"""Exact certificates for pure-T triorthogonal magic-state factories (qc-lab, Python 3.12 via uv).

Subcommands
-----------
snapshot   Parse the frontier of arXiv:2610.06535 (Tables 1-3, from its TeX source) and of the live
           factory catalogue (master_catalog.json + master_catalog_large.json at a given commit)
           into ``data/msd_triorthogonal/frontier_snapshot.json``.  Run once; inputs are local
           downloads whose SHA-256 is recorded.
baselines  Re-verify the published [[15,1,3]], [[49,1,5]], [[63,11,3]] and [[127,23,3]] matrices
           (tests/fixtures/msd_baselines.json) with every engine below.
design     Rebuild a one-copy four-block design (L, removed flats, Z, h1, h2 -- or cubic forms C1, C2)
           and certify the factory it defines.

Engines (all exact unless stated):
  * pure-T moments: every single, pair and triple overlap parity of the N rows (Python ints);
  * GF(2) ranks: checks independent, outputs independent modulo the checks;
  * d_Z by the syndrome criterion (reduced factory: d_Z >= 3 iff syndromes nonzero and distinct),
    with an explicit weight-d witness re-checked at the definition level;
  * d_Z by ``scripts/msd_dz_enum.c`` (C11, compiled here with -Wall -Wextra -Werror and UBSan):
    exhaustive counts of accepted and accepted-harmful fault sets of each size up to d;
  * d_Z by the integer-only Brouwer-Zimmermann engine of ``qc_lab.distance_ilp``;
  * d_Z by the HiGHS MILP of ``qc_lab.distance_ilp`` (floating-point cross-check only).

Usage:
    uv run python scripts/certify_msd_triorthogonal.py baselines --out data/msd_triorthogonal/baseline_reproduction.json
    uv run python scripts/certify_msd_triorthogonal.py design data/msd_triorthogonal/designs/fb8_798_226.json \
        --out data/msd_triorthogonal/qc-msd-798-226-3.json
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import re
import subprocess
import tempfile
import time
from pathlib import Path
from typing import Any

from qc_lab.distance_ilp import DistanceError, prove_css_side_distance
from qc_lab.msd_triorthogonal import (
    columns_from_rows,
    columns_sha256,
    css_matrices,
    cubic_form_points,
    design_punctures,
    four_block_parent,
    four_block_points,
    gamma,
    labels_and_syndromes,
    one_copy_design_conditions,
    puncture,
    rows_from_columns,
    verify_pure_t_factory,
    witness_is_accepted_harmful,
)

ROOT = Path(__file__).resolve().parent.parent
C_SOURCE = ROOT / "scripts" / "msd_dz_enum.c"
SNAPSHOT = ROOT / "data" / "msd_triorthogonal" / "frontier_snapshot.json"
CFLAGS = ["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-DNDEBUG", "-fsanitize=undefined",
          "-fno-sanitize-recover=all"]
SOURCES = [
    "src/qc_lab/msd_triorthogonal.py",
    "src/qc_lab/distance_ilp.py",
    "scripts/certify_msd_triorthogonal.py",
    "scripts/msd_dz_enum.c",
]


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def source_digest() -> dict[str, str]:
    """SHA-256 of every source file the certificate depends on, plus one combined digest."""
    files = {name: sha256_file(ROOT / name) for name in SOURCES}
    combined = hashlib.sha256("".join(f"{k}:{v}\n" for k, v in sorted(files.items())).encode()).hexdigest()
    return {"source_sha256": combined, "files": files}


# ----------------------------------------------------------------------------- C11 enumerator


def run_c_enumerator(rows: list[int], k: int, n: int, wmax: int, workdir: Path) -> dict[str, Any]:
    exe = workdir / "msd_dz_enum"
    if not exe.exists():
        subprocess.run(["cc", *CFLAGS, "-o", str(exe), str(C_SOURCE)], check=True, capture_output=True)
    cols = labels_and_syndromes(rows, k, n)
    r = len(rows) - k
    inp = workdir / "factory.txt"
    with inp.open("w") as fh:
        fh.write(f"{n} {k} {r}\n")
        for label, syn in cols:
            fh.write(f"{label:x} {syn:x}\n")
    t0 = time.perf_counter()
    out = subprocess.run([str(exe), str(inp), str(wmax)], check=True, capture_output=True, text=True).stdout
    seconds = round(time.perf_counter() - t0, 3)
    records = [json.loads(line) for line in out.splitlines() if line.strip()]
    result: dict[str, Any] = {"engine": "msd_dz_enum.c (C11, exhaustive)", "cflags": " ".join(CFLAGS),
                              "per_weight": records, "seconds": seconds}
    last = records[-1]
    if "d_Z" in last:
        result["d_Z"] = last["d_Z"]
        result["A_d"] = last["accepted_harmful"]
        result["witness"] = last["witness"]
        if not witness_is_accepted_harmful(rows, k, last["witness"]):
            raise RuntimeError("C enumerator witness failed definition-level re-check")
    else:
        result["d_Z_lower_bound"] = last["d_Z_lower_bound"]
    return result


# ----------------------------------------------------------------------------- BZ + MILP


def run_distance_ilp(rows: list[int], k: int, n: int, time_limit: float, max_candidates: int) -> dict[str, Any]:
    hx, hz = css_matrices(rows, k, n)
    out: dict[str, Any] = {}
    t0 = time.perf_counter()
    try:
        cert = prove_css_side_distance(hx, hz, "Z", method="gf2", max_candidates=max_candidates)
        out["brouwer_zimmermann"] = {"d_Z": cert.distance, "lower_bound_exact": cert.lower_bound_exact,
                                     "witness_support": [j for j, b in enumerate(cert.witness) if b],
                                     "stats": cert.stats, "seconds": round(time.perf_counter() - t0, 3)}
    except DistanceError as exc:
        out["brouwer_zimmermann"] = {"error": str(exc)}
    t0 = time.perf_counter()
    try:
        cert = prove_css_side_distance(hx, hz, "Z", method="milp", time_limit=time_limit)
        out["highs_milp"] = {"d_Z": cert.distance, "lower_bound_exact": cert.lower_bound_exact,
                             "witness_support": [j for j, b in enumerate(cert.witness) if b],
                             "stats": cert.stats, "seconds": round(time.perf_counter() - t0, 3)}
    except DistanceError as exc:
        out["highs_milp"] = {"error": str(exc), "seconds": round(time.perf_counter() - t0, 3)}
    return out


# ----------------------------------------------------------------------------- frontier


def load_snapshot() -> dict[str, Any]:
    return json.loads(SNAPSHOT.read_text())


def frontier_comparison(n: int, k: int, d: int, snap: dict[str, Any]) -> dict[str, Any]:
    """gamma against both sources: best same-d gamma at n' <= n, and Pareto dominance."""
    g = gamma(n, k, d)
    out: dict[str, Any] = {"n": n, "k": k, "d": d, "gamma": round(g, 6), "n_over_k": round(n / k, 6)}
    for name in ("paper_2610_06535_table1", "live_catalog"):
        entries = snap[name]["pure_T"]
        same_d = [e for e in entries if e["d"] == d and e["n"] <= n]
        best = min(same_d, key=lambda e: gamma(e["n"], e["k"], d), default=None)
        dominators = [e for e in entries if e["n"] <= n and e["k"] >= k and e["d"] >= d]
        out[name] = {
            "best_same_d_at_n_le": None if best is None else {
                "n": best["n"], "k": best["k"], "d": d, "gamma": round(gamma(best["n"], best["k"], d), 6),
                **({"label": best["label"]} if "label" in best else {})},
            "strictly_lower_gamma": best is None or g < gamma(best["n"], best["k"], d) - 1e-12,
            "dominated_by": [{key: e[key] for key in ("n", "k", "d") if key in e} for e in dominators][:5],
        }
    t3 = snap["paper_2610_06535_table3"]
    row = next((e for e in t3 if e["d"] == d), None)
    if row is not None:
        out["paper_table3_same_d"] = {**row, "beats": g < row["gamma_exact"] - 1e-12}
    return out


def build_snapshot(tex: Path, catalog_dir: Path, commit: str, out: Path) -> None:
    src = tex.read_text(encoding="utf-8")
    start = src.index(r"\label{tab:catalogue}")
    end = src.index(r"\label{tab:catalogue-mixed}")
    ents = re.findall(r"(\d+)\s*&\s*\$\\factory\{(\d+)\}\{(\d+)\}\{(\\geq?\s*)?(\d+)\}\$\s*&\s*(\d+)", src[start:end])
    table1 = sorted(({"idx": int(i), "n": int(n), "k": int(k), "d": int(d), "d_lower_bound_only": bool(ge),
                      "N": int(big_n)} for i, n, k, ge, d, big_n in ents), key=lambda e: e["idx"])
    if len(table1) != 220:
        raise RuntimeError(f"parsed {len(table1)} Table-1 rows, expected 220")
    t3 = []
    for m in re.finditer(r"\$(\d)\$ & \$\\factory\{(\d+)\}\{(\d+)\}\{(\d)\}\$ & \$([\d.]+)\$ & "
                         r"\$\\factory\{(\d+)\}\{(\d+)\}\{(\d)\}\$ & \$\\mathbf\{([\d.]+)\}\$", src):
        d = int(m.group(1))
        n, k = int(m.group(6)), int(m.group(7))
        t3.append({"d": d, "haah_hastings": {"n": int(m.group(2)), "k": int(m.group(3)), "gamma": float(m.group(5))},
                   "n": n, "k": k, "gamma_printed": float(m.group(9)), "gamma_exact": round(gamma(n, k, d), 6)})
    t2 = [{"output": m.group(1), "n": int(m.group(2)), "k": int(m.group(3)), "d": int(m.group(4)), "N": int(m.group(5))}
          for m in re.finditer(r"^\$(.+?)\$ & \$\\factory\{(\d+)\}\{(\d+)\}\{(\d+)\}\$ & (\d+)\\\\", src, re.M)]
    files = {}
    live = []
    for fname in ("master_catalog.json", "master_catalog_large.json"):
        path = catalog_dir / fname
        files[fname] = sha256_file(path)
        for row in json.loads(path.read_text())["factories"]:
            if row.get("gate_family") != "T":
                continue
            parts = row["gate"].split("+")
            if len(parts) != row["k"] or not all(p.strip().isdigit() for p in parts):
                continue
            live.append({"n": row["n"], "k": row["k"], "d": row["d"], "N": row["N"],
                         "d_is_exact": row.get("d_is_exact"), "label": row.get("catalog_label")})
    live.sort(key=lambda e: (e["d"], e["n"], -e["k"]))
    snap = {
        "paper_2610_06535_table1": {"source": "arXiv:2610.06535v1 TeX source, Table 1 (tab:catalogue)",
                                    "tex_sha256": sha256_file(tex), "pure_T": table1},
        "paper_2610_06535_table2": t2,
        "paper_2610_06535_table3": t3,
        "live_catalog": {"source": "https://github.com/shubhamj810/magic-state-factory-repo",
                         "commit": commit, "files_sha256": files,
                         "filter": "gate_family == 'T' and gate == '0+1+...+(k-1)' (pure T^k)",
                         "pure_T": live},
    }
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(snap, indent=1) + "\n")
    print(f"snapshot: {len(table1)} Table-1 rows, {len(t2)} Table-2 rows, {len(t3)} Table-3 rows, "
          f"{len(live)} live pure-T rows")


# ----------------------------------------------------------------------------- certification


def certify_rows(rows: list[int], k: int, n: int, *, expect_d: int, time_limit: float,
                 max_candidates: int, workdir: Path) -> dict[str, Any]:
    t0 = time.perf_counter()
    oracle = verify_pure_t_factory(rows, k, n)
    oracle["seconds"] = round(time.perf_counter() - t0, 3)
    if not (oracle["moments_ok"] and oracle["checks_independent"] and oracle["outputs_independent_mod_checks"]
            and oracle["reduced"]):
        raise RuntimeError(f"factory fails the exact oracle: {oracle}")
    cert: dict[str, Any] = {"exact_oracle": oracle}
    cert["c11_enumerator"] = run_c_enumerator(rows, k, n, expect_d, workdir)
    cert.update(run_distance_ilp(rows, k, n, time_limit, max_candidates))
    found = {"c11": cert["c11_enumerator"].get("d_Z"), "bz": cert["brouwer_zimmermann"].get("d_Z")}
    if expect_d == 3:
        found["syndrome_criterion"] = 3 if oracle["d_ge_3"] and oracle["weight3_witness"] else None
        if oracle["weight3_witness"] and not witness_is_accepted_harmful(rows, k, oracle["weight3_witness"]):
            raise RuntimeError("weight-3 witness failed re-check")
    exact = {key: v for key, v in found.items() if v is not None}
    if set(exact.values()) != {expect_d} or len(exact) < 2:
        raise RuntimeError(f"exact engines disagree or fail: {found}")
    cert["d_Z"] = expect_d
    cert["d_Z_exact_engines"] = sorted(exact)
    milp = cert["highs_milp"].get("d_Z")
    cert["milp_agrees"] = milp == expect_d if milp is not None else None
    return cert


def sorted_catalog_columns(rows: list[int], n: int) -> list[list[int]]:
    return sorted(columns_from_rows(rows, n))


def cmd_baselines(args: argparse.Namespace) -> None:
    fixture = json.loads((ROOT / "tests" / "fixtures" / "msd_baselines.json").read_text())
    snap = load_snapshot()
    results = {"source": {key: fixture[key] for key in ("source", "source_commit", "source_file", "license")},
               "provenance": source_digest(), "factories": {}}
    with tempfile.TemporaryDirectory() as tmp:
        for label, fac in fixture["factories"].items():
            if columns_sha256(fac["columns"]) != fac["columns_sha256"]:
                raise RuntimeError(f"{label}: fixture columns digest mismatch")
            rows = rows_from_columns(fac["columns"], fac["N"])
            cert = certify_rows(rows, fac["k"], fac["n"], expect_d=fac["d"], time_limit=args.milp_time_limit,
                                max_candidates=args.max_candidates, workdir=Path(tmp))
            a_d = cert["c11_enumerator"].get("A_d")
            cert["catalog_A_d"] = fac["A_d"]
            cert["A_d_matches_catalog"] = a_d == fac["A_d"]
            cert["gamma"] = round(gamma(fac["n"], fac["k"], fac["d"]), 6)
            cert["frontier"] = frontier_comparison(fac["n"], fac["k"], fac["d"], snap)
            results["factories"][label] = cert
            print(f"{label}: d_Z={cert['d_Z']} engines={cert['d_Z_exact_engines']} milp={cert['milp_agrees']} "
                  f"A_d={a_d} (catalog {fac['A_d']}) gamma={cert['gamma']}")
    Path(args.out).write_text(json.dumps(results, indent=1, default=str) + "\n")


def design_h_points(design: dict[str, Any]) -> tuple[list[int], list[int]]:
    """h_1, h_2 as point lists: given directly, or as cubic forms C_1, C_2 (no removed flats)."""
    if "h1_points" in design:
        return sorted(design["h1_points"]), sorted(design["h2_points"])
    if design.get("removed_flats"):
        raise ValueError("cubic-form designs are defined on the full space only")
    return cubic_form_points(design["L"], design["C1"]), cubic_form_points(design["L"], design["C2"])


def cmd_design(args: argparse.Namespace) -> None:
    design = json.loads(Path(args.design).read_text())
    L = design["L"]
    flats = design.get("removed_flats", [])
    points = four_block_points(L, flats)
    size = len(points)
    h1, h2 = design_h_points(design)
    J = design_punctures(L, flats, design["Z"], h1, h2)
    if "J" in design and design["J"] != J:
        raise RuntimeError("design puncture list does not match its (Z, h1, h2) rebuild")
    rows, kept = puncture(four_block_parent(L, flats), 4 * size, J)
    k = len(J)
    n = len(kept)
    t0 = time.perf_counter()
    conditions = one_copy_design_conditions(L, flats, design["Z"], h1, h2)
    conditions["seconds"] = round(time.perf_counter() - t0, 3)
    if not conditions["d_ge_3_predicted"]:
        raise RuntimeError(f"design fails the one-copy syndrome conditions: {conditions}")
    snap = load_snapshot()
    with tempfile.TemporaryDirectory() as tmp:
        cert = certify_rows(rows, k, n, expect_d=3, time_limit=args.milp_time_limit,
                            max_candidates=args.max_candidates, workdir=Path(tmp))
    cert["one_copy_design_conditions"] = conditions
    cols = sorted_catalog_columns(rows, n)
    out = {
        "claim": f"[[{n},{k},3]] pure-T^{k} generalised triorthogonal factory (binary CSS), d_Z = 3 exactly",
        "parameters": {"n": n, "k": k, "d_Z": 3, "r": len(rows) - k, "N": len(rows),
                       "gamma": round(gamma(n, k, 3), 6), "n_over_k": round(n / k, 6)},
        "construction": {
            "family": "four-block", "L": L, "removed_flats": flats, "punctures": J, "k": k, "N": len(rows),
            "convention": "the four-block family of the factory catalogue: S = F_2^L minus the removed 4-flats "
                          "[o,d1,d2,d3,d4], points numbered 0..M-1 increasing; coordinate b*M+i is point i in "
                          "block b; parent rows (f,f,f,f) for the reduced basis of F = (1, x_i, x_i x_j on S)^perp, "
                          "then (0,a,0,a) and (0,0,a,a) for a = 1, x_0..x_{L-1}; each puncture in list order "
                          "turns the first unchosen row that is 1 there into the next output and is added to "
                          "every other row that is 1 there; checks are the unchosen rows in parent order",
        },
        "design": {
            "kind": "one-copy design: puncture b(p)*M + i(p), b(p) = h1(p) + 2*h2(p), for every p in S outside Z",
            "Z": sorted(design["Z"]), "h1_points": h1, "h2_points": h2,
            **({"C1": design["C1"], "C2": design["C2"],
                "cubic_rule": "h_s = sum over T in C_s of the monomial x^(complement of T)"} if "C1" in design else {}),
            "z_support": design.get("z_support"), "extra_points": design.get("extra_points"),
        },
        "matrix": {
            "row_encoding": "hex, bit t = kept parent coordinate kept[t] (increasing order)",
            "kept_coordinates": kept,
            "G1_rows_hex": [f"{row:x}" for row in rows[:k]],
            "G0_rows_hex": [f"{row:x}" for row in rows[k:]],
            "columns_sha256": columns_sha256(cols),
            "columns_convention": "catalogue convention: each column the sorted list of wires it touches "
                                  "(outputs 0..k-1, checks k..N-1), the list sorted lexicographically",
        },
        "verification": cert,
        "frontier": frontier_comparison(n, k, 3, snap),
        "provenance": source_digest(),
    }
    Path(args.out).write_text(json.dumps(out, indent=1, default=str) + "\n")
    f = out["frontier"]
    print(f"[[{n},{k},3]] gamma={out['parameters']['gamma']} engines={cert['d_Z_exact_engines']} "
          f"milp={cert['milp_agrees']} A_3={cert['c11_enumerator'].get('A_d')} | paper best<=n: "
          f"{f['paper_2610_06535_table1']['best_same_d_at_n_le']} | live best<=n: "
          f"{f['live_catalog']['best_same_d_at_n_le']}")


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    s = sub.add_parser("snapshot")
    s.add_argument("--paper-tex", required=True, type=Path)
    s.add_argument("--catalog-dir", required=True, type=Path)
    s.add_argument("--commit", required=True)
    s.add_argument("--out", type=Path, default=SNAPSHOT)
    for name in ("baselines", "design"):
        p = sub.add_parser(name)
        if name == "design":
            p.add_argument("design")
        p.add_argument("--out", required=True)
        p.add_argument("--milp-time-limit", type=float, default=600.0)
        p.add_argument("--max-candidates", type=int, default=20_000_000)
    args = ap.parse_args()
    if args.cmd == "snapshot":
        build_snapshot(args.paper_tex, args.catalog_dir, args.commit, args.out)
    elif args.cmd == "baselines":
        cmd_baselines(args)
    else:
        cmd_design(args)


if __name__ == "__main__":
    main()
