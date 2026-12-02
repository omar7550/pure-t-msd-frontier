"""Exact certificates for distance-4 pure-T factories from one-copy (u | u+v) designs (qc-lab, Python 3.12 via uv).

A design file gives L, r, the punctured points P (increasing) and the punctured copy h(p) of each
point.  The script rebuilds the parent W = {(a, a + b) : a in RM(r, L), b in RM(1, L)}
(``qc_lab.msd_uuv.uuv_parent``), punctures the coordinates h(p) * 2^L + p with ``puncture`` of
``qc_lab.msd_triorthogonal`` and proves, with integers only:

  * pure-T moments: every single, pair and triple overlap parity of the N rows
    (``verify_pure_t_factory``: outputs odd, everything else even);
  * GF(2) ranks: checks independent, outputs independent modulo the checks; columns nonzero and
    pairwise distinct;
  * the Z-distance d_Z = min{ wt(e) : G_0 e = 0 and G_1 e != 0 } equals 4, by three exhaustive
    engines that read the same (label, syndrome) columns: ``qc_lab.msd_uuv.distance4_analysis``
    (Python), ``scripts/msd_dz_enum.c`` and ``scripts/msd_mitm.c`` (C11, compiled here with
    -Wall -Wextra -Werror and UBSan).  Each counts every accepted fault set of size 1, 2 and 3 (none
    is harmful) and every accepted harmful fault set of size 4 (A_4), and one weight-4 witness is
    re-checked at the definition level;
  * the comparison with the pinned populations (catalogue rows passing the stated gate filter, applied
    through ``uuv_d4_catalogue_gates.json``; TABLE V of arXiv:2610.06535v1 as stored in the snapshot) and
    with the distance-4 members of Lemma 4.1 of arXiv:2608.24000v1 (``uuv_d4_lemma41_family.json``),
    with gamma enclosed by exact rational bounds and every same-distance comparison decided by integer
    cross-multiplication.

The explicit matrix is written to a deterministic gzip sidecar next to the certificate, and its
digests are recorded.

Usage:
    uv run python scripts/certify_msd_uuv.py data/msd_triorthogonal/designs/uuv12_6626_1566.json \
        --out data/msd_triorthogonal/qc-msd-6626-1566-4.json
"""

from __future__ import annotations

import argparse
import gzip
import hashlib
import json
import subprocess
import tempfile
import time
from pathlib import Path
from typing import Any

from qc_lab.msd_triorthogonal import (
    columns_from_rows,
    columns_sha256,
    labels_and_syndromes,
    puncture,
    verify_pure_t_factory,
    witness_is_accepted_harmful,
)
from qc_lab.msd_uuv import (
    decimal_bounds,
    distance4_analysis,
    gamma_interval,
    same_distance_gamma_order,
    uuv_design_punctures,
    uuv_parent,
)

ROOT = Path(__file__).resolve().parent.parent
SNAPSHOT = ROOT / "data" / "msd_triorthogonal" / "frontier_snapshot.json"
GATES = ROOT / "data" / "msd_triorthogonal" / "uuv_d4_catalogue_gates.json"
FAMILY = ROOT / "data" / "msd_triorthogonal" / "uuv_d4_lemma41_family.json"
POPULATION_A_FILTER = "gate_family == 'T' and gate == '0+1+...+(k-1)'"
PAPER_KEY = "paper_2610_06535_v1_table_V"  # stored in the snapshot under the key "paper_2610_06535_table1"
CFLAGS = ["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-DNDEBUG", "-fsanitize=undefined",
          "-fno-sanitize-recover=all"]
SOURCES = [
    "src/qc_lab/msd_triorthogonal.py",
    "src/qc_lab/msd_uuv.py",
    "scripts/certify_msd_uuv.py",
    "scripts/msd_dz_enum.c",
    "scripts/msd_mitm.c",
    "scripts/msd_uuv_prior_art.py",
]
CERTIFIED_PROPERTY = (
    "Z-distance of the factory: d_Z = min{ wt(e) : e in GF(2)^n, G_0 e = 0, G_1 e != 0 }, the smallest number "
    "of input Z faults that pass every check (accepted) and flip at least one output (harmful); equivalently "
    "the Z-distance of the CSS code with X-stabilisers G_0, X-logicals G_1 and Z-stabilisers ker G. This is "
    "the distance d of the catalogue (theory/01_factories_and_distance.md, section Circuit distance) and of "
    "gamma = log(n/k)/log(d)"
)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def source_digest() -> dict[str, Any]:
    files = {name: sha256_bytes((ROOT / name).read_bytes()) for name in SOURCES}
    combined = sha256_bytes("".join(f"{k}:{v}\n" for k, v in sorted(files.items())).encode())
    return {"source_sha256": combined, "files": files}


def write_columns(cols: list[tuple[int, int]], k: int, r: int, path: Path) -> None:
    with path.open("w") as fh:
        fh.write(f"{len(cols)} {k} {r}\n")
        for label, syn in cols:
            fh.write(f"{label:x} {syn:x}\n")


def run_engine(source: str, rows: list[int], k: int, inp: Path, wmax: int, workdir: Path) -> dict[str, Any]:
    exe = workdir / Path(source).stem
    if not exe.exists():
        subprocess.run(["cc", *CFLAGS, "-o", str(exe), str(ROOT / source)], check=True, capture_output=True)
    t0 = time.perf_counter()
    out = subprocess.run([str(exe), str(inp), str(wmax)], check=True, capture_output=True, text=True).stdout
    records = [json.loads(line) for line in out.splitlines() if line.strip()]
    result: dict[str, Any] = {"engine": f"{Path(source).name} (C11, exhaustive)", "cflags": " ".join(CFLAGS),
                              "per_weight": records, "seconds": round(time.perf_counter() - t0, 3)}
    last = records[-1]
    if "d_Z" in last:
        result["d_Z"] = last["d_Z"]
        result["A_d"] = last["accepted_harmful"]
        result["witness"] = last["witness"]
        if not witness_is_accepted_harmful(rows, k, last["witness"]):
            raise RuntimeError(f"{source} witness failed the definition-level re-check")
    else:
        result["d_Z_lower_bound"] = last["d_Z_lower_bound"]
    return result


def gamma_record(n: int, k: int, d: int) -> dict[str, Any]:
    lo, hi = gamma_interval(n, k, d)
    dlo, dhi = decimal_bounds(lo, hi, 9)
    return {"expression": f"ln({n}/{k})/ln({d})", "lower_9dp": dlo, "upper_9dp": dhi}


def population_a(snap: dict[str, Any], gates: dict[str, Any]) -> tuple[list[dict], list[dict]]:
    """The snapshot's catalogue rows that pass POPULATION_A_FILTER, and those that do not (with their gate)."""
    kept, left_out = [], []
    for e in snap["live_catalog"]["pure_T"]:
        family, gate = gates["gates"][e["label"]]
        if family == "T" and gate == "+".join(str(i) for i in range(e["k"])):
            kept.append(e)
        else:
            left_out.append({**e, "gate_family": family, "gate": gate})
    return kept, left_out


def frontier(n: int, k: int, d: int, snap: dict[str, Any], gates: dict[str, Any]) -> dict[str, Any]:
    """Same-distance comparison with both pinned populations; every decision is an integer comparison."""
    out: dict[str, Any] = {"gamma": gamma_record(n, k, d), "sources": {}}
    kept, left_out = population_a(snap, gates)
    populations = {"live_catalog": (kept, "d_is_exact"), PAPER_KEY: (snap["paper_2610_06535_table1"]["pure_T"],
                                                                     "d_lower_bound_only")}
    for name, (population, status_key) in populations.items():
        rows = [e for e in population if e["d"] == d]
        if name == "live_catalog":
            exact = [e for e in rows if e.get("d_is_exact") is True]
        else:
            exact = [e for e in rows if e.get("d_lower_bound_only") is False]
        other = [e for e in rows if e not in exact]
        best = exact[0] if exact else None  # exact minimum of n/k, by integer comparisons only
        for e in exact:
            if same_distance_gamma_order(e["n"], e["k"], best["n"], best["k"]) < 0:
                best = e
        lower_than_all_exact = all(same_distance_gamma_order(n, k, e["n"], e["k"]) < 0 for e in exact)
        dominated_by = [e for e in population if e["n"] <= n and e["k"] >= k and e["d"] >= d]
        rec = {
            "population_rows": len(population),
            "rows_with_stated_d": len(rows),
            "rows_with_stated_d_and_exact_status": len(exact),
            "rows_with_stated_d_other_status": len(other),
            "status_field": status_key,
            "max_n_of_rows_with_stated_d": max((e["n"] for e in rows), default=None),
            "lowest_gamma_exact_row": None if best is None else {
                "n": best["n"], "k": best["k"], "d": d, **({"label": best["label"]} if "label" in best else {}),
                "gamma": gamma_record(best["n"], best["k"], d)},
            "ours_lower_than_every_exact_row": lower_than_all_exact,
            "integer_test_against_lowest": None if best is None else {
                "lhs_n_ours_times_k_row": n * best["k"], "rhs_n_row_times_k_ours": best["n"] * k},
            "rows_dominating_ours": [{key: e[key] for key in ("n", "k", "d")} for e in dominated_by],
        }
        if name == "live_catalog":
            rec["filter"] = POPULATION_A_FILTER
            rec["snapshot_rows_left_out"] = [{key: e[key] for key in ("label", "n", "k", "d", "gate_family", "gate")}
                                             for e in left_out]
        else:
            rec["snapshot_key"] = "paper_2610_06535_table1"
            rec["printed_table"] = "TABLE V of arXiv:2610.06535v1"
        out["sources"][name] = rec
    return out


def lemma41_comparison(name: str, family: dict[str, Any]) -> dict[str, Any]:
    """Where the distance-4 members of Lemma 4.1 of arXiv:2608.24000v1 first fall below this factory."""
    first = family["all_members_d4"]["first_m_below"][name]
    one = family["one_parameter_family"]["first_r_below"][name]
    return {
        "family_data": "data/msd_triorthogonal/uuv_d4_lemma41_family.json",
        "ours_below_every_d4_member_with_m_at_most": first["m"] - 1,
        "first_member_below_ours": first,
        "one_parameter_family_first_r_below_ours": one,
    }


def comparison_scope(n: int, k: int, fr: dict[str, Any], lem: dict[str, Any]) -> str:
    a, b = fr["sources"]["live_catalog"], fr["sources"][PAPER_KEY]
    mm = lem["ours_below_every_d4_member_with_m_at_most"]
    return (f"[[{n},{k},4]] has gamma below every d = 4 row of population (a) ({a['rows_with_stated_d']} rows: catalogue "
            f"rows with {POPULATION_A_FILTER}) and of population (b) ({b['rows_with_stated_d']} rows: {b['printed_table']}), "
            f"and below every d = 4 member of Lemma 4.1 of arXiv:2608.24000v1 with m <= {mm}, that is with n < 2^{mm}; "
            f"members with m >= {mm + 1} include lower ones, the first at m = {lem['first_member_below_ours']['m']}")


def certify(design_path: Path, out_path: Path, buckets: int) -> dict[str, Any]:
    design = json.loads(design_path.read_text())
    L, r = design["L"], design["r"]
    points, copies = design["points"], design["copies"]
    J = uuv_design_punctures(L, points, copies)
    parent = uuv_parent(L, r)
    timing: dict[str, float] = {}
    t0 = time.perf_counter()
    rows, kept = puncture(parent, 2 << L, J)
    timing["puncture"] = round(time.perf_counter() - t0, 3)
    k, n = len(J), len(kept)
    t0 = time.perf_counter()
    oracle = verify_pure_t_factory(rows, k, n)
    timing["oracle"] = round(time.perf_counter() - t0, 3)
    if not (oracle["moments_ok"] and oracle["checks_independent"] and oracle["outputs_independent_mod_checks"]
            and oracle["reduced"] and oracle["d_ge_3"]):
        raise RuntimeError(f"factory fails the exact oracle: { {key: oracle[key] for key in oracle if key != 'A_3'} }")
    cols = labels_and_syndromes(rows, k, n)
    t0 = time.perf_counter()
    d4 = distance4_analysis(cols, buckets)
    timing["python_distance4"] = round(time.perf_counter() - t0, 3)
    if not d4["d_ge_4"] or d4["weight4_witness"] is None:
        raise RuntimeError(f"distance-4 analysis fails: {d4}")
    if not witness_is_accepted_harmful(rows, k, d4["weight4_witness"]):
        raise RuntimeError("weight-4 witness failed the definition-level re-check")
    cert: dict[str, Any] = {"certified_property": CERTIFIED_PROPERTY,
                            "exact_oracle": {key: oracle[key] for key in oracle if key not in ("A_3",)},
                            "python_distance4": d4}
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        inp = work / "factory.txt"
        write_columns(cols, k, len(rows) - k, inp)
        cert["c11_msd_dz_enum"] = run_engine("scripts/msd_dz_enum.c", rows, k, inp, 4, work)
        cert["c11_msd_mitm"] = run_engine("scripts/msd_mitm.c", rows, k, inp, 4, work)
    found = {"python_distance4": 4 if d4["d_ge_4"] else None, "msd_dz_enum": cert["c11_msd_dz_enum"].get("d_Z"),
             "msd_mitm": cert["c11_msd_mitm"].get("d_Z")}
    if set(found.values()) != {4}:
        raise RuntimeError(f"exact engines disagree: {found}")
    for engine in ("c11_msd_dz_enum", "c11_msd_mitm"):
        per = cert[engine]["per_weight"]
        if [rec["weight"] for rec in per] != [1, 2, 3, 4] or any(rec["accepted_harmful"] for rec in per[:3]):
            raise RuntimeError(f"{engine}: unexpected per-weight record {per}")
    a4 = {d4["A_4"], cert["c11_msd_dz_enum"]["A_d"], cert["c11_msd_mitm"]["A_d"]}
    if len(a4) != 1:
        raise RuntimeError(f"A_4 counts disagree: {a4}")
    cert["d_Z"] = 4
    cert["A_4"] = d4["A_4"]
    cert["d_Z_exact_engines"] = sorted(found)
    cert["seconds"] = timing
    # explicit matrix in a deterministic gzip sidecar
    matrix = {"row_encoding": "hex, bit t = kept parent coordinate kept[t] (increasing order)",
              "kept_coordinates": kept,
              "G1_rows_hex": [f"{row:x}" for row in rows[:k]],
              "G0_rows_hex": [f"{row:x}" for row in rows[k:]]}
    raw = (json.dumps(matrix, separators=(",", ":")) + "\n").encode("ascii")
    side = out_path.with_name(out_path.name.replace(".json", ".matrix.json.gz"))
    gz = gzip.compress(raw, compresslevel=9, mtime=0)
    side.write_bytes(gz)
    snap = json.loads(SNAPSHOT.read_text())
    fr = frontier(n, k, 4, snap, json.loads(GATES.read_text()))
    lem = lemma41_comparison(out_path.name, json.loads(FAMILY.read_text()))
    out = {
        "claim": f"[[{n},{k},4]] pure-T^{k} generalised triorthogonal factory (binary CSS), d_Z = 4 exactly",
        "parameters": {"n": n, "k": k, "d_Z": 4, "r": len(rows) - k, "N": len(rows)},
        "construction": {
            "family": "(u | u+v) weighted Reed-Muller parent, one-copy design",
            "L": L, "r": r, "punctures": J, "k": k, "N": len(rows),
            "convention": "parent rows (m, m) for the monomials m = x^S, |S| <= r, S increasing as a bit mask, "
                          "then (0, b) for b = 1, x_0..x_{L-1}; coordinate y*2^L + x is point x in copy y; "
                          "the design punctures h(p)*2^L + p for every point p of P (increasing); each "
                          "puncture in list order turns the first unchosen row that is 1 there into the next "
                          "output and is added to every other row that is 1 there; checks are the unchosen "
                          "rows in parent order",
        },
        "design": {"file": design_path.name, "sha256": sha256_bytes(design_path.read_bytes())},
        "matrix": {
            "sidecar": side.name,
            "sidecar_gzip_sha256": sha256_bytes(gz),
            "sidecar_json_sha256": sha256_bytes(raw),
            "columns_sha256": columns_sha256(sorted(columns_from_rows(rows, n))),
            "columns_convention": "each column the sorted list of wires it touches (outputs 0..k-1, checks "
                                  "k..N-1), the list sorted lexicographically",
        },
        "verification": cert,
        "frontier": {"snapshot": "data/msd_triorthogonal/frontier_snapshot.json",
                     "snapshot_sha256": sha256_bytes(SNAPSHOT.read_bytes()),
                     "catalogue_gates": "data/msd_triorthogonal/uuv_d4_catalogue_gates.json",
                     "catalogue_gates_sha256": sha256_bytes(GATES.read_bytes()), **fr},
        "lemma41_family": {**lem, "family_data_sha256": sha256_bytes(FAMILY.read_bytes())},
        "comparison_scope": comparison_scope(n, k, fr, lem),
        "provenance": source_digest(),
    }
    out_path.write_text(json.dumps(out, indent=1, default=str) + "\n")
    return out


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("design", type=Path)
    ap.add_argument("--out", required=True, type=Path)
    ap.add_argument("--buckets", type=int, default=16, help="passes of the Python A_4 count (memory bound)")
    args = ap.parse_args()
    out = certify(args.design, args.out, args.buckets)
    p = out["parameters"]
    f = out["frontier"]
    print(f"[[{p['n']},{p['k']},4]] A_4={out['verification']['A_4']} engines={out['verification']['d_Z_exact_engines']} "
          f"gamma in [{f['gamma']['lower_9dp']}, {f['gamma']['upper_9dp']}] "
          f"lower than every exact d=4 row: {[s['ours_lower_than_every_exact_row'] for s in f['sources'].values()]}; "
          f"{out['comparison_scope']}")


if __name__ == "__main__":
    main()
