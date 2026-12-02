"""Exact certification pipeline for MSD Phase 3 one-copy (u | u+v) distance-4 pure-T factories.

For each Phase 3 design file in ``data/msd_triorthogonal/phase3/designs/``:
  1. Verifies Lemma 1 (2r + 1 < L) and Bravyi-Haah puncturing triorthogonality closure
     via ``scripts/verify_msd_uuv_phase3_triorth.py`` (plus full Python ``verify_pure_t_factory``
     and Phase 1/2 ``msd_dz_enum.c`` / ``msd_mitm.c`` cross-check for L <= 12).
  2. Compiles and runs TWO algorithmically independent C11 exact distance-4 verifiers
     (with -std=c11 -O3 -Wall -Wextra -Werror -DNDEBUG -fsanitize=undefined
     -fno-sanitize-recover=all -pthread):
       - Engine 1 (``scripts/msd_uuv_phase3_verify_hash.c``): forward M4RI RREF on [A|_P | A|_Z],
         exact Schur-complement rank check, 100% single + 100% pair + ~1M stratified triple
         moments directly on kept columns, Bloom bit-filter + open-addressing hash table
         exhaustive w=1,2,3 check, raw matrix-level weight-4 witness check (and exact A_4 for L <= 12).
       - Engine 2 (``scripts/msd_uuv_phase3_verify_sort.c``): right-to-left transposed RREF
         building G_0 on full 2^(L+1) coordinates (verifying G_0|_J == 0 before dropping J),
         16-bit top-prefix radix-bucketed qsort sorted-array exhaustive w=1,2,3 check (zero
         hash tables), and direct raw parent-monomial harmfulness check of weight-4 witness.
  3. Recomputes exact rational outward-rounded 9-decimal gamma enclosures and exact integer
     frontier comparisons against:
       - Population (a): magic-state-factory-repo (pinned commit 7f738166..., 98 exact d=4 rows)
       - Population (b): TABLE V of arXiv:2610.06535v1 (28 exact d=4 rows)
       - Phase 2 flagship: [[6626, 1566, 4]]
       - Sub-linearity criterion: n < 4 * k (<=> gamma = ln(n/k)/ln(4) < 1)
       - Wills (arXiv:2608.24000v1) Lemma 4.1 exact big-int crossings (all d=4 members).
  4. Also runs a regression check of BOTH new C11 engines on committed Phase 2
     ``uuv12_6626_1566.json`` confirming exact A_4 = 60,998,241 agreement.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

from qc_lab.msd_uuv import decimal_bounds, gamma_interval, same_distance_gamma_order

from msd_uuv_phase3_lemma41 import compute_lemma41_crossings
from verify_msd_uuv_phase3_triorth import load_design, verify_design_triorthogonality

DATA = ROOT / "data" / "msd_triorthogonal"
PHASE3_DIR = DATA / "phase3"
DESIGNS_DIR = PHASE3_DIR / "designs"
SNAPSHOT = DATA / "frontier_snapshot.json"
GATES = DATA / "uuv_d4_catalogue_gates.json"
PRIOR_ART_PIN = PHASE3_DIR / "prior_art_pin.json"
POPULATION_A_FILTER = "gate_family == 'T' and gate == '0+1+...+(k-1)'"

CFLAGS_P3 = [
    "-std=c11",
    "-O3",
    "-Wall",
    "-Wextra",
    "-Werror",
    "-DNDEBUG",
    "-fsanitize=undefined",
    "-fno-sanitize-recover=all",
    "-pthread",
]
CFLAGS_P12 = [
    "-std=c11",
    "-O2",
    "-Wall",
    "-Wextra",
    "-Werror",
    "-DNDEBUG",
    "-fsanitize=undefined",
    "-fno-sanitize-recover=all",
]

SOURCES = [
    "scripts/msd_uuv_phase3_engine.c",
    "scripts/msd_uuv_phase3_verify_hash.c",
    "scripts/msd_uuv_phase3_verify_sort.c",
    "scripts/verify_msd_uuv_phase3_triorth.py",
    "scripts/msd_uuv_phase3_lemma41.py",
    "scripts/certify_msd_uuv_phase3.py",
]

CERTIFIED_PROPERTY = (
    "Z-distance of the factory: d_Z = min{ wt(e) : e in GF(2)^n, G_0 e = 0, G_1 e != 0 }, the smallest number "
    "of input Z faults that pass every check (accepted) and flip at least one output (harmful); equivalently "
    "the Z-distance of the CSS code with X-stabilisers G_0, X-logicals G_1 and Z-stabilisers ker G. This is "
    "the distance d of the catalogue (theory/01_factories_and_distance.md, section Circuit distance) and of "
    "gamma = log(n/k)/log(d)."
)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def source_digest() -> dict[str, Any]:
    files = {rel: sha256_bytes((ROOT / rel).read_bytes()) for rel in SOURCES}
    combined = sha256_bytes("".join(f"{k}:{v}\n" for k, v in sorted(files.items())).encode("ascii"))
    return {"source_sha256": combined, "files": files}


def gamma_record(n: int, k: int, d: int) -> dict[str, Any]:
    lo, hi = gamma_interval(n, k, d)
    dlo, dhi = decimal_bounds(lo, hi, 9)
    return {
        "expression": f"ln({n}/{k})/ln({d})",
        "lower_9dp": dlo,
        "upper_9dp": dhi,
        "sublinear_n_lt_4k": (n < 4 * k) if d == 4 else None,
        "integer_sublinear_gap_4k_minus_n": (4 * k - n) if d == 4 else None,
    }


def population_a(snap: dict[str, Any], gates: dict[str, Any]) -> list[dict[str, Any]]:
    kept = []
    for e in snap["live_catalog"]["pure_T"]:
        family, gate = gates["gates"][e["label"]]
        if family == "T" and gate == "+".join(str(i) for i in range(e["k"])):
            kept.append(e)
    return kept


def frontier_comparison(n: int, k: int, snap: dict[str, Any], gates: dict[str, Any]) -> dict[str, Any]:
    kept = population_a(snap, gates)
    populations = {
        "live_catalog": (kept, "d_is_exact"),
        "paper_2610_06535_v1_table_V": (snap["paper_2610_06535_table1"]["pure_T"], "d_lower_bound_only"),
    }
    sources: dict[str, Any] = {}
    for name, (pop, _) in populations.items():
        rows = [e for e in pop if e["d"] == 4]
        if name == "live_catalog":
            exact = [e for e in rows if e.get("d_is_exact") is True]
        else:
            exact = [e for e in rows if e.get("d_lower_bound_only") is False]
        best = exact[0]
        for e in exact[1:]:
            if same_distance_gamma_order(e["n"], e["k"], best["n"], best["k"]) < 0:
                best = e
        lower_than_all = all(same_distance_gamma_order(n, k, e["n"], e["k"]) < 0 for e in exact)
        dominated_by = [e for e in pop if e["n"] <= n and e["k"] >= k and e["d"] >= 4]
        sources[name] = {
            "population_rows": len(pop),
            "rows_with_stated_d4": len(rows),
            "rows_with_exact_d4": len(exact),
            "lowest_gamma_exact_row": {
                "n": best["n"],
                "k": best["k"],
                "d": 4,
                **({"label": best["label"]} if "label" in best else {}),
                "gamma": gamma_record(best["n"], best["k"], 4),
            },
            "ours_lower_than_every_exact_row": lower_than_all,
            "integer_test_against_lowest": {
                "lhs_n_ours_times_k_row": n * best["k"],
                "rhs_n_row_times_k_ours": best["n"] * k,
                "strictly_lower": n * best["k"] < best["n"] * k,
            },
            "rows_dominating_ours": [{key: e[key] for key in ("n", "k", "d")} for e in dominated_by],
        }
    phase2_n, phase2_k = 6626, 1566
    return {
        "gamma": gamma_record(n, k, 4),
        "sources": sources,
        "vs_phase2_6626_1566": {
            "phase2_n": phase2_n,
            "phase2_k": phase2_k,
            "lhs_n_ours_times_k_p2": n * phase2_k,
            "rhs_n_p2_times_k_ours": phase2_n * k,
            "ours_strictly_lower_gamma": n * phase2_k < phase2_n * k,
            "ours_strictly_pareto_dominates": n < phase2_n and k > phase2_k,
        },
    }


def compile_bin(src: Path, out_bin: Path, cflags: list[str]) -> Path:
    if not out_bin.exists():
        subprocess.run(["cc", *cflags, "-o", str(out_bin), str(src)], check=True, capture_output=True)
    return out_bin


def run_regression_phase2(work: Path, threads: int) -> dict[str, Any]:
    """Cross-check BOTH new C11 engines on committed Phase 2 uuv12_6626_1566.json."""
    design = DATA / "designs" / "uuv12_6626_1566.json"
    v_hash = compile_bin(ROOT / "scripts" / "msd_uuv_phase3_verify_hash.c", work / "verify_hash", CFLAGS_P3)
    v_sort = compile_bin(ROOT / "scripts" / "msd_uuv_phase3_verify_sort.c", work / "verify_sort", CFLAGS_P3)

    # 1. Design mode for both engines (hash with --check-moments --count-a4)
    out_h = subprocess.run(
        [str(v_hash), "--design", str(design), "--check-moments", "--count-a4", "--buckets", "16", "--threads", str(threads)],
        check=True, capture_output=True, text=True,
    ).stdout
    res_h = json.loads(out_h.strip().splitlines()[-1])

    out_s = subprocess.run(
        [str(v_sort), "--design", str(design), "--threads", str(threads)],
        check=True, capture_output=True, text=True,
    ).stdout
    res_s = json.loads(out_s.strip().splitlines()[-1])

    # 2. --from-cols mode on exact Phase 2 columns to confirm A_4 = 60,998,241 in BOTH engines
    from qc_lab.msd_triorthogonal import labels_and_syndromes, puncture
    from qc_lab.msd_uuv import uuv_design_punctures, uuv_parent

    d = json.loads(design.read_text())
    J = uuv_design_punctures(d["L"], d["points"], d["copies"])
    rows, kept = puncture(uuv_parent(d["L"], d["r"]), 2 << d["L"], J)
    cols = labels_and_syndromes(rows, len(J), len(kept))
    cols_file = work / "p2_6626_1566.cols.txt"
    with cols_file.open("w") as fh:
        fh.write(f"{len(cols)} {len(J)} {len(rows) - len(J)}\n")
        for lab, syn in cols:
            fh.write(f"{lab:x} {syn:x}\n")

    out_hc = subprocess.run(
        [str(v_hash), "--from-cols", str(cols_file), "--count-a4", "--buckets", "16", "--threads", str(threads)],
        check=True, capture_output=True, text=True,
    ).stdout
    res_hc = json.loads(out_hc.strip().splitlines()[-1])

    out_sc = subprocess.run(
        [str(v_sort), "--from-cols", str(cols_file), "--count-a4", "--buckets", "16", "--threads", str(threads)],
        check=True, capture_output=True, text=True,
    ).stdout
    res_sc = json.loads(out_sc.strip().splitlines()[-1])

    expected_a4 = 60998241
    for tag, r in (("hash_design", res_h), ("sort_design", res_s), ("hash_cols", res_hc), ("sort_cols", res_sc)):
        if r["d_Z"] != 4 or r["w1_accepted"] != 0 or r["w2_accepted"] != 0 or r["w3_accepted"] != 0:
            raise RuntimeError(f"regression {tag} failed: {r}")
    for tag, r in (("hash_design", res_h), ("hash_cols", res_hc), ("sort_cols", res_sc)):
        if r["A_4"] != expected_a4:
            raise RuntimeError(f"regression {tag} A_4 mismatch: {r['A_4']} != {expected_a4}")

    reg = {
        "target": "Phase 2 committed [[6626,1566,4]] (uuv12_6626_1566.json)",
        "design_sha256": sha256_bytes(design.read_bytes()),
        "expected_A_4": expected_a4,
        "all_exact_match": True,
        "engine1_hash_design": res_h,
        "engine2_sort_design": res_s,
        "engine1_hash_from_cols": res_hc,
        "engine2_sort_from_cols": res_sc,
    }
    (PHASE3_DIR / "regression_phase2_6626_1566.json").write_text(json.dumps(reg, indent=2) + "\n")
    return reg


def certify_design(
    design_path: Path,
    work: Path,
    threads: int,
    check_moments: bool,
    lemma41_data: dict[str, Any],
    snap: dict[str, Any],
    gates: dict[str, Any],
) -> dict[str, Any]:
    d = load_design(design_path)
    L, r_rm, k, n = d["L"], d["r"], d["k"], d["n"]
    v_hash = compile_bin(ROOT / "scripts" / "msd_uuv_phase3_verify_hash.c", work / "verify_hash", CFLAGS_P3)
    v_sort = compile_bin(ROOT / "scripts" / "msd_uuv_phase3_verify_sort.c", work / "verify_sort", CFLAGS_P3)

    cmd_h = [str(v_hash), "--design", str(design_path), "--threads", str(threads)]
    if check_moments:
        cmd_h.append("--check-moments")
    if L <= 12:
        cmd_h += ["--count-a4", "--buckets", "16"]
    out_h = subprocess.run(cmd_h, check=True, capture_output=True, text=True).stdout
    res_h = json.loads(out_h.strip().splitlines()[-1])

    cmd_s = [str(v_sort), "--design", str(design_path), "--threads", str(threads)]
    out_s = subprocess.run(cmd_s, check=True, capture_output=True, text=True).stdout
    res_s = json.loads(out_s.strip().splitlines()[-1])

    if res_h["d_Z"] != 4 or res_s["d_Z"] != 4:
        raise RuntimeError(f"distance verification failed: hash={res_h}, sort={res_s}")
    if (
        res_h["w1_accepted"] != 0 or res_h["w2_accepted"] != 0 or res_h["w3_accepted"] != 0
        or res_s["w1_accepted"] != 0 or res_s["w2_accepted"] != 0 or res_s["w3_accepted"] != 0
    ):
        raise RuntimeError(f"nonzero w<=3 accepted sets: hash={res_h}, sort={res_s}")
    if not res_h.get("witness_raw_verified") or not res_s.get("witness_parent_verified"):
        raise RuntimeError("witness verification flag false")

    triorth = verify_design_triorthogonality(design_path, c11_hash_result=res_h, full_python_triples=(L <= 12))

    # For L <= 12, also cross-check against unchanged Phase 1/2 msd_dz_enum.c and msd_mitm.c
    p12_cross: dict[str, Any] | None = None
    if L <= 12:
        from qc_lab.msd_triorthogonal import labels_and_syndromes, puncture, witness_is_accepted_harmful
        from qc_lab.msd_uuv import uuv_design_punctures, uuv_parent

        J = uuv_design_punctures(L, d["points"], d["copies"])
        rows, kept = puncture(uuv_parent(L, r_rm), 2 << L, J)
        cols = labels_and_syndromes(rows, k, n)
        cols_file = work / f"p3_{n}_{k}.cols.txt"
        with cols_file.open("w") as fh:
            fh.write(f"{n} {k} {len(rows) - k}\n")
            for lab, syn in cols:
                fh.write(f"{lab:x} {syn:x}\n")
        # Cross-check witnesses of both Phase 3 engines directly in Python
        if not witness_is_accepted_harmful(rows, k, res_h["witness"]):
            raise RuntimeError("Engine 1 witness failed Python witness_is_accepted_harmful")
        if not witness_is_accepted_harmful(rows, k, res_s["witness"]):
            raise RuntimeError("Engine 2 witness failed Python witness_is_accepted_harmful")
        dz_exe = compile_bin(ROOT / "scripts" / "msd_dz_enum.c", work / "msd_dz_enum", CFLAGS_P12)
        mitm_exe = compile_bin(ROOT / "scripts" / "msd_mitm.c", work / "msd_mitm", CFLAGS_P12)
        dz_out = subprocess.run([str(dz_exe), str(cols_file), "4"], check=True, capture_output=True, text=True).stdout
        dz_recs = [json.loads(line) for line in dz_out.splitlines() if line.strip()]
        mitm_out = subprocess.run([str(mitm_exe), str(cols_file), "4", "16"], check=True, capture_output=True, text=True).stdout
        mitm_recs = [json.loads(line) for line in mitm_out.splitlines() if line.strip()]
        if dz_recs[-1]["d_Z"] != 4 or mitm_recs[-1]["d_Z"] != 4:
            raise RuntimeError("Phase 1/2 C11 engine disagreed on d_Z")
        if not (res_h["A_4"] == dz_recs[-1]["accepted_harmful"] == mitm_recs[-1]["accepted_harmful"]):
            raise RuntimeError("A_4 disagreement across engines")
        p12_cross = {
            "msd_dz_enum_d_Z": dz_recs[-1]["d_Z"],
            "msd_dz_enum_A_4": dz_recs[-1]["accepted_harmful"],
            "msd_dz_enum_witness": dz_recs[-1]["witness"],
            "msd_mitm_d_Z": mitm_recs[-1]["d_Z"],
            "msd_mitm_A_4": mitm_recs[-1]["accepted_harmful"],
            "msd_mitm_witness": mitm_recs[-1]["witness"],
            "python_witness_recheck": True,
        }

    cert_name = f"qc-msd-{n}-{k}-4.json"
    fr = frontier_comparison(n, k, snap, gates)
    lem_entry = lemma41_data["all_members_d4"]["first_m_below"][cert_name]
    one_entry = lemma41_data["one_parameter_family"]["first_r_below"][cert_name]

    cert = {
        "claim": f"[[{n},{k},4]] pure-T^{k} generalised triorthogonal factory (binary CSS), d_Z = 4 exactly",
        "parameters": {
            "n": n,
            "k": k,
            "d_Z": 4,
            "r_chk": res_h["r_chk"],
            "N": res_h["N"],
        },
        "construction": {
            "family": "(u | u+v) weighted Reed-Muller parent, one-copy design",
            "L": L,
            "r": r_rm,
            "k": k,
            "n": n,
            "copy1_count": triorth["copy1_count"],
            "is_downset_on_y0": triorth["is_downset_on_y0"],
            "design_file": f"data/msd_triorthogonal/phase3/designs/{design_path.name}",
            "design_sha256": d["sha256"],
        },
        "verification": {
            "certified_property": CERTIFIED_PROPERTY,
            "d_Z": 4,
            "A_4": res_h.get("A_4"),
            "d_Z_exact_engines": (
                ["msd_uuv_phase3_verify_hash", "msd_uuv_phase3_verify_sort", "msd_dz_enum", "msd_mitm"]
                if p12_cross is not None
                else ["msd_uuv_phase3_verify_hash", "msd_uuv_phase3_verify_sort"]
            ),
            "cflags_phase3": " ".join(CFLAGS_P3),
            "triorthogonality": triorth,
            "c11_engine1_hash": res_h,
            "c11_engine2_sort": res_s,
            **({"phase12_crosscheck": p12_cross} if p12_cross is not None else {}),
        },
        "frontier": {
            "snapshot": "data/msd_triorthogonal/frontier_snapshot.json",
            "snapshot_sha256": sha256_bytes(SNAPSHOT.read_bytes()),
            "catalogue_gates": "data/msd_triorthogonal/uuv_d4_catalogue_gates.json",
            "catalogue_gates_sha256": sha256_bytes(GATES.read_bytes()),
            "prior_art_pin": "data/msd_triorthogonal/phase3/prior_art_pin.json",
            "prior_art_pin_sha256": sha256_bytes(PRIOR_ART_PIN.read_bytes()),
            **fr,
        },
        "lemma41_family": {
            "family_data": "data/msd_triorthogonal/phase3/lemma41_phase3_crossings.json",
            "ours_below_every_d4_member_with_m_at_most": lem_entry["ours_below_every_d4_member_with_m_at_most"],
            "first_member_below_ours": lem_entry,
            "one_parameter_family_first_r_below_ours": one_entry,
        },
        "provenance": source_digest(),
    }
    out_path = PHASE3_DIR / cert_name
    out_path.write_text(json.dumps(cert, indent=2) + "\n")
    return cert


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--threads", type=int, default=3)
    ap.add_argument("--skip-regression", action="store_true")
    ap.add_argument("--no-moments", action="store_true")
    args = ap.parse_args()
    threads = max(1, min(3, args.threads))

    design_paths = sorted(DESIGNS_DIR.glob("*.json"))
    if not design_paths:
        raise RuntimeError(f"no designs found in {DESIGNS_DIR}")

    factories = []
    for p in design_paths:
        d = load_design(p)
        factories.append((f"qc-msd-{d['n']}-{d['k']}-4.json", d["n"], d["k"]))

    lemma41_data = compute_lemma41_crossings(factories)
    (PHASE3_DIR / "lemma41_phase3_crossings.json").write_text(json.dumps(lemma41_data, indent=2) + "\n")

    snap = json.loads(SNAPSHOT.read_text())
    gates = json.loads(GATES.read_text())

    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        if not args.skip_regression:
            print("[regression] verifying Phase 2 [[6626,1566,4]] with BOTH Phase 3 C11 engines...", flush=True)
            reg = run_regression_phase2(work, threads)
            print(f"  [regression OK] A_4={reg['expected_A_4']} hash={reg['engine1_hash_design']['total_seconds']}s sort={reg['engine2_sort_design']['total_seconds']}s", flush=True)
        for p in design_paths:
            d = load_design(p)
            print(f"[certify] {p.name} (L={d['L']}, r={d['r']}, [[{d['n']},{d['k']},4]])...", flush=True)
            cert = certify_design(p, work, threads, not args.no_moments, lemma41_data, snap, gates)
            g = cert["frontier"]["gamma"]
            mmax = cert["lemma41_family"]["ours_below_every_d4_member_with_m_at_most"]
            eh = cert["verification"]["c11_engine1_hash"]
            es = cert["verification"]["c11_engine2_sort"]
            print(
                f"  [CERTIFIED] [[{d['n']},{d['k']},4]] gamma in [{g['lower_9dp']}, {g['upper_9dp']}] "
                f"sublinear={g['sublinear_n_lt_4k']} Wills_m<={mmax} "
                f"E1={eh['total_seconds']}s E2={es['total_seconds']}s",
                flush=True,
            )


if __name__ == "__main__":
    main()
