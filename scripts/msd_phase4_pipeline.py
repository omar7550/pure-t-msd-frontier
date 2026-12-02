"""Exact certification and frontier comparison pipeline for MSD Phase 4 (distance-3 pure-T frontier).

Certifies one-copy four-block designs at L = 10, 11, 12, 13 using:
  1. Bitpacked C11 engine (scripts/msd_phase4_engine.c): canonical parent rebuild,
     Lemma 1 parent-orthogonality check, exact puncture reduction (G_1|_J = I_k, G_0|_J = 0),
     exact GF(2) ranks, 100% single moments, 100% pair moments, full (L <= 11) or
     stratified (L >= 12, including 100% of all check-touching triples + 1M deterministic
     output triples) triple moments, exact columns_sha256, and raw row-major witness check;
  2. Independent C11 verifier #1 (scripts/msd_phase4_verify_hash.c): open-addressed
     chained syndrome table, exact w1, w2, w3 counts and A_3;
  3. Independent C11 verifier #2 (scripts/msd_phase4_verify_sort.c): qsort + binary search,
     exact w1, w2, w3 counts and A_3;
  4. On L = 10 designs (n <= 3122): additional cross-check against unchanged Phase 1
     scripts/msd_dz_enum.c, scripts/msd_mitm.c, and full Python qc_lab.msd_triorthogonal
     (one_copy_design_conditions + verify_pure_t_factory over 100% of single/pair/triple moments);
  5. Phase 1 regression check of both new C11 verifiers and the C11 engine on committed
     [[798, 226, 3]] (A_3 = 49,716) and [[1574, 474, 3]] (A_3 = 215,813);
  6. Exact integer frontier comparison (n * k' < n' * k) against all 350 exact d = 3 rows
     of the pinned live catalogue (filtered to the 1,522 pure-T rows), all 149 exact d = 3
     rows of arXiv:2610.06535v1 TABLE V, Phase 1 records, and Wills arXiv:2608.24000v1,
     with outward-rounded 9-decimal gamma enclosures.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import subprocess
import tempfile
import time
from math import comb
from pathlib import Path
from typing import Any

from qc_lab.msd_triorthogonal import (
    columns_from_rows,
    columns_sha256,
    design_punctures,
    four_block_parent,
    four_block_points,
    one_copy_design_conditions,
    puncture,
    verify_pure_t_factory,
    witness_is_accepted_harmful,
)
from qc_lab.msd_uuv import (
    binom_above,
    decimal_bounds,
    gamma_interval,
    lemma41_members_with_distance,
    same_distance_gamma_order,
)

ROOT = Path(__file__).resolve().parent.parent
DATA_P1 = ROOT / "data" / "msd_triorthogonal"
DATA_P4 = DATA_P1 / "phase4"
DESIGNS_P4 = DATA_P4 / "designs"

CFLAGS_P4 = [
    "-std=c11",
    "-O3",
    "-Wall",
    "-Wextra",
    "-Werror",
    "-DNDEBUG",
    "-fsanitize=undefined",
    "-fno-sanitize-recover=all",
]
CFLAGS_P1 = [
    "-std=c11",
    "-O2",
    "-Wall",
    "-Wextra",
    "-Werror",
    "-DNDEBUG",
    "-fsanitize=undefined",
    "-fno-sanitize-recover=all",
]

PHASE4_SOURCES = [
    "scripts/msd_phase4_engine.c",
    "scripts/msd_phase4_verify_hash.c",
    "scripts/msd_phase4_verify_sort.c",
    "scripts/msd_phase4_pipeline.py",
    "src/qc_lab/msd_triorthogonal.py",
    "src/qc_lab/msd_uuv.py",
    "scripts/msd_dz_enum.c",
    "scripts/msd_mitm.c",
    "data/msd_triorthogonal/frontier_snapshot.json",
    "data/msd_triorthogonal/uuv_d4_catalogue_gates.json",
]

TARGETS = [
    {
        "id": "fb10f16_2351_721",
        "design": "fb10f16_2351_721.json",
        "cert": "qc-msd-2351-721-3.json",
        "triples": "full",
        "cross_check_phase1": True,
        "role": "Strictly Pareto-dominates catalogue n <= 2400 champion [[2360,712,3]]",
    },
    {
        "id": "fb10_3119_977",
        "design": "fb10_3119_977.json",
        "cert": "qc-msd-3119-977-3.json",
        "triples": "full",
        "cross_check_phase1": True,
        "role": "Strictly Pareto-dominates global #1 catalogue d = 3 factory [[3122,974,3]]",
    },
    {
        "id": "fb11_6201_1991",
        "design": "fb11_6201_1991.json",
        "cert": "qc-msd-6201-1991-3.json",
        "triples": "full",
        "cross_check_phase1": False,
        "role": "Global d = 3 pure-T frontier at L = 11",
    },
    {
        "id": "fb12_12356_4028",
        "design": "fb12_12356_4028.json",
        "cert": "qc-msd-12356-4028-3.json",
        "triples": "stratified",
        "cross_check_phase1": False,
        "role": "Global d = 3 pure-T frontier at L = 12",
    },
    {
        "id": "fb13_24656_8112",
        "design": "fb13_24656_8112.json",
        "cert": "qc-msd-24656-8112-3.json",
        "triples": "stratified",
        "cross_check_phase1": False,
        "role": "Global d = 3 pure-T frontier at L = 13",
    },
]


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def provenance_block() -> dict[str, Any]:
    files = {rel: sha256_file(ROOT / rel) for rel in PHASE4_SOURCES}
    combined = hashlib.sha256(
        "".join(f"{k}:{v}\n" for k, v in sorted(files.items())).encode("ascii")
    ).hexdigest()
    return {"source_sha256": combined, "files": files}


def gamma_enclosure_dict(n: int, k: int, d: int = 3) -> dict[str, Any]:
    lo, hi = gamma_interval(n, k, d)
    lo_s, hi_s = decimal_bounds(lo, hi, places=9)
    return {
        "formula": f"ln({n}/{k})/ln({d})",
        "enclosure_9dp": [lo_s, hi_s],
        "float_approx": round(math.log(n / k) / math.log(d), 9),
    }


def load_filtered_populations() -> dict[str, Any]:
    snap = json.loads((DATA_P1 / "frontier_snapshot.json").read_text())
    gates_doc = json.loads((DATA_P1 / "uuv_d4_catalogue_gates.json").read_text())
    gmap = gates_doc["gates"]

    live_all = snap["live_catalog"]["pure_T"]
    live_pure_t = []
    excluded = []
    for row in live_all:
        lbl = row["label"]
        gf, gstr = gmap[lbl]
        want = "+".join(str(i) for i in range(row["k"]))
        if gf == "T" and gstr == want:
            live_pure_t.append(row)
        else:
            excluded.append({"label": lbl, "n": row["n"], "k": row["k"], "d": row["d"], "gate_family": gf, "gate": gstr})

    d3_live = [e for e in live_pure_t if e["d"] == 3]
    d3_live_exact = [e for e in d3_live if e.get("d_is_exact") is True]

    t1_all = snap["paper_2610_06535_table1"]["pure_T"]
    d3_t1 = [e for e in t1_all if e["d"] == 3]
    d3_t1_exact = [e for e in d3_t1 if not e.get("d_lower_bound_only")]

    p1_records = []
    for cert_name in [
        "qc-msd-209-47-3.json",
        "qc-msd-359-89-3.json",
        "qc-msd-407-105-3.json",
        "qc-msd-654-178-3.json",
        "qc-msd-798-226-3.json",
        "qc-msd-1574-474-3.json",
    ]:
        c = json.loads((DATA_P1 / cert_name).read_text())
        p = c["parameters"]
        p1_records.append({"certificate": cert_name, "n": p["n"], "k": p["k"], "d": p["d_Z"], "r": p["r"]})

    return {
        "catalogue_commit": snap["live_catalog"]["commit"],
        "live_pure_t_count": len(live_pure_t),
        "live_excluded": excluded,
        "live_d3_count": len(d3_live),
        "live_d3_exact_count": len(d3_live_exact),
        "live_d3_exact": d3_live_exact,
        "live_pure_t": live_pure_t,
        "table_v_total": len(t1_all),
        "table_v_d3_count": len(d3_t1),
        "table_v_d3_exact_count": len(d3_t1_exact),
        "table_v_d3_exact": d3_t1_exact,
        "table_v_all": t1_all,
        "table_iii_d3": next(e for e in snap["paper_2610_06535_table3"] if e["d"] == 3),
        "phase1_records": p1_records,
    }


def wills_d3_audit() -> dict[str, Any]:
    """Exact enumeration of Wills arXiv:2608.24000v1 Lemma 4.1 & Example 3.8 at d = 3."""
    lemma41_d3 = []
    for m in range(3, 105):
        lemma41_d3.extend(lemma41_members_with_distance(m, 3))
    ex38_d3 = []
    for m in range(4, 31):
        for r in range(1, m):
            if not (3 * r < m and 2 * r < m):
                continue
            for w in range(0, r):
                if binom_above(r + 1, w) == 3:
                    k = sum(comb(m, i) for i in range(w + 1))
                    n = (1 << m) - k
                    ex38_d3.append({"m": m, "r": r, "w": w, "n": n, "k": k, "d": 3, **gamma_enclosure_dict(n, k, 3)})
    return {
        "source": "A. Wills, arXiv:2608.24000v1 (Aug 2026)",
        "lemma41_m_checked": [3, 104],
        "lemma41_d3_members_count": len(lemma41_d3),
        "lemma41_d3_proof_note": (
            "For positive integers h, w <= r, d = min(C(r+1, >w), 2^(r-h+1) + C(r-h+1, >w)). "
            "If h = r then d <= 2; if h <= r - 1 and w = r then d = 1; if h <= r - 1 and w <= r - 1 "
            "then r >= 2, C(r+1, >w) >= r + 2 >= 4, and 2^(r-h+1) >= 4, so d >= 4. Hence no admissible "
            "Lemma 4.1 member has d = 3."
        ),
        "example38_d3_m_checked": [4, 30],
        "example38_d3_family": "[[2^m - 1, 1, 3]] for m >= 4 (r = 1, w = 0)",
        "example38_d3_best": ex38_d3[0],
    }


def compare_against_frontier(n: int, k: int, pops: dict[str, Any]) -> dict[str, Any]:
    def cmp_int(n2: int, k2: int) -> dict[str, Any]:
        lhs = n * k2
        rhs = n2 * k
        return {
            "n_ours": n,
            "k_ours": k,
            "n_ref": n2,
            "k_ref": k2,
            "lhs_n_kref": lhs,
            "rhs_nref_k": rhs,
            "strictly_lower_gamma": lhs < rhs,
            "order": same_distance_gamma_order(n, k, n2, k2),
        }

    live_d3 = pops["live_d3_exact"]
    t5_d3 = pops["table_v_d3_exact"]

    best_live_global = min(live_d3, key=lambda e: e["n"] / e["k"])
    live_le_n = [e for e in live_d3 if e["n"] <= n]
    best_live_le_n = min(live_le_n, key=lambda e: e["n"] / e["k"])
    best_t5_global = min(t5_d3, key=lambda e: e["n"] / e["k"])
    best_p1 = min(pops["phase1_records"], key=lambda e: e["n"] / e["k"])

    beats_all_live_d3 = all(n * e["k"] < e["n"] * k for e in live_d3)
    beats_all_live_d3_le_n = all(n * e["k"] < e["n"] * k for e in live_le_n)
    beats_all_t5_d3 = all(n * e["k"] < e["n"] * k for e in t5_d3)

    strictly_dominates_live = [
        {"label": e["label"], "n": e["n"], "k": e["k"], "d": e["d"]}
        for e in live_d3
        if e["n"] > n and e["k"] < k
    ]
    weakly_dominates_live = [
        {"label": e["label"], "n": e["n"], "k": e["k"], "d": e["d"]}
        for e in live_d3
        if e["n"] >= n and e["k"] <= k and (e["n"] > n or e["k"] < k)
    ]
    dominated_by_live_any_d = [
        {"label": e["label"], "n": e["n"], "k": e["k"], "d": e["d"]}
        for e in pops["live_pure_t"]
        if e["n"] <= n and e["k"] >= k and e["d"] >= 3
    ]

    # Smallest n' in live d=3 catalogue with strictly lower gamma than ours (if any)
    lower_live_d3 = [e for e in live_d3 if e["n"] * k < n * e["k"]]
    first_lower_live_d3 = min(lower_live_d3, key=lambda e: e["n"]) if lower_live_d3 else None

    return {
        "gamma": gamma_enclosure_dict(n, k, 3),
        "live_catalog_d3_exact": {
            "population_count": len(live_d3),
            "beats_all_global": beats_all_live_d3,
            "beats_all_n_le": beats_all_live_d3_le_n,
            "global_best": {
                "label": best_live_global["label"],
                "n": best_live_global["n"],
                "k": best_live_global["k"],
                "d": 3,
                "gamma": gamma_enclosure_dict(best_live_global["n"], best_live_global["k"], 3),
                "integer_test": cmp_int(best_live_global["n"], best_live_global["k"]),
            },
            "best_at_n_le": {
                "label": best_live_le_n["label"],
                "n": best_live_le_n["n"],
                "k": best_live_le_n["k"],
                "d": 3,
                "gamma": gamma_enclosure_dict(best_live_le_n["n"], best_live_le_n["k"], 3),
                "integer_test": cmp_int(best_live_le_n["n"], best_live_le_n["k"]),
            },
            "first_lower_gamma_entry": None if first_lower_live_d3 is None else {
                "label": first_lower_live_d3["label"],
                "n": first_lower_live_d3["n"],
                "k": first_lower_live_d3["k"],
                "d": 3,
                "gamma": gamma_enclosure_dict(first_lower_live_d3["n"], first_lower_live_d3["k"], 3),
            },
            "strictly_pareto_dominates": strictly_dominates_live[:10],
            "strictly_pareto_dominates_count": len(strictly_dominates_live),
            "weakly_pareto_dominates_count": len(weakly_dominates_live),
            "dominated_by_any_d_count": len(dominated_by_live_any_d),
        },
        "paper_2610_06535_table_v_d3_exact": {
            "population_count": len(t5_d3),
            "beats_all_global": beats_all_t5_d3,
            "global_best": {
                "n": best_t5_global["n"],
                "k": best_t5_global["k"],
                "d": 3,
                "gamma": gamma_enclosure_dict(best_t5_global["n"], best_t5_global["k"], 3),
                "integer_test": cmp_int(best_t5_global["n"], best_t5_global["k"]),
            },
        },
        "phase1_best": {
            "certificate": best_p1["certificate"],
            "n": best_p1["n"],
            "k": best_p1["k"],
            "d": 3,
            "gamma": gamma_enclosure_dict(best_p1["n"], best_p1["k"], 3),
            "integer_test": cmp_int(best_p1["n"], best_p1["k"]),
        },
    }


def compile_binaries(tmpdir: Path) -> dict[str, Path]:
    bins: dict[str, Path] = {}
    specs = [
        ("engine", ROOT / "scripts" / "msd_phase4_engine.c", [*CFLAGS_P4, "-pthread"]),
        ("verify_hash", ROOT / "scripts" / "msd_phase4_verify_hash.c", CFLAGS_P4),
        ("verify_sort", ROOT / "scripts" / "msd_phase4_verify_sort.c", [*CFLAGS_P4, "-pthread"]),
        ("p1_dz_enum", ROOT / "scripts" / "msd_dz_enum.c", CFLAGS_P1),
        ("p1_mitm", ROOT / "scripts" / "msd_mitm.c", CFLAGS_P1),
    ]
    for name, src, flags in specs:
        exe = tmpdir / name
        subprocess.run(["cc", *flags, "-o", str(exe), str(src)], check=True, capture_output=True)
        bins[name] = exe
    return bins


def run_json_cmd(cmd: list[str]) -> tuple[dict[str, Any], float]:
    t0 = time.perf_counter()
    proc = subprocess.run(cmd, check=True, capture_output=True, text=True)
    dt = round(time.perf_counter() - t0, 3)
    lines = [ln for ln in proc.stdout.splitlines() if ln.strip()]
    return json.loads(lines[-1]), dt


def run_phase1_regression(bins: dict[str, Path], tmpdir: Path) -> dict[str, Any]:
    cases = [
        ("qc-msd-798-226-3.json", "fb8_798_226.json", 798, 226, 49716),
        ("qc-msd-1574-474-3.json", "fb9_1574_474.json", 1574, 474, 215813),
    ]
    results = {}
    for cert_name, design_name, n_exp, k_exp, a3_exp in cases:
        p1_cert = json.loads((DATA_P1 / cert_name).read_text())
        design_path = DATA_P1 / "designs" / design_name
        cols_path = tmpdir / f"reg_{n_exp}_{k_exp}.cols"
        eng, dt_eng = run_json_cmd([
            str(bins["engine"]), "build", str(design_path),
            "--cols-out", str(cols_path), "--triples", "full", "--threads", "3",
        ])
        vh, dt_vh = run_json_cmd([str(bins["verify_hash"]), str(cols_path)])
        vs, dt_vs = run_json_cmd([str(bins["verify_sort"]), str(cols_path), "3"])
        wit = vh["witness"]
        raw, _ = run_json_cmd([
            str(bins["engine"]), "build", str(design_path),
            "--triples", "none", "--witness", f"{wit[0]},{wit[1]},{wit[2]}",
        ])
        assert eng["n"] == n_exp and eng["k"] == k_exp
        assert eng["columns_sha256"] == p1_cert["matrix"]["columns_sha256"]
        assert eng["single_violations"] == 0 and eng["pair_violations"] == 0 and eng["triple_violations"] == 0
        assert vh["d_Z"] == 3 and vh["A_3"] == a3_exp
        assert vs["d_Z"] == 3 and vs["A_3"] == a3_exp and vs["witness"] == wit
        assert raw["raw_witness_check"]["accepted"] is True and raw["raw_witness_check"]["harmful"] is True
        results[cert_name] = {
            "design": f"data/msd_triorthogonal/designs/{design_name}",
            "n": n_exp,
            "k": k_exp,
            "r": eng["r"],
            "committed_columns_sha256": p1_cert["matrix"]["columns_sha256"],
            "engine_columns_sha256_match": True,
            "committed_A_3": a3_exp,
            "verify_hash": {**vh, "seconds": dt_vh},
            "verify_sort": {**vs, "seconds": dt_vs},
            "engine_seconds": dt_eng,
            "raw_witness_check": raw["raw_witness_check"],
        }
        print(f"[regression] {cert_name}: columns_sha256 MATCH, A_3={a3_exp} (hash={dt_vh}s, sort={dt_vs}s)")
    out = {
        "claim": "Phase 4 C11 engine and both independent C11 d_Z = 3 verifiers reproduce committed Phase 1 records bit-for-bit",
        "cflags_phase4": " ".join(CFLAGS_P4),
        "cases": results,
        "provenance": provenance_block(),
    }
    (DATA_P4 / "phase1_regression.json").write_text(json.dumps(out, indent=1) + "\n")
    return out


def certify_target(target: dict[str, Any], bins: dict[str, Path], tmpdir: Path, pops: dict[str, Any]) -> dict[str, Any]:
    design_path = DESIGNS_P4 / target["design"]
    design = json.loads(design_path.read_text())
    cols_path = tmpdir / f"{target['id']}.cols"

    eng, dt_eng = run_json_cmd([
        str(bins["engine"]), "build", str(design_path),
        "--cols-out", str(cols_path), "--triples", target["triples"], "--threads", "3",
    ])
    assert eng["h1_in_F"] and eng["h2_in_F"] and eng["J_matches_design"]
    assert eng["lemma1_f_ortho_quad"] and eng["puncture_identity_ok"]
    assert eng["checks_independent"] and eng["outputs_independent_mod_checks"] and eng["reduced"]
    assert eng["single_violations"] == 0 and eng["pair_violations"] == 0 and eng["triple_violations"] == 0

    vh, dt_vh = run_json_cmd([str(bins["verify_hash"]), str(cols_path)])
    vs, dt_vs = run_json_cmd([str(bins["verify_sort"]), str(cols_path), "3"])
    assert vh["d_Z"] == 3 and vs["d_Z"] == 3
    assert vh["w1_accepted"] == 0 and vh["w2_accepted"] == 0 and vh["reduced"] is True
    assert vs["w1_accepted"] == 0 and vs["w2_accepted"] == 0 and vs["reduced"] is True
    assert vh["A_3"] == vs["A_3"] and vh["witness"] == vs["witness"]

    wit = vh["witness"]
    raw, dt_raw = run_json_cmd([
        str(bins["engine"]), "build", str(design_path),
        "--triples", "none", "--witness", f"{wit[0]},{wit[1]},{wit[2]}",
    ])
    assert raw["raw_witness_check"]["accepted"] is True and raw["raw_witness_check"]["harmful"] is True
    assert raw["columns_sha256"] == eng["columns_sha256"]

    ver: dict[str, Any] = {
        "c11_engine_build": {**eng, "wall_seconds": dt_eng},
        "c11_verify_hash": {**vh, "wall_seconds": dt_vh},
        "c11_verify_sort": {**vs, "wall_seconds": dt_vs},
        "raw_matrix_witness_check": {**raw["raw_witness_check"], "wall_seconds": dt_raw},
        "d_Z_exact_engines": ["msd_phase4_verify_hash", "msd_phase4_verify_sort"],
    }

    if target["cross_check_phase1"]:
        p1_dz, dt_p1_dz = run_json_cmd([str(bins["p1_dz_enum"]), str(cols_path), "3"])
        p1_mitm, dt_p1_mitm = run_json_cmd([str(bins["p1_mitm"]), str(cols_path), "3"])
        assert p1_dz["d_Z"] == 3 and p1_dz["accepted_harmful"] == vh["A_3"]
        assert p1_mitm["d_Z"] == 3 and p1_mitm["accepted_harmful"] == vh["A_3"]
        ver["phase1_msd_dz_enum"] = {**p1_dz, "wall_seconds": dt_p1_dz}
        ver["phase1_msd_mitm"] = {**p1_mitm, "wall_seconds": dt_p1_mitm}
        ver["d_Z_exact_engines"].extend(["msd_dz_enum", "msd_mitm"])

        # Full Python unchanged Phase 1 oracle cross-check (100% single, pair, triple moments!)
        L = design["L"]
        flats = design.get("removed_flats", [])
        t_py0 = time.perf_counter()
        cond = one_copy_design_conditions(L, flats, design["Z"], design["h1_points"], design["h2_points"])
        assert cond["d_ge_3_predicted"] is True and cond["a"] == 1
        J_py = design_punctures(L, flats, design["Z"], design["h1_points"], design["h2_points"])
        assert J_py == design["J"]
        pts = four_block_points(L, flats)
        rows, kept = puncture(four_block_parent(L, flats), 4 * len(pts), J_py)
        py_sha = columns_sha256(sorted(columns_from_rows(rows, len(kept))))
        assert py_sha == eng["columns_sha256"]
        py_oracle = verify_pure_t_factory(rows, len(J_py), len(kept))
        dt_py = round(time.perf_counter() - t_py0, 3)
        assert py_oracle["moments_ok"] is True
        assert py_oracle["checks_independent"] is True
        assert py_oracle["outputs_independent_mod_checks"] is True
        assert py_oracle["reduced"] is True
        assert py_oracle["d_ge_3"] is True
        assert py_oracle["A_3"] == vh["A_3"]
        assert list(py_oracle["weight3_witness"]) == wit
        assert witness_is_accepted_harmful(rows, len(J_py), wit) is True
        ver["phase1_python_oracle"] = {
            "one_copy_design_conditions": cond,
            "verify_pure_t_factory": py_oracle,
            "columns_sha256_match": True,
            "witness_is_accepted_harmful": True,
            "wall_seconds": dt_py,
        }
        ver["d_Z_exact_engines"].append("python_verify_pure_t_factory")

    n, k, r, big_n = eng["n"], eng["k"], eng["r"], eng["N"]
    g_info = gamma_enclosure_dict(n, k, 3)
    frontier = compare_against_frontier(n, k, pops)

    cert = {
        "claim": f"[[{n},{k},3]] pure-T^{k} generalised triorthogonal factory (binary CSS), d_Z = 3 exactly",
        "role": target["role"],
        "parameters": {
            "n": n,
            "k": k,
            "d_Z": 3,
            "r": r,
            "N": big_n,
            "A_3": vh["A_3"],
            "gamma_formula": g_info["formula"],
            "gamma_enclosure_9dp": g_info["enclosure_9dp"],
            "gamma_float_approx": g_info["float_approx"],
            "n_over_k_exact": f"{n}/{k}",
        },
        "construction": {
            "family": "four-block",
            "L": design["L"],
            "removed_flats_count": len(design.get("removed_flats", [])),
            "M": eng["M"],
            "Z_size": len(design["Z"]),
            "design_file": f"data/msd_triorthogonal/phase4/designs/{target['design']}",
            "design_sha256": sha256_file(design_path),
            "columns_sha256": eng["columns_sha256"],
            "search": design.get("search"),
        },
        "verification": ver,
        "frontier": frontier,
        "provenance": provenance_block(),
    }

    out_path = DATA_P4 / target["cert"]
    out_path.write_text(json.dumps(cert, indent=1) + "\n")
    print(
        f"[certified] [[{n},{k},3]] r={r} A_3={vh['A_3']:,} "
        f"gamma={g_info['enclosure_9dp']} "
        f"engines={len(ver['d_Z_exact_engines'])} "
        f"(build={dt_eng}s, hash={dt_vh}s, sort={dt_vs}s)"
    )
    return cert


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--only", nargs="*", help="optional target ids to certify")
    args = ap.parse_args()

    DATA_P4.mkdir(parents=True, exist_ok=True)
    pops = load_filtered_populations()
    wills = wills_d3_audit()

    with tempfile.TemporaryDirectory(prefix="msd_phase4_cert_") as tmp:
        tmpdir = Path(tmp)
        bins = compile_binaries(tmpdir)
        reg = run_phase1_regression(bins, tmpdir)

        certs = []
        selected = TARGETS if not args.only else [t for t in TARGETS if t["id"] in args.only]
        for target in selected:
            certs.append(certify_target(target, bins, tmpdir, pops))

    # Write combined summary + literature metadata for note generation and tests
    summary = {
        "catalogue": {
            "repository": "https://github.com/shubhamj810/magic-state-factory-repo",
            "commit": pops["catalogue_commit"],
            "ls_remote_head_verified_utc": "2026-12-02T14:34:31Z",
            "ls_remote_head_commit": "7f738166c013444c401f7afde04294f8627afc4e",
            "pure_T_rows": pops["live_pure_t_count"],
            "excluded_non_pure_T_rows": pops["live_excluded"],
            "exact_d3_rows": pops["live_d3_exact_count"],
        },
        "paper_2610_06535v1": {
            "table_v_total_rows": pops["table_v_total"],
            "table_v_exact_d3_rows": pops["table_v_d3_exact_count"],
            "table_iii_d3_row": pops["table_iii_d3"],
        },
        "wills_2608_24000v1": wills,
        "asymptotic_limit": {
            "family": "four-block one-copy a = 1 designs: k = 2^L - 2 - C(L,2), n = 3*2^L + 2 + C(L,2)",
            "ratio_limit": "n / k -> 3 as L -> infinity",
            "gamma_limit": "ln(3) / ln(3) = 1 (strictly approached from above: gamma > 1 for all finite L)",
        },
        "phase1_regression_file": "data/msd_triorthogonal/phase4/phase1_regression.json",
        "phase1_regression_pass": all(
            c["engine_columns_sha256_match"] for c in reg["cases"].values()
        ),
        "certificates": [
            {
                "file": f"data/msd_triorthogonal/phase4/{t['cert']}",
                "id": t["id"],
                "n": c["parameters"]["n"],
                "k": c["parameters"]["k"],
                "d_Z": 3,
                "r": c["parameters"]["r"],
                "N": c["parameters"]["N"],
                "A_3": c["parameters"]["A_3"],
                "gamma_enclosure_9dp": c["parameters"]["gamma_enclosure_9dp"],
                "columns_sha256": c["construction"]["columns_sha256"],
                "role": t["role"],
            }
            for t, c in zip(selected, certs)
        ],
        "provenance": provenance_block(),
    }
    (DATA_P4 / "phase4_summary.json").write_text(json.dumps(summary, indent=1) + "\n")
    print(f"Wrote {DATA_P4 / 'phase4_summary.json'} ({len(certs)} certified factories)")


if __name__ == "__main__":
    main()
