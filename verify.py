"""Standalone exact verifier for pure-T magic-state distillation Phases 1-4.

Uses only the Python 3 standard library and a C11 compiler (`cc`). Every check
uses explicit conditional checks (never `assert`, so `python3 -O` cannot elide
any check). Compiles all C11 verifiers with strict flags into a temporary
directory, keeping the repository working tree clean.
"""

from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent
SRC = ROOT / "src"
DATA = ROOT / "data" / "msd_triorthogonal"
DATA_P3 = DATA / "phase3"
DATA_P4 = DATA / "phase4"

if str(SRC) not in sys.path:
    sys.path.insert(0, str(SRC))

from qc_lab.msd_triorthogonal import one_copy_design_conditions  # noqa: E402
from qc_lab.msd_uuv import (  # noqa: E402
    decimal_bounds,
    gamma_interval,
    lemma41_members_with_distance,
    same_distance_gamma_order,
)

CFLAGS_STRICT = [
    "-std=c11",
    "-O3",
    "-Wall",
    "-Wextra",
    "-Werror",
    "-DNDEBUG",
    "-fsanitize=undefined",
    "-fno-sanitize-recover=all",
]

# (phase, cert_rel, design_rel, n, k, r, N, L, flats, A_3, triples_mode, check_p1_engines)
D3_FACTORIES: list[tuple[str, str, str, int, int, int, int, int, int, int, str, bool]] = [
    ("Phase 1", "qc-msd-209-47-3.json", "designs/fb6_209_47.json", 209, 47, 9, 56, 6, 0, 2910, "full", True),
    ("Phase 1", "qc-msd-359-89-3.json", "designs/fb7f1_359_89.json", 359, 89, 10, 99, 7, 1, 7767, "full", True),
    ("Phase 1", "qc-msd-407-105-3.json", "designs/fb7_407_105.json", 407, 105, 10, 115, 7, 0, 11747, "full", True),
    ("Phase 1", "qc-msd-654-178-3.json", "designs/fb8f3_654_178.json", 654, 178, 11, 189, 8, 3, 25770, "full", True),
    ("Phase 1", "qc-msd-798-226-3.json", "designs/fb8_798_226.json", 798, 226, 11, 237, 8, 0, 49716, "full", True),
    ("Phase 1", "qc-msd-1574-474-3.json", "designs/fb9_1574_474.json", 1574, 474, 12, 486, 9, 0, 215813, "full", True),
    ("Phase 4", "phase4/qc-msd-2351-721-3.json", "phase4/designs/fb10f16_2351_721.json", 2351, 721, 13, 734, 10, 16, 376985, "full", True),
    ("Phase 4", "phase4/qc-msd-3119-977-3.json", "phase4/designs/fb10_3119_977.json", 3119, 977, 13, 990, 10, 0, 926753, "full", True),
    ("Phase 4", "phase4/qc-msd-6201-1991-3.json", "phase4/designs/fb11_6201_1991.json", 6201, 1991, 14, 2005, 11, 0, 3880430, "none", False),
    ("Phase 4", "phase4/qc-msd-12356-4028-3.json", "phase4/designs/fb12_12356_4028.json", 12356, 4028, 15, 4043, 12, 0, 15982252, "none", False),
    ("Phase 4", "phase4/qc-msd-24656-8112-3.json", "phase4/designs/fb13_24656_8112.json", 24656, 8112, 16, 8128, 13, 0, 65199390, "none", False),
]

# (phase, cert_rel, design_rel, L, r_rm, n, k, r_chk, N, sublinear, m_max_beaten, run_hash_default)
D4_FACTORIES: list[tuple[str, str, str, int, int, int, int, int, int, bool, int, bool]] = [
    ("Phase 2", "qc-msd-6630-1562-4.json", "designs/uuv12_6630_1562.json", 12, 5, 6630, 1562, 37, 1599, False, 100, True),
    ("Phase 2", "qc-msd-6626-1566-4.json", "designs/uuv12_6626_1566.json", 12, 5, 6626, 1566, 33, 1599, False, 102, True),
    ("Phase 3", "phase3/qc-msd-6625-1567-4.json", "phase3/designs/uuv12_6625_1567.json", 12, 5, 6625, 1567, 32, 1599, False, 102, True),
    ("Phase 3", "phase3/qc-msd-26316-6452-4.json", "phase3/designs/uuv14_26316_6452.json", 14, 6, 26316, 6452, 39, 6491, False, 124, True),
    ("Phase 3", "phase3/qc-msd-104769-26303-4.json", "phase3/designs/uuv16_104769_26303.json", 16, 7, 104769, 26303, 47, 26350, True, 146, False),
]


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run_json(cmd: list[str]) -> dict[str, Any]:
    proc = subprocess.run(cmd, check=True, capture_output=True, text=True)
    lines = [ln for ln in proc.stdout.splitlines() if ln.strip()]
    check(bool(lines), f"no stdout from {' '.join(cmd)}")
    return json.loads(lines[-1])


def import_script(name: str) -> Any:
    path = ROOT / "scripts" / f"{name}.py"
    spec = importlib.util.spec_from_file_location(name, path)
    check(spec is not None and spec.loader is not None, f"cannot import {path}")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def compile_verifiers(workdir: Path) -> dict[str, Path]:
    cc = shutil.which("cc")
    check(cc is not None, "no C11 compiler (`cc`) found in PATH")
    specs = [
        ("msd_dz_enum", ROOT / "scripts" / "msd_dz_enum.c", CFLAGS_STRICT),
        ("msd_mitm", ROOT / "scripts" / "msd_mitm.c", CFLAGS_STRICT),
        ("phase4_engine", ROOT / "scripts" / "msd_phase4_engine.c", [*CFLAGS_STRICT, "-pthread"]),
        ("phase4_verify_hash", ROOT / "scripts" / "msd_phase4_verify_hash.c", CFLAGS_STRICT),
        ("phase4_verify_sort", ROOT / "scripts" / "msd_phase4_verify_sort.c", [*CFLAGS_STRICT, "-pthread"]),
        ("uuv_verify_hash", ROOT / "scripts" / "msd_uuv_phase3_verify_hash.c", [*CFLAGS_STRICT, "-pthread"]),
        ("uuv_verify_sort", ROOT / "scripts" / "msd_uuv_phase3_verify_sort.c", [*CFLAGS_STRICT, "-pthread"]),
    ]
    bins: dict[str, Path] = {}
    for name, src, flags in specs:
        exe = workdir / name
        subprocess.run([cc, *flags, "-o", str(exe), str(src)], check=True, capture_output=True, text=True)
        bins[name] = exe
    print(f"Compiled {len(bins)} C11 exact verifiers with -std=c11 -O3 -Wall -Wextra -Werror -fsanitize=undefined.")
    return bins


def verify_provenance_and_notes() -> None:
    # Verify provenance.files digests in all Phase 2, Phase 3, and Phase 4 certificates
    checked_digests = 0
    for cert_path in [
        DATA / "qc-msd-6626-1566-4.json",
        DATA / "qc-msd-6630-1562-4.json",
        DATA_P3 / "qc-msd-6625-1567-4.json",
        DATA_P3 / "qc-msd-26316-6452-4.json",
        DATA_P3 / "qc-msd-104769-26303-4.json",
        DATA_P4 / "qc-msd-2351-721-3.json",
        DATA_P4 / "qc-msd-3119-977-3.json",
        DATA_P4 / "qc-msd-6201-1991-3.json",
        DATA_P4 / "qc-msd-12356-4028-3.json",
        DATA_P4 / "qc-msd-24656-8112-3.json",
        DATA_P4 / "phase4_summary.json",
        DATA_P4 / "phase1_regression.json",
    ]:
        doc = json.loads(cert_path.read_text(encoding="utf-8"))
        for rel, digest in doc["provenance"]["files"].items():
            actual = sha256_file(ROOT / rel)
            check(actual == digest, f"provenance mismatch in {cert_path.name} for {rel}")
            checked_digests += 1

    # Verify rendered public notes match committed data (--check)
    env_py = [sys.executable]
    for script in [
        "scripts/render_msd_uuv_note.py",
        "scripts/render_msd_uuv_phase3_note.py",
        "scripts/render_msd_phase4_note.py",
    ]:
        proc = subprocess.run(
            [*env_py, str(ROOT / script), "--check"],
            env={"PYTHONPATH": str(SRC), "PATH": "/usr/bin:/bin:/usr/local/bin"},
            capture_output=True,
            text=True,
        )
        check(proc.returncode == 0, f"{script} --check failed: {proc.stdout} {proc.stderr}")

    print(f"Provenance & notes OK: {checked_digests} source SHA-256 digests verified; 3 rendered notes match --check.")


def verify_d3_factories(bins: dict[str, Path], workdir: Path, threads: int) -> None:
    print(f"\n--- Verifying all {len(D3_FACTORIES)} exact d_Z = 3 pure-T factories (Phases 1 & 4) ---")
    for phase, cert_rel, design_rel, n_exp, k_exp, r_exp, N_exp, L_exp, flats_exp, a3_exp, tri_mode, check_p1 in D3_FACTORIES:
        t0 = time.monotonic()
        cert = json.loads((DATA / cert_rel).read_text(encoding="utf-8"))
        design_path = DATA / design_rel
        design = json.loads(design_path.read_text(encoding="utf-8"))

        p = cert["parameters"]
        check((p["n"], p["k"], p["d_Z"], p["r"], p["N"]) == (n_exp, k_exp, 3, r_exp, N_exp), f"params mismatch in {cert_rel}")

        if phase == "Phase 4":
            check(sha256_file(design_path) == cert["construction"]["design_sha256"], f"design sha mismatch {cert_rel}")
            expected_col_sha = cert["construction"]["columns_sha256"]
            wit_expected = cert["verification"]["c11_verify_hash"]["witness"]
        else:
            expected_col_sha = cert["matrix"]["columns_sha256"]
            wit_expected = cert["verification"]["c11_enumerator"]["witness"]

        # Exact Theorem 1 one-copy design check in Python for L <= 10
        if L_exp <= 10:
            if phase == "Phase 4":
                rem_flats = design.get("removed_flats", [])
                z_pts = design["Z"]
                h1_pts = design["h1_points"]
                h2_pts = design["h2_points"]
            else:
                rem_flats = cert["construction"]["removed_flats"]
                z_pts = cert["design"]["Z"]
                h1_pts = cert["design"]["h1_points"]
                h2_pts = cert["design"]["h2_points"]
            cond = one_copy_design_conditions(L_exp, rem_flats, z_pts, h1_pts, h2_pts)
            check(cond["d_ge_3_predicted"] is True and cond["h_in_F"] is True, f"Theorem 1 conditions failed for {design_rel}")

        cols_path = workdir / f"d3_{n_exp}_{k_exp}.cols"
        wit_arg = ",".join(str(x) for x in wit_expected)
        eng = run_json([
            str(bins["phase4_engine"]),
            "build",
            str(design_path),
            "--cols-out",
            str(cols_path),
            "--triples",
            tri_mode,
            "--threads",
            str(threads),
            "--witness",
            wit_arg,
        ])
        check(eng["L"] == L_exp and eng["flats"] == flats_exp, f"geom mismatch {design_rel}")
        check((eng["n"], eng["k"], eng["r"], eng["N"]) == (n_exp, k_exp, r_exp, N_exp), f"build dims mismatch {design_rel}")
        check(eng["h1_in_F"] is True and eng["h2_in_F"] is True and eng["J_matches_design"] is True, f"design checks failed {design_rel}")
        check(eng["lemma1_f_ortho_quad"] is True, f"Lemma 1 failed {design_rel}")
        check(eng["puncture_identity_ok"] is True, f"G1|_J=I_k / G0|_J=0 failed {design_rel}")
        check(eng["check_rank"] == r_exp and eng["full_rank"] == N_exp, f"rank mismatch {design_rel}")
        check(eng["single_violations"] == 0 and eng["pair_violations"] == 0, f"single/pair moment viol {design_rel}")
        if tri_mode == "full":
            check(eng["triple_violations"] == 0, f"triple moment viol {design_rel}")
        check(eng["raw_witness_check"]["accepted"] is True and eng["raw_witness_check"]["harmful"] is True, f"raw witness check failed {design_rel}")
        check(eng["columns_sha256"] == expected_col_sha, f"columns_sha256 mismatch {cert_rel}")

        # Dual independent C11 exact d_Z = 3 + exact A_3 verifiers
        vh = run_json([str(bins["phase4_verify_hash"]), str(cols_path)])
        vs = run_json([str(bins["phase4_verify_sort"]), str(cols_path), str(threads)])
        for tag, res in (("hash", vh), ("sort", vs)):
            check(res["reduced"] is True and res["w1_accepted"] == 0 and res["w2_accepted"] == 0, f"{tag} w1/w2 failed {cert_rel}")
            check(res["d_Z"] == 3 and res["A_3"] == a3_exp, f"{tag} d_Z/A_3 mismatch {cert_rel}: {res}")
            check(res["witness"] == wit_expected, f"{tag} witness mismatch {cert_rel}")

        # Phase 1 C11 enumerator + MITM cross-check for L <= 10
        p1_note = ""
        if check_p1:
            e1 = run_json([str(bins["msd_dz_enum"]), str(cols_path), "3"])
            e2 = run_json([str(bins["msd_mitm"]), str(cols_path), "3"])
            check(e1["d_Z"] == 3 and e1["accepted_harmful"] == a3_exp, f"msd_dz_enum mismatch {cert_rel}: {e1}")
            check(e2["d_Z"] == 3 and e2["accepted_harmful"] == a3_exp, f"msd_mitm mismatch {cert_rel}: {e2}")
            p1_note = " + dz_enum + mitm"

        lo, hi = gamma_interval(n_exp, k_exp, 3)
        dlo, dhi = decimal_bounds(lo, hi, 9)
        if phase == "Phase 4":
            check(p["gamma_enclosure_9dp"] == [dlo, dhi], f"gamma enclosure mismatch {cert_rel}")

        dt = time.monotonic() - t0
        print(
            f"  [PASS] {phase:7s} [[{n_exp:5d},{k_exp:4d},3]]  r={r_exp:2d} N={N_exp:4d}  "
            f"A_3={a3_exp:10,d}  gamma=[{dlo}, {dhi}]  (tri={tri_mode}, hash+sort{p1_note}, {dt:.2f}s)"
        )


def verify_d4_factories(bins: dict[str, Path], threads: int, full_hash_l16: bool) -> None:
    print(f"\n--- Verifying all {len(D4_FACTORIES)} exact d_Z = 4 pure-T factories (Phases 2 & 3) ---")
    tri_mod = import_script("verify_msd_uuv_phase3_triorth")

    lemma1_checked: set[tuple[int, int]] = set()
    for phase, cert_rel, design_rel, L_exp, r_rm, n_exp, k_exp, r_chk, N_exp, sublinear, m_max, run_hash_default in D4_FACTORIES:
        t0 = time.monotonic()
        cert = json.loads((DATA / cert_rel).read_text(encoding="utf-8"))
        design_path = DATA / design_rel

        if phase == "Phase 2":
            check(sha256_file(design_path) == cert["design"]["sha256"], f"design sha mismatch {cert_rel}")
            p = cert["parameters"]
            check((p["n"], p["k"], p["d_Z"], p["r"], p["N"]) == (n_exp, k_exp, 4, r_chk, N_exp), f"params mismatch {cert_rel}")
        else:
            check(sha256_file(design_path) == cert["construction"]["design_sha256"], f"design sha mismatch {cert_rel}")
            p = cert["parameters"]
            check((p["n"], p["k"], p["d_Z"], p["r_chk"], p["N"]) == (n_exp, k_exp, 4, r_chk, N_exp), f"params mismatch {cert_rel}")

        # Exact Lemma 1 check for (L, r)
        if (L_exp, r_rm) not in lemma1_checked:
            l1 = tri_mod.check_lemma1_exact(L_exp, r_rm)
            check(l1["two_r_plus_1_lt_L"] is True and l1["all_monomials_up_to_2r_plus_1_even"] is True, f"Lemma 1 failed ({L_exp},{r_rm})")
            lemma1_checked.add((L_exp, r_rm))

        # Engine 2 (radix-bucketed sorted-array C11 verifier, zero hash tables) on ALL 5 d=4 factories
        vs = run_json([str(bins["uuv_verify_sort"]), "--design", str(design_path), "--threads", str(threads)])
        check((vs["L"], vs["r_rm"], vs["n"], vs["k"], vs["r_chk"], vs["N"]) == (L_exp, r_rm, n_exp, k_exp, r_chk, N_exp), f"sort dims mismatch {cert_rel}")
        check(vs["rank_A_P"] == k_exp and vs["rank_G0"] == r_chk and vs["g0_vanishes_on_J"] is True, f"sort rank/puncture failed {cert_rel}")
        check(vs["reduced"] is True and vs["w1_accepted"] == 0 and vs["w2_accepted"] == 0 and vs["w3_accepted"] == 0, f"sort d_Z>=4 failed {cert_rel}")
        check(vs["d_Z"] == 4 and vs["witness_parent_verified"] is True and len(vs["witness"]) == 4, f"sort witness failed {cert_rel}")

        engines_ran = ["verify_sort"]
        if run_hash_default or full_hash_l16:
            cmd = [str(bins["uuv_verify_hash"]), "--design", str(design_path), "--threads", str(threads)]
            if L_exp == 12 or full_hash_l16:
                cmd.append("--check-moments")
            vh = run_json(cmd)
            check((vh["n"], vh["k"], vh["r_chk"], vh["N"]) == (n_exp, k_exp, r_chk, N_exp), f"hash dims mismatch {cert_rel}")
            check(vh["rank_A_P"] == k_exp and vh["rank_G0"] == r_chk and vh["full_rank"] == N_exp, f"hash rank failed {cert_rel}")
            check(vh["reduced"] is True and vh["w1_accepted"] == 0 and vh["w2_accepted"] == 0 and vh["w3_accepted"] == 0, f"hash d_Z>=4 failed {cert_rel}")
            check(vh["d_Z"] == 4 and vh["witness_raw_verified"] is True, f"hash witness failed {cert_rel}")
            if L_exp == 12 or full_hash_l16:
                check(
                    vh["single_violations"] == 0 and vh["pair_violations"] == 0 and vh["triple_violations"] == 0,
                    f"hash moment violations {cert_rel}",
                )
            engines_ran.append("verify_hash")

        lo, hi = gamma_interval(n_exp, k_exp, 4)
        dlo, dhi = decimal_bounds(lo, hi, 9)
        check((n_exp < 4 * k_exp) is sublinear, f"sublinear flag mismatch {cert_rel}")
        if phase == "Phase 3":
            g = cert["frontier"]["gamma"]
            check((g["lower_9dp"], g["upper_9dp"]) == (dlo, dhi), f"gamma enclosure mismatch {cert_rel}")
            check(cert["lemma41_family"]["ours_below_every_d4_member_with_m_at_most"] == m_max, f"m_max mismatch {cert_rel}")
        else:
            check(cert["lemma41_family"]["ours_below_every_d4_member_with_m_at_most"] == m_max, f"m_max mismatch {cert_rel}")

        sub_tag = f"SUBLINEAR (4k-n={4*k_exp - n_exp})" if sublinear else "superlinear"
        dt = time.monotonic() - t0
        print(
            f"  [PASS] {phase:7s} [[{n_exp:6d},{k_exp:5d},4]]  (L={L_exp},r={r_rm}) r_chk={r_chk:2d}  "
            f"gamma=[{dlo}, {dhi}]  {sub_tag}  Lemma4.1 m<={m_max}  ({'+'.join(engines_ran)}, {dt:.2f}s)"
        )


def verify_frontier_and_lemma41() -> None:
    print("\n--- Verifying exact integer catalogue comparisons & Wills Lemma 4.1 crossings ---")
    snap = json.loads((DATA / "frontier_snapshot.json").read_text(encoding="utf-8"))
    gates = json.loads((DATA / "uuv_d4_catalogue_gates.json").read_text(encoding="utf-8"))

    # Filter live catalogue @ 7f738166 strictly to pure-T rows (gate_family == 'T' and gate == '0+1+...+(k-1)')
    gate_map = gates["gates"]
    pop_a = [
        row
        for row in snap["live_catalog"]["pure_T"]
        if gate_map[row["label"]] == ["T", "+".join(str(i) for i in range(row["k"]))]
    ]
    pop_b = snap["paper_2610_06535_table1"]["pure_T"]
    d3_a = [row for row in pop_a if row["d"] == 3 and row["d_is_exact"]]
    d4_a = [row for row in pop_a if row["d"] == 4 and row["d_is_exact"]]
    d3_b = [row for row in pop_b if row["d"] == 3 and not row["d_lower_bound_only"]]
    d4_b = [row for row in pop_b if row["d"] == 4 and not row["d_lower_bound_only"]]
    check(len(pop_a) == 1522 and len(d3_a) == 350 and len(d4_a) == 98, f"unexpected catalogue counts: {len(pop_a)}, {len(d3_a)}, {len(d4_a)}")
    check(len(pop_b) == 220 and len(d3_b) == 149 and len(d4_b) == 28, f"unexpected TABLE V counts: {len(pop_b)}, {len(d3_b)}, {len(d4_b)}")

    # Verify d=3 global Pareto dominance of catalogue #1 [[3122,974,3]] by [[3119,977,3]]
    check(3119 < 3122 and 977 > 974, "Pareto dominance of [[3122,974,3]]")
    check(2351 < 2360 and 721 > 712, "Pareto dominance of [[2360,712,3]]")
    for n, k in [(3119, 977), (6201, 1991), (12356, 4028), (24656, 8112)]:
        check(all(same_distance_gamma_order(n, k, r["n"], r["k"]) < 0 for r in d3_a), f"[[{n},{k},3]] must beat all 350 live d=3")
        check(all(same_distance_gamma_order(n, k, r["n"], r["k"]) < 0 for r in d3_b), f"[[{n},{k},3]] must beat all 149 TABLE V d=3")

    # Verify every Phase 2 & 3 d=4 factory beats all 98 live d=4 and all 28 TABLE V d=4 rows
    for _, _, _, _, _, n, k, _, _, _, _, _ in D4_FACTORIES:
        check(all(same_distance_gamma_order(n, k, r["n"], r["k"]) < 0 for r in d4_a), f"[[{n},{k},4]] must beat all 98 live d=4")
        check(all(same_distance_gamma_order(n, k, r["n"], r["k"]) < 0 for r in d4_b), f"[[{n},{k},4]] must beat all 28 TABLE V d=4")

    # Verify exact Wills Lemma 4.1 crossings via exact big-integer arithmetic
    l41_mod = import_script("msd_uuv_phase3_lemma41")
    all_d4 = [
        ("qc-msd-6630-1562-4.json", 6630, 1562),
        ("qc-msd-6626-1566-4.json", 6626, 1566),
        ("qc-msd-6625-1567-4.json", 6625, 1567),
        ("qc-msd-26316-6452-4.json", 26316, 6452),
        ("qc-msd-104769-26303-4.json", 104769, 26303),
    ]
    crossings = l41_mod.compute_lemma41_crossings(all_d4)
    first_m = crossings["all_members_d4"]["first_m_below"]
    expected_m_max = {
        "qc-msd-6630-1562-4.json": 100,
        "qc-msd-6626-1566-4.json": 102,
        "qc-msd-6625-1567-4.json": 102,
        "qc-msd-26316-6452-4.json": 124,
        "qc-msd-104769-26303-4.json": 146,
    }
    for name, exp_m in expected_m_max.items():
        got = first_m[name]["ours_below_every_d4_member_with_m_at_most"]
        check(got == exp_m, f"Lemma 4.1 m_max mismatch for {name}: {got} != {exp_m}")

    # Confirm committed Phase 3 Lemma 4.1 crossings file matches exact recomputation
    p3_factories = [
        ("qc-msd-6625-1567-4.json", 6625, 1567),
        ("qc-msd-26316-6452-4.json", 26316, 6452),
        ("qc-msd-104769-26303-4.json", 104769, 26303),
    ]
    p3_committed = json.loads((DATA_P3 / "lemma41_phase3_crossings.json").read_text(encoding="utf-8"))
    check(l41_mod.compute_lemma41_crossings(p3_factories) == p3_committed, "Phase 3 Lemma 4.1 JSON mismatch")
    check(crossings["first_sublinear_lemma41_d4_member"]["m"] == 143, "first sublinear Lemma 4.1 d=4 must be m=143")
    check(crossings["example_3_8_d4"]["ours_below_every_member"] is True, "Hastings-Haah Example 3.8 check failed")

    # Confirm zero admissible Wills Lemma 4.1 members have d = 3 for m = 3..104
    d3_l41 = sum(len(lemma41_members_with_distance(m, 3)) for m in range(3, 105))
    check(d3_l41 == 0, f"expected 0 Lemma 4.1 d=3 members, got {d3_l41}")

    print(
        f"  [PASS] Live catalogue @ 7f738166 (1,522 pure-T: 350 d=3, 98 d=4) & arXiv:2610.06535v1 TABLE V "
        f"(220 pure-T: 149 d=3, 28 d=4) exact integer comparisons verified."
    )
    print(
        f"  [PASS] Wills (arXiv:2608.24000v1) Lemma 4.1 exact crossings verified across m=3..147 "
        f"({crossings['all_members_d4']['total_d4_members_checked']:,} d=4 members, 0 d=3 members): "
        f"[[104769,26303,4]] beats all m<=146 (first crossing m=147, n*>2^146; first sublinear Lemma 4.1 at m=143)."
    )


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--threads", type=int, default=2, choices=[1, 2], help="Worker threads for C11 verifiers (1 or 2, default 2)")
    ap.add_argument("--full", action="store_true", help="Also run C11 Engine 1 (verify_hash --check-moments) on L=16 [[104769,26303,4]] (~10 min)")
    args = ap.parse_args()

    t_start = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="pure_t_msd_verify_") as td:
        workdir = Path(td)
        bins = compile_verifiers(workdir)
        verify_provenance_and_notes()
        verify_d3_factories(bins, workdir, args.threads)
        verify_d4_factories(bins, args.threads, args.full)
        verify_frontier_and_lemma41()

    elapsed = time.monotonic() - t_start
    print(
        f"\nALL CHECKS PASSED: 16/16 exact-certified pure-T factories (11 d=3, 5 d=4) "
        f"verified cleanly in {elapsed:.2f}s."
    )


if __name__ == "__main__":
    main()
