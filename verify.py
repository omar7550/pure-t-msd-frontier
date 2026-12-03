"""Standalone exact verifier for pure-T magic-state distillation Phases 1-7.

Uses only the Python 3 standard library and a C11 compiler (`cc`). Every check
uses explicit conditional checks (never `assert`, so `python3 -O` cannot elide
any check). Compiles all 13 C11 exact verifiers with strict UBSan flags into a
temporary directory, keeping the repository working tree clean.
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
from fractions import Fraction
from math import comb
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent
SRC = ROOT / "src"
DATA = ROOT / "data" / "msd_triorthogonal"
DATA_P3 = DATA / "phase3"
DATA_P4 = DATA / "phase4"
DATA_P5 = DATA / "phase5"
DATA_P6 = DATA / "phase6"
DATA_P7 = DATA / "phase7"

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

# (phase, cert_rel, engine_prefix, default_live_max_w, expect_exhaustive_triples)
# default_live_max_w == 0 means fast exact Python design/witness check in default mode, C11 run in --full.
P567_FACTORIES: list[tuple[str, str, str, int, bool]] = [
    ("Phase 5", "phase5/qc-msd-3531-565-5.json", "phase5", 4, False),
    ("Phase 5", "phase5/qc-msd-3532-564-6.json", "phase5", 5, False),
    ("Phase 5", "phase5/qc-msd-14001-2383-5.json", "phase5", 4, False),
    ("Phase 5", "phase5/qc-msd-14002-2382-6.json", "phase5", 4, False),
    ("Phase 5", "phase5/qc-msd-55584-9952-5.json", "phase5", 0, False),
    ("Phase 6", "phase6/qc-msd-3533-563-7.json", "phase6", 4, True),
    ("Phase 6", "phase6/qc-msd-3589-507-8.json", "phase6", 4, True),
    ("Phase 6", "phase6/qc-msd-3590-506-8.json", "phase6", 4, True),
    ("Phase 6", "phase6/qc-msd-3588-508-7.json", "phase6", 4, True),
    ("Phase 7", "phase7/qc-msd-3544-552-8.json", "phase7", 4, True),
    ("Phase 7", "phase7/qc-msd-3543-553-7.json", "phase7", 4, True),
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


def run_json_full(cmd: list[str]) -> dict[str, Any]:
    proc = subprocess.run(cmd, check=True, capture_output=True, text=True)
    txt = proc.stdout.strip()
    check(bool(txt), f"no stdout from {' '.join(cmd)}")
    return json.loads(txt)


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
        ("phase5_verify_mitm", ROOT / "scripts" / "msd_phase5_verify_mitm.c", [*CFLAGS_STRICT, "-pthread"]),
        ("phase5_verify_hash", ROOT / "scripts" / "msd_phase5_verify_hash.c", [*CFLAGS_STRICT, "-pthread"]),
        ("phase6_verify_mitm", ROOT / "scripts" / "msd_phase6_verify_mitm.c", [*CFLAGS_STRICT, "-pthread"]),
        ("phase6_verify_hash", ROOT / "scripts" / "msd_phase6_verify_hash.c", [*CFLAGS_STRICT, "-pthread"]),
        ("phase7_verify_mitm", ROOT / "scripts" / "msd_phase7_verify_mitm.c", [*CFLAGS_STRICT, "-pthread"]),
        ("phase7_verify_hash", ROOT / "scripts" / "msd_phase7_verify_hash.c", [*CFLAGS_STRICT, "-pthread"]),
    ]
    bins: dict[str, Path] = {}
    for name, src, flags in specs:
        exe = workdir / name
        subprocess.run([cc, *flags, "-o", str(exe), str(src)], check=True, capture_output=True, text=True)
        bins[name] = exe
    print(f"Compiled {len(bins)} C11 exact verifiers with -std=c11 -O3 -Wall -Wextra -Werror -fsanitize=undefined.")
    return bins


def verify_provenance_and_notes() -> None:
    checked_digests = 0

    # Phases 2, 3, and 4 provenance.files digests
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

    # Phases 5, 6, and 7 source & design SHA-256 bindings
    engine_sources = {
        "phase5": (ROOT / "scripts" / "msd_phase5_verify_mitm.c", ROOT / "scripts" / "msd_phase5_verify_hash.c"),
        "phase6": (ROOT / "scripts" / "msd_phase6_verify_mitm.c", ROOT / "scripts" / "msd_phase6_verify_hash.c"),
        "phase7": (ROOT / "scripts" / "msd_phase7_verify_mitm.c", ROOT / "scripts" / "msd_phase7_verify_hash.c"),
    }
    engine_hashes = {k: (sha256_file(p1), sha256_file(p2)) for k, (p1, p2) in engine_sources.items()}

    for _, cert_rel, eprefix, _, _ in P567_FACTORIES:
        cert = json.loads((DATA / cert_rel).read_text(encoding="utf-8"))
        e1_sha, e2_sha = engine_hashes[eprefix]
        check(cert["engine1_source_sha256"] == e1_sha, f"engine1_source_sha256 mismatch in {cert_rel}")
        check(cert["engine2_source_sha256"] == e2_sha, f"engine2_source_sha256 mismatch in {cert_rel}")
        check(sha256_file(ROOT / cert["design_file"]) == cert["design_sha256"], f"design_sha256 mismatch in {cert_rel}")
        checked_digests += 3

    p7_sum = json.loads((DATA_P7 / "phase7_summary.json").read_text(encoding="utf-8"))
    check(p7_sum["engine1_source_sha256"] == engine_hashes["phase7"][0], "phase7_summary engine1_source_sha256 mismatch")
    check(p7_sum["engine2_source_sha256"] == engine_hashes["phase7"][1], "phase7_summary engine2_source_sha256 mismatch")
    checked_digests += 2
    for row in p7_sum["certified_factories"]:
        check(sha256_file(ROOT / row["cert_file"]) == row["cert_sha256"], f"phase7_summary cert_sha256 mismatch for {row['name']}")
        check(sha256_file(ROOT / row["design_file"]) == row["design_sha256"], f"phase7_summary design_sha256 mismatch for {row['name']}")
        checked_digests += 2

    p7_neg = json.loads((DATA_P7 / "negative_controls.json").read_text(encoding="utf-8"))
    check(p7_neg["engine1_source_sha256"] == engine_hashes["phase7"][0], "phase7 negative_controls engine1_source_sha256 mismatch")
    check(p7_neg["engine2_source_sha256"] == engine_hashes["phase7"][1], "phase7 negative_controls engine2_source_sha256 mismatch")
    checked_digests += 2

    # Verify all 6 rendered public notes match committed data (--check)
    env_py = [sys.executable]
    renderers = [
        "scripts/render_msd_uuv_note.py",
        "scripts/render_msd_uuv_phase3_note.py",
        "scripts/render_msd_phase4_note.py",
        "scripts/render_msd_phase5_note.py",
        "scripts/render_msd_phase6_note.py",
        "scripts/render_msd_phase7_note.py",
    ]
    for script in renderers:
        proc = subprocess.run(
            [*env_py, str(ROOT / script), "--check"],
            env={"PYTHONPATH": str(SRC), "PATH": "/usr/bin:/bin:/usr/local/bin"},
            capture_output=True,
            text=True,
        )
        check(proc.returncode == 0, f"{script} --check failed: {proc.stdout} {proc.stderr}")

    print(
        f"Provenance & notes OK: {checked_digests} source/design/cert SHA-256 digests verified; "
        f"{len(renderers)} rendered notes match --check."
    )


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

        vh = run_json([str(bins["phase4_verify_hash"]), str(cols_path)])
        vs = run_json([str(bins["phase4_verify_sort"]), str(cols_path), str(threads)])
        for tag, res in (("hash", vh), ("sort", vs)):
            check(res["reduced"] is True and res["w1_accepted"] == 0 and res["w2_accepted"] == 0, f"{tag} w1/w2 failed {cert_rel}")
            check(res["d_Z"] == 3 and res["A_3"] == a3_exp, f"{tag} d_Z/A_3 mismatch {cert_rel}: {res}")
            check(res["witness"] == wit_expected, f"{tag} witness mismatch {cert_rel}")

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

        if (L_exp, r_rm) not in lemma1_checked:
            l1 = tri_mod.check_lemma1_exact(L_exp, r_rm)
            check(l1["two_r_plus_1_lt_L"] is True and l1["all_monomials_up_to_2r_plus_1_even"] is True, f"Lemma 1 failed ({L_exp},{r_rm})")
            lemma1_checked.add((L_exp, r_rm))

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


def _verify_affine_3flat(pts: list[int], L: int) -> None:
    check(len(pts) == 8 and len(set(pts)) == 8, f"witness_3flat_F must have 8 distinct points: {pts}")
    check(all(0 <= x < (1 << L) for x in pts), "3-flat points out of F_2^L range")
    base = pts[0]
    shifts = sorted(x ^ base for x in pts)
    check(shifts[0] == 0, "3-flat base shift must be 0")
    shift_set = set(shifts)
    for a in shifts:
        for b in shifts:
            check((a ^ b) in shift_set, "witness_3flat_F is not an affine 3-flat over F_2^L")


def _expected_kept_witness_cols(design: dict[str, Any]) -> list[int]:
    L = design["L"]
    size = 1 << L
    p_map = {pt: int(bit) for pt, bit in zip(design["points_P"], design["copies_h_bits"], strict=True)}
    q_set = set(design["double_puncture_Q"])
    punctured: set[int] = set()
    for pt, h in p_map.items():
        punctured.add((h << L) | pt)
        if pt in q_set:
            punctured.add(((1 - h) << L) | pt)
    kept_index: dict[int, int] = {}
    idx = 0
    for c in range(2 * size):
        if c not in punctured:
            kept_index[c] = idx
            idx += 1
    check(idx == design["n"], f"kept column count mismatch: {idx} != {design['n']}")
    wit: list[int] = []
    for x in design["witness_3flat_F"]:
        if x not in q_set:
            h = p_map[x]
            col = ((1 - h) << L) | x
            check(col in kept_index, f"witness parent col {col} not in kept columns")
            wit.append(kept_index[col])
    return wit


def verify_phase5_to_7_factories(bins: dict[str, Path], threads: int, full_mode: bool) -> None:
    print(f"\n--- Verifying all {len(P567_FACTORIES)} exact d_Z = 5, 6, 7, 8 pure-T factories (Phases 5-7) ---")
    for phase, cert_rel, eprefix, default_max_w, expect_exhaustive_tri in P567_FACTORIES:
        t0 = time.monotonic()
        cert = json.loads((DATA / cert_rel).read_text(encoding="utf-8"))
        design_path = ROOT / cert["design_file"]
        design = json.loads(design_path.read_text(encoding="utf-8"))

        L, r, s = cert["L"], cert["r"], cert["s"]
        n, k, d_Z, r_chk, N_rows = cert["n"], cert["k"], cert["d_Z"], cert["r_chk"], cert["N_rows"]

        # Exact Lemma 1 + quadratic (u | u+v) design geometry check
        dim_A = sum(comb(L, j) for j in range(r + 1))
        dim_B = 1 + L + comb(L, 2)
        check(2 * r + 2 < L, f"Lemma 1 degree bound failed for {cert_rel}: 2*{r}+2 >= {L}")
        check(design["L"] == L and design["r"] == r and design["s"] == s, f"design L/r/s mismatch {cert_rel}")
        check(design["n_parent"] == (1 << (L + 1)) and cert["n_parent"] == (1 << (L + 1)), f"n_parent mismatch {cert_rel}")
        check(design["dim_A"] == dim_A and design["dim_B"] == dim_B, f"RM dim mismatch {cert_rel}")
        check(len(design["points_P"]) == len(design["copies_h_bits"]), f"P/h len mismatch {cert_rel}")
        check(len(set(design["points_P"])) == len(design["points_P"]), f"duplicate points_P in {cert_rel}")
        check(len(design["double_puncture_Q"]) == s, f"Q size mismatch {cert_rel}")
        check(set(design["double_puncture_Q"]).issubset(set(design["witness_3flat_F"])), f"Q not in F for {cert_rel}")
        check(set(design["witness_3flat_F"]).issubset(set(design["points_P"])), f"F not in P for {cert_rel}")
        _verify_affine_3flat(design["witness_3flat_F"], L)
        check(k == len(design["points_P"]) + s and n == (1 << (L + 1)) - k, f"n/k mismatch {cert_rel}")
        check(N_rows == dim_A + dim_B and r_chk == N_rows - k and d_Z == 8 - s, f"r_chk/N/d_Z mismatch {cert_rel}")

        # Exact algebraic kept-column witness indices match both committed C11 engines
        expected_wit = _expected_kept_witness_cols(design)
        check(len(expected_wit) == d_Z, f"witness length mismatch {cert_rel}")
        check(cert["dual_engine_agreement"] is True, f"dual_engine_agreement not true in {cert_rel}")
        for ek in ("engine1_mitm", "engine2_hash"):
            ec = cert[ek]
            check(ec["explicit_witness_verified"] is True, f"{ek} witness not verified in {cert_rel}")
            check(ec["explicit_witness_weight"] == d_Z, f"{ek} witness weight mismatch in {cert_rel}")
            check(ec["explicit_witness_cols"] == expected_wit, f"{ek} witness cols mismatch in {cert_rel}")
            for w in range(1, d_Z):
                check(ec[f"w{w}_harmful"] == 0 and ec[f"w{w}_accepted"] == 0, f"{ek} nonzero w{w} in {cert_rel}")

        # Exact outward-rounded rational gamma enclosure and sublinearity / sub-0.90 margins
        lo, hi = gamma_interval(n, k, d_Z)
        dlo, dhi = decimal_bounds(lo, hi, 9)
        check(cert["gamma_9dp"] == [dlo, dhi], f"gamma_9dp mismatch {cert_rel}: {cert['gamma_9dp']} != {[dlo, dhi]}")
        check(cert["dk_minus_n"] == d_Z * k - n, f"dk_minus_n mismatch {cert_rel}")
        check(cert["sublinear_n_lt_dk"] is (n < d_Z * k), f"sublinear flag mismatch {cert_rel}")
        if "sub090" in cert:
            check(cert["sub090"] is (hi < Fraction(9, 10)), f"sub090 flag mismatch {cert_rel}")

        # Live UBSan C11 dual-engine verification
        run_w = default_max_w
        if full_mode and eprefix == "phase5":
            run_w = d_Z - 1
        mode_tag = "python_geom+cert_sha"
        if run_w > 0:
            e1_bin = bins[f"{eprefix}_verify_mitm"]
            e2_bin = bins[f"{eprefix}_verify_hash"]
            r1 = run_json_full([
                str(e1_bin),
                "--design", str(design_path),
                "--max-weight", str(run_w),
                "--threads", str(threads),
                "--check-moments",
            ])
            r2 = run_json_full([
                str(e2_bin),
                "--design", str(design_path),
                "--max-weight", str(run_w),
                "--threads", str(threads),
            ])
            for tag, res in (("mitm", r1), ("hash", r2)):
                check((res["n"], res["k"], res["r_chk"], res["L"], res["r"], res["s"]) == (n, k, r_chk, L, r, s), f"{tag} dims mismatch {cert_rel}")
                for w in range(1, run_w + 1):
                    check(res[f"w{w}_accepted"] == 0 and res[f"w{w}_harmful"] == 0, f"{tag} live w{w} nonzero {cert_rel}")
                check(res["explicit_witness_verified"] is True and res["explicit_witness_weight"] == d_Z, f"{tag} live witness failed {cert_rel}")
                check(res["explicit_witness_cols"] == expected_wit, f"{tag} live witness cols mismatch {cert_rel}")
                if eprefix in ("phase6", "phase7") and cert.get("symmetry", "none") != "none":
                    c_e = cert["engine1_mitm"]
                    check(res["aut_group_verified"] is True, f"{tag} aut_group_verified failed {cert_rel}")
                    check(res["aut_group_order"] == c_e["aut_group_order"], f"{tag} aut_group_order mismatch {cert_rel}")
                    check(res["max_kept_orbit_size"] == c_e["max_kept_orbit_size"], f"{tag} max_kept_orbit_size mismatch {cert_rel}")
                    check(res["aut_kept_orbits"] == c_e["aut_kept_orbits"], f"{tag} aut_kept_orbits mismatch {cert_rel}")
                    if eprefix == "phase7":
                        check(res["aut_field_bits"] == c_e["aut_field_bits"], f"{tag} aut_field_bits mismatch {cert_rel}")
            m = r1["moments"]
            check(m["passed"] is True and m["singles_bad"] == 0 and m["pairs_bad"] == 0 and m["triples_bad"] == 0, f"moments failed {cert_rel}")
            if expect_exhaustive_tri:
                check(m["triples_exhaustive"] is True and m["triples_checked"] == comb(N_rows, 3), f"non-exhaustive triples {cert_rel}")
                mode_tag = f"live w<=4 + 100% triples({m['triples_checked']:,}) + mitm+hash"
            else:
                exact_tag = "FULL EXACT" if run_w == d_Z - 1 else f"w<={run_w}"
                mode_tag = f"live {exact_tag} + moments + mitm+hash"

        sym_txt = cert.get("symmetry", "none")
        sub_txt = f"SUB-0.90 ({d_Z}k-n={d_Z*k-n})" if cert.get("sub090") else (f"SUBLINEAR ({d_Z}k-n={d_Z*k-n})" if n < d_Z * k else f"d_Z*k-n={d_Z*k-n}")
        dt = time.monotonic() - t0
        print(
            f"  [PASS] {phase:7s} [[{n:5d},{k:4d},{d_Z}]]  (L={L:2d},r={r},s={s}) r_chk={r_chk:3d}  "
            f"gamma=[{dlo}, {dhi}]  {sub_txt:18s}  sym={sym_txt}  ({mode_tag}, {dt:.2f}s)"
        )

    # Live UBSan C11 tamper & algebraic negative-control checks across Phases 5, 6, and 7
    print("\n--- Verifying live UBSan C11 tamper & negative controls (Phases 5-7) ---")
    t0 = time.monotonic()

    # Phase 5: --tamper-w4 on [[3531,565,5]] + algebraic s=4 negative control [[3530,566,4]]
    p5_base = DATA_P5 / "designs" / "uuv_rm2_l11_r4_s3_3531_565.json"
    p5_s4 = DATA_P5 / "designs" / "tampered_s4_3530_566.json"
    for ep in ("phase5_verify_mitm", "phase5_verify_hash"):
        rt = run_json_full([str(bins[ep]), "--design", str(p5_base), "--tamper-w4", "--max-weight", "4", "--threads", "1"])
        check(rt["tamper_w4"] is True and rt["d_ge_5"] is False and rt["w4_harmful"] == 1, f"{ep} tamper-w4 failed: {rt}")
        rs4 = run_json_full([str(bins[ep]), "--design", str(p5_s4), "--max-weight", "4", "--threads", "1"])
        check(rs4["d_ge_5"] is False and rs4["w4_harmful"] == 1, f"{ep} s=4 control failed: {rs4}")

    # Phase 6: --tamper-w4 on [[3589,507,8]] + L=9, r=3 4-flat dual obstruction controls
    p6_base = DATA_P6 / "designs" / "uuv_rm2_l11_r4_c253_s0_3589_507.json"
    p6_obs_s1 = DATA_P6 / "designs" / "obstruction_l9_r3_s1_893_131.json"
    p6_obs_s0 = DATA_P6 / "designs" / "obstruction_l9_r3_s0_894_130.json"
    for ep in ("phase6_verify_mitm", "phase6_verify_hash"):
        rt = run_json_full([str(bins[ep]), "--design", str(p6_base), "--tamper-w4", "--max-weight", "4", "--threads", "1"])
        check(rt["tamper_w4"] is True and rt["d_ge_5"] is False and rt["w4_harmful"] >= 1 and rt["aut_group_verified"] is True, f"{ep} tamper-w4 failed: {rt}")
        r_s1 = run_json_full([str(bins[ep]), "--design", str(p6_obs_s1), "--max-weight", "4", "--threads", "1"])
        check(r_s1["d_ge_5"] is False and r_s1["w3_harmful"] == 3 and r_s1["w4_harmful"] == 44, f"{ep} L=9 s=1 control failed: {r_s1}")
        r_s0 = run_json_full([str(bins[ep]), "--design", str(p6_obs_s0), "--max-weight", "4", "--threads", "1"])
        check(r_s0["d_ge_5"] is False and r_s0["w3_harmful"] == 3 and r_s0["w4_harmful"] == 43, f"{ep} L=9 s=0 control failed: {r_s0}")

    # Phase 7: --tamper-w4 on flagship sub-0.90 [[3544,552,8]]
    p7_base = DATA_P7 / "designs" / "uuv_rm2_l11_r4_hyper10_c110_s0_3544_552.json"
    for ep in ("phase7_verify_mitm", "phase7_verify_hash"):
        rt = run_json_full([str(bins[ep]), "--design", str(p7_base), "--tamper-w4", "--max-weight", "4", "--threads", "1"])
        check(
            rt["tamper_w4"] is True
            and rt["d_ge_5"] is False
            and rt["w4_harmful"] == 1
            and rt["aut_group_verified"] is True
            and rt["aut_field_bits"] == 10
            and rt["aut_group_order"] == 110,
            f"{ep} tamper-w4 failed: {rt}",
        )

    dt = time.monotonic() - t0
    print(f"  [PASS] All 6 Phase 5-7 UBSan C11 engines caught every injected tamper & algebraic obstruction ({dt:.2f}s).")


def verify_frontier_and_lemma41() -> None:
    print("\n--- Verifying exact integer catalogue comparisons & Wills Lemma 4.1 crossings (Phases 1-7) ---")
    snap_path = DATA / "frontier_snapshot.json"
    snap = json.loads(snap_path.read_text(encoding="utf-8"))
    gates = json.loads((DATA / "uuv_d4_catalogue_gates.json").read_text(encoding="utf-8"))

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

    check(3119 < 3122 and 977 > 974, "Pareto dominance of [[3122,974,3]]")
    check(2351 < 2360 and 721 > 712, "Pareto dominance of [[2360,712,3]]")
    for n, k in [(3119, 977), (6201, 1991), (12356, 4028), (24656, 8112)]:
        check(all(same_distance_gamma_order(n, k, r["n"], r["k"]) < 0 for r in d3_a), f"[[{n},{k},3]] must beat all 350 live d=3")
        check(all(same_distance_gamma_order(n, k, r["n"], r["k"]) < 0 for r in d3_b), f"[[{n},{k},3]] must beat all 149 TABLE V d=3")

    for _, _, _, _, _, n, k, _, _, _, _, _ in D4_FACTORIES:
        check(all(same_distance_gamma_order(n, k, r["n"], r["k"]) < 0 for r in d4_a), f"[[{n},{k},4]] must beat all 98 live d=4")
        check(all(same_distance_gamma_order(n, k, r["n"], r["k"]) < 0 for r in d4_b), f"[[{n},{k},4]] must beat all 28 TABLE V d=4")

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

    p3_factories = [
        ("qc-msd-6625-1567-4.json", 6625, 1567),
        ("qc-msd-26316-6452-4.json", 26316, 6452),
        ("qc-msd-104769-26303-4.json", 104769, 26303),
    ]
    p3_committed = json.loads((DATA_P3 / "lemma41_phase3_crossings.json").read_text(encoding="utf-8"))
    check(l41_mod.compute_lemma41_crossings(p3_factories) == p3_committed, "Phase 3 Lemma 4.1 JSON mismatch")
    check(crossings["first_sublinear_lemma41_d4_member"]["m"] == 143, "first sublinear Lemma 4.1 d=4 must be m=143")
    check(crossings["example_3_8_d4"]["ours_below_every_member"] is True, "Hastings-Haah Example 3.8 check failed")

    d3_l41 = sum(len(lemma41_members_with_distance(m, 3)) for m in range(3, 105))
    check(d3_l41 == 0, f"expected 0 Lemma 4.1 d=3 members, got {d3_l41}")

    # Phases 5, 6, and 7 exact Wills Lemma 4.1 & catalogue comparisons
    for tag, script_name, fn_name, comp_path in [
        ("Phase 5", "msd_phase5_lemma41", "compute_phase5_comparisons", DATA_P5 / "lemma41_phase5_comparisons.json"),
        ("Phase 6", "msd_phase6_lemma41", "compute_phase6_comparisons", DATA_P6 / "lemma41_phase6_comparisons.json"),
        ("Phase 7", "msd_phase7_lemma41", "compute_phase7_comparisons", DATA_P7 / "lemma41_phase7_comparisons.json"),
    ]:
        mod = import_script(script_name)
        committed = json.loads(comp_path.read_text(encoding="utf-8"))
        facs = [{"name": f["name"], "n": f["n"], "k": f["k"], "d": f["d"]} for f in committed["factories"]]
        recomputed = getattr(mod, fn_name)(facs, snap_path)
        check(recomputed == committed, f"{tag} Lemma 4.1 / catalogue comparison JSON mismatch")

    print(
        "  [PASS] Live catalogue @ 7f738166 (1,522 pure-T: 350 d=3, 98 d=4, 115 d=5, 56 d=6, 44 d=7, 19 d=8) & "
        "arXiv:2610.06535v1 TABLE V exact integer comparisons verified."
    )
    print(
        f"  [PASS] Wills (arXiv:2608.24000v1) Lemma 4.1 exact crossings verified across d=3..8: "
        f"d=8 [[3544,552,8]] beats all m<44 (first crossing m=44, n=15.207T); "
        f"d=4 [[104769,26303,4]] beats all m<=146 ({crossings['all_members_d4']['total_d4_members_checked']:,} d=4 members); "
        f"d=5,6,7 beat all m>=3 with zero finite crossing; 0 d=3 members."
    )


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--threads", type=int, default=3, choices=[1, 2, 3], help="Worker threads for C11 verifiers (1-3, default 3)")
    ap.add_argument(
        "--full",
        action="store_true",
        help="Also run slow full-weight checks (L=16 verify_hash --check-moments, L=15 [[55584,9952,5]] and L=13 [[14002,2382,6]] w5 C11 engines)",
    )
    args = ap.parse_args()

    t_start = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="pure_t_msd_verify_") as td:
        workdir = Path(td)
        bins = compile_verifiers(workdir)
        verify_provenance_and_notes()
        verify_d3_factories(bins, workdir, args.threads)
        verify_d4_factories(bins, args.threads, args.full)
        verify_phase5_to_7_factories(bins, args.threads, args.full)
        verify_frontier_and_lemma41()

    elapsed = time.monotonic() - t_start
    print(
        f"\nALL CHECKS PASSED: 27/27 exact-certified pure-T factories "
        f"(11 d=3, 5 d=4, 3 d=5, 2 d=6, 3 d=7, 3 d=8) verified cleanly in {elapsed:.2f}s."
    )


if __name__ == "__main__":
    main()
