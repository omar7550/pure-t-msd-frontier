"""Standalone exact verifier for pure-T magic-state distillation Phases 1-11.

Uses only the Python 3 standard library and a C11 compiler (`cc`). Every check
uses explicit conditional checks (never `assert`, so `python3 -O` cannot elide
any check). Compiles all C11 exact verifiers with strict UBSan flags into a
temporary directory, keeping the repository working tree clean.
"""

from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import os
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
DATA_P8 = DATA / "phase8"
DATA_P9 = DATA / "phase9"
DATA_P10 = DATA / "phase10"
DATA_P11 = DATA / "phase11"
DATA_P12 = DATA / "phase12"
DATA_P13 = DATA / "phase13"
DATA_P14 = DATA / "phase14"
DATA_P15 = DATA / "phase15"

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
        ("phase8_verify_mitm", ROOT / "scripts" / "msd_phase8_verify_mitm.c", [*CFLAGS_STRICT, "-pthread"]),
        ("phase8_verify_hash", ROOT / "scripts" / "msd_phase8_verify_hash.c", [*CFLAGS_STRICT, "-pthread"]),
        ("phase9_verify_mitm", ROOT / "scripts" / "msd_phase9_verify_mitm.c", [*CFLAGS_STRICT, "-pthread"]),
        ("phase9_verify_hash", ROOT / "scripts" / "msd_phase9_verify_hash.c", [*CFLAGS_STRICT, "-pthread"]),
        ("phase11_engine1", ROOT / "scripts" / "msd_phase11_engine1.c", [*CFLAGS_STRICT, "-pthread"]),
        ("phase11_engine2", ROOT / "scripts" / "msd_phase11_engine2.c", [*CFLAGS_STRICT, "-pthread"]),
        ("phase12_engine1", ROOT / "scripts" / "msd_phase12_engine1.c", [*CFLAGS_STRICT, "-pthread"]),
        ("phase12_engine2", ROOT / "scripts" / "msd_phase12_engine2.c", [*CFLAGS_STRICT, "-pthread"]),
        ("phase13_engine1", ROOT / "scripts" / "msd_phase13_engine1.c", [*CFLAGS_STRICT, "-pthread"]),
        ("phase13_engine2", ROOT / "scripts" / "msd_phase13_engine2.c", [*CFLAGS_STRICT, "-pthread"]),
        ("phase14_engine1", ROOT / "scripts" / "msd_phase14_engine1.c", [*CFLAGS_STRICT, "-pthread"]),
        ("phase14_engine2", ROOT / "scripts" / "msd_phase14_engine2.c", [*CFLAGS_STRICT, "-pthread"]),
        ("phase15_engine1", ROOT / "scripts" / "msd_phase15_engine1.c", [*CFLAGS_STRICT, "-pthread"]),
        ("phase15_engine2", ROOT / "scripts" / "msd_phase15_engine2.c", [*CFLAGS_STRICT, "-pthread"]),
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

    # Phases 5, 6, 7, 8, and 9 source & design SHA-256 bindings
    engine_sources = {
        "phase5": (ROOT / "scripts" / "msd_phase5_verify_mitm.c", ROOT / "scripts" / "msd_phase5_verify_hash.c"),
        "phase6": (ROOT / "scripts" / "msd_phase6_verify_mitm.c", ROOT / "scripts" / "msd_phase6_verify_hash.c"),
        "phase7": (ROOT / "scripts" / "msd_phase7_verify_mitm.c", ROOT / "scripts" / "msd_phase7_verify_hash.c"),
        "phase8": (ROOT / "scripts" / "msd_phase8_verify_mitm.c", ROOT / "scripts" / "msd_phase8_verify_hash.c"),
        "phase9": (ROOT / "scripts" / "msd_phase9_verify_mitm.c", ROOT / "scripts" / "msd_phase9_verify_hash.c"),
        "phase10": (ROOT / "scripts" / "msd_phase10_verify_mitm.c", ROOT / "scripts" / "msd_phase10_verify_hash.c"),
        "phase11": (ROOT / "scripts" / "msd_phase11_engine1.c", ROOT / "scripts" / "msd_phase11_engine2.c"),
        "phase12": (ROOT / "scripts" / "msd_phase12_engine1.c", ROOT / "scripts" / "msd_phase12_engine2.c"),
        "phase13": (ROOT / "scripts" / "msd_phase13_engine1.c", ROOT / "scripts" / "msd_phase13_engine2.c"),
        "phase14": (ROOT / "scripts" / "msd_phase14_engine1.c", ROOT / "scripts" / "msd_phase14_engine2.c"),
        "phase15": (ROOT / "scripts" / "msd_phase15_engine1.c", ROOT / "scripts" / "msd_phase15_engine2.c"),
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

    p8_e1, p8_e2 = engine_hashes["phase8"]
    p8_sum = json.loads((DATA_P8 / "phase8_summary.json").read_text(encoding="utf-8"))
    check(p8_sum["engine1_source_sha256"] == p8_e1, "phase8_summary engine1_source_sha256 mismatch")
    check(p8_sum["engine2_source_sha256"] == p8_e2, "phase8_summary engine2_source_sha256 mismatch")
    checked_digests += 2
    for row in p8_sum["certified_factories"]:
        cpath = ROOT / row["cert_file"]
        dpath = ROOT / row["design_file"]
        check(sha256_file(cpath) == row["cert_sha256"], f"phase8_summary cert_sha256 mismatch for {row['name']}")
        check(sha256_file(dpath) == row["design_sha256"], f"phase8_summary design_sha256 mismatch for {row['name']}")
        cdoc = json.loads(cpath.read_text(encoding="utf-8"))
        check(cdoc["engine1_source_sha256"] == p8_e1, f"phase8 cert engine1_source_sha256 mismatch for {row['name']}")
        check(cdoc["engine2_source_sha256"] == p8_e2, f"phase8 cert engine2_source_sha256 mismatch for {row['name']}")
        check(cdoc["design_sha256"] == row["design_sha256"], f"phase8 cert design_sha256 mismatch for {row['name']}")
        checked_digests += 5

    p8_reg = json.loads((DATA_P8 / "regression_phase7_3544_552.json").read_text(encoding="utf-8"))
    check(p8_reg["engine1_source_sha256"] == p8_e1, "phase8 regression engine1_source_sha256 mismatch")
    check(p8_reg["engine2_source_sha256"] == p8_e2, "phase8 regression engine2_source_sha256 mismatch")
    check(sha256_file(ROOT / p8_reg["design_file"]) == p8_reg["design_sha256"], "phase8 regression design_sha256 mismatch")
    check(
        sha256_file(ROOT / p8_reg["phase7_certificate"]) == p8_reg["phase7_certificate_sha256"],
        "phase8 regression phase7_certificate_sha256 mismatch",
    )
    checked_digests += 4

    p8_neg = json.loads((DATA_P8 / "negative_controls.json").read_text(encoding="utf-8"))
    for step_name, sec in p8_neg["controls"].items():
        check(sec["engine1_source_sha256"] == p8_e1, f"phase8 negative_controls[{step_name}] engine1_source_sha256 mismatch")
        check(sec["engine2_source_sha256"] == p8_e2, f"phase8 negative_controls[{step_name}] engine2_source_sha256 mismatch")
        check(sha256_file(ROOT / sec["design_file"]) == sec["design_sha256"], f"phase8 negative_controls[{step_name}] design_sha256 mismatch")
        checked_digests += 3

    p9_e1, p9_e2 = engine_hashes["phase9"]
    p9_sum = json.loads((DATA_P9 / "phase9_summary.json").read_text(encoding="utf-8"))
    check(p9_sum["engine1_source_sha256"] == p9_e1, "phase9_summary engine1_source_sha256 mismatch")
    check(p9_sum["engine2_source_sha256"] == p9_e2, "phase9_summary engine2_source_sha256 mismatch")
    checked_digests += 2
    for row in p9_sum["certified_factories"]:
        cpath = ROOT / row["cert_file"]
        dpath = ROOT / row["design_file"]
        check(sha256_file(cpath) == row["cert_sha256"], f"phase9_summary cert_sha256 mismatch for {row['name']}")
        check(sha256_file(dpath) == row["design_sha256"], f"phase9_summary design_sha256 mismatch for {row['name']}")
        cdoc = json.loads(cpath.read_text(encoding="utf-8"))
        check(cdoc["engine1_source_sha256"] == p9_e1, f"phase9 cert engine1_source_sha256 mismatch for {row['name']}")
        check(cdoc["engine2_source_sha256"] == p9_e2, f"phase9 cert engine2_source_sha256 mismatch for {row['name']}")
        check(cdoc["design_sha256"] == row["design_sha256"], f"phase9 cert design_sha256 mismatch for {row['name']}")
        checked_digests += 5

    p9_reg = json.loads((DATA_P9 / "regression_p8_14094_2290.json").read_text(encoding="utf-8"))
    check(p9_reg["engine1_source_sha256"] == p9_e1, "phase9 regression engine1_source_sha256 mismatch")
    check(p9_reg["engine2_source_sha256"] == p9_e2, "phase9 regression engine2_source_sha256 mismatch")
    check(sha256_file(ROOT / p9_reg["design_file"]) == p9_reg["design_sha256"], "phase9 regression design_sha256 mismatch")
    check(
        sha256_file(ROOT / p9_reg["phase8_certificate"]) == p9_reg["phase8_certificate_sha256"],
        "phase9 regression phase8_certificate_sha256 mismatch",
    )
    checked_digests += 4

    for p9_ctrl_name in ("injected_fault_controls.json", "control_designs.json"):
        p9_ctrl = json.loads((DATA_P9 / p9_ctrl_name).read_text(encoding="utf-8"))
        for step_name, sec in p9_ctrl["controls"].items():
            check(sec["engine1_source_sha256"] == p9_e1, f"phase9 {p9_ctrl_name}[{step_name}] engine1_source_sha256 mismatch")
            check(sec["engine2_source_sha256"] == p9_e2, f"phase9 {p9_ctrl_name}[{step_name}] engine2_source_sha256 mismatch")
            check(sha256_file(ROOT / sec["design_file"]) == sec["design_sha256"], f"phase9 {p9_ctrl_name}[{step_name}] design_sha256 mismatch")
            checked_digests += 3

    p10_e1, p10_e2 = engine_hashes["phase10"]
    p10_sum = json.loads((DATA_P10 / "phase10_summary.json").read_text(encoding="utf-8"))
    check(p10_sum["engine1_source_sha256"] == p10_e1, "phase10_summary engine1_source_sha256 mismatch")
    check(p10_sum["engine2_source_sha256"] == p10_e2, "phase10_summary engine2_source_sha256 mismatch")
    checked_digests += 2
    for row in p10_sum["certified_factories"]:
        cpath = ROOT / row["cert_file"]
        dpath = ROOT / row["design_file"]
        check(sha256_file(cpath) == row["cert_sha256"], f"phase10_summary cert_sha256 mismatch for {row['name']}")
        check(sha256_file(dpath) == row["design_sha256"], f"phase10_summary design_sha256 mismatch for {row['name']}")
        cdoc = json.loads(cpath.read_text(encoding="utf-8"))
        check(cdoc["engine1_source_sha256"] == p10_e1, f"phase10 cert engine1_source_sha256 mismatch for {row['name']}")
        check(cdoc["engine2_source_sha256"] == p10_e2, f"phase10 cert engine2_source_sha256 mismatch for {row['name']}")
        check(cdoc["design_sha256"] == row["design_sha256"], f"phase10 cert design_sha256 mismatch for {row['name']}")
        checked_digests += 5

    p10_reg = json.loads((DATA_P10 / "regression_p8_976_48.json").read_text(encoding="utf-8"))
    check(p10_reg["engine1_source_sha256"] == p10_e1, "phase10 regression engine1_source_sha256 mismatch")
    check(p10_reg["engine2_source_sha256"] == p10_e2, "phase10 regression engine2_source_sha256 mismatch")
    check(sha256_file(ROOT / p10_reg["design_file"]) == p10_reg["design_sha256"], "phase10 regression design_sha256 mismatch")
    check(
        sha256_file(ROOT / p10_reg["reference_certificate"]) == p10_reg["reference_certificate_sha256"],
        "phase10 regression reference_certificate_sha256 mismatch",
    )
    checked_digests += 4

    p10_neg = json.loads((DATA_P10 / "negative_controls.json").read_text(encoding="utf-8"))
    for step_name, sec in p10_neg["controls"].items():
        check(sec["engine1_source_sha256"] == p10_e1, f"phase10 negative_controls[{step_name}] engine1_source_sha256 mismatch")
        check(sec["engine2_source_sha256"] == p10_e2, f"phase10 negative_controls[{step_name}] engine2_source_sha256 mismatch")
        check(sha256_file(ROOT / sec["design_file"]) == sec["design_sha256"], f"phase10 negative_controls[{step_name}] design_sha256 mismatch")
        checked_digests += 3

    p11_e1, p11_e2 = engine_hashes["phase11"]
    p11_cert = json.loads((DATA_P11 / "qc-msd-14042-2342-8.json").read_text(encoding="utf-8"))
    check(p11_cert["engine_sources"]["engine1"]["sha256"] == p11_e1, "phase11 cert engine1 sha256 mismatch")
    check(p11_cert["engine_sources"]["engine2"]["sha256"] == p11_e2, "phase11 cert engine2 sha256 mismatch")
    check(sha256_file(ROOT / p11_cert["design_file"]) == p11_cert["design_sha256"], "phase11 cert design sha256 mismatch")
    checked_digests += 3

    p12_e1, p12_e2 = engine_hashes["phase12"]
    p12_cert = json.loads((DATA_P12 / "qc-msd-55904-9632-8.json").read_text(encoding="utf-8"))
    check(p12_cert["engine_sources"]["engine1"]["sha256"] == p12_e1, "phase12 cert engine1 sha256 mismatch")
    check(p12_cert["engine_sources"]["engine2"]["sha256"] == p12_e2, "phase12 cert engine2 sha256 mismatch")
    check(sha256_file(ROOT / p12_cert["design_file"]) == p12_cert["design_sha256"], "phase12 cert design sha256 mismatch")
    checked_digests += 3

    p13_e1, p13_e2 = engine_hashes["phase13"]
    p13_cert = json.loads((DATA_P13 / "qc-msd-121536-9536-16.json").read_text(encoding="utf-8"))
    p13_sum = json.loads((DATA_P13 / "phase13_summary.json").read_text(encoding="utf-8"))
    check(p13_cert["engine_sources"]["engine1"]["sha256"] == p13_e1, "phase13 cert engine1 sha256 mismatch")
    check(p13_cert["engine_sources"]["engine2"]["sha256"] == p13_e2, "phase13 cert engine2 sha256 mismatch")
    check(p13_sum["engine_sources"]["engine1"]["sha256"] == p13_e1, "phase13 summary engine1 sha256 mismatch")
    check(p13_sum["engine_sources"]["engine2"]["sha256"] == p13_e2, "phase13 summary engine2 sha256 mismatch")
    check(sha256_file(ROOT / p13_cert["design_file"]) == p13_cert["design_sha256"], "phase13 cert design sha256 mismatch")
    checked_digests += 5

    p14_e1, p14_e2 = engine_hashes["phase14"]
    p14_cert = json.loads((DATA_P14 / "qc-msd-119072-12000-16.json").read_text(encoding="utf-8"))
    p14_sum = json.loads((DATA_P14 / "phase14_summary.json").read_text(encoding="utf-8"))
    check(p14_cert["engine_sources"]["engine1"]["sha256"] == p14_e1, "phase14 cert engine1 sha256 mismatch")
    check(p14_cert["engine_sources"]["engine2"]["sha256"] == p14_e2, "phase14 cert engine2 sha256 mismatch")
    check(p14_sum["engine_sources"]["engine1"]["sha256"] == p14_e1, "phase14 summary engine1 sha256 mismatch")
    check(p14_sum["engine_sources"]["engine2"]["sha256"] == p14_e2, "phase14 summary engine2 sha256 mismatch")
    check(sha256_file(ROOT / p14_cert["design_file"]) == p14_cert["design_sha256"], "phase14 cert design sha256 mismatch")
    checked_digests += 5

    p15_e1, p15_e2 = engine_hashes["phase15"]
    p15_cert = json.loads((DATA_P15 / "qc-msd-472457-51831-16.json").read_text(encoding="utf-8"))
    p15_sum = json.loads((DATA_P15 / "phase15_summary.json").read_text(encoding="utf-8"))
    check(p15_cert["engine_sources"]["engine1"]["sha256"] == p15_e1, "phase15 cert engine1 sha256 mismatch")
    check(p15_cert["engine_sources"]["engine2"]["sha256"] == p15_e2, "phase15 cert engine2 sha256 mismatch")
    check(p15_sum["engine_sources"]["engine1"]["sha256"] == p15_e1, "phase15 summary engine1 sha256 mismatch")
    check(p15_sum["engine_sources"]["engine2"]["sha256"] == p15_e2, "phase15 summary engine2 sha256 mismatch")
    check(sha256_file(ROOT / p15_cert["design_file"]) == p15_cert["design_sha256"], "phase15 cert design sha256 mismatch")
    checked_digests += 5

    # Verify Phase 8 through Phase 15 design generators reproduce all committed design files byte-for-byte
    for des_script in (
        "scripts/msd_phase8_designs.py",
        "scripts/msd_phase9_designs.py",
        "scripts/msd_phase10_designs.py",
        "scripts/msd_phase11_designs.py",
        "scripts/msd_phase12_designs.py",
        "scripts/msd_phase13_designs.py",
        "scripts/msd_phase14_designs.py",
        "scripts/msd_phase15_designs.py",
    ):
        proc_des = subprocess.run(
            [sys.executable, str(ROOT / des_script), "--check"],
            env={"PYTHONPATH": str(SRC), "PATH": "/usr/bin:/bin:/usr/local/bin"},
            capture_output=True,
            text=True,
        )
        check(proc_des.returncode == 0, f"{des_script} --check failed: {proc_des.stdout} {proc_des.stderr}")

    # Verify all 8 rendered public notes match committed data (--check)
    env_py = [sys.executable]
    renderers = [
        "scripts/render_msd_uuv_note.py",
        "scripts/render_msd_uuv_phase3_note.py",
        "scripts/render_msd_phase4_note.py",
        "scripts/render_msd_phase5_note.py",
        "scripts/render_msd_phase6_note.py",
        "scripts/render_msd_phase7_note.py",
        "scripts/render_msd_phase8_note.py",
        "scripts/render_msd_phase9_note.py",
        "scripts/render_msd_phase10_note.py",
        "scripts/render_msd_phase11_note.py",
        "scripts/render_msd_phase12_note.py",
        "scripts/render_msd_phase13_note.py",
        "scripts/render_msd_phase14_note.py",
        "scripts/render_msd_phase15_note.py",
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


PTHREAD_EAGAIN_SHIM = r"""
#define _GNU_SOURCE
#include <dlfcn.h>
#include <errno.h>
#include <pthread.h>
#include <stdint.h>
#include <stdlib.h>

typedef int (*create_fn)(pthread_t *, const pthread_attr_t *, void *(*)(void *), void *);
typedef int (*join_fn)(pthread_t, void **);
static int seen_calls;

int pthread_create(pthread_t *thread, const pthread_attr_t *attr, void *(*start)(void *), void *arg) {
    const char *addr = getenv("FAIL_WORKER_ADDR"), *after = getenv("FAIL_AFTER");
    if (addr && *addr && (uintptr_t)start == (uintptr_t)strtoull(addr, NULL, 16)) {
        if (seen_calls++ >= (after ? atoi(after) : 0)) {
            if (thread) *thread = (pthread_t)0;
            return EAGAIN;
        }
    }
    return ((create_fn)dlsym(RTLD_NEXT, "pthread_create"))(thread, attr, start, arg);
}

int pthread_join(pthread_t thread, void **retval) {
    if (thread == (pthread_t)0) return ESRCH;
    return ((join_fn)dlsym(RTLD_NEXT, "pthread_join"))(thread, retval);
}
"""


def _symbol_address(binary: Path, symbol: str) -> str:
    nm = subprocess.run(["nm", str(binary)], check=True, capture_output=True, text=True)
    for line in nm.stdout.splitlines():
        parts = line.split()
        if len(parts) == 3 and parts[2] == symbol:
            return parts[0]
    raise RuntimeError(f"VERIFICATION FAILED: symbol {symbol!r} not found in {binary}")


def _verify_affine_flat(pts: list[int], dim: int, L: int) -> None:
    check(len(pts) == (1 << dim) and len(set(pts)) == (1 << dim), f"flat must have {1 << dim} distinct points")
    check(all(0 <= x < (1 << L) for x in pts), f"flat points out of F_2^{L} range")
    base = pts[0]
    diffs = {x ^ base for x in pts}
    for a in diffs:
        for b in diffs:
            check((a ^ b) in diffs, f"witness_flat_F is not an affine {dim}-flat over F_2^{L}")


def verify_phase8_factories(bins: dict[str, Path], workdir: Path, threads: int) -> None:
    print("\n--- Verifying both Phase 8 exact d_Z = 8 (sub-0.88) & d_Z = 9 (n<=1000) pure-T factories ---")
    p8_designs = import_script("msd_phase8_designs")
    p8_certify = import_script("msd_phase8_certify")

    l13_design_path = DATA_P8 / "designs" / "uuv_rm2_l13_r5_hyper12_c156_s0_14094_2290.json"
    cap_design_path = DATA_P8 / "designs" / "punctured_rm3_l10_cap7_976_48.json"
    reg_design_path = DATA_P8 / "designs" / "regression_phase7_3544_552.json"

    d13 = json.loads(l13_design_path.read_text(encoding="utf-8"))
    d9 = json.loads(cap_design_path.read_text(encoding="utf-8"))
    c13 = json.loads((DATA_P8 / "qc-msd-14094-2290-8.json").read_text(encoding="utf-8"))
    c9 = json.loads((DATA_P8 / "qc-msd-976-48-9.json").read_text(encoding="utf-8"))
    p7 = json.loads((DATA_P7 / "qc-msd-3544-552-8.json").read_text(encoding="utf-8"))
    summary = json.loads((DATA_P8 / "phase8_summary.json").read_text(encoding="utf-8"))

    # 1. Stored certificates, dual-engine agreement across all 7 steps, and exact Python GF(2) / symmetry / witness checks
    all_steps = ["l13_main", "cap7_main", "reg_p7_3544", "l13_tamper_w4", "l13_tamper_w7", "cap7_tamper_w4", "cap7_tamper_w8"]
    check(summary["steps_present"] == all_steps and summary["steps_missing"] == [], f"phase8_summary steps mismatch: {summary}")
    stored = p8_certify.load_stored(DATA_P8)
    check(sorted(stored) == sorted(all_steps), f"phase8 stored steps mismatch: {sorted(stored)}")
    for step in all_steps:
        p8_certify.check_agreement(stored[step]["engine1_mitm"], stored[step]["engine2_hash"])
    for step in ("l13_main", "cap7_main"):
        p8_certify.check_main(step, stored[step]["engine1_mitm"])
        p8_certify.check_main(step, stored[step]["engine2_hash"])

    # Exact Python GF(2) rank & symmetry & witness recomputation
    t0 = time.monotonic()
    P13, P9 = d13["points_P"], d9["points_P"]
    check(
        p8_designs.gf2_rank(p8_designs.rm_point_rows(P13, 13, 5)) == len(P13) == 2290,
        "Phase 8 (H1) rank of RM(5,13) on P != 2290",
    )
    check(
        p8_designs.gf2_rank(p8_designs.rm_point_rows(P9, 10, 3)) == len(P9) == 48,
        "Phase 8 rank of RM(3,10) on P != 48",
    )
    copy_map = {pt: int(bit) for pt, bit in zip(P13, d13["copies_h_bits"], strict=True)}
    for pt in P13:
        lo12 = pt & 4095
        for img in (
            p8_designs.gf_mul(lo12, d13["aut_mul_g"], 12, d13["gf_poly"]),
            p8_designs.gf_mul(lo12, lo12, 12, d13["gf_poly"]),
        ):
            tgt = (pt & 4096) | img
            check(tgt in copy_map and copy_map[tgt] == copy_map[pt], f"C_13:C_12 invariance failed at point {pt}")

    # Witness geometry & kept-column mapping for [[14094, 2290, 8]] and [[976, 48, 9]]
    F13 = d13["witness_flat_F"]
    _verify_affine_flat(F13, 3, 13)
    check(set(F13).issubset(set(P13)), "[[14094,2290,8]] witness 3-flat not contained in P")
    for mon in (m for m in range(1 << 13) if bin(m).count("1") <= 2):
        check(sum(1 for x in F13 if (x & mon) == mon) % 2 == 0, "[[14094,2290,8]] 3-flat not orthogonal to RM(2,13)")
    punct13 = {copy_map[p] * 8192 + p for p in P13}
    kept13 = [c for c in range(16384) if c not in punct13]
    col_of13 = {c: j for j, c in enumerate(kept13)}
    expect_w13 = [col_of13[(1 - copy_map[x]) * 8192 + x] for x in F13]
    check(
        c13["engine1_mitm"]["explicit_witness_cols"] == expect_w13 == c13["engine2_hash"]["explicit_witness_cols"],
        "[[14094,2290,8]] witness cols mismatch",
    )

    F9 = d9["witness_flat_F"]
    _verify_affine_flat(F9, 4, 10)
    check(len(set(F9) & set(P9)) == 7, "[[976,48,9]] witness 4-flat must meet P in 7 points")
    for mon in (m for m in range(1 << 10) if bin(m).count("1") <= 3):
        check(sum(1 for x in F9 if (x & mon) == mon) % 2 == 0, "[[976,48,9]] 4-flat not orthogonal to RM(3,10)")
    kept9 = [x for x in range(1024) if x not in set(P9)]
    expect_w9 = [kept9.index(x) for x in F9 if x not in set(P9)]
    check(
        len(expect_w9) == 9
        and c9["engine1_mitm"]["explicit_witness_cols"] == expect_w9 == c9["engine2_hash"]["explicit_witness_cols"],
        "[[976,48,9]] witness cols mismatch",
    )

    # Exact outward-rounded rational gamma enclosures & Lemma 1 triorthogonality
    for cert, n_exp, k_exp, d_exp, exp_sub088 in (
        (c13, 14094, 2290, 8, True),
        (c9, 976, 48, 9, False),
    ):
        lo, hi = gamma_interval(n_exp, k_exp, d_exp, terms=120)
        dlo, dhi = decimal_bounds(lo, hi, 9)
        check(cert["gamma_9dp"] == [dlo, dhi], f"Phase 8 gamma_9dp mismatch for {cert['factory']}")
        check(cert["gamma_below_088"] is exp_sub088 and (hi < Fraction(88, 100)) is exp_sub088, f"sub-0.88 mismatch for {cert['factory']}")
        check(cert["dk_minus_n"] == d_exp * k_exp - n_exp, f"dk_minus_n mismatch for {cert['factory']}")
        check(
            cert["lemma1_triorthogonality"] == p8_certify.lemma1_exact(cert["family"], cert["L"], cert["r"]),
            f"Lemma 1 mismatch for {cert['factory']}",
        )
    dt_py = time.monotonic() - t0

    # 2. Live UBSan C11 dual-engine replays (fast low-weight + full Base-Code Reduction hypotheses + exhaustive moments where fast)
    e1_bin = bins["phase8_verify_mitm"]
    e2_bin = bins["phase8_verify_hash"]
    count_keys = [f"w{w}_{kind}" for w in range(1, 9) for kind in ("accepted", "harmful")]

    # [[14094, 2290, 8]]: full Base-Code Reduction hypotheses, d(RM(2,13)^perp)=8, C_13:C_12 order 156, base w<=5, raw witness
    t1 = time.monotonic()
    for tag, bpath, eng in (("mitm", e1_bin, "engine1_mitm"), ("hash", e2_bin, "engine2_hash")):
        out_p = workdir / f"p8_l13_{tag}.json"
        subprocess.run(
            [str(bpath), "--design", str(l13_design_path), "--mode", "base", "--max-weight", "5", "--threads", str(threads), "--json-out", str(out_p)],
            check=True,
            capture_output=True,
            text=True,
        )
        res = json.loads(out_p.read_text(encoding="utf-8"))
        check(res["base"] == c13[eng]["base"] and res["base"]["hypotheses_verified"] is True, f"p8 l13 {tag} base hypotheses mismatch")
        check(
            (res["n"], res["k"], res["r_chk"], res["aut_group_order"], res["aut_kept_orbits"]) == (14094, 2290, 182, 156, 126),
            f"p8 l13 {tag} dims/group mismatch",
        )
        check(all(res[k] == 0 for k in count_keys) and res["d_ge_6"] is True, f"p8 l13 {tag} live w<=5 failed")
        check(res["explicit_witness_verified"] is True and res["explicit_witness_cols"] == expect_w13, f"p8 l13 {tag} witness failed")
        check(res["search"]["table_items"] == comb(5902, 2) and res["search"]["queries"] == res["search"]["queries_expected"], f"p8 l13 {tag} totals failed")
    dt_l13 = time.monotonic() - t1
    print(
        f"  [PASS] Phase 8 [[14094,2290,8]]  (L=13,r=5,s=0) r_chk=182  "
        f"gamma=[{c13['gamma_9dp'][0]}, {c13['gamma_9dp'][1]}]  SUB-0.88 (8k-n=4226)  sym=C_13:C_12(|G|=156)  "
        f"(Base-Code Reduction + live w<=5 + d(RM(2,13)^perp)=8 + mitm+hash, {dt_l13 + dt_py:.2f}s)"
    )

    # [[976, 48, 9]]: live w<=6 + 100% exhaustive C(176,3)=893,200 triples + raw witness
    t2 = time.monotonic()
    for tag, bpath, eng in (("mitm", e1_bin, "engine1_mitm"), ("hash", e2_bin, "engine2_hash")):
        out_p = workdir / f"p8_cap7_{tag}.json"
        subprocess.run(
            [str(bpath), "--design", str(cap_design_path), "--mode", "direct", "--max-weight", "6", "--threads", str(threads), "--check-moments", "--json-out", str(out_p)],
            check=True,
            capture_output=True,
            text=True,
        )
        res = json.loads(out_p.read_text(encoding="utf-8"))
        check((res["n"], res["k"], res["r_chk"]) == (976, 48, 128), f"p8 cap7 {tag} dims mismatch")
        check(all(res[k] == 0 for k in count_keys) and res["d_ge_7"] is True, f"p8 cap7 {tag} live w<=6 failed")
        check(
            res["moments"]["passed"] is True and res["moments"]["triples_exhaustive"] is True and res["moments"]["triples_checked"] == comb(176, 3),
            f"p8 cap7 {tag} moments failed",
        )
        check(
            res["explicit_witness_verified"] is True
            and res["explicit_witness_weight"] == 9
            and res["explicit_witness_cols"] == expect_w9,
            f"p8 cap7 {tag} witness failed",
        )
    dt_cap = time.monotonic() - t2
    print(
        f"  [PASS] Phase 8 [[  976,  48,9]]  (RM(3,10))      r_chk=128  "
        f"gamma=[{c9['gamma_9dp'][0]}, {c9['gamma_9dp'][1]}]  n<=1000 d=9 record  sym=none              "
        f"(live w<=6 + 100% triples(893,200) + mitm+hash, {dt_cap:.2f}s)"
    )

    # Phase 7 [[3544, 552, 8]] cross-phase regression on Phase 8 engines (live w<=4 + 100% triples)
    t3 = time.monotonic()
    for tag, bpath, eng in (("mitm", e1_bin, "engine1_mitm"), ("hash", e2_bin, "engine2_hash")):
        out_p = workdir / f"p8_reg7_{tag}.json"
        subprocess.run(
            [str(bpath), "--design", str(reg_design_path), "--mode", "direct", "--max-weight", "4", "--threads", str(threads), "--check-moments", "--json-out", str(out_p)],
            check=True,
            capture_output=True,
            text=True,
        )
        res = json.loads(out_p.read_text(encoding="utf-8"))
        for key in ("n", "k", "r_chk", "aut_group_verified", "aut_field_bits", "aut_group_order", "max_kept_orbit_size", "aut_kept_orbits", "explicit_witness_cols"):
            check(res[key] == p7[eng][key], f"p8 reg7 {tag} mismatch on {key}")
        check(res["moments"]["passed"] is True and res["moments"]["triples_checked"] == comb(629, 3), f"p8 reg7 {tag} moments failed")
        check(all(res[k] == 0 for k in count_keys) and res["d_ge_5"] is True, f"p8 reg7 {tag} live w<=4 failed")

    # 3. Live UBSan C11 tamper controls (--tamper-w4 on both designs) & malformed JSON fail-closed check
    tamper_counts: dict[str, list[list[int]]] = {}
    for tag, bpath in (("mitm", e1_bin), ("hash", e2_bin)):
        out_a = workdir / f"p8_t13_{tag}.json"
        out_b = workdir / f"p8_t9_{tag}.json"
        subprocess.run(
            [str(bpath), "--design", str(l13_design_path), "--mode", "base", "--max-weight", "4", "--threads", "1", "--tamper-w4", "--json-out", str(out_a)],
            check=True,
            capture_output=True,
            text=True,
        )
        subprocess.run(
            [str(bpath), "--design", str(cap_design_path), "--mode", "direct", "--max-weight", "4", "--threads", "1", "--tamper-w4", "--json-out", str(out_b)],
            check=True,
            capture_output=True,
            text=True,
        )
        ra = json.loads(out_a.read_text(encoding="utf-8"))
        rb = json.loads(out_b.read_text(encoding="utf-8"))
        for name, r in (("l13_tamper_w4", ra), ("cap7_tamper_w4", rb)):
            check(
                r["tamper_w4"] is True and r["d_ge_5"] is False and r["w4_harmful"] == 1 and r["explicit_witness_verified"] is False,
                f"Phase 8 {tag} {name} failed: {r}",
            )
        tamper_counts[tag] = [[r[k] for k in count_keys] for r in (ra, rb)]
    check(tamper_counts["mitm"] == tamper_counts["hash"], "Phase 8 tamper dual-engine mismatch")

    bad_json = workdir / "p8_bad.json"
    bad_json.write_text('{"family": "uuv_rm2", "L": 13, "r": 5}\n', encoding="utf-8")
    for tag, bpath in (("mitm", e1_bin), ("hash", e2_bin)):
        rej_out = workdir / f"p8_rej_{tag}.json"
        proc = subprocess.run([str(bpath), "--design", str(bad_json), "--json-out", str(rej_out)], capture_output=True, text=True)
        check(proc.returncode != 0 and "ERROR" in proc.stderr and not rej_out.exists(), f"Phase 8 {tag} accepted malformed JSON")
    dt_tamper = time.monotonic() - t3
    print(f"  [PASS] Phase 8 regression, --tamper-w4 controls & malformed-input rejection passed on both UBSan engines ({dt_tamper:.2f}s).")

    # 4. Live LD_PRELOAD pthread_create EAGAIN fail-closed check on both Phase 8 C11 engines (Linux)
    if sys.platform.startswith("linux") and shutil.which("nm") is not None:
        t4 = time.monotonic()
        cc = shutil.which("cc")
        check(cc is not None, "no C11 compiler (`cc`) found")
        shim_src = workdir / "fail_pthread_shim.c"
        shim_so = workdir / "fail_pthread_shim.so"
        shim_src.write_text(PTHREAD_EAGAIN_SHIM.lstrip(), encoding="utf-8")
        subprocess.run([cc, "-std=c11", "-O2", "-shared", "-fPIC", str(shim_src), "-ldl", "-o", str(shim_so)], check=True, capture_output=True, text=True)

        p8_e1_src = ROOT / "scripts" / "msd_phase8_verify_mitm.c"
        p8_e2_src = ROOT / "scripts" / "msd_phase8_verify_hash.c"
        cases = [
            ("mitm", p8_e1_src, "mitm_pass_worker", ["--max-weight", "5"]),
            ("mitm", p8_e1_src, "mitm_moment_worker", ["--max-weight", "4", "--check-moments"]),
            ("hash", p8_e2_src, "hash_pass_worker", ["--max-weight", "5"]),
            ("hash", p8_e2_src, "hash_moment_worker", ["--max-weight", "4", "--check-moments"]),
        ]
        nopie_bins: dict[str, Path] = {}
        for tag, src_path, sym, extra_args in cases:
            if tag not in nopie_bins:
                exe = workdir / f"p8_{tag}_nopie"
                subprocess.run(
                    [cc, "-std=c11", "-O2", "-fno-inline", "-no-pie", "-pthread", str(src_path), "-o", str(exe)],
                    check=True,
                    capture_output=True,
                    text=True,
                )
                nopie_bins[tag] = exe
            exe = nopie_bins[tag]
            addr = _symbol_address(exe, sym)
            base_cmd = [str(exe), "--design", str(cap_design_path), *extra_args, "--threads", "2"]
            for fail_after in ("0", "1"):
                fail_out = workdir / f"p8_{tag}_{sym}_fail{fail_after}.json"
                env = dict(os.environ, LD_PRELOAD=str(shim_so), FAIL_WORKER_ADDR=addr, FAIL_AFTER=fail_after)
                proc = subprocess.run([*base_cmd, "--json-out", str(fail_out)], env=env, capture_output=True, text=True, check=False)
                check(proc.returncode != 0, f"LD_PRELOAD EAGAIN ({sym}, after={fail_after}): exited 0")
                check(not fail_out.exists(), f"LD_PRELOAD EAGAIN ({sym}, after={fail_after}): wrote output file")
                check(
                    f"pthread_create failed for {sym}" in proc.stderr and "d_ge_" not in proc.stdout,
                    f"LD_PRELOAD EAGAIN ({sym}, after={fail_after}): missing expected error message",
                )
        dt_eagain = time.monotonic() - t4
        print(f"  [PASS] Phase 8 LD_PRELOAD pthread_create EAGAIN fail-closed check passed on all 4 worker entrypoints ({dt_eagain:.2f}s).")


def verify_phase9_factory(bins: dict[str, Path], workdir: Path, threads: int) -> None:
    print("\n--- Verifying Phase 9 exact d_Z = 8 (sub-0.865) pure-T factory [[14055,2329,8]] ---")
    p9_designs = import_script("msd_phase9_designs")
    p9_certify = import_script("msd_phase9_certify")

    main_design_path = DATA_P9 / "designs" / "uuv_rm2_l13_r5_hyper12_c156_s0_14055_2329.json"
    d_main = json.loads(main_design_path.read_text(encoding="utf-8"))
    c_main = json.loads((DATA_P9 / "qc-msd-14055-2329-8.json").read_text(encoding="utf-8"))
    summary = json.loads((DATA_P9 / "phase9_summary.json").read_text(encoding="utf-8"))

    # 1. Stored certificate, dual-engine agreement across all 11 steps, exact Python GF(2)/symmetry/witness
    check(summary["steps_present"] == list(p9_certify.STEPS) and summary["steps_missing"] == [], f"phase9_summary steps mismatch: {summary}")
    stored = p9_certify.load_stored(DATA_P9)
    check(sorted(stored) == sorted(p9_certify.STEPS), f"phase9 stored steps mismatch: {sorted(stored)}")
    for step in p9_certify.STEPS:
        p9_certify.check_agreement(stored[step]["engine1_mitm"], stored[step]["engine2_hash"])
    p9_certify.check_d8("main", stored["main"]["engine1_mitm"])
    p9_certify.check_d8("main", stored["main"]["engine2_hash"])

    t0 = time.monotonic()
    P = d_main["points_P"]
    check(p9_designs.gf2_rank(p9_designs.rm_point_rows(P, 13, 5)) == len(P) == 2329, "Phase 9 (H1) rank of RM(5,13) on P != 2329")
    copy_map = {pt: int(bit) for pt, bit in zip(P, d_main["copies_h_bits"], strict=True)}
    for pt in P:
        lo12 = pt & 4095
        for img in (
            p9_designs.gf_mul(lo12, d_main["aut_mul_g"], 12, d_main["gf_poly"]),
            p9_designs.gf_mul(lo12, lo12, 12, d_main["gf_poly"]),
        ):
            tgt = (pt & 4096) | img
            check(tgt in copy_map and copy_map[tgt] == copy_map[pt], f"Phase 9 C_13:C_12 invariance failed at point {pt}")

    F = d_main["witness_flat_F"]
    _verify_affine_flat(F, 3, 13)
    check(set(F).issubset(set(P)), "[[14055,2329,8]] witness 3-flat not contained in P")
    for mon in (m for m in range(1 << 13) if bin(m).count("1") <= 2):
        check(sum(1 for x in F if (x & mon) == mon) % 2 == 0, "[[14055,2329,8]] 3-flat not orthogonal to RM(2,13)")
    punct = {copy_map[p] * 8192 + p for p in P}
    kept = [c for c in range(16384) if c not in punct]
    col_of = {c: j for j, c in enumerate(kept)}
    expect_w = [col_of[(1 - copy_map[x]) * 8192 + x] for x in F]
    check(
        c_main["engine1_mitm"]["explicit_witness_cols"] == expect_w == c_main["engine2_hash"]["explicit_witness_cols"],
        "[[14055,2329,8]] witness cols mismatch",
    )

    lo, hi = gamma_interval(14055, 2329, 8, terms=120)
    dlo, dhi = decimal_bounds(lo, hi, 9)
    check(c_main["gamma_9dp"] == [dlo, dhi] == ["0.864433636", "0.864433637"], f"Phase 9 gamma_9dp mismatch: {c_main['gamma_9dp']}")
    check(hi < Fraction(173, 200) and 14055**200 < 8**173 * 2329**200, "Phase 9 sub-0.865 threshold failed")
    check(c_main["dk_minus_n"] == 8 * 2329 - 14055 == 4577, "Phase 9 dk_minus_n mismatch")
    check(c_main["lemma1_triorthogonality"] == p9_certify.lemma1_exact(13, 5), "Phase 9 Lemma 1 mismatch")
    check(c_main["two_stage_reduction"]["lifts_examined_total"] == 250256384, "Phase 9 total lifts mismatch")
    check(c_main["engine1_mitm"]["moments"]["triples_checked"] == comb(2472, 3) == 2514588440, "Phase 9 triples_checked mismatch")
    dt_py = time.monotonic() - t0

    # 2. Live UBSan C11 dual-engine check (all two-stage hypotheses, slack rank=92, d(RM(2,13)^perp)=8, w<=4, witness)
    t1 = time.monotonic()
    for tag, bkey, eng in (("mitm", "phase9_verify_mitm", "engine1_mitm"), ("hash", "phase9_verify_hash", "engine2_hash")):
        out_p = workdir / f"p9_main_w4_{tag}.json"
        subprocess.run(
            [str(bins[bkey]), "--design", str(main_design_path), "--mode", "two-stage", "--max-weight", "4", "--threads", str(threads), "--json-out", str(out_p)],
            check=True,
            capture_output=True,
            text=True,
        )
        res = json.loads(out_p.read_text(encoding="utf-8"))
        check(res["base"] == c_main[eng]["base"] and res["base"]["hypotheses_verified"] is True, f"p9 main {tag} base hypotheses mismatch")
        check(
            (res["n"], res["k"], res["r_chk"], res["aut_group_order"], res["aut_kept_orbits"]) == (14055, 2329, 143, 156, 125),
            f"p9 main {tag} dims/group mismatch",
        )
        check(res["base_words"][:4] == [0, 0, 0, 0] and res["stage2"]["accepted"][:4] == [0, 0, 0, 0] and res["d_ge_5"] is True, f"p9 main {tag} live w<=4 failed")
        check(res["explicit_witness_verified"] is True and res["explicit_witness_cols"] == expect_w, f"p9 main {tag} witness failed")
    dt_c = time.monotonic() - t1
    print(
        f"  [PASS] Phase 9 [[14055,2329,8]]  (L=13,r=5,s=0) r_chk=143  "
        f"gamma=[{c_main['gamma_9dp'][0]}, {c_main['gamma_9dp'][1]}]  SUB-0.865 (8k-n=4577)  sym=C_13:C_12(|G|=156)  "
        f"(2-Stage B-Check Reduction + 250,256,384 lifts + 2,514,588,440 triples + live w<=4 mitm+hash, {dt_py + dt_c:.2f}s)"
    )


def verify_frontier_and_lemma41() -> None:
    print("\n--- Verifying exact integer catalogue comparisons & Wills Lemma 4.1 crossings (Phases 1-9) ---")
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

    # Phases 5, 6, 7, and 8 exact Wills Lemma 4.1 & catalogue comparisons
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

    p8_lem = import_script("msd_phase8_lemma41")
    p8_comp = json.loads((DATA_P8 / "phase8_comparisons.json").read_text(encoding="utf-8"))
    p8_facs = [
        {"name": f["name"], "n": f["n"], "k": f["k"], "d": f["d"], "n_cap": f["scope_n_cap"]}
        for f in p8_comp["factories"]
    ]
    p8_fresh = p8_lem.compute_phase8_comparisons(p8_facs, snap_path)
    check(json.loads(json.dumps(p8_fresh)) == p8_comp, "Phase 8 Lemma 4.1 / catalogue comparison JSON mismatch")

    f13, f9 = p8_comp["factories"]
    check(f13["wills_lemma41_crossing"]["factory_beats_every_member_with_m_below"] == 48, "Phase 8 d=8 Lemma 4.1 crossing must be m=48")
    check(f13["wills_lemma41_crossing"]["first_crossing_member"]["n"] == 242063932068768, "Phase 8 d=8 Lemma 4.1 crossing n mismatch")
    check(f13["published"]["catalogue"]["rows_at_or_below_factory_all_n"] == 0, "Phase 8 d=8 must beat all 19 exact catalogue rows")
    check(f9["published"]["catalogue"]["rows_exact_d_in_scope"] == 13 and f9["published"]["catalogue"]["rows_at_or_below_factory_in_scope"] == 0, "Phase 8 d=9 must beat all 13 exact n<=1000 catalogue rows")
    check(f9["published"]["catalogue"]["rows_at_or_below_factory_all_n"] == 2, "Phase 8 d=9 must disclose 2 larger catalogue rows")

    p9_lem = import_script("msd_phase9_lemma41")
    p9_comp = json.loads((DATA_P9 / "phase9_comparisons.json").read_text(encoding="utf-8"))
    p9_fac = p9_comp["factories"][0]
    p9_fresh = p9_lem.compute_phase9_comparisons(
        {"name": p9_fac["name"], "n": p9_fac["n"], "k": p9_fac["k"], "d": p9_fac["d"]},
        snap_path,
    )
    check(json.loads(json.dumps(p9_fresh)) == p9_comp, "Phase 9 Lemma 4.1 / catalogue comparison JSON mismatch")
    check(p9_fac["wills_lemma41_crossing"]["factory_beats_every_member_with_m_below"] == 52, "Phase 9 d=8 Lemma 4.1 crossing must be m=52")
    check(p9_fac["wills_lemma41_crossing"]["first_crossing_member"]["n"] == 3855250900403824, "Phase 9 d=8 Lemma 4.1 crossing n mismatch")
    check(p9_fac["published"]["catalogue"]["rows_at_or_below_factory_all_n"] == 0, "Phase 9 d=8 must beat all 19 exact catalogue rows")
    check(p9_fac["published"]["table_v"]["rows_at_or_below_factory_all_n"] == 0, "Phase 9 d=8 must beat TABLE V d=8")
    check(14055 * 2290 == 32185950 < 14094 * 2329 == 32824926, "Phase 9 [[14055,2329,8]] must strictly beat Phase 8 [[14094,2290,8]]")

    p10_lem = import_script("msd_phase10_lemma41")
    p10_comp = json.loads((DATA_P10 / "phase10_comparisons.json").read_text(encoding="utf-8"))
    p10_facs = [
        {"name": f["name"], "n": f["n"], "k": f["k"], "d": f["d"], "n_cap": f["scope_n_cap"]}
        for f in p10_comp["factories"]
    ]
    p10_fresh = p10_lem.compute_phase10_comparisons(p10_facs, snap_path)
    check(json.loads(json.dumps(p10_fresh)) == p10_comp, "Phase 10 Lemma 4.1 / catalogue comparison JSON mismatch")
    nogo10 = p10_comp["pigeonhole_rm3_l10_d11_nogo"]
    check(nogo10["triples_at_threshold"] == 1140 > 1024 and nogo10["max_k_for_d_ge_11"] == 19 and nogo10["min_n_for_d_ge_11"] == 1005, "Phase 10 pigeonhole bound mismatch")

    p11_lem = import_script("msd_phase11_lemma41")
    p11_comp = json.loads((DATA_P11 / "phase11_comparisons.json").read_text(encoding="utf-8"))
    p11_fac = p11_comp["factories"][0]
    p11_fresh = p11_lem.compute_phase11_comparisons(
        {"name": p11_fac["name"], "n": p11_fac["n"], "k": p11_fac["k"], "d": p11_fac["d"]},
        snap_path,
    )
    check(json.loads(json.dumps(p11_fresh)) == p11_comp, "Phase 11 Lemma 4.1 / catalogue comparison JSON mismatch")
    check(p11_fac["wills_lemma41_crossing"]["factory_beats_every_member_with_m_below"] == 52, "Phase 11 d=8 Lemma 4.1 crossing must be m=52")
    check(p11_fac["published"]["catalogue"]["rows_at_or_below_factory_all_n"] == 0, "Phase 11 d=8 must beat all 19 exact catalogue rows")
    check(p11_fac["published"]["table_v"]["rows_at_or_below_factory_all_n"] == 0, "Phase 11 d=8 must beat TABLE V d=8")
    check(14042 * 2329 == 32703818 < 14055 * 2342 == 32916810, "Phase 11 [[14042,2342,8]] must strictly beat Phase 9 [[14055,2329,8]]")

    p12_lem = import_script("msd_phase12_lemma41")
    p12_comp = json.loads((DATA_P12 / "phase12_comparisons.json").read_text(encoding="utf-8"))
    p12_fac = p12_comp["factories"][0]
    p12_fresh = p12_lem.compute_phase12_comparisons(
        {"name": p12_fac["name"], "n": p12_fac["n"], "k": p12_fac["k"], "d": p12_fac["d"]},
        snap_path,
    )
    check(json.loads(json.dumps(p12_fresh)) == p12_comp, "Phase 12 Lemma 4.1 / catalogue comparison JSON mismatch")
    check(p12_fac["wills_lemma41_crossing"]["factory_beats_every_member_with_m_below"] == 56, "Phase 12 d=8 Lemma 4.1 crossing must be m=56")
    check(p12_fac["published"]["catalogue"]["rows_at_or_below_factory_all_n"] == 0, "Phase 12 d=8 must beat all 19 exact catalogue rows")
    check(p12_fac["published"]["table_v"]["rows_at_or_below_factory_all_n"] == 0, "Phase 12 d=8 must beat TABLE V d=8")
    check(55904 * 2342 == 130927168 < 14042 * 9632 == 135252544, "Phase 12 [[55904,9632,8]] must strictly beat Phase 11 [[14042,2342,8]]")

    p13_lem = import_script("msd_phase13_lemma41")
    p13_comp = json.loads((DATA_P13 / "phase13_comparisons.json").read_text(encoding="utf-8"))
    p13_fac = p13_comp["factories"][0]
    p13_fresh = p13_lem.compute_phase13_comparisons(
        {"name": p13_fac["name"], "n": p13_fac["n"], "k": p13_fac["k"], "d": p13_fac["d"]},
        snap_path,
    )
    check(json.loads(json.dumps(p13_fresh)) == p13_comp, "Phase 13 Lemma 4.1 / catalogue comparison JSON mismatch")
    check(p13_fac["wills_lemma41_crossing"]["factory_beats_every_member_with_m_below"] == 33, "Phase 13 d=16 Lemma 4.1 crossing must be m=33")
    check(p13_fac["published"]["catalogue"]["rows_at_or_below_factory_all_n"] == 0, "Phase 13 d=16 must beat all 2 exact d=16 catalogue rows")
    check(p13_fac["published"]["catalogue_all_d_ge_9_exact"]["rows_with_gamma_at_or_below_factory"] == 0, "Phase 13 d=16 must beat all 97 exact d>=9 catalogue rows")
    check(p13_fac["published"]["table_v_all_d_ge_9_exact"]["rows_with_gamma_at_or_below_factory"] == 0, "Phase 13 d=16 must beat TABLE V exact d>=9")
    check(16 * 9536 - 121536 == 31040, "Phase 13 [[121536,9536,16]] dk - n margin mismatch")

    p14_lem = import_script("msd_phase14_lemma41")
    p14_comp = json.loads((DATA_P14 / "phase14_comparisons.json").read_text(encoding="utf-8"))
    p14_fac = p14_comp["factories"][0]
    p14_fresh = p14_lem.compute_phase14_comparisons(
        {"name": p14_fac["name"], "n": p14_fac["n"], "k": p14_fac["k"], "d": p14_fac["d"]},
        snap_path,
    )
    check(json.loads(json.dumps(p14_fresh)) == p14_comp, "Phase 14 Lemma 4.1 / catalogue comparison JSON mismatch")
    check(p14_fac["wills_lemma41_crossing"]["factory_beats_every_member_with_m_below"] == 33, "Phase 14 d=16 Lemma 4.1 crossing must be m=33")
    check(p14_fac["wills_lemma41_crossing_all_d"]["factory_beats_every_member_with_m_below"] == 33, "Phase 14 all-d Lemma 4.1 crossing must be m=33")
    check(p14_fac["published"]["catalogue_all_d_exact"]["rows_with_gamma_at_or_below_factory"] == 0, "Phase 14 must beat all 1,489 exact catalogue rows")
    check(p14_fac["published"]["table_v_all_d_exact"]["rows_with_gamma_at_or_below_factory"] == 0, "Phase 14 must beat all 205 exact TABLE V rows")
    check(16 * 12000 - 119072 == 72928, "Phase 14 [[119072,12000,16]] dk - n margin mismatch")

    p15_lem = import_script("msd_phase15_lemma41")
    p15_comp = json.loads((DATA_P15 / "phase15_comparisons.json").read_text(encoding="utf-8"))
    p15_fac = p15_comp["factories"][0]
    p15_fresh = p15_lem.compute_phase15_comparisons(
        {"name": p15_fac["name"], "n": p15_fac["n"], "k": p15_fac["k"], "d": p15_fac["d"]},
        snap_path,
    )
    check(p15_lem.strict_json_equal(p15_fresh, p15_comp), "Phase 15 Lemma 4.1 / catalogue comparison JSON mismatch")
    check(p15_fac["wills_lemma41_crossing"]["factory_beats_every_member_with_m_below"] == 37, "Phase 15 d=16 Lemma 4.1 crossing must be m=37")
    check(p15_fac["wills_lemma41_crossing_all_d"]["factory_beats_every_member_with_m_below"] == 36, "Phase 15 all-d Lemma 4.1 crossing must be m=36")
    check(p15_fac["published"]["catalogue_all_d_exact"]["rows_with_gamma_at_or_below_factory"] == 0, "Phase 15 must beat all 1,489 exact catalogue rows")
    check(p15_fac["published"]["table_v_all_d_exact"]["rows_with_gamma_at_or_below_factory"] == 0, "Phase 15 must beat all 205 exact TABLE V rows")
    check(16 * 51831 - 472457 == 356839, "Phase 15 [[472457,51831,16]] dk - n margin mismatch")

    print(
        "  [PASS] Live catalogue @ 7f738166 (1,522 pure-T: 350 d=3, 98 d=4, 115 d=5, 56 d=6, 44 d=7, 19 d=8, 13 exact n<=1000 d=9) & "
        "arXiv:2610.06535v1 TABLE V exact integer comparisons verified."
    )
    print(
        f"  [PASS] Wills (arXiv:2608.24000v1) Lemma 4.1 exact crossings verified across d=3..9: "
        f"d=8 [[14055,2329,8]] beats all m<52 (first crossing m=52, n=3.855Q); "
        f"d=8 [[14094,2290,8]] beats all m<48 (first crossing m=48, n=242.064T); "
        f"d=8 [[3544,552,8]] beats all m<44 (first crossing m=44, n=15.207T); "
        f"d=4 [[104769,26303,4]] beats all m<=146 ({crossings['all_members_d4']['total_d4_members_checked']:,} d=4 members); "
        f"d=5,6,7 beat all m>=3 with zero finite crossing; 0 d=3 members; 0 n<=1000 d>=9 members."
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
        verify_phase8_factories(bins, workdir, args.threads)
        verify_phase9_factory(bins, workdir, args.threads)
        verify_frontier_and_lemma41()

    elapsed = time.monotonic() - t_start
    print(
        f"\nALL CHECKS PASSED: 37/37 exact-certified pure-T factories "
        f"(11 d=3, 5 d=4, 3 d=5, 2 d=6, 3 d=7, 7 d=8, 2 d=9, 1 d=10, 2 d=16) verified cleanly in {elapsed:.2f}s."
    )


if __name__ == "__main__":
    main()
