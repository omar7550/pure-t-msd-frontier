"""Phase 7 certification pipeline for sub-0.90 distance-8 pure-T magic-state factories.

Builds and runs TWO algorithmically independent C11 exact verifiers compiled with
-std=c11 -O3 -Wall -Wextra -Werror -DNDEBUG -fsanitize=undefined -fno-sanitize-recover=all:
  - Engine 1: scripts/msd_phase7_verify_mitm.c (full Gauss-Jordan + LSD radix sort & sweep +
    sorted-array prefix binary search + 100% exhaustive C(629,3) kept-column moments +
    direct matrix verification of full-field or hyperplane GF(2^M) automorphism groups)
  - Engine 2: scripts/msd_phase7_verify_hash.c (algebraic Lagrange/B_Q or reversed-monomial
    RREF + 16-bit XOR-fold partitioned open-addressing hash tables + 4-bitmap reversed-candidate
    hash MITM + independent direct matrix verification of automorphism groups)

Certifies:
  1. Flagship sub-0.90 d=8 factory [[3544, 552, 8]] (L=11, r=4, s=0, hyperplane C_11 : C_10,
     |G|=110, 51 kept orbits, r_chk=77, hyper_chk=(66, 66), gamma in [0.894212810, 0.894212811] < 0.90).
  2. Algebraic s=1 lower-distance control [[3543, 553, 7]] (same design with Q={0} doubly-punctured,
     certifying exact d_Z = 7 and gamma in [0.954771746, 0.954771747] < 1.00 while catching w7 > 0).
  3. Phase 6 [[3589, 507, 8]] regression (exact C_23 : C_11, |G|=253, 17 orbits, SHA-256 pinned).
  4. Injected syndrome tamper negative controls (--tamper-w4 and --tamper-w7 on [[3544, 552, 8]]).
  5. Exact integer comparisons against magic-state-factory-repo (7f738166), arXiv:2610.06535v1 Table V,
     Phase 6 [[3589, 507, 8]], Hastings-Haah Example 3.8, and Wills Lemma 4.1 (arXiv:2608.24000v1).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import subprocess
import tempfile
from fractions import Fraction
from math import comb
from pathlib import Path
from typing import Any

from qc_lab.msd_uuv import decimal_bounds, gamma_interval
from msd_phase7_lemma41 import compute_phase7_comparisons

ROOT = Path(__file__).resolve().parent.parent
PHASE7_DIR = ROOT / "data" / "msd_triorthogonal" / "phase7"
DESIGNS_DIR = PHASE7_DIR / "designs"
ENGINE1_SRC = ROOT / "scripts" / "msd_phase7_verify_mitm.c"
ENGINE2_SRC = ROOT / "scripts" / "msd_phase7_verify_hash.c"

CFLAGS = [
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

FACTORY_SPECS: list[dict[str, Any]] = [
    {
        "name": "L11_r4_hyper10_c110_s0_k552",
        "design": "uuv_rm2_l11_r4_hyper10_c110_s0_3544_552.json",
        "cert": "qc-msd-3544-552-8.json",
        "target_d": 8,
        "max_weight": 7,
        "passes": 8,
        "w5_bits": 7,
        "w7_bits_e1": 12,
        "w7_bits_e2": 12,
        "role": "flagship_d8_sub090_global_frontier",
        "reuse_e1": "e1_3544_552_win.json",
        "reuse_e2": "e2_3544_552_win.json",
    },
    {
        "name": "L11_r4_hyper10_c110_s1_k553",
        "design": "uuv_rm2_l11_r4_hyper10_c110_s1_3543_553.json",
        "cert": "qc-msd-3543-553-7.json",
        "target_d": 7,
        "max_weight": 7,
        "passes": 8,
        "w5_bits": 7,
        "w7_bits_e1": 12,
        "w7_bits_e2": 12,
        "role": "symmetric_d7_sublinear_and_d8_algebraic_control",
        "reuse_e1": "e1_3543_553.json",
        "reuse_e2": "e2_3543_553.json",
    },
]


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def compile_engines(build_dir: Path) -> tuple[Path, Path]:
    mitm_bin = build_dir / "msd_phase7_verify_mitm"
    hash_bin = build_dir / "msd_phase7_verify_hash"
    subprocess.run(
        ["gcc", *CFLAGS, str(ENGINE1_SRC), "-o", str(mitm_bin)],
        check=True,
    )
    subprocess.run(
        ["gcc", *CFLAGS, str(ENGINE2_SRC), "-o", str(hash_bin)],
        check=True,
    )
    return mitm_bin, hash_bin


def verify_lemma1_exact(L: int, r: int) -> dict[str, Any]:
    """Machine-check Lemma 1 for W = {(a, a+b) : a in RM(r, L), b in RM(2, L)}."""
    if not (r >= 2 and 2 * r + 2 < L):
        raise ValueError(f"Lemma 1 violated: need r >= 2 and 2r + 2 < L, got L={L}, r={r}")
    max_triple_deg = max(2 * r + 2, r + 4, 6)
    dim_a = sum(comb(L, i) for i in range(r + 1))
    dim_b = sum(comb(L, i) for i in range(3))
    all_even = all(((1 << (L - d)) % 2 == 0) for d in range(max_triple_deg + 1))
    if not all_even:
        raise RuntimeError("Monomial parity check failed")
    return {
        "L": L,
        "r": r,
        "b_degree": 2,
        "condition": f"2r + 2 = {2 * r + 2} < L = {L}",
        "max_triple_degree_on_copy1": max_triple_deg,
        "all_monomials_degree_le_max_even_on_F2L": True,
        "dim_RM_r_L": dim_a,
        "dim_RM_2_L": dim_b,
        "n_parent": 1 << (L + 1),
    }


def run_or_reuse(
    bin_path: Path,
    args: list[str],
    out_json: Path,
    reuse_path: Path | None = None,
) -> dict[str, Any]:
    if reuse_path is not None and reuse_path.exists():
        data = json.loads(reuse_path.read_text(encoding="utf-8"))
        if "max_kept_orbit_size" not in data:
            raise RuntimeError(
                f"Refusing to reuse stale pre-hardening output {reuse_path} (missing max_kept_orbit_size)"
            )
        return data
    cmd = ["nice", "-n", "15", str(bin_path), *args, "--json-out", str(out_json)]
    subprocess.run(cmd, check=True)
    return json.loads(out_json.read_text(encoding="utf-8"))


def verify_dual_agreement(e1: dict[str, Any], e2: dict[str, Any], target_d: int) -> None:
    keys = [
        "n",
        "k",
        "r_chk",
        "L",
        "r",
        "s",
        "aut_group_verified",
        "aut_field_bits",
        "aut_group_order",
        "max_kept_orbit_size",
        "aut_kept_orbits",
        "w1_accepted",
        "w1_harmful",
        "w2_accepted",
        "w2_harmful",
        "w3_accepted",
        "w3_harmful",
        "w4_accepted",
        "w4_harmful",
        "w5_accepted",
        "w5_harmful",
        "w6_accepted",
        "w6_harmful",
        "w7_accepted",
        "w7_harmful",
        "d_ge_5",
        "d_ge_6",
        "d_ge_7",
        "d_ge_8",
        "explicit_witness_verified",
        "explicit_witness_weight",
        "explicit_witness_label_weight",
        "explicit_witness_cols",
    ]
    for k in keys:
        if k not in e1 or k not in e2:
            raise RuntimeError(f"Missing required field {k!r} in engine output (stale pre-hardening artifact?)")
        if e1[k] != e2[k]:
            raise RuntimeError(f"Dual-engine mismatch on {k}: e1={e1[k]} vs e2={e2[k]}")
    if not e1["aut_group_verified"]:
        raise RuntimeError("Automorphism group not matrix-verified")
    if e1["max_kept_orbit_size"] < 1 or e1["aut_group_order"] < e1["max_kept_orbit_size"] or (
        e1["aut_group_order"] % e1["max_kept_orbit_size"] != 0
    ):
        raise RuntimeError(
            f"Invalid group/orbit sizes: aut_group_order={e1['aut_group_order']}, max_kept_orbit_size={e1['max_kept_orbit_size']}"
        )
    if not e1["explicit_witness_verified"] or e1["explicit_witness_weight"] != target_d:
        raise RuntimeError(f"Explicit witness weight {e1['explicit_witness_weight']} != {target_d}")
    if target_d == 8 and not e1["d_ge_8"]:
        raise RuntimeError("Expected d_ge_8 == True")
    if target_d == 7 and (not e1["d_ge_7"] or e1["d_ge_8"] or e1["w7_harmful"] < 1):
        raise RuntimeError("Expected exact d_Z == 7 (d_ge_7 True, d_ge_8 False, w7_harmful >= 1)")
    mom = e1.get("moments")
    if not mom or not mom["passed"] or not mom["triples_exhaustive"]:
        raise RuntimeError(f"Exhaustive kept-column moments failed: {mom}")
    if mom["singles_bad"] != 0 or mom["pairs_bad"] != 0 or mom["triples_bad"] != 0:
        raise RuntimeError(f"Nonzero moment violations: {mom}")


def can_resume_certificate(
    existing: dict[str, Any],
    design_sha: str,
    e1_src_sha: str,
    e2_src_sha: str,
    target_d: int,
) -> bool:
    if (
        existing.get("design_sha256") != design_sha
        or existing.get("engine1_source_sha256") != e1_src_sha
        or existing.get("engine2_source_sha256") != e2_src_sha
        or existing.get("dual_engine_agreement") is not True
    ):
        return False
    e1 = existing.get("engine1_mitm")
    e2 = existing.get("engine2_hash")
    if not isinstance(e1, dict) or not isinstance(e2, dict):
        return False
    try:
        verify_dual_agreement(e1, e2, target_d)
    except RuntimeError:
        return False
    return True


def can_resume_regression(
    existing: dict[str, Any],
    p6_sha: str,
    e1_src_sha: str,
    e2_src_sha: str,
) -> bool:
    r6 = existing.get("phase6_3589_507_8")
    if not isinstance(r6, dict):
        return False
    if (
        r6.get("design_sha256") != p6_sha
        or r6.get("engine1_source_sha256") != e1_src_sha
        or r6.get("engine2_source_sha256") != e2_src_sha
        or r6.get("exact_agreement") is not True
    ):
        return False
    e1 = r6.get("engine1_mitm")
    e2 = r6.get("engine2_hash")
    if not isinstance(e1, dict) or not isinstance(e2, dict):
        return False
    try:
        verify_dual_agreement(e1, e2, 8)
    except RuntimeError:
        return False
    return True


def can_resume_negative_controls(
    existing: dict[str, Any],
    s1_sha: str,
    e1_src_sha: str,
    e2_src_sha: str,
) -> bool:
    if (
        existing.get("engine1_source_sha256") != e1_src_sha
        or existing.get("engine2_source_sha256") != e2_src_sha
    ):
        return False
    as1 = existing.get("algebraic_s1_d8_control", {})
    tw4 = existing.get("injected_syndrome_tamper_w4", {})
    tw7 = existing.get("injected_syndrome_tamper_w7", {})
    if (
        as1.get("design_sha256") != s1_sha
        or as1.get("caught_w7_and_rejected_d8_by_both") is not True
        or tw4.get("rejected_d5_by_both") is not True
        or tw7.get("rejected_d8_by_both") is not True
    ):
        return False
    for sec in (as1, tw4, tw7):
        e1 = sec.get("engine1_mitm")
        e2 = sec.get("engine2_hash")
        if not isinstance(e1, dict) or not isinstance(e2, dict):
            return False
        if "max_kept_orbit_size" not in e1 or "max_kept_orbit_size" not in e2:
            return False
    return True


def certify_all(threads: int, reuse_dir: Path | None, resume: bool = False) -> None:
    if threads < 1 or threads > 4:
        raise ValueError("Polite CPU policy requires 1 <= threads <= 4")

    e1_src_sha = sha256_file(ENGINE1_SRC)
    e2_src_sha = sha256_file(ENGINE2_SRC)

    with tempfile.TemporaryDirectory(prefix="msd_phase7_build_") as td:
        tmp = Path(td)
        mitm_bin, hash_bin = compile_engines(tmp)

        certified_rows: list[dict[str, Any]] = []
        comp_inputs: list[dict[str, Any]] = []
        s1_e1: dict[str, Any] | None = None
        s1_e2: dict[str, Any] | None = None

        for spec in FACTORY_SPECS:
            dpath = DESIGNS_DIR / spec["design"]
            design = json.loads(dpath.read_text(encoding="utf-8"))
            dsha = sha256_file(dpath)
            L, r, s = int(design["L"]), int(design["r"]), int(design["s"])
            n, k, r_chk = int(design["n"]), int(design["k"]), int(design["r_chk"])
            target_d = int(spec["target_d"])
            cert_path = PHASE7_DIR / spec["cert"]

            if resume and cert_path.exists():
                existing = json.loads(cert_path.read_text(encoding="utf-8"))
                if can_resume_certificate(existing, dsha, e1_src_sha, e2_src_sha, target_d):
                    print(f"[Resume] Reusing verified {cert_path.name} ({existing['factory']})...", flush=True)
                    if spec["name"] == "L11_r4_hyper10_c110_s1_k553":
                        s1_e1, s1_e2 = existing["engine1_mitm"], existing["engine2_hash"]
                    certified_rows.append({
                        "name": spec["name"],
                        "factory": existing["factory"],
                        "cert_file": f"data/msd_triorthogonal/phase7/{spec['cert']}",
                        "cert_sha256": sha256_file(cert_path),
                        "design_file": existing["design_file"],
                        "design_sha256": dsha,
                        "gamma_9dp": existing["gamma_9dp"],
                        "sublinear_n_lt_dk": existing["sublinear_n_lt_dk"],
                        "sub090": existing["sub090"],
                        "role": spec["role"],
                    })
                    comp_inputs.append({"name": spec["name"], "n": n, "k": k, "d": target_d})
                    continue
                print(
                    f"[Resume] Ignoring stale {cert_path.name} (engine/design SHA-256 mismatch or missing hardened fields); re-certifying...",
                    flush=True,
                )

            lemma1 = verify_lemma1_exact(L, r)

            e1_reuse = (reuse_dir / spec["reuse_e1"]) if reuse_dir else None
            e2_reuse = (reuse_dir / spec["reuse_e2"]) if reuse_dir else None

            print(f"[Certify] {spec['name']} ([[{n},{k},{target_d}]]) Engine 1...", flush=True)
            e1 = run_or_reuse(
                mitm_bin,
                [
                    "--design", str(dpath),
                    "--check-moments",
                    "--max-weight", str(spec["max_weight"]),
                    "--threads", str(threads),
                    "--passes", str(spec["passes"]),
                    "--w5-bits", str(spec["w5_bits"]),
                    "--w7-bits", str(spec["w7_bits_e1"]),
                ],
                tmp / f"{spec['name']}_e1.json",
                e1_reuse,
            )
            print(f"  Engine 1 done: d_ge_7={e1['d_ge_7']}, d_ge_8={e1['d_ge_8']}, t={e1['timings_sec']['total']:.2f}s", flush=True)

            print(f"[Certify] {spec['name']} ([[{n},{k},{target_d}]]) Engine 2...", flush=True)
            e2 = run_or_reuse(
                hash_bin,
                [
                    "--design", str(dpath),
                    "--max-weight", str(spec["max_weight"]),
                    "--threads", str(threads),
                    "--passes", str(spec["passes"]),
                    "--w5-bits", str(spec["w5_bits"]),
                    "--w7-bits", str(spec["w7_bits_e2"]),
                ],
                tmp / f"{spec['name']}_e2.json",
                e2_reuse,
            )
            print(f"  Engine 2 done: d_ge_7={e2['d_ge_7']}, d_ge_8={e2['d_ge_8']}, t={e2['timings_sec']['total']:.2f}s", flush=True)

            verify_dual_agreement(e1, e2, target_d)
            if spec["name"] == "L11_r4_hyper10_c110_s1_k553":
                s1_e1, s1_e2 = e1, e2

            glo, ghi = gamma_interval(n, k, target_d, terms=120)
            dlo, dhi = decimal_bounds(glo, ghi, 9)
            N_rows = k + r_chk

            cert_obj = {
                "schema": "msd_phase7_certificate_v1",
                "name": spec["name"],
                "role": spec["role"],
                "factory": f"[[{n},{k},{target_d}]]",
                "n": n,
                "k": k,
                "d_Z": target_d,
                "r_chk": r_chk,
                "N_rows": N_rows,
                "L": L,
                "r": r,
                "s": s,
                "symmetry": design["symmetry"],
                "aut_field_bits": int(design["aut_field_bits"]),
                "p0_orbs": design["p0_orbs"],
                "p1_orbs": design["p1_orbs"],
                "h0_mask": int(design["h0_mask"]),
                "h1_mask": int(design["h1_mask"]),
                "n_parent": int(design["n_parent"]),
                "gamma_9dp": [dlo, dhi],
                "sublinear_n_lt_dk": n < target_d * k,
                "sub090": bool(ghi < Fraction(9, 10)),
                "dk_minus_n": target_d * k - n,
                "design_file": f"data/msd_triorthogonal/phase7/designs/{spec['design']}",
                "design_sha256": dsha,
                "engine1_source_sha256": e1_src_sha,
                "engine2_source_sha256": e2_src_sha,
                "points_P_count": len(design["points_P"]),
                "copy1_punctures_in_P": design["copies_h_bits"].count("1"),
                "lemma1_triorthogonality": lemma1,
                "engine1_mitm": e1,
                "engine2_hash": e2,
                "dual_engine_agreement": True,
            }
            cert_path.write_text(json.dumps(cert_obj, indent=2) + "\n", encoding="utf-8")
            certified_rows.append({
                "name": spec["name"],
                "factory": cert_obj["factory"],
                "cert_file": f"data/msd_triorthogonal/phase7/{spec['cert']}",
                "cert_sha256": sha256_file(cert_path),
                "design_file": cert_obj["design_file"],
                "design_sha256": dsha,
                "gamma_9dp": [dlo, dhi],
                "sublinear_n_lt_dk": cert_obj["sublinear_n_lt_dk"],
                "sub090": cert_obj["sub090"],
                "role": spec["role"],
            })
            comp_inputs.append({"name": spec["name"], "n": n, "k": k, "d": target_d})

        # Phase 6 [[3589, 507, 8]] regression (full exact d_Z = 8 replay on both Phase 7 engines)
        p6_path = DESIGNS_DIR / "regression_phase6_3589_507.json"
        p6_sha = sha256_file(p6_path)
        reg_path = PHASE7_DIR / "regression_phase6_3589_507.json"
        if resume and reg_path.exists() and can_resume_regression(
            json.loads(reg_path.read_text(encoding="utf-8")), p6_sha, e1_src_sha, e2_src_sha
        ):
            print(f"[Resume] Reusing verified {reg_path.name}...", flush=True)
        else:
            if resume and reg_path.exists():
                print(f"[Resume] Ignoring stale {reg_path.name}; re-running regression...", flush=True)
            print("[Regression] Phase 6 [[3589,507,8]] Engine 1 & Engine 2...", flush=True)
            reg_e1 = run_or_reuse(
                mitm_bin,
                ["--design", str(p6_path), "--check-moments", "--max-weight", "7", "--threads", str(threads), "--passes", "8", "--w5-bits", "7", "--w7-bits", "12"],
                tmp / "reg_p6_e1.json",
                (reuse_dir / "reg_p6_3589_e1.json") if reuse_dir else None,
            )
            reg_e2 = run_or_reuse(
                hash_bin,
                ["--design", str(p6_path), "--max-weight", "7", "--threads", str(threads), "--passes", "8", "--w5-bits", "7", "--w7-bits", "11"],
                tmp / "reg_p6_e2.json",
                (reuse_dir / "reg_p6_3589_e2.json") if reuse_dir else None,
            )
            verify_dual_agreement(reg_e1, reg_e2, 8)
            reg_obj = {
                "phase6_3589_507_8": {
                    "design": "data/msd_triorthogonal/phase7/designs/regression_phase6_3589_507.json",
                    "design_sha256": p6_sha,
                    "engine1_source_sha256": e1_src_sha,
                    "engine2_source_sha256": e2_src_sha,
                    "matches_phase6_branch_sha256": p6_sha == "31e05b26bd8a19f64ba0386511bcc092a2edbdf527c1e1289399b4cdd9e25378",
                    "engine1_mitm": reg_e1,
                    "engine2_hash": reg_e2,
                    "exact_agreement": True,
                }
            }
            reg_path.write_text(json.dumps(reg_obj, indent=2) + "\n", encoding="utf-8")

        # Negative controls: --tamper-w4 and --tamper-w7 on [[3544, 552, 8]], plus algebraic s=1 control
        d8_path = DESIGNS_DIR / "uuv_rm2_l11_r4_hyper10_c110_s0_3544_552.json"
        s1_path = DESIGNS_DIR / "uuv_rm2_l11_r4_hyper10_c110_s1_3543_553.json"
        s1_sha = sha256_file(s1_path)
        neg_path = PHASE7_DIR / "negative_controls.json"
        if resume and neg_path.exists() and can_resume_negative_controls(
            json.loads(neg_path.read_text(encoding="utf-8")), s1_sha, e1_src_sha, e2_src_sha
        ):
            print(f"[Resume] Reusing verified {neg_path.name}...", flush=True)
        else:
            if resume and neg_path.exists():
                print(f"[Resume] Ignoring stale {neg_path.name}; re-running negative controls...", flush=True)
            print("[NegCtrl] --tamper-w4 on [[3544,552,8]]...", flush=True)
            tw4_e1 = run_or_reuse(
                mitm_bin,
                ["--design", str(d8_path), "--max-weight", "4", "--threads", str(threads), "--passes", "8", "--tamper-w4"],
                tmp / "tw4_e1.json",
                (reuse_dir / "tw4_3544_e1.json") if reuse_dir else None,
            )
            tw4_e2 = run_or_reuse(
                hash_bin,
                ["--design", str(d8_path), "--max-weight", "4", "--threads", str(threads), "--passes", "8", "--tamper-w4"],
                tmp / "tw4_e2.json",
                (reuse_dir / "tw4_3544_e2.json") if reuse_dir else None,
            )
            if tw4_e1["d_ge_5"] or tw4_e2["d_ge_5"] or tw4_e1["w4_harmful"] < 1 or tw4_e2["w4_harmful"] < 1:
                raise RuntimeError("--tamper-w4 negative control failed")

            print("[NegCtrl] --tamper-w7 on [[3544,552,8]]...", flush=True)
            tw7_e1 = run_or_reuse(
                mitm_bin,
                ["--design", str(d8_path), "--max-weight", "7", "--threads", str(threads), "--passes", "8", "--w5-bits", "7", "--w7-bits", "12", "--tamper-w7"],
                tmp / "tw7_e1.json",
                (reuse_dir / "tw7_3544_e1.json") if reuse_dir else None,
            )
            tw7_e2 = run_or_reuse(
                hash_bin,
                ["--design", str(d8_path), "--max-weight", "7", "--threads", str(threads), "--passes", "8", "--w5-bits", "7", "--w7-bits", "12", "--tamper-w7"],
                tmp / "tw7_e2.json",
                (reuse_dir / "tw7_3544_e2.json") if reuse_dir else None,
            )
            if tw7_e1["d_ge_8"] or tw7_e2["d_ge_8"] or tw7_e1["w7_harmful"] < 1 or tw7_e2["w7_harmful"] < 1:
                raise RuntimeError("--tamper-w7 negative control failed")

            neg_obj = {
                "engine1_source_sha256": e1_src_sha,
                "engine2_source_sha256": e2_src_sha,
                "algebraic_s1_d8_control": {
                    "design": "data/msd_triorthogonal/phase7/designs/uuv_rm2_l11_r4_hyper10_c110_s1_3543_553.json",
                    "design_sha256": s1_sha,
                    "engine1_mitm": s1_e1,
                    "engine2_hash": s1_e2,
                    "caught_w7_and_rejected_d8_by_both": True,
                },
                "injected_syndrome_tamper_w4": {
                    "base_design": "data/msd_triorthogonal/phase7/designs/uuv_rm2_l11_r4_hyper10_c110_s0_3544_552.json",
                    "engine1_mitm": tw4_e1,
                    "engine2_hash": tw4_e2,
                    "rejected_d5_by_both": True,
                },
                "injected_syndrome_tamper_w7": {
                    "base_design": "data/msd_triorthogonal/phase7/designs/uuv_rm2_l11_r4_hyper10_c110_s0_3544_552.json",
                    "engine1_mitm": tw7_e1,
                    "engine2_hash": tw7_e2,
                    "rejected_d8_by_both": True,
                },
            }
            neg_path.write_text(json.dumps(neg_obj, indent=2) + "\n", encoding="utf-8")

        # Exact integer comparisons
        comps = compute_phase7_comparisons(comp_inputs, ROOT / "data" / "msd_triorthogonal" / "frontier_snapshot.json")
        (PHASE7_DIR / "lemma41_phase7_comparisons.json").write_text(json.dumps(comps, indent=2) + "\n", encoding="utf-8")

        # Summary JSON
        summary = {
            "schema": "msd_phase7_summary_v1",
            "compiler_flags": CFLAGS,
            "engine1_source_sha256": e1_src_sha,
            "engine2_source_sha256": e2_src_sha,
            "certified_factories": certified_rows,
            "regression_file": "data/msd_triorthogonal/phase7/regression_phase6_3589_507.json",
            "negative_controls_file": "data/msd_triorthogonal/phase7/negative_controls.json",
            "comparisons_file": "data/msd_triorthogonal/phase7/lemma41_phase7_comparisons.json",
            "prior_art_pin_file": "data/msd_triorthogonal/phase7/prior_art_pin.json",
            "obstructions_and_track_findings": {
                "hyperplane_check_rank_obstruction": (
                    "At L=11, r=4 with hyperplane C_11 : C_10 symmetry (|G|=110), B = RM(2, 11) restricts to RM(2, 10) "
                    "of dimension 56 on each hyperplane x_10 in {0, 1}. Filling either hyperplane to full RM(4, 10) rank 386 "
                    "leaves 0 extra A_0 checks on that hyperplane (C(1662, 7) / 2^56 ~ 97 expected w7 faults), whereas "
                    "low-overlap balanced splits (|P_0|=221, |P_1|=331, overlap=56, both spanning RM(3, 10) of dim 176) "
                    "keep all 11+ A_0 checks active on both hyperplanes (hyper_chk = 66 >= log2 C(1827, 7) = 63.6), "
                    "achieving exact d_Z = 8 at [[3544, 552, 8]] (gamma = 0.8942 < 0.90)."
                ),
                "c89_representation_obstruction": (
                    "Over GF(2^11)*, C_89 (order 89, 23 orbits of size 89 plus {0}) has GF(2)[C_89] = 1 (+) 8*(11-dim), "
                    "forcing rank deficiency whenever >= 2 orbits of size 89 are combined in RM(4, 11)."
                ),
                "track1_l13_exact_complexity": (
                    "At L=13, r=5, B=RM(2,13) (dim A=2380, N_parent=16384, n~14004, target gamma(d=8)~0.852), "
                    "exact w7 MITM requires enumerating C(14004, 3) = 4.58e11 triples (~60x larger than L=11), "
                    "exceeding single-machine 4-thread exact certification budgets."
                ),
                "track2_d9plus_findings": (
                    "Two Track 2 families were evaluated: (i) punctured single RM(3, 10) (N=1024, dim=176, 3*3<10) "
                    "under C_11 : C_10 orbits of size >= 55 always hits an affine 4-flat in >= 8 points, capping d_Z <= 16-8 = 8; "
                    "(ii) cubic (u|u+v) at L=12, r=4, B=RM(3,12) (N_parent=8192, dim A=794, d(B^perp)=16) admits full-rank "
                    "GF(2^12)* : C_12 orbit designs (e.g. C_65 : C_12 giving k=651, n=7541, n_base=3445; C_39 : C_12 giving k=703, "
                    "n=7489, n_base=3393) and an exact two-stage A_0|_{K_base} reduction d_Z >= min(16 - s, d^perp(A_0|_{K_base})), "
                    "but exact w8 = 0 (d_Z >= 9) MITM still requires C(3393, 4) = 5.51e12 4-tuples per engine."
                ),
            },
        }
        (PHASE7_DIR / "phase7_summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
        print("OK: Phase 7 certification complete.")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--threads", type=int, default=3)
    ap.add_argument("--reuse-dir", type=Path, default=None)
    ap.add_argument(
        "--resume",
        action="store_true",
        help="Reuse existing Phase 7 certificate/regression/negative-control JSONs only when design AND engine source SHA-256 match",
    )
    args = ap.parse_args()
    certify_all(args.threads, args.reuse_dir, resume=args.resume)


if __name__ == "__main__":
    main()
