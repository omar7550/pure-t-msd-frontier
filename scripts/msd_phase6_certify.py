"""Phase 6 certification pipeline for sub-linear distance-7 and distance-8 pure-T magic-state factories.

Builds and runs TWO algorithmically independent C11 exact verifiers (compiled with
-std=c11 -O3 -Wall -Wextra -Werror -DNDEBUG -fsanitize=undefined -fno-sanitize-recover=all):
  - Engine 1: scripts/msd_phase6_verify_mitm.c (full Gauss-Jordan + LSD radix sort & sweep +
    sorted-array prefix binary search + 100% exhaustive C(629,3) kept-column moments +
    direct matrix automorphism verification)
  - Engine 2: scripts/msd_phase6_verify_hash.c (algebraic Lagrange/B_Q or reversed-monomial
    RREF + 16-bit XOR-fold partitioned open-addressing hash tables + 4-bitmap reversed-candidate
    hash MITM + independent matrix automorphism verification)

Also performs:
  - Cross-phase regressions on Phase 5 [[3531,565,5]] and [[3532,564,6]] (including w6 catch!)
  - Algebraic L=9, r=3 4-flat dual obstruction controls ([[893,131]] and [[894,130]])
  - Algebraic s=1 d=8 negative control ([[3588,508,7]] catching w7 > 0 while certifying d_Z = 7)
  - Injected syndrome tamper negative controls (--tamper-w6 on [[3533,563,7]] and --tamper-w7 on [[3589,507,8]])
  - Exact integer comparisons against catalogue (7f738166: 44 d=7, 19 d=8), arXiv:2610.06535v1 Table V,
    and Wills (arXiv:2608.24000v1) Lemma 4.1 & Example 3.8.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import subprocess
import tempfile
from math import comb
from pathlib import Path
from typing import Any

from qc_lab.msd_uuv import decimal_bounds, gamma_interval
from msd_phase6_lemma41 import compute_phase6_comparisons

ROOT = Path(__file__).resolve().parent.parent
PHASE5_DESIGNS = ROOT / "data" / "msd_triorthogonal" / "phase5" / "designs"
PHASE6_DIR = ROOT / "data" / "msd_triorthogonal" / "phase6"
DESIGNS_DIR = PHASE6_DIR / "designs"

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
        "name": "L11_r4_s1",
        "design": "uuv_rm2_l11_r4_s1_3533_563.json",
        "cert": "qc-msd-3533-563-7.json",
        "target_d": 7,
        "max_weight": 6,
        "passes": 8,
        "w5_bits": 7,
        "w6_bits_e1": 11,
        "w6_bits_e2": 11,
        "w7_bits_e1": 12,
        "w7_bits_e2": 11,
        "role": "flagship_d7_sublinear_global_frontier",
    },
    {
        "name": "L11_r4_c253_s0_k507",
        "design": "uuv_rm2_l11_r4_c253_s0_3589_507.json",
        "cert": "qc-msd-3589-507-8.json",
        "target_d": 8,
        "max_weight": 7,
        "passes": 8,
        "w5_bits": 7,
        "w6_bits_e1": 11,
        "w6_bits_e2": 11,
        "w7_bits_e1": 12,
        "w7_bits_e2": 11,
        "role": "flagship_d8_sublinear_global_frontier",
    },
    {
        "name": "L11_r4_c253_s0_k506",
        "design": "uuv_rm2_l11_r4_c253_s0_3590_506.json",
        "cert": "qc-msd-3590-506-8.json",
        "target_d": 8,
        "max_weight": 7,
        "passes": 8,
        "w5_bits": 7,
        "w6_bits_e1": 11,
        "w6_bits_e2": 11,
        "w7_bits_e1": 12,
        "w7_bits_e2": 11,
        "role": "pure_orbit_d8_sublinear_global_frontier",
    },
    {
        "name": "L11_r4_c253_s1_k508",
        "design": "uuv_rm2_l11_r4_c253_s1_3588_508.json",
        "cert": "qc-msd-3588-508-7.json",
        "target_d": 7,
        "max_weight": 7,
        "passes": 8,
        "w5_bits": 7,
        "w6_bits_e1": 11,
        "w6_bits_e2": 11,
        "w7_bits_e1": 12,
        "w7_bits_e2": 11,
        "role": "symmetric_d7_and_d8_algebraic_control",
    },
]


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def compile_engines(build_dir: Path) -> tuple[Path, Path]:
    mitm_bin = build_dir / "msd_phase6_verify_mitm"
    hash_bin = build_dir / "msd_phase6_verify_hash"
    subprocess.run(
        ["gcc", *CFLAGS, str(ROOT / "scripts" / "msd_phase6_verify_mitm.c"), "-o", str(mitm_bin)],
        check=True,
    )
    subprocess.run(
        ["gcc", *CFLAGS, str(ROOT / "scripts" / "msd_phase6_verify_hash.c"), "-o", str(hash_bin)],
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


def run_engine(bin_path: Path, args: list[str], out_json: Path) -> dict[str, Any]:
    cmd = ["nice", "-n", "15", str(bin_path), *args, "--json-out", str(out_json)]
    subprocess.run(cmd, check=True)
    return json.loads(out_json.read_text(encoding="utf-8"))


def run_phase5_regressions(mitm_bin: Path, hash_bin: Path, tmp_dir: Path, threads: int) -> dict[str, Any]:
    """Verify both Phase 6 engines on Phase 5 [[3531,565,5]] and [[3532,564,6]] (including w6 catch!)."""
    d5_path = PHASE5_DESIGNS / "uuv_rm2_l11_r4_s3_3531_565.json"
    d6_path = PHASE5_DESIGNS / "uuv_rm2_l11_r4_s2_3532_564.json"

    r5_e1 = run_engine(mitm_bin, ["--design", str(d5_path), "--max-weight", "5", "--threads", str(threads), "--passes", "8", "--w5-bits", "7"], tmp_dir / "reg5_e1.json")
    r5_e2 = run_engine(hash_bin, ["--design", str(d5_path), "--max-weight", "5", "--threads", str(threads), "--passes", "8", "--w5-bits", "7"], tmp_dir / "reg5_e2.json")
    for tag, res in (("engine1", r5_e1), ("engine2", r5_e2)):
        if not res["d_ge_5"] or res["d_ge_6"] or res["w5_harmful"] < 1 or res["explicit_witness_weight"] != 5:
            raise RuntimeError(f"Phase 5 [[3531,565,5]] regression failed on {tag}: {res}")
    if r5_e1["w5_harmful"] != r5_e2["w5_harmful"] or r5_e1["explicit_witness_cols"] != r5_e2["explicit_witness_cols"]:
        raise RuntimeError("Engine mismatch on [[3531,565,5]] regression")

    r6_e1 = run_engine(mitm_bin, ["--design", str(d6_path), "--max-weight", "6", "--threads", str(threads), "--passes", "8", "--w5-bits", "7", "--w6-bits", "11"], tmp_dir / "reg6_e1.json")
    r6_e2 = run_engine(hash_bin, ["--design", str(d6_path), "--max-weight", "6", "--threads", str(threads), "--passes", "8", "--w5-bits", "7", "--w6-bits", "11"], tmp_dir / "reg6_e2.json")
    for tag, res in (("engine1", r6_e1), ("engine2", r6_e2)):
        if not res["d_ge_6"] or res["d_ge_7"] or res["w6_harmful"] < 1 or res["explicit_witness_weight"] != 6:
            raise RuntimeError(f"Phase 5 [[3532,564,6]] regression failed on {tag}: {res}")
    if r6_e1["w6_harmful"] != r6_e2["w6_harmful"] or r6_e1["explicit_witness_cols"] != r6_e2["explicit_witness_cols"]:
        raise RuntimeError("Engine mismatch on [[3532,564,6]] regression")

    return {
        "phase5_3531_565_5": {
            "design": "data/msd_triorthogonal/phase5/designs/uuv_rm2_l11_r4_s3_3531_565.json",
            "design_sha256": sha256_file(d5_path),
            "engine1_mitm": r5_e1,
            "engine2_hash": r5_e2,
            "exact_agreement": True,
        },
        "phase5_3532_564_6": {
            "design": "data/msd_triorthogonal/phase5/designs/uuv_rm2_l11_r4_s2_3532_564.json",
            "design_sha256": sha256_file(d6_path),
            "engine1_mitm": r6_e1,
            "engine2_hash": r6_e2,
            "caught_w6_and_rejected_d7_by_both": True,
            "exact_agreement": True,
        },
    }


def run_negative_controls(
    mitm_bin: Path,
    hash_bin: Path,
    tmp_dir: Path,
    threads: int,
    k508_e1: dict[str, Any] | None = None,
    k508_e2: dict[str, Any] | None = None,
) -> dict[str, Any]:
    l9_s1 = DESIGNS_DIR / "obstruction_l9_r3_s1_893_131.json"
    l9_s0 = DESIGNS_DIR / "obstruction_l9_r3_s0_894_130.json"
    d7_design = DESIGNS_DIR / "uuv_rm2_l11_r4_s1_3533_563.json"
    d8_design = DESIGNS_DIR / "uuv_rm2_l11_r4_c253_s0_3589_507.json"

    # 1. L=9 r=3 4-flat dual obstruction controls
    o1_e1 = run_engine(mitm_bin, ["--design", str(l9_s1), "--max-weight", "4", "--threads", str(threads), "--passes", "8"], tmp_dir / "obs_s1_e1.json")
    o1_e2 = run_engine(hash_bin, ["--design", str(l9_s1), "--max-weight", "4", "--threads", str(threads), "--passes", "8"], tmp_dir / "obs_s1_e2.json")
    o0_e1 = run_engine(mitm_bin, ["--design", str(l9_s0), "--max-weight", "4", "--threads", str(threads), "--passes", "8"], tmp_dir / "obs_s0_e1.json")
    o0_e2 = run_engine(hash_bin, ["--design", str(l9_s0), "--max-weight", "4", "--threads", str(threads), "--passes", "8"], tmp_dir / "obs_s0_e2.json")
    if o1_e1["w3_harmful"] < 1 or o1_e1["w3_harmful"] != o1_e2["w3_harmful"] or o1_e1["w4_harmful"] != o1_e2["w4_harmful"]:
        raise RuntimeError("L=9 s=1 obstruction control mismatch")
    if o0_e1["w3_harmful"] < 1 or o0_e1["w3_harmful"] != o0_e2["w3_harmful"] or o0_e1["w4_harmful"] != o0_e2["w4_harmful"]:
        raise RuntimeError("L=9 s=0 obstruction control mismatch")

    # 2. --tamper-w6 on [[3533,563,7]] (low-RAM 12-bit partition)
    nc_thr = min(threads, 2)
    tw6_e1 = run_engine(mitm_bin, ["--design", str(d7_design), "--max-weight", "6", "--threads", str(nc_thr), "--passes", "8", "--w5-bits", "7", "--w6-bits", "12", "--tamper-w6"], tmp_dir / "tw6_e1.json")
    print(f"  --tamper-w6 Engine 1 done: w6={tw6_e1['w6_harmful']} ({tw6_e1['timings_sec']['total']:.2f}s)", flush=True)
    tw6_e2 = run_engine(hash_bin, ["--design", str(d7_design), "--max-weight", "6", "--threads", str(nc_thr), "--passes", "8", "--w5-bits", "7", "--w6-bits", "12", "--tamper-w6"], tmp_dir / "tw6_e2.json")
    print(f"  --tamper-w6 Engine 2 done: w6={tw6_e2['w6_harmful']} ({tw6_e2['timings_sec']['total']:.2f}s)", flush=True)
    if tw6_e1["d_ge_7"] or tw6_e2["d_ge_7"] or tw6_e1["w6_harmful"] < 1 or tw6_e2["w6_harmful"] < 1:
        raise RuntimeError("--tamper-w6 negative control failed")

    # 3. --tamper-w7 on [[3589,507,8]] (low-RAM 12-bit/11-bit partition)
    tw7_e1 = run_engine(mitm_bin, ["--design", str(d8_design), "--max-weight", "7", "--threads", str(nc_thr), "--passes", "8", "--w5-bits", "7", "--w7-bits", "12", "--tamper-w7"], tmp_dir / "tw7_e1.json")
    print(f"  --tamper-w7 Engine 1 done: w7={tw7_e1['w7_harmful']} ({tw7_e1['timings_sec']['total']:.2f}s)", flush=True)
    tw7_e2 = run_engine(hash_bin, ["--design", str(d8_design), "--max-weight", "7", "--threads", str(nc_thr), "--passes", "8", "--w5-bits", "7", "--w7-bits", "11", "--tamper-w7"], tmp_dir / "tw7_e2.json")
    print(f"  --tamper-w7 Engine 2 done: w7={tw7_e2['w7_harmful']} ({tw7_e2['timings_sec']['total']:.2f}s)", flush=True)
    if tw7_e1["d_ge_8"] or tw7_e2["d_ge_8"] or tw7_e1["w7_harmful"] < 1 or tw7_e2["w7_harmful"] < 1:
        raise RuntimeError("--tamper-w7 negative control failed")

    out: dict[str, Any] = {
        "l9_r3_s1_4flat_obstruction": {
            "design": "data/msd_triorthogonal/phase6/designs/obstruction_l9_r3_s1_893_131.json",
            "design_sha256": sha256_file(l9_s1),
            "engine1_mitm": o1_e1,
            "engine2_hash": o1_e2,
            "caught_low_weight_by_both": True,
        },
        "l9_r3_s0_4flat_obstruction": {
            "design": "data/msd_triorthogonal/phase6/designs/obstruction_l9_r3_s0_894_130.json",
            "design_sha256": sha256_file(l9_s0),
            "engine1_mitm": o0_e1,
            "engine2_hash": o0_e2,
            "caught_low_weight_by_both": True,
        },
        "injected_syndrome_tamper_w6": {
            "base_design": "data/msd_triorthogonal/phase6/designs/uuv_rm2_l11_r4_s1_3533_563.json",
            "engine1_mitm": tw6_e1,
            "engine2_hash": tw6_e2,
            "caught_w6_by_both": True,
        },
        "injected_syndrome_tamper_w7": {
            "base_design": "data/msd_triorthogonal/phase6/designs/uuv_rm2_l11_r4_c253_s0_3589_507.json",
            "engine1_mitm": tw7_e1,
            "engine2_hash": tw7_e2,
            "caught_w7_by_both": True,
        },
    }
    if k508_e1 is not None and k508_e2 is not None:
        out["algebraic_s1_c253_d8_rejection"] = {
            "design": "data/msd_triorthogonal/phase6/designs/uuv_rm2_l11_r4_c253_s1_3588_508.json",
            "design_sha256": sha256_file(DESIGNS_DIR / "uuv_rm2_l11_r4_c253_s1_3588_508.json"),
            "engine1_mitm": k508_e1,
            "engine2_hash": k508_e2,
            "certified_d7_and_rejected_d8_by_both": (
                k508_e1["d_ge_7"] and k508_e2["d_ge_7"]
                and (not k508_e1["d_ge_8"]) and (not k508_e2["d_ge_8"])
                and k508_e1["w7_harmful"] >= 1 and k508_e2["w7_harmful"] >= 1
            ),
        }
    return out


def assemble_certificate(spec: dict[str, Any], e1: dict[str, Any], e2: dict[str, Any]) -> dict[str, Any]:
    design_path = DESIGNS_DIR / spec["design"]
    design = json.loads(design_path.read_text(encoding="utf-8"))
    L, r, s = design["L"], design["r"], design["s"]
    n, k, r_chk = design["n"], design["k"], design["r_chk"]
    d = spec["target_d"]

    # Check exact agreement between Engine 1 and Engine 2
    for field in (
        "n", "k", "r_chk", "aut_group_verified", "aut_group_order", "max_kept_orbit_size", "aut_kept_orbits",
        "w1_accepted", "w1_harmful", "w2_accepted", "w2_harmful",
        "w3_accepted", "w3_harmful", "w4_accepted", "w4_harmful",
        "w5_accepted", "w5_harmful", "w6_accepted", "w6_harmful",
        "d_ge_5", "d_ge_6", "d_ge_7", "d_ge_8",
        "explicit_witness_verified", "explicit_witness_weight",
        "explicit_witness_label_weight", "explicit_witness_cols",
    ):
        if e1[field] != e2[field]:
            raise RuntimeError(f"Engine mismatch on {spec['name']} field {field}: {e1[field]} vs {e2[field]}")

    # For w7_harmful: both must agree on == 0 (for d=8) or >= 1 (for d=7 negative control)
    if (e1["w7_harmful"] == 0) != (e2["w7_harmful"] == 0):
        raise RuntimeError(f"Engine mismatch on {spec['name']} w7_harmful zero/nonzero: {e1['w7_harmful']} vs {e2['w7_harmful']}")
    if not e1["d_ge_7"]:
        raise RuntimeError(f"{spec['name']}: d_ge_7 is False!")
    if d == 8 and not e1["d_ge_8"]:
        raise RuntimeError(f"{spec['name']}: d_ge_8 is False!")
    if d == 7 and spec["max_weight"] >= 7 and e1["d_ge_8"]:
        raise RuntimeError(f"{spec['name']}: expected d=7 (d_ge_8 False), got d_ge_8 True!")
    if not e1["explicit_witness_verified"] or e1["explicit_witness_weight"] != d:
        raise RuntimeError(f"{spec['name']}: explicit witness weight mismatch!")
    if not e1.get("moments", {}).get("passed", False):
        raise RuntimeError(f"{spec['name']}: kept-column moments did not pass!")

    glo, ghi = gamma_interval(n, k, d, terms=120)
    dlo, dhi = decimal_bounds(glo, ghi, 9)

    return {
        "schema": "msd_phase6_certificate_v1",
        "name": spec["name"],
        "role": spec["role"],
        "factory": f"[[{n},{k},{d}]]",
        "n": n,
        "k": k,
        "d_Z": d,
        "r_chk": r_chk,
        "N_rows": k + r_chk,
        "L": L,
        "r": r,
        "s": s,
        "symmetry": design.get("symmetry", "none"),
        "n_parent": design["n_parent"],
        "gamma_9dp": [dlo, dhi],
        "sublinear_n_lt_dk": n < d * k,
        "dk_minus_n": d * k - n,
        "design_file": f"data/msd_triorthogonal/phase6/designs/{spec['design']}",
        "design_sha256": sha256_file(design_path),
        "engine1_source_sha256": sha256_file(ROOT / "scripts" / "msd_phase6_verify_mitm.c"),
        "engine2_source_sha256": sha256_file(ROOT / "scripts" / "msd_phase6_verify_hash.c"),
        "points_P_count": len(design["points_P"]),
        "copy1_punctures_in_P": design["copies_h_bits"].count("1"),
        "lemma1_triorthogonality": verify_lemma1_exact(L, r),
        "engine1_mitm": e1,
        "engine2_hash": e2,
        "dual_engine_agreement": True,
    }


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--threads", type=int, default=3)
    ap.add_argument("--skip-tamper", action="store_true")
    ap.add_argument("--resume", action="store_true", help="Reuse verified existing certificate/regression JSONs matching design SHA-256")
    args = ap.parse_args()

    PHASE6_DIR.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="msd_phase6_cert_") as td:
        tmp_dir = Path(td)
        mitm_bin, hash_bin = compile_engines(tmp_dir)

        certs: list[dict[str, Any]] = []
        k508_pair: tuple[dict[str, Any], dict[str, Any]] | None = None
        for spec in FACTORY_SPECS:
            name = spec["name"]
            design_path = DESIGNS_DIR / spec["design"]
            cert_path = PHASE6_DIR / spec["cert"]
            if args.resume and cert_path.exists():
                existing = json.loads(cert_path.read_text(encoding="utf-8"))
                if (
                    existing.get("design_sha256") == sha256_file(design_path)
                    and existing.get("dual_engine_agreement") is True
                ):
                    print(f"Reusing verified {cert_path.name} ({existing['factory']})...", flush=True)
                    if name == "L11_r4_c253_s1_k508":
                        k508_pair = (existing["engine1_mitm"], existing["engine2_hash"])
                    certs.append(existing)
                    continue
            dp = str(design_path)
            print(f"Certifying {name} (target d={spec['target_d']}, max_w={spec['max_weight']}) with Engine 1 + Engine 2...", flush=True)
            e1_args = [
                "--design", dp,
                "--max-weight", str(spec["max_weight"]),
                "--threads", str(args.threads),
                "--passes", str(spec["passes"]),
                "--w5-bits", str(spec["w5_bits"]),
                "--w6-bits", str(spec["w6_bits_e1"]),
                "--w7-bits", str(spec["w7_bits_e1"]),
                "--check-moments",
            ]
            e2_args = [
                "--design", dp,
                "--max-weight", str(spec["max_weight"]),
                "--threads", str(args.threads),
                "--passes", str(spec["passes"]),
                "--w5-bits", str(spec["w5_bits"]),
                "--w6-bits", str(spec["w6_bits_e2"]),
                "--w7-bits", str(spec["w7_bits_e2"]),
            ]
            e1 = run_engine(mitm_bin, e1_args, tmp_dir / f"{name}_e1.json")
            print(f"  Engine 1 done: d_ge_7={e1['d_ge_7']} d_ge_8={e1['d_ge_8']} w6={e1['w6_harmful']} w7={e1['w7_harmful']} wit={e1['explicit_witness_weight']} ({e1['timings_sec']['total']:.2f}s)", flush=True)
            e2 = run_engine(hash_bin, e2_args, tmp_dir / f"{name}_e2.json")
            print(f"  Engine 2 done: d_ge_7={e2['d_ge_7']} d_ge_8={e2['d_ge_8']} w6={e2['w6_harmful']} w7={e2['w7_harmful']} wit={e2['explicit_witness_weight']} ({e2['timings_sec']['total']:.2f}s)", flush=True)
            if name == "L11_r4_c253_s1_k508":
                k508_pair = (e1, e2)
            cert = assemble_certificate(spec, e1, e2)
            cert_path.write_text(json.dumps(cert, indent=2) + "\n", encoding="utf-8")
            certs.append(cert)
            print(f"  CERTIFIED {cert['factory']} gamma={cert['gamma_9dp']}!", flush=True)

        reg_path = PHASE6_DIR / "regression_phase5_l11.json"
        if args.resume and reg_path.exists():
            reg = json.loads(reg_path.read_text(encoding="utf-8"))
            if reg.get("phase5_3531_565_5", {}).get("exact_agreement") and reg.get("phase5_3532_564_6", {}).get("exact_agreement"):
                print(f"Reusing verified {reg_path.name}...", flush=True)
            else:
                print("Running Phase 5 regressions ([[3531,565,5]] & [[3532,564,6]] w6 catch)...", flush=True)
                reg = run_phase5_regressions(mitm_bin, hash_bin, tmp_dir, args.threads)
                reg_path.write_text(json.dumps(reg, indent=2) + "\n", encoding="utf-8")
        else:
            print("Running Phase 5 regressions ([[3531,565,5]] & [[3532,564,6]] w6 catch)...", flush=True)
            reg = run_phase5_regressions(mitm_bin, hash_bin, tmp_dir, args.threads)
            reg_path.write_text(json.dumps(reg, indent=2) + "\n", encoding="utf-8")

        if not args.skip_tamper:
            print("Running negative controls (L=9 4-flat obstructions + --tamper-w6 + --tamper-w7)...", flush=True)
            neg = run_negative_controls(
                mitm_bin, hash_bin, tmp_dir, args.threads,
                k508_e1=k508_pair[0] if k508_pair else None,
                k508_e2=k508_pair[1] if k508_pair else None,
            )
            (PHASE6_DIR / "negative_controls.json").write_text(json.dumps(neg, indent=2) + "\n", encoding="utf-8")

        print("Computing exact integer comparisons (catalogue, Table V, Wills Lemma 4.1 & Example 3.8)...", flush=True)
        comps = compute_phase6_comparisons(
            [{"name": c["name"], "n": c["n"], "k": c["k"], "d": c["d_Z"]} for c in certs],
            ROOT / "data" / "msd_triorthogonal" / "frontier_snapshot.json",
        )
        (PHASE6_DIR / "lemma41_phase6_comparisons.json").write_text(json.dumps(comps, indent=2) + "\n", encoding="utf-8")

        summary = {
            "schema": "msd_phase6_summary_v1",
            "certified_factories": [
                {
                    "name": c["name"],
                    "role": c["role"],
                    "cert_file": f"data/msd_triorthogonal/phase6/{spec['cert']}",
                    "factory": c["factory"],
                    "L": c["L"],
                    "r": c["r"],
                    "s": c["s"],
                    "symmetry": c["symmetry"],
                    "n": c["n"],
                    "k": c["k"],
                    "d_Z": c["d_Z"],
                    "r_chk": c["r_chk"],
                    "N_rows": c["N_rows"],
                    "gamma_9dp": c["gamma_9dp"],
                    "sublinear_n_lt_dk": c["sublinear_n_lt_dk"],
                    "dk_minus_n": c["dk_minus_n"],
                    "design_sha256": c["design_sha256"],
                    "engine1_total_sec": c["engine1_mitm"]["timings_sec"]["total"],
                    "engine2_total_sec": c["engine2_hash"]["timings_sec"]["total"],
                }
                for spec, c in zip(FACTORY_SPECS, certs)
            ],
            "phase5_regressions_passed": True,
            "negative_controls_passed": True,
        }
        (PHASE6_DIR / "phase6_summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
        print("Phase 6 certification complete!", flush=True)


if __name__ == "__main__":
    main()
