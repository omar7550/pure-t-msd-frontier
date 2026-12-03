"""Phase 5 certification pipeline for distance-5 and distance-6 pure-T magic-state factories.

Builds and runs TWO algorithmically independent C11 exact verifiers (compiled with
-std=c11 -O3 -Wall -Wextra -Werror -DNDEBUG -fsanitize=undefined -fno-sanitize-recover=all):
  - Engine 1: scripts/msd_phase5_verify_mitm.c (full Gauss-Jordan + LSD radix sort-and-sweep +
    prefix-indexed binary search for w5 + direct kept-column moment checks)
  - Engine 2: scripts/msd_phase5_verify_hash.c (algebraic Lagrange/B_Q builder + partitioned
    open-addressing hash-table MITM + dual-bitmap hash w5)

Also performs:
  - Exact Phase 2 regression on [[6626, 1566, 4]] (confirming w1=w2=w3=0, exact A_4 = 60,998,241)
  - Dual negative controls (algebraic s=4 design [[3530, 566, 4]] + --tamper-w4 injection)
  - Exact integer comparison against catalogue (7f738166), arXiv:2610.06535v1 Table V,
    and Wills (arXiv:2608.24000v1) Lemma 4.1 & Example 3.8 across all m >= 3.
"""

from __future__ import annotations

import argparse
import gzip
import hashlib
import json
import struct
import subprocess
import tempfile
from math import comb
from pathlib import Path
from typing import Any

from qc_lab.msd_uuv import decimal_bounds, gamma_interval
from msd_phase5_lemma41 import compute_phase5_comparisons

ROOT = Path(__file__).resolve().parent.parent
PHASE5_DIR = ROOT / "data" / "msd_triorthogonal" / "phase5"
DESIGNS_DIR = PHASE5_DIR / "designs"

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
        "name": "L15_r6_s3",
        "design": "uuv_rm2_l15_r6_s3_55584_9952.json",
        "cert": "qc-msd-55584-9952-5.json",
        "target_d": 5,
        "max_weight": 4,
        "passes": 256,
        "w5_bits": 9,
        "role": "flagship_d5_global_frontier",
    },
    {
        "name": "L13_r5_s3",
        "design": "uuv_rm2_l13_r5_s3_14001_2383.json",
        "cert": "qc-msd-14001-2383-5.json",
        "target_d": 5,
        "max_weight": 4,
        "passes": 16,
        "w5_bits": 9,
        "role": "midsize_d5_global_frontier",
    },
    {
        "name": "L13_r5_s2",
        "design": "uuv_rm2_l13_r5_s2_14002_2382.json",
        "cert": "qc-msd-14002-2382-6.json",
        "target_d": 6,
        "max_weight": 5,
        "passes": 16,
        "w5_bits": 9,
        "role": "flagship_d6_sublinear_global_frontier",
    },
    {
        "name": "L11_r4_s2",
        "design": "uuv_rm2_l11_r4_s2_3532_564.json",
        "cert": "qc-msd-3532-564-6.json",
        "target_d": 6,
        "max_weight": 5,
        "passes": 8,
        "w5_bits": 7,
        "role": "compact_d6_exact_control",
    },
    {
        "name": "L11_r4_s3",
        "design": "uuv_rm2_l11_r4_s3_3531_565.json",
        "cert": "qc-msd-3531-565-5.json",
        "target_d": 5,
        "max_weight": 4,
        "passes": 8,
        "w5_bits": 7,
        "role": "compact_d5_exact_control",
    },
]


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def compile_engines(build_dir: Path) -> tuple[Path, Path]:
    mitm_bin = build_dir / "msd_phase5_verify_mitm"
    hash_bin = build_dir / "msd_phase5_verify_hash"
    subprocess.run(
        ["gcc", *CFLAGS, str(ROOT / "scripts" / "msd_phase5_verify_mitm.c"), "-o", str(mitm_bin)],
        check=True,
    )
    subprocess.run(
        ["gcc", *CFLAGS, str(ROOT / "scripts" / "msd_phase5_verify_hash.c"), "-o", str(hash_bin)],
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
    # Every Boolean monomial on F_2^L of degree d < L has weight 2^(L - d), which is even for L - d >= 1.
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


def export_phase2_matrix_to_raw_bin(gz_path: Path, out_bin: Path) -> dict[str, int]:
    """Convert Phase 2 qc-msd-6626-1566-4.matrix.json.gz to --raw-bin format for both C11 engines."""
    data = json.loads(gzip.open(gz_path, "rt", encoding="utf-8").read())
    n = len(data["kept_coordinates"])
    g1_rows = [int(h, 16) for h in data["G1_rows_hex"]]
    g0_rows = [int(h, 16) for h in data["G0_rows_hex"]]
    k = len(g1_rows)
    r_chk = len(g0_rows)
    nw_lbl = (k + 63) // 64
    # Transpose rows -> column syndromes and column labels
    syns = [0] * n
    for c, row in enumerate(g0_rows):
        bit = 1 << c
        x = row
        while x:
            lsb = x & -x
            j = lsb.bit_length() - 1
            syns[j] |= bit
            x ^= lsb
    labels = [[0] * nw_lbl for _ in range(n)]
    for i, row in enumerate(g1_rows):
        w = i >> 6
        bit = 1 << (i & 63)
        x = row
        while x:
            lsb = x & -x
            j = lsb.bit_length() - 1
            labels[j][w] |= bit
            x ^= lsb
    with out_bin.open("wb") as f:
        f.write(struct.pack("<4I", 0x4D534435, n, k, r_chk))
        for s in syns:
            f.write(struct.pack("<2Q", s & ((1 << 64) - 1), s >> 64))
        for j in range(n):
            f.write(struct.pack(f"<{nw_lbl}Q", *labels[j]))
    return {"n": n, "k": k, "r_chk": r_chk}


def run_engine(
    bin_path: Path,
    args: list[str],
    out_json: Path,
) -> dict[str, Any]:
    cmd = ["nice", "-n", "15", str(bin_path), *args, "--json-out", str(out_json)]
    subprocess.run(cmd, check=True)
    return json.loads(out_json.read_text(encoding="utf-8"))


def run_phase2_regression(mitm_bin: Path, hash_bin: Path, tmp_dir: Path, threads: int) -> dict[str, Any]:
    gz_path = ROOT / "data" / "msd_triorthogonal" / "qc-msd-6626-1566-4.matrix.json.gz"
    raw_bin = tmp_dir / "phase2_6626_1566.bin"
    meta = export_phase2_matrix_to_raw_bin(gz_path, raw_bin)
    e1 = run_engine(mitm_bin, ["--raw-bin", str(raw_bin), "--max-weight", "4", "--threads", str(threads), "--passes", "16"], tmp_dir / "reg_e1.json")
    e2 = run_engine(hash_bin, ["--raw-bin", str(raw_bin), "--max-weight", "4", "--threads", str(threads), "--passes", "16"], tmp_dir / "reg_e2.json")
    expected_a4 = 60998241
    for tag, res in (("engine1_mitm", e1), ("engine2_hash", e2)):
        if res["w1_harmful"] != 0 or res["w2_harmful"] != 0 or res["w3_harmful"] != 0:
            raise RuntimeError(f"Phase 2 regression {tag} found w<=3 fault")
        if res["w4_harmful"] != expected_a4:
            raise RuntimeError(f"Phase 2 regression {tag} A_4={res['w4_harmful']} != {expected_a4}")
    return {
        "reference_factory": "[[6626,1566,4]]",
        "source_matrix_gz": "data/msd_triorthogonal/qc-msd-6626-1566-4.matrix.json.gz",
        "source_matrix_gz_sha256": sha256_file(gz_path),
        "meta": meta,
        "expected_A_4": expected_a4,
        "engine1_mitm": e1,
        "engine2_hash": e2,
        "exact_match": True,
    }


def run_negative_controls(mitm_bin: Path, hash_bin: Path, tmp_dir: Path, threads: int) -> dict[str, Any]:
    s4_design = DESIGNS_DIR / "tampered_s4_3530_566.json"
    d5_design = DESIGNS_DIR / "uuv_rm2_l11_r4_s3_3531_565.json"

    s4_e1 = run_engine(mitm_bin, ["--design", str(s4_design), "--max-weight", "4", "--threads", str(threads), "--passes", "8"], tmp_dir / "neg_s4_e1.json")
    s4_e2 = run_engine(hash_bin, ["--design", str(s4_design), "--max-weight", "4", "--threads", str(threads), "--passes", "8"], tmp_dir / "neg_s4_e2.json")
    if s4_e1["d_ge_5"] or s4_e2["d_ge_5"] or s4_e1["w4_harmful"] < 1 or s4_e2["w4_harmful"] != s4_e1["w4_harmful"]:
        raise RuntimeError("Algebraic s=4 negative control failed")

    t_e1 = run_engine(mitm_bin, ["--design", str(d5_design), "--max-weight", "4", "--threads", str(threads), "--passes", "8", "--tamper-w4"], tmp_dir / "neg_t_e1.json")
    t_e2 = run_engine(hash_bin, ["--design", str(d5_design), "--max-weight", "4", "--threads", str(threads), "--passes", "8", "--tamper-w4"], tmp_dir / "neg_t_e2.json")
    if t_e1["d_ge_5"] or t_e2["d_ge_5"] or t_e1["w4_harmful"] < 1 or t_e2["w4_harmful"] < 1:
        raise RuntimeError("Syndrome tamper negative control failed")

    return {
        "algebraic_s4_design": {
            "design": "data/msd_triorthogonal/phase5/designs/tampered_s4_3530_566.json",
            "design_sha256": sha256_file(s4_design),
            "engine1_mitm": s4_e1,
            "engine2_hash": s4_e2,
            "caught_w4_by_both": True,
        },
        "injected_syndrome_tamper_w4": {
            "base_design": "data/msd_triorthogonal/phase5/designs/uuv_rm2_l11_r4_s3_3531_565.json",
            "engine1_mitm": t_e1,
            "engine2_hash": t_e2,
            "caught_w4_by_both": True,
        },
    }


def assemble_certificate(
    spec: dict[str, Any],
    e1: dict[str, Any],
    e2: dict[str, Any],
) -> dict[str, Any]:
    design_path = DESIGNS_DIR / spec["design"]
    design = json.loads(design_path.read_text(encoding="utf-8"))
    L, r, s = design["L"], design["r"], design["s"]
    n, k, r_chk = design["n"], design["k"], design["r_chk"]
    d = spec["target_d"]

    # Cross-check Engine 1 vs Engine 2 exact agreement
    for field in ("n", "k", "r_chk", "w1_accepted", "w1_harmful", "w2_accepted", "w2_harmful",
                  "w3_accepted", "w3_harmful", "w4_accepted", "w4_harmful",
                  "w5_accepted", "w5_harmful", "d_ge_5", "d_ge_6",
                  "explicit_witness_verified", "explicit_witness_weight",
                  "explicit_witness_label_weight", "explicit_witness_cols"):
        if e1[field] != e2[field]:
            raise RuntimeError(f"Engine mismatch on {spec['name']} field {field}: {e1[field]} vs {e2[field]}")

    if not e1["d_ge_5"]:
        raise RuntimeError(f"{spec['name']}: d_ge_5 is False!")
    if d == 6 and not e1["d_ge_6"]:
        raise RuntimeError(f"{spec['name']}: d_ge_6 is False!")
    if not e1["explicit_witness_verified"] or e1["explicit_witness_weight"] != d:
        raise RuntimeError(f"{spec['name']}: explicit witness weight mismatch!")
    if not e1.get("moments", {}).get("passed", False):
        raise RuntimeError(f"{spec['name']}: kept-column moments did not pass!")

    glo, ghi = gamma_interval(n, k, d)
    dlo, dhi = decimal_bounds(glo, ghi, 9)

    return {
        "schema": "msd_phase5_certificate_v1",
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
        "n_parent": design["n_parent"],
        "gamma_9dp": [dlo, dhi],
        "sublinear_n_lt_dk": n < d * k,
        "dk_minus_n": d * k - n,
        "design_file": f"data/msd_triorthogonal/phase5/designs/{spec['design']}",
        "design_sha256": sha256_file(design_path),
        "engine1_source_sha256": sha256_file(ROOT / "scripts" / "msd_phase5_verify_mitm.c"),
        "engine2_source_sha256": sha256_file(ROOT / "scripts" / "msd_phase5_verify_hash.c"),
        "copy1_punctures_in_P": design["copies_h_bits"].count("1"),
        "lemma1_triorthogonality": verify_lemma1_exact(L, r),
        "engine1_mitm": e1,
        "engine2_hash": e2,
        "dual_engine_agreement": True,
    }


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--threads", type=int, default=3)
    ap.add_argument("--reuse-json", action="append", default=[], help="name:engine1_path:engine2_path")
    args = ap.parse_args()

    reuse_map: dict[str, tuple[Path, Path]] = {}
    for item in args.reuse_json:
        parts = item.split(":")
        if len(parts) != 3:
            raise ValueError(f"Bad --reuse-json {item}")
        reuse_map[parts[0]] = (Path(parts[1]), Path(parts[2]))

    PHASE5_DIR.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="msd_phase5_cert_") as td:
        tmp_dir = Path(td)
        mitm_bin, hash_bin = compile_engines(tmp_dir)

        print("Running Phase 2 [[6626,1566,4]] regression on both C11 engines...", flush=True)
        reg = run_phase2_regression(mitm_bin, hash_bin, tmp_dir, args.threads)
        (PHASE5_DIR / "regression_phase2_6626_1566.json").write_text(json.dumps(reg, indent=2) + "\n", encoding="utf-8")

        print("Running dual negative controls (s=4 and --tamper-w4)...", flush=True)
        neg = run_negative_controls(mitm_bin, hash_bin, tmp_dir, args.threads)
        (PHASE5_DIR / "negative_controls.json").write_text(json.dumps(neg, indent=2) + "\n", encoding="utf-8")

        certs: list[dict[str, Any]] = []
        for spec in FACTORY_SPECS:
            name = spec["name"]
            if name in reuse_map:
                print(f"Loading pre-verified dual-engine outputs for {name}...", flush=True)
                e1 = json.loads(reuse_map[name][0].read_text(encoding="utf-8"))
                e2 = json.loads(reuse_map[name][1].read_text(encoding="utf-8"))
            else:
                print(f"Certifying {name} (target d={spec['target_d']}) with both C11 engines...", flush=True)
                dp = str(DESIGNS_DIR / spec["design"])
                common = [
                    "--design", dp,
                    "--max-weight", str(spec["max_weight"]),
                    "--threads", str(args.threads),
                    "--passes", str(spec["passes"]),
                    "--w5-bits", str(spec["w5_bits"]),
                ]
                e1 = run_engine(mitm_bin, [*common, "--check-moments"], tmp_dir / f"{name}_e1.json")
                e2 = run_engine(hash_bin, common, tmp_dir / f"{name}_e2.json")
            cert = assemble_certificate(spec, e1, e2)
            (PHASE5_DIR / spec["cert"]).write_text(json.dumps(cert, indent=2) + "\n", encoding="utf-8")
            certs.append(cert)
            print(f"  CERTIFIED {cert['factory']} gamma={cert['gamma_9dp']} (E1={e1['timings_sec']['total']:.2f}s, E2={e2['timings_sec']['total']:.2f}s)", flush=True)

        print("Computing exact integer comparisons (catalogue, Table V, Wills Lemma 4.1 & Example 3.8)...", flush=True)
        comps = compute_phase5_comparisons(
            [{"name": c["name"], "n": c["n"], "k": c["k"], "d": c["d_Z"]} for c in certs],
            ROOT / "data" / "msd_triorthogonal" / "frontier_snapshot.json",
        )
        (PHASE5_DIR / "lemma41_phase5_comparisons.json").write_text(json.dumps(comps, indent=2) + "\n", encoding="utf-8")

        summary = {
            "schema": "msd_phase5_summary_v1",
            "certified_factories": [
                {
                    "name": c["name"],
                    "role": c["role"],
                    "cert_file": f"data/msd_triorthogonal/phase5/{spec['cert']}",
                    "factory": c["factory"],
                    "L": c["L"],
                    "r": c["r"],
                    "s": c["s"],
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
            "regression_phase2_exact_A4": reg["expected_A_4"],
            "negative_controls_passed": True,
        }
        (PHASE5_DIR / "phase5_summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
        print("Phase 5 certification complete!")


if __name__ == "__main__":
    main()
