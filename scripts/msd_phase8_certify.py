"""Phase 8 certification pipeline: two exact C11 engines on two pure-T magic-state factories.

Factories:
  * ``[[14094, 2290, 8]]``: quadratic (u | u+v) parent on RM(5, 13) and RM(2, 13), puncture set invariant
    under the hyperplane group C_13 : C_12, certified through the Base-Code Reduction (engines in
    ``--mode base``): every hypothesis of the reduction is checked on reconstructed matrices and the
    base code D of length 5,902 is shown to have no nonzero codeword of weight <= 7.
  * ``[[976, 48, 9]]``: RM(3, 10) punctured on 48 points, certified by a direct exhaustive search of
    weights 1..8 on the factory (engines in ``--mode direct``).

Both engines are compiled with
``-std=c11 -O3 -Wall -Wextra -Werror -DNDEBUG -fsanitize=undefined -fno-sanitize-recover=all -pthread``:
  * Engine 1 ``scripts/msd_phase8_verify_mitm.c`` (row Gauss-Jordan builder, sorted prefix-bucket arrays
    with binary search);
  * Engine 2 ``scripts/msd_phase8_verify_hash.c`` (reverse-order RREF and point-evaluation builders,
    blocked Bloom filters and a reversed-candidate open-addressing hash table).

Steps (each runs both engines, one after the other):
  l13_main, cap7_main, reg_p7_3544 (the Phase 7 ``[[3544, 552, 8]]`` design replayed by the Phase 8
  engines), l13_tamper_w4, l13_tamper_w7, cap7_tamper_w4, cap7_tamper_w8.

Usage:
  uv run python scripts/msd_phase8_certify.py --write [--only STEP ...]
      runs the steps and rewrites the files under data/msd_triorthogonal/phase8/ (steps not selected
      keep the results already stored there);
  uv run python scripts/msd_phase8_certify.py --replay DIR [--only STEP ...]
      runs the steps again, writes their results into DIR and compares every deterministic field with
      the stored files; nothing under data/ is modified.  Exit status 1 on any difference.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import subprocess
import sys
import tempfile
from fractions import Fraction
from math import comb
from pathlib import Path
from typing import Any

from qc_lab.msd_uuv import decimal_bounds, gamma_interval

sys.path.insert(0, str(Path(__file__).resolve().parent))
from msd_phase8_lemma41 import compute_phase8_comparisons  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
DATA = ROOT / "data" / "msd_triorthogonal"
PHASE8_DIR = DATA / "phase8"
DESIGNS_DIR = PHASE8_DIR / "designs"
ENGINE1_SRC = ROOT / "scripts" / "msd_phase8_verify_mitm.c"
ENGINE2_SRC = ROOT / "scripts" / "msd_phase8_verify_hash.c"
PHASE7_CERT = DATA / "phase7" / "qc-msd-3544-552-8.json"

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

L13_DESIGN = "uuv_rm2_l13_r5_hyper12_c156_s0_14094_2290.json"
CAP_DESIGN = "punctured_rm3_l10_cap7_976_48.json"
REG_DESIGN = "regression_phase7_3544_552.json"

STEPS: dict[str, dict[str, Any]] = {
    "l13_main": {"design": L13_DESIGN, "args": ["--mode", "base", "--max-weight", "7", "--check-moments"]},
    "cap7_main": {"design": CAP_DESIGN, "args": ["--mode", "direct", "--max-weight", "8", "--check-moments"]},
    "reg_p7_3544": {"design": REG_DESIGN, "args": ["--mode", "direct", "--max-weight", "7", "--check-moments"]},
    "l13_tamper_w4": {"design": L13_DESIGN, "args": ["--mode", "base", "--max-weight", "4", "--tamper-w4"]},
    "l13_tamper_w7": {"design": L13_DESIGN, "args": ["--mode", "base", "--max-weight", "7", "--tamper-w7", "--count-all"]},
    "cap7_tamper_w4": {"design": CAP_DESIGN, "args": ["--mode", "direct", "--max-weight", "4", "--tamper-w4"]},
    "cap7_tamper_w8": {"design": CAP_DESIGN, "args": ["--mode", "direct", "--max-weight", "8", "--tamper-w8", "--count-all"]},
}
TAMPER_STEPS = ["l13_tamper_w4", "l13_tamper_w7", "cap7_tamper_w4", "cap7_tamper_w8"]

CERT_FILES = {"l13_main": "qc-msd-14094-2290-8.json", "cap7_main": "qc-msd-976-48-9.json"}
REG_FILE = "regression_phase7_3544_552.json"
NEG_FILE = "negative_controls.json"
COMP_FILE = "phase8_comparisons.json"
SUMMARY_FILE = "phase8_summary.json"

FACTORY_META: dict[str, dict[str, Any]] = {
    "l13_main": {
        "name": "L13_r5_hyper12_c156_s0_k2290",
        "role": "d8_base_code_reduction",
        "target_d": 8,
        "n_cap": None,
    },
    "cap7_main": {
        "name": "RM3_10_cap7_k48",
        "role": "d9_direct_n_le_1000",
        "target_d": 9,
        "n_cap": 1000,
    },
}

# Fields that depend on the run (wall time, thread scheduling), excluded from every comparison.
VOLATILE_KEYS = {"timings_sec", "elapsed_sec", "first_harmful_cols"}

# Fields on which the two engines must agree exactly.
AGREE_TOP = (
    ["schema", "family", "mode", "L", "r", "s", "n", "k", "r_chk", "n_parent", "dim_A", "dim_B", "G1_identity_and_G0_zero_on_punctures"]
    + ["aut_declared", "aut_group_verified", "aut_field_bits", "aut_group_order", "max_kept_orbit_size", "aut_kept_orbits", "base"]
    + ["tamper_w4", "tamper_w7", "tamper_w8"]
    + [f"w{w}_{kind}" for w in range(1, 9) for kind in ("accepted", "harmful")]
    + [f"d_ge_{j}" for j in range(5, 10)]
    + ["first_harmful_weight", "explicit_witness_verified", "explicit_witness_weight", "explicit_witness_label_weight", "explicit_witness_cols"]
)
AGREE_SEARCH = [
    "code",
    "columns",
    "syndrome_bits",
    "orbit_reduced",
    "anchors",
    "max_weight_requested",
    "weights_searched_max",
    "counts_w1_to_w4",
    "counts_w5_up",
    "anchored_ran",
    "table_set_size",
    "table_items",
    "table_items_expected",
    "queries",
    "queries_expected",
]
AGREE_MOMENTS = ["passed", "rows", "singles_checked", "singles_bad", "pairs_checked", "pairs_bad", "triples_checked", "triples_bad", "triples_exhaustive"]

# Fields of the Phase 7 certificate that the Phase 8 engines must reproduce on the same design.
PHASE7_SHARED = (
    ["n", "k", "r_chk", "L", "r", "s", "aut_group_verified", "aut_field_bits", "aut_group_order", "max_kept_orbit_size", "aut_kept_orbits"]
    + [f"w{w}_{kind}" for w in range(1, 8) for kind in ("accepted", "harmful")]
    + [f"d_ge_{j}" for j in range(5, 9)]
    + ["explicit_witness_verified", "explicit_witness_weight", "explicit_witness_label_weight", "explicit_witness_cols"]
)
PHASE7_SHARED_MOMENTS = ["passed", "singles_checked", "singles_bad", "pairs_checked", "pairs_bad", "triples_checked", "triples_bad", "triples_exhaustive"]


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def strip_volatile(obj: Any) -> Any:
    if isinstance(obj, dict):
        return {k: strip_volatile(v) for k, v in obj.items() if k not in VOLATILE_KEYS}
    if isinstance(obj, list):
        return [strip_volatile(v) for v in obj]
    return obj


def compile_engines(build_dir: Path) -> tuple[Path, Path]:
    e1 = build_dir / "msd_phase8_verify_mitm"
    e2 = build_dir / "msd_phase8_verify_hash"
    subprocess.run(["gcc", *CFLAGS, str(ENGINE1_SRC), "-o", str(e1)], check=True)
    subprocess.run(["gcc", *CFLAGS, str(ENGINE2_SRC), "-o", str(e2)], check=True)
    return e1, e2


def lemma1_exact(family: str, L: int, r: int) -> dict[str, Any]:
    """Exact condition under which every single, pair and triple moment of the parent code is even.

    A monomial of degree e < L takes the value 1 at 2^(L - e) points, an even number.  For the
    (u | u+v) parent every product of at most three rows restricted to one copy is a sum of monomials
    of degree at most max(2r + 2, r + 4, 6) (copy 1) and the copy-0 part of a product without a (0 | b)
    factor is repeated on copy 1; for punctured RM(r, L) the degree is at most 3r.
    """
    max_deg = max(2 * r + 2, r + 4, 6) if family == "uuv_rm2" else 3 * r
    if not max_deg < L:
        raise ValueError(f"triorthogonality condition violated: degree bound {max_deg} is not below L = {L}")
    if not all((1 << (L - e)) % 2 == 0 for e in range(max_deg + 1)):
        raise RuntimeError("a monomial of degree below L has an odd number of ones")
    cond = f"2r + 2 = {2 * r + 2} < L = {L}" if family == "uuv_rm2" else f"3r = {3 * r} < L = {L}"
    return {"family": family, "L": L, "r": r, "condition": cond, "max_triple_degree": max_deg, "all_monomials_up_to_max_degree_even": True}


def check_agreement(e1: dict[str, Any], e2: dict[str, Any]) -> None:
    for key in AGREE_TOP:
        if key not in e1 or key not in e2:
            raise RuntimeError(f"engine output lacks {key!r}")
        if e1[key] != e2[key]:
            raise RuntimeError(f"dual-engine mismatch on {key}: {e1[key]!r} vs {e2[key]!r}")
    for key in AGREE_SEARCH:
        if e1["search"][key] != e2["search"][key]:
            raise RuntimeError(f"dual-engine mismatch on search.{key}: {e1['search'][key]!r} vs {e2['search'][key]!r}")
    if (e1["moments"] is None) != (e2["moments"] is None):
        raise RuntimeError("only one engine reported moments")
    if e1["moments"] is not None:
        for key in AGREE_MOMENTS:
            if e1["moments"][key] != e2["moments"][key]:
                raise RuntimeError(f"dual-engine mismatch on moments.{key}")
    if e1["engine"] != "msd_phase8_verify_mitm" or e2["engine"] != "msd_phase8_verify_hash":
        raise RuntimeError("unexpected engine names")


def check_main(step: str, e: dict[str, Any]) -> None:
    """Acceptance conditions of the two certified factories, applied to each engine's output."""
    d = FACTORY_META[step]["target_d"]
    if any(e[f"w{w}_accepted"] or e[f"w{w}_harmful"] for w in range(1, d)):
        raise RuntimeError(f"{step}: a zero-syndrome set of weight below {d} was found")
    if e["search"]["weights_searched_max"] != d - 1 or not e[f"d_ge_{d}"]:
        raise RuntimeError(f"{step}: d >= {d} was not established")
    if not e["explicit_witness_verified"] or e["explicit_witness_weight"] != d:
        raise RuntimeError(f"{step}: no verified harmful witness of weight {d}")
    mom = e["moments"]
    rows = e["k"] + e["r_chk"]
    if not mom or not mom["passed"] or not mom["triples_exhaustive"] or mom["rows"] != rows:
        raise RuntimeError(f"{step}: kept-column moments failed")
    if (mom["singles_checked"], mom["pairs_checked"], mom["triples_checked"]) != (rows, comb(rows, 2), comb(rows, 3)):
        raise RuntimeError(f"{step}: kept-column moments are not exhaustive")
    st = e["search"]
    if st["table_items"] != st["table_items_expected"] or st["queries"] != st["queries_expected"]:
        raise RuntimeError(f"{step}: enumeration totals differ from the binomial totals")
    if step == "l13_main":
        b = e["base"]
        if not (e["mode"] == "base" and b["hypotheses_verified"] and b["hyp_rank_A_on_P_full"] and b["hyp_no_double_punctures"]):
            raise RuntimeError("l13_main: Base-Code Reduction hypotheses not verified")
        if not (b["bperp_distance"] == 8 and b["bperp_zero_sum_sets_weight_le_7"] == 0 and b["bperp_weight8_flat_verified"]):
            raise RuntimeError("l13_main: d(RM(2,13)^perp) = 8 not verified")
        if not (b["fold_rows_in_G0_rowspace"] and b["fold_rows_checked"] == b["delta"]):
            raise RuntimeError("l13_main: folded base checks not verified")
        if not (e["aut_group_verified"] and e["aut_group_order"] == 156 and b["aut_group_verified"] and b["aut_group_order"] == 156):
            raise RuntimeError("l13_main: automorphism group not verified")
        if e["d_ge_9"]:
            raise RuntimeError("l13_main: the reduction cannot give d >= 9")
    else:
        if e["mode"] != "direct" or e["search"]["orbit_reduced"] or e["search"]["anchors"] != e["n"]:
            raise RuntimeError("cap7_main: expected an unreduced direct search")


def check_tamper(step: str, e1: dict[str, Any], e2: dict[str, Any]) -> dict[str, Any]:
    """The injected weight-w set must be found at weight w by both engines, with equal counts at every weight.

    Replacing a syndrome can also create other zero-syndrome sets (through codewords of the untampered
    code that contain the columns used); these are reported, not forbidden.
    """
    w = int(step.rsplit("_w", 1)[1])
    for e in (e1, e2):
        if not e[f"tamper_w{w}"] or e["search"]["weights_searched_max"] != w or e[f"w{w}_harmful"] < 1 or e[f"d_ge_{w + 1}"]:
            raise RuntimeError(f"{step}: the injected weight-{w} set was not caught at weight {w}")
        if e["explicit_witness_verified"]:
            raise RuntimeError(f"{step}: a tampered run must not report a verified witness")
    counts = {str(v): [e1[f"w{v}_accepted"], e1[f"w{v}_harmful"]] for v in range(1, w + 1)}
    if counts != {str(v): [e2[f"w{v}_accepted"], e2[f"w{v}_harmful"]] for v in range(1, w + 1)}:
        raise RuntimeError(f"{step}: the engines disagree on the counts")
    return {
        "injected_weight": w,
        "rejected_d_ge": w + 1,
        "w_harmful_engine1": e1[f"w{w}_harmful"],
        "w_harmful_engine2": e2[f"w{w}_harmful"],
        "counts_accepted_harmful_by_weight": counts,
        "weights_below_injected_with_zero_syndrome_sets": [v for v in range(1, w) if e1[f"w{v}_accepted"]],
        "rejected_by_both": True,
    }


def run_engine(binary: Path, design: Path, args: list[str], threads: int, out_json: Path, progress: bool = False) -> dict[str, Any]:
    cmd = ["nice", "-n", "15", str(binary), "--design", str(design), *args, "--threads", str(threads), "--json-out", str(out_json)]
    if progress:
        cmd.append("--progress")
    subprocess.run(cmd, check=True)
    return json.loads(out_json.read_text(encoding="utf-8"))


def run_step(step: str, e1_bin: Path, e2_bin: Path, threads: int, tmp: Path, progress: bool = False) -> dict[str, Any]:
    spec = STEPS[step]
    design = DESIGNS_DIR / spec["design"]
    print(f"[{step}] engine 1 ...", flush=True)
    e1 = run_engine(e1_bin, design, spec["args"], threads, tmp / f"{step}_e1.json", progress)
    print(f"[{step}] engine 1 done in {e1['timings_sec']['total']:.1f} s; engine 2 ...", flush=True)
    e2 = run_engine(e2_bin, design, spec["args"], threads, tmp / f"{step}_e2.json", progress)
    print(f"[{step}] engine 2 done in {e2['timings_sec']['total']:.1f} s", flush=True)
    check_agreement(e1, e2)
    if step in FACTORY_META:
        check_main(step, e1)
        check_main(step, e2)
    return {"engine1_mitm": e1, "engine2_hash": e2}


def section_header(step: str) -> dict[str, Any]:
    spec = STEPS[step]
    return {
        "step": step,
        "design_file": f"data/msd_triorthogonal/phase8/designs/{spec['design']}",
        "design_sha256": sha256_file(DESIGNS_DIR / spec["design"]),
        "engine_args": spec["args"],
        "engine1_source_sha256": sha256_file(ENGINE1_SRC),
        "engine2_source_sha256": sha256_file(ENGINE2_SRC),
        "compiler_flags": CFLAGS,
    }


def build_certificate(step: str, res: dict[str, Any]) -> dict[str, Any]:
    meta = FACTORY_META[step]
    e1 = res["engine1_mitm"]
    design = json.loads((DESIGNS_DIR / STEPS[step]["design"]).read_text(encoding="utf-8"))
    n, k, d = e1["n"], e1["k"], meta["target_d"]
    if (n, k) != (design["n"], design["k"]) or d != design["target_d"]:
        raise RuntimeError(f"{step}: engine parameters differ from the design file")
    glo, ghi = gamma_interval(n, k, d, terms=120)
    cert: dict[str, Any] = {
        "schema": "msd_phase8_certificate_v1",
        "name": meta["name"],
        "role": meta["role"],
        "factory": f"[[{n},{k},{d}]]",
        "n": n,
        "k": k,
        "d_Z": d,
        "family": e1["family"],
        "mode": e1["mode"],
        "L": e1["L"],
        "r": e1["r"],
        "s": e1["s"],
        "symmetry": design["symmetry"],
        "r_chk": e1["r_chk"],
        "N_rows": k + e1["r_chk"],
        "n_parent": e1["n_parent"],
        "scope_n_cap": meta["n_cap"],
        "gamma_9dp": list(decimal_bounds(glo, ghi, 9)),
        "gamma_below_088": bool(ghi < Fraction(88, 100)),
        "sublinear_n_lt_dk": n < d * k,
        "dk_minus_n": d * k - n,
        **section_header(step),
        "lemma1_triorthogonality": lemma1_exact(e1["family"], e1["L"], e1["r"]),
        "engine1_mitm": e1,
        "engine2_hash": res["engine2_hash"],
        "dual_engine_agreement": True,
    }
    if step == "l13_main":
        b = e1["base"]
        cert["base_code_reduction"] = {
            "bound": "d_Z >= min(d(RM(2, L)^perp), d(D)) for every choice of copy bits",
            "n_base": b["n_base"],
            "delta_A0": b["delta"],
            "rank_A_on_P": b["rank_A_on_P"],
            "n_P": b["n_P"],
            "double_punctures": b["double_punctures"],
            "d_B_perp": b["bperp_distance"],
            "base_code_weights_1_to_7_zero": True,
            "d_Z_lower_bound": 8,
            "explicit_weight8_witness_on_factory": True,
            "copies_h_bits_copy1_count": design["copies_h_bits"].count("1"),
        }
    return cert


def build_regression(res: dict[str, Any]) -> dict[str, Any]:
    p7 = json.loads(PHASE7_CERT.read_text(encoding="utf-8"))
    design_sha = sha256_file(DESIGNS_DIR / REG_DESIGN)
    mismatches = []
    for eng8, eng7 in (("engine1_mitm", "engine1_mitm"), ("engine2_hash", "engine2_hash")):
        for key in PHASE7_SHARED:
            if res[eng8][key] != p7[eng7][key]:
                mismatches.append(f"{eng8}.{key}")
        for key in PHASE7_SHARED_MOMENTS:
            if res[eng8]["moments"][key] != p7["engine1_mitm"]["moments"][key]:
                mismatches.append(f"{eng8}.moments.{key}")
    if design_sha != p7["design_sha256"]:
        mismatches.append("design_sha256")
    if mismatches:
        raise RuntimeError(f"Phase 7 regression mismatch: {mismatches}")
    return {
        "schema": "msd_phase8_regression_v1",
        **section_header("reg_p7_3544"),
        "phase7_certificate": "data/msd_triorthogonal/phase7/qc-msd-3544-552-8.json",
        "phase7_certificate_sha256": sha256_file(PHASE7_CERT),
        "design_sha256_equals_phase7_design_sha256": True,
        "fields_compared_with_phase7_certificate": PHASE7_SHARED,
        "moment_fields_compared_with_phase7_engine1": PHASE7_SHARED_MOMENTS,
        "matches_phase7_certificate": True,
        "engine1_mitm": res["engine1_mitm"],
        "engine2_hash": res["engine2_hash"],
        "dual_engine_agreement": True,
    }


def build_negative_controls(results: dict[str, dict[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {"schema": "msd_phase8_negative_controls_v1", "controls": {}}
    for step in TAMPER_STEPS:
        if step not in results:
            continue
        res = results[step]
        out["controls"][step] = {
            **section_header(step),
            **check_tamper(step, res["engine1_mitm"], res["engine2_hash"]),
            "engine1_mitm": res["engine1_mitm"],
            "engine2_hash": res["engine2_hash"],
            "dual_engine_agreement": True,
        }
    return out


def load_stored(directory: Path) -> dict[str, dict[str, Any]]:
    """Engine results per step, read back from the result files in ``directory``."""
    out: dict[str, dict[str, Any]] = {}
    for step, name in CERT_FILES.items():
        p = directory / name
        if p.exists():
            c = json.loads(p.read_text(encoding="utf-8"))
            out[step] = {"engine1_mitm": c["engine1_mitm"], "engine2_hash": c["engine2_hash"]}
    p = directory / REG_FILE
    if p.exists():
        c = json.loads(p.read_text(encoding="utf-8"))
        out["reg_p7_3544"] = {"engine1_mitm": c["engine1_mitm"], "engine2_hash": c["engine2_hash"]}
    p = directory / NEG_FILE
    if p.exists():
        c = json.loads(p.read_text(encoding="utf-8"))
        for step, sec in c["controls"].items():
            out[step] = {"engine1_mitm": sec["engine1_mitm"], "engine2_hash": sec["engine2_hash"]}
    return out


def dump(path: Path, obj: Any) -> None:
    path.write_text(json.dumps(obj, indent=2) + "\n", encoding="utf-8")


def assemble(directory: Path, results: dict[str, dict[str, Any]]) -> None:
    """Writes every result file whose steps are present in ``results``."""
    directory.mkdir(parents=True, exist_ok=True)
    for step, name in CERT_FILES.items():
        if step in results:
            dump(directory / name, build_certificate(step, results[step]))
    if "reg_p7_3544" in results:
        dump(directory / REG_FILE, build_regression(results["reg_p7_3544"]))
    if any(step in results for step in TAMPER_STEPS):
        dump(directory / NEG_FILE, build_negative_controls(results))
    present = [s for s in FACTORY_META if s in results]
    if present:
        factories = [
            {"name": FACTORY_META[s]["name"], "n": results[s]["engine1_mitm"]["n"], "k": results[s]["engine1_mitm"]["k"], "d": FACTORY_META[s]["target_d"], "n_cap": FACTORY_META[s]["n_cap"]}
            for s in present
        ]
        dump(directory / COMP_FILE, compute_phase8_comparisons(factories, DATA / "frontier_snapshot.json"))
    summary: dict[str, Any] = {
        "schema": "msd_phase8_summary_v1",
        "compiler_flags": CFLAGS,
        "engine1_source": "scripts/msd_phase8_verify_mitm.c",
        "engine1_source_sha256": sha256_file(ENGINE1_SRC),
        "engine2_source": "scripts/msd_phase8_verify_hash.c",
        "engine2_source_sha256": sha256_file(ENGINE2_SRC),
        "steps_present": [s for s in STEPS if s in results],
        "steps_missing": [s for s in STEPS if s not in results],
        "certified_factories": [],
        "step_seconds": {s: {"engine1_mitm": results[s]["engine1_mitm"]["timings_sec"]["total"], "engine2_hash": results[s]["engine2_hash"]["timings_sec"]["total"]} for s in STEPS if s in results},
        "regression_file": f"data/msd_triorthogonal/phase8/{REG_FILE}",
        "negative_controls_file": f"data/msd_triorthogonal/phase8/{NEG_FILE}",
        "comparisons_file": f"data/msd_triorthogonal/phase8/{COMP_FILE}",
        "prior_art_pin_file": "data/msd_triorthogonal/phase8/prior_art_pin.json",
    }
    for step, name in CERT_FILES.items():
        if step not in results:
            continue
        cert = json.loads((directory / name).read_text(encoding="utf-8"))
        summary["certified_factories"].append(
            {
                "step": step,
                "name": cert["name"],
                "role": cert["role"],
                "factory": cert["factory"],
                "cert_file": f"data/msd_triorthogonal/phase8/{name}",
                "cert_sha256": sha256_file(directory / name),
                "design_file": cert["design_file"],
                "design_sha256": cert["design_sha256"],
                "gamma_9dp": cert["gamma_9dp"],
            }
        )
    dump(directory / SUMMARY_FILE, summary)


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    grp = ap.add_mutually_exclusive_group(required=True)
    grp.add_argument("--write", action="store_true", help="run the steps and rewrite data/msd_triorthogonal/phase8/")
    grp.add_argument("--replay", type=Path, metavar="DIR", help="run the steps into DIR and compare with the stored files")
    ap.add_argument("--only", action="append", choices=list(STEPS), help="restrict to these steps (repeatable)")
    ap.add_argument("--threads", type=int, default=3)
    ap.add_argument("--progress", action="store_true", help="let the engines print progress lines on stderr")
    args = ap.parse_args()
    if not 1 <= args.threads <= 3:
        raise SystemExit("polite CPU policy: 1 <= threads <= 3")
    steps = args.only or list(STEPS)

    with tempfile.TemporaryDirectory(prefix="msd_phase8_build_") as td:
        tmp = Path(td)
        e1_bin, e2_bin = compile_engines(tmp)
        fresh = {step: run_step(step, e1_bin, e2_bin, args.threads, tmp, args.progress) for step in steps}

    if args.write:
        results = load_stored(PHASE8_DIR)
        results.update(fresh)
        assemble(PHASE8_DIR, results)
        print(f"OK: wrote results for {', '.join(steps)}")
        return

    assemble(args.replay, fresh)
    stored = load_stored(PHASE8_DIR)
    bad = []
    for step in steps:
        if step not in stored:
            bad.append(f"{step}: no stored result")
        elif strip_volatile(stored[step]) != strip_volatile(fresh[step]):
            bad.append(f"{step}: deterministic fields differ from the stored result")
    if bad:
        print("REPLAY MISMATCH:\n  " + "\n  ".join(bad), file=sys.stderr)
        sys.exit(1)
    print(f"OK: replay of {', '.join(steps)} matches the stored results on every deterministic field")


if __name__ == "__main__":
    main()
