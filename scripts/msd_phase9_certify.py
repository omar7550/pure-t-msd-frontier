"""Phase 9 certification pipeline: two exact C11 engines on the pure-T factory ``[[14055, 2329, 8]]``.

The factory is the quadratic (u | u+v) parent on RM(5, 13) and RM(2, 13) punctured once on each point of a
set P of 2,329 points invariant under the hyperplane group C_13 : C_12.  Its base code D (5,863 points, 51
checks) has words of weight 5, 6 and 7, so the Phase 8 bound d_Z >= min(8, d(D)) gives only 5.  Both engines
run in ``--mode two-stage``: stage 1 lists every word of D of weight at most 7 up to the verified group,
stage 2 tests every kept-column vector of weight at most 7 whose fold is one of these words against
G_0 e = 0 on the reconstructed check matrix.

Both engines are compiled with
``-std=c11 -O3 -Wall -Wextra -Werror -DNDEBUG -fsanitize=undefined -fno-sanitize-recover=all -pthread``:
  * Engine 1 ``scripts/msd_phase9_verify_mitm.c`` (row Gauss-Jordan builder, sorted prefix-bucket arrays
    with binary search, second stage by sorted slack tables);
  * Engine 2 ``scripts/msd_phase9_verify_hash.c`` (reverse-order RREF and point-evaluation builders,
    blocked Bloom filters and a reversed-candidate hash table, second stage by literal enumeration).

Steps (each runs both engines, one after the other):
  main                    the factory, weights up to 7, all kept-column moments;
  reg_p8_14094            the Phase 8 design ``[[14094, 2290, 8]]`` replayed by the Phase 9 engines;
  main_tamper_w7          an injected base word of weight 7 with a lift of zero syndrome;
  main_inject_none ... main_inject_PK
                          injected faults of weight 4 with each kind of slack columns (--tamper-w4);
  ctrl_copy0_w5           the same P with every puncture on copy 0, weights up to 5 (a different factory in
                          which the base words of weight 5 lift to harmful vectors of weight 5);
  ctrl_fixed_points_w7    the same P with only the two fixed points punctured on copy 1, weights up to 7
                          (a different factory in which lifts survive with and without a slack column).

Usage:
  uv run python scripts/msd_phase9_certify.py --write [--only STEP ...]
      runs the steps and rewrites the files under data/msd_triorthogonal/phase9/ (steps not selected
      keep the results already stored there);
  uv run python scripts/msd_phase9_certify.py --replay DIR [--only STEP ...]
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
from math import comb
from pathlib import Path
from typing import Any

from qc_lab.msd_uuv import decimal_bounds, gamma_interval

sys.path.insert(0, str(Path(__file__).resolve().parent))
from msd_phase9_lemma41 import compute_phase9_comparisons, gamma_80dp  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
DATA = ROOT / "data" / "msd_triorthogonal"
PHASE9_DIR = DATA / "phase9"
DESIGNS_DIR = PHASE9_DIR / "designs"
ENGINE1_SRC = ROOT / "scripts" / "msd_phase9_verify_mitm.c"
ENGINE2_SRC = ROOT / "scripts" / "msd_phase9_verify_hash.c"
PHASE8_CERT = DATA / "phase8" / "qc-msd-14094-2290-8.json"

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

MAIN_DESIGN = "uuv_rm2_l13_r5_hyper12_c156_s0_14055_2329.json"
COPY0_DESIGN = "control_copy0_14055_2329.json"
FIXED_DESIGN = "control_fixed_points_14055_2329.json"
REG_DESIGN = "regression_p8_14094_2290.json"

SLACK_KINDS = ["none", "P", "PP", "K", "PPP", "PK"]
# Name of each slack kind in the engines' accepted_by_slack record, and its weight s_P + 2 s_K.
SLACK_FIELD = {"none": "none", "P": "one_P", "PP": "two_P", "K": "pair_K", "PPP": "three_P", "PK": "one_P_and_pair_K"}
SLACK_WEIGHT = {"none": 0, "P": 1, "PP": 2, "K": 2, "PPP": 3, "PK": 3}

TWO_STAGE_7 = ["--mode", "two-stage", "--max-weight", "7"]
STEPS: dict[str, dict[str, Any]] = {
    "main": {"design": MAIN_DESIGN, "args": [*TWO_STAGE_7, "--check-moments"]},
    "reg_p8_14094": {"design": REG_DESIGN, "args": [*TWO_STAGE_7, "--check-moments"]},
    "main_tamper_w7": {"design": MAIN_DESIGN, "args": [*TWO_STAGE_7, "--tamper-w7"]},
    **{
        f"main_inject_{kind}": {"design": MAIN_DESIGN, "args": ["--mode", "two-stage", "--max-weight", "4", "--tamper-w4", "--tamper-slack", kind]}
        for kind in SLACK_KINDS
    },
    "ctrl_copy0_w5": {"design": COPY0_DESIGN, "args": ["--mode", "two-stage", "--max-weight", "5"]},
    "ctrl_fixed_points_w7": {"design": FIXED_DESIGN, "args": TWO_STAGE_7},
}
INJECT_STEPS = ["main_tamper_w7"] + [f"main_inject_{kind}" for kind in SLACK_KINDS]
CONTROL_DESIGN_STEPS = ["ctrl_copy0_w5", "ctrl_fixed_points_w7"]

CERT_FILE = "qc-msd-14055-2329-8.json"
REG_FILE = "regression_p8_14094_2290.json"
INJ_FILE = "injected_fault_controls.json"
CTRL_FILE = "control_designs.json"
COMP_FILE = "phase9_comparisons.json"
SUMMARY_FILE = "phase9_summary.json"

FACTORY_META = {"name": "L13_r5_hyper12_c156_s0_k2329", "role": "d8_two_stage_reduction", "target_d": 8}

# Fields that depend on the run (wall time), excluded from every comparison.
VOLATILE_KEYS = {"timings_sec", "elapsed_sec"}

# Fields on which the two engines must agree exactly.
AGREE_TOP = (
    ["schema", "family", "mode", "L", "r", "s", "n", "k", "r_chk", "n_parent", "dim_A", "dim_B", "G1_identity_and_G0_zero_on_punctures"]
    + ["aut_declared", "aut_group_verified", "aut_field_bits", "aut_group_order", "max_kept_orbit_size", "aut_kept_orbits", "base"]
    + ["tamper_w4", "tamper_w7", "tamper_w8", "tamper_slack", "tamper_base_weight", "base_words"]
    + [f"d_ge_{j}" for j in range(5, 10)]
    + ["explicit_witness_verified", "explicit_witness_weight", "explicit_witness_label_weight", "explicit_witness_cols"]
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
AGREE_STAGE2 = [
    "max_total_weight",
    "max_slack_weight",
    "syndrome_bits",
    "kept_copies_of_P",
    "base_points",
    "canonical_words",
    "lifts",
    "accepted",
    "harmful",
    "accepted_by_slack",
    "least_accepted_weight",
    "least_accepted_cols",
    "least_base_word_weight",
    "least_base_word_points",
]
AGREE_MOMENTS = ["passed", "rows", "singles_checked", "singles_bad", "pairs_checked", "pairs_bad", "triples_checked", "triples_bad", "triples_exhaustive"]

# Phase 8 certificate field -> Phase 9 engine field, for the regression on the Phase 8 design.  In Phase 8
# the counts w{j}_accepted and w{j}_harmful of the base search both count words of the base code; Phase 9
# reports them as base_words[j - 1].
PHASE8_SAME_NAME = (
    ["n", "k", "r_chk", "L", "r", "s", "n_parent", "dim_A", "dim_B", "aut_declared", "aut_group_verified", "aut_field_bits", "aut_group_order"]
    + ["max_kept_orbit_size", "aut_kept_orbits"]
    + [f"d_ge_{j}" for j in range(5, 10)]
    + ["explicit_witness_verified", "explicit_witness_weight", "explicit_witness_label_weight", "explicit_witness_cols"]
)
PHASE8_BASE_FIELDS = [
    "n_base",
    "delta",
    "n_P",
    "rank_A_on_P",
    "hyp_rank_A_on_P_full",
    "double_punctures",
    "hyp_no_double_punctures",
    "fold_rows_checked",
    "fold_rows_in_G0_rowspace",
    "bperp_dim_B",
    "bperp_points",
    "bperp_generators_verified",
    "bperp_orbit_chain",
    "bperp_lookups",
    "bperp_zero_sum_sets_weight_le_7",
    "bperp_weight8_flat_verified",
    "bperp_distance",
    "aut_group_verified",
    "aut_group_order",
    "max_orbit_size",
    "orbits",
    "hypotheses_verified",
]
PHASE8_SEARCH_FIELDS = AGREE_SEARCH
PHASE8_MOMENT_FIELDS = AGREE_MOMENTS


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def strip_volatile(obj: Any) -> Any:
    if isinstance(obj, dict):
        return {k: strip_volatile(v) for k, v in obj.items() if k not in VOLATILE_KEYS}
    if isinstance(obj, list):
        return [strip_volatile(v) for v in obj]
    return obj


def compile_engines(build_dir: Path) -> tuple[Path, Path]:
    e1 = build_dir / "msd_phase9_verify_mitm"
    e2 = build_dir / "msd_phase9_verify_hash"
    subprocess.run(["gcc", *CFLAGS, str(ENGINE1_SRC), "-o", str(e1)], check=True)
    subprocess.run(["gcc", *CFLAGS, str(ENGINE2_SRC), "-o", str(e2)], check=True)
    return e1, e2


def lemma1_exact(L: int, r: int) -> dict[str, Any]:
    """Exact condition under which every single, pair and triple moment of the (u | u+v) parent is even.

    A monomial of degree e < L takes the value 1 at 2^(L - e) points, an even number.  Every product of at
    most three rows restricted to one copy is a sum of monomials of degree at most max(2r + 2, r + 4, 6)
    (copy 1), and the copy-0 part of a product without a (0 | b) factor is repeated on copy 1.
    """
    max_deg = max(2 * r + 2, r + 4, 6)
    if not max_deg < L:
        raise ValueError(f"triorthogonality condition violated: degree bound {max_deg} is not below L = {L}")
    if not all((1 << (L - e)) % 2 == 0 for e in range(max_deg + 1)):
        raise RuntimeError("a monomial of degree below L has an odd number of ones")
    return {"family": "uuv_rm2", "L": L, "r": r, "condition": f"2r + 2 = {2 * r + 2} < L = {L}", "max_triple_degree": max_deg, "all_monomials_up_to_max_degree_even": True}


def lifts_per_word(n_p: int, n_base: int, w: int, slack: int) -> int:
    """Number of kept-column vectors of weight at most w + slack whose fold is a given base word of weight w.

    2^w copy choices, times the placements of s_P kept copies of points of P and s_K further base points on
    both copies with s_P + 2 s_K <= slack.
    """
    placements = sum(comb(n_p, a) * comb(n_base - w, b) for b in range(slack // 2 + 1) for a in range(slack - 2 * b + 1))
    return (1 << w) * placements


def expected_lifts(e: dict[str, Any]) -> list[int]:
    st = e["stage2"]
    top = st["max_total_weight"]
    return [st["canonical_words"][w - 1] * lifts_per_word(st["kept_copies_of_P"], st["base_points"], w, top - w) if w <= top else 0 for w in range(1, 8)]


def check_agreement(e1: dict[str, Any], e2: dict[str, Any]) -> None:
    for key in AGREE_TOP:
        if key not in e1 or key not in e2:
            raise RuntimeError(f"engine output lacks {key!r}")
        if e1[key] != e2[key]:
            raise RuntimeError(f"dual-engine mismatch on {key}: {e1[key]!r} vs {e2[key]!r}")
    for key in AGREE_SEARCH:
        if e1["search"][key] != e2["search"][key]:
            raise RuntimeError(f"dual-engine mismatch on search.{key}: {e1['search'][key]!r} vs {e2['search'][key]!r}")
    for key in AGREE_STAGE2:
        if e1["stage2"][key] != e2["stage2"][key]:
            raise RuntimeError(f"dual-engine mismatch on stage2.{key}: {e1['stage2'][key]!r} vs {e2['stage2'][key]!r}")
    if (e1["moments"] is None) != (e2["moments"] is None):
        raise RuntimeError("only one engine reported moments")
    if e1["moments"] is not None:
        for key in AGREE_MOMENTS:
            if e1["moments"][key] != e2["moments"][key]:
                raise RuntimeError(f"dual-engine mismatch on moments.{key}")
    if e1["engine"] != "msd_phase9_verify_mitm" or e2["engine"] != "msd_phase9_verify_hash":
        raise RuntimeError("unexpected engine names")
    for e in (e1, e2):  # the lifts examined are all the lifts that exist
        if e["stage2"]["lifts"] != expected_lifts(e):
            raise RuntimeError("the number of lifts examined differs from the number of lifts that exist")
        st = e["stage2"]
        if sum(st["accepted"]) != sum(st["accepted_by_slack"].values()):
            raise RuntimeError("accepted lifts by weight and by slack kind do not add up to the same total")


def check_hypotheses(step: str, e: dict[str, Any]) -> None:
    b = e["base"]
    if not (e["mode"] == "two-stage" and b["hypotheses_verified"] and b["hyp_rank_A_on_P_full"] and b["hyp_no_double_punctures"]):
        raise RuntimeError(f"{step}: hypotheses of the two-stage reduction not verified")
    if not (b["bperp_distance"] == 8 and b["bperp_zero_sum_sets_weight_le_7"] == 0 and b["bperp_weight8_flat_verified"]):
        raise RuntimeError(f"{step}: d(RM(2,13)^perp) = 8 not verified")
    if not (b["fold_rows_in_G0_rowspace"] and b["fold_rows_checked"] == b["delta"]):
        raise RuntimeError(f"{step}: folded base checks not verified")
    if not (b["slack_columns_equivalent_to_RM2_points"] and b["slack_rank_RM2_points"] == b["slack_rank_columns"] == b["slack_rank_joint"] == e["dim_B"]):
        raise RuntimeError(f"{step}: slack columns are not an injective linear image of the RM(2, L) evaluation vectors")
    if not (e["aut_group_verified"] and e["aut_group_order"] == 156 and b["aut_group_verified"] and b["aut_group_order"] == 156):
        raise RuntimeError(f"{step}: automorphism group not verified")


def check_d8(step: str, e: dict[str, Any]) -> None:
    """Acceptance conditions for a certified distance 8, applied to each engine's output."""
    check_hypotheses(step, e)
    st, s1 = e["stage2"], e["search"]
    if s1["weights_searched_max"] != 7 or st["max_total_weight"] != 7 or s1["code"] != "base_code_D" or not s1["orbit_reduced"]:
        raise RuntimeError(f"{step}: the search did not cover weights 1 to 7 of the base code")
    if s1["table_items"] != s1["table_items_expected"] or s1["queries"] != s1["queries_expected"]:
        raise RuntimeError(f"{step}: enumeration totals differ from the binomial totals")
    if any(st["accepted"]) or any(st["harmful"]) or st["least_accepted_weight"] != 0:
        raise RuntimeError(f"{step}: a kept-column vector of weight below 8 with G_0 e = 0 was found")
    if st["canonical_words"][4:] != e["base_words"][4:] or any(c > b for c, b in zip(st["canonical_words"][:4], e["base_words"][:4])):
        raise RuntimeError(f"{step}: stage 2 did not lift the canonical base words of stage 1")
    if not (e["d_ge_8"] and not e["d_ge_9"]):
        raise RuntimeError(f"{step}: d >= 8 was not established")
    if not e["explicit_witness_verified"] or e["explicit_witness_weight"] != 8:
        raise RuntimeError(f"{step}: no verified harmful witness of weight 8")
    mom = e["moments"]
    rows = e["k"] + e["r_chk"]
    if not mom or not mom["passed"] or not mom["triples_exhaustive"] or mom["rows"] != rows:
        raise RuntimeError(f"{step}: kept-column moments failed")
    if (mom["singles_checked"], mom["pairs_checked"], mom["triples_checked"]) != (rows, comb(rows, 2), comb(rows, 3)):
        raise RuntimeError(f"{step}: kept-column moments are not exhaustive")


def check_injection(step: str, e1: dict[str, Any], e2: dict[str, Any]) -> dict[str, Any]:
    """The injected fault must be reported by both engines: its base word in stage 1, its two lifts in stage 2.

    Replacing syndromes can create further zero-syndrome sets (through words that contain the replaced
    column); these are reported, not forbidden, and the engines must agree on every count.
    """
    tw = 7 if step == "main_tamper_w7" else 4
    kind = STEPS[step]["args"][STEPS[step]["args"].index("--tamper-slack") + 1] if "--tamper-slack" in STEPS[step]["args"] else "none"
    bw = tw - SLACK_WEIGHT[kind]
    for e in (e1, e2):
        st = e["stage2"]
        if not e[f"tamper_w{tw}"] or e["tamper_slack"] != kind or e["tamper_base_weight"] != bw:
            raise RuntimeError(f"{step}: tamper options not echoed")
        if e["base_words"][bw - 1] < 1 or st["canonical_words"][bw - 1] < 1:
            raise RuntimeError(f"{step}: the injected base word of weight {bw} was not listed")
        if st["accepted"][tw - 1] < 2 or st["accepted_by_slack"][SLACK_FIELD[kind]] < 2 or e[f"d_ge_{max(tw + 1, 5)}"]:
            raise RuntimeError(f"{step}: the injected fault of weight {tw} was not caught")
        if e["explicit_witness_verified"]:
            raise RuntimeError(f"{step}: a tampered run must not report a verified witness")
    st = e1["stage2"]
    return {
        "injected_fault_weight": tw,
        "injected_slack_kind": kind,
        "injected_base_word_weight": bw,
        "rejected_d_ge": max(tw + 1, 5),
        "base_words_by_weight": e1["base_words"],
        "accepted_lifts_by_weight": st["accepted"],
        "accepted_lifts_by_slack_kind": st["accepted_by_slack"],
        "only_the_injected_fault": st["accepted"] == [2 if w == tw else 0 for w in range(1, 8)] and sum(st["accepted_by_slack"].values()) == 2,
        "rejected_by_both": True,
    }


def check_control_design(step: str, e1: dict[str, Any], e2: dict[str, Any]) -> dict[str, Any]:
    """A control design is an untampered factory with the same P and other copy bits: lifts must survive."""
    for e in (e1, e2):
        check_hypotheses(step, e)
        st = e["stage2"]
        if not any(st["accepted"]) or st["accepted"] != st["harmful"] or st["least_accepted_weight"] < 1 or e["d_ge_8"]:
            raise RuntimeError(f"{step}: no harmful lift was reported for the control design")
        if e["tamper_w4"] or e["tamper_w7"]:
            raise RuntimeError(f"{step}: a control design is run without tampering")
    st = e1["stage2"]
    first = st["least_accepted_weight"]
    return {
        "weights_examined_up_to": st["max_total_weight"],
        "base_words_by_weight": e1["base_words"],
        "canonical_words_lifted_by_weight": st["canonical_words"],
        "accepted_lifts_by_weight": st["accepted"],
        "harmful_lifts_by_weight": st["harmful"],
        "accepted_lifts_by_slack_kind": st["accepted_by_slack"],
        "least_harmful_weight": first,
        "least_harmful_cols": st["least_accepted_cols"],
        "d_Z_upper_bound_from_the_least_harmful_lift": first,
        "d_ge_flags": {f"d_ge_{j}": e1[f"d_ge_{j}"] for j in range(5, 10)},
        "caught_by_both": True,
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
    if step in ("main", "reg_p8_14094"):
        check_d8(step, e1)
        check_d8(step, e2)
    return {"engine1_mitm": e1, "engine2_hash": e2}


def section_header(step: str) -> dict[str, Any]:
    spec = STEPS[step]
    return {
        "step": step,
        "design_file": f"data/msd_triorthogonal/phase9/designs/{spec['design']}",
        "design_sha256": sha256_file(DESIGNS_DIR / spec["design"]),
        "engine_args": spec["args"],
        "engine1_source_sha256": sha256_file(ENGINE1_SRC),
        "engine2_source_sha256": sha256_file(ENGINE2_SRC),
        "compiler_flags": CFLAGS,
    }


def build_certificate(res: dict[str, Any]) -> dict[str, Any]:
    e1 = res["engine1_mitm"]
    design = json.loads((DESIGNS_DIR / MAIN_DESIGN).read_text(encoding="utf-8"))
    n, k, d = e1["n"], e1["k"], FACTORY_META["target_d"]
    if (n, k) != (design["n"], design["k"]) or d != design["target_d"]:
        raise RuntimeError("engine parameters differ from the design file")
    glo, ghi = gamma_interval(n, k, d, terms=120)
    b, st = e1["base"], e1["stage2"]
    return {
        "schema": "msd_phase9_certificate_v1",
        "name": FACTORY_META["name"],
        "role": FACTORY_META["role"],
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
        "gamma_9dp": list(decimal_bounds(glo, ghi, 9)),
        "gamma_80dp": gamma_80dp(n, k, d),
        "sublinear_n_lt_dk": n < d * k,
        "dk_minus_n": d * k - n,
        **section_header("main"),
        "lemma1_triorthogonality": lemma1_exact(e1["L"], e1["r"]),
        "two_stage_reduction": {
            "statement": "every kept-column vector e of weight at most 7 with G_0 e = 0 folds on the points outside P to a word of the base code D; every such e is examined",
            "n_base": b["n_base"],
            "delta_A0": b["delta"],
            "rank_A_on_P": b["rank_A_on_P"],
            "n_P": b["n_P"],
            "double_punctures": b["double_punctures"],
            "d_B_perp": b["bperp_distance"],
            "base_words_by_weight": e1["base_words"],
            "base_words_weights_1_to_4": "all words",
            "base_words_weights_5_to_7": "canonical words (one or more per orbit of the verified group)",
            "base_code_minimum_weight": next((w for w in range(1, 8) if e1["base_words"][w - 1]), None),
            "canonical_words_lifted_by_weight": st["canonical_words"],
            "lifts_examined_by_base_weight": st["lifts"],
            "lifts_examined_total": sum(st["lifts"]),
            "lifts_per_canonical_word_by_base_weight": {str(w): lifts_per_word(st["kept_copies_of_P"], st["base_points"], w, 7 - w) for w in range(7 - st["max_slack_weight"], 8)},
            "lifts_with_zero_syndrome": sum(st["accepted"]),
            "d_Z_lower_bound": 8,
            "explicit_weight8_witness_on_factory": True,
            "copies_h_bits_copy1_count": design["copies_h_bits"].count("1"),
            "copy_rule": design["copy_rule"],
        },
        "engine1_mitm": e1,
        "engine2_hash": res["engine2_hash"],
        "dual_engine_agreement": True,
    }


def build_regression(res: dict[str, Any]) -> dict[str, Any]:
    p8 = json.loads(PHASE8_CERT.read_text(encoding="utf-8"))
    design_sha = sha256_file(DESIGNS_DIR / REG_DESIGN)
    mismatches = []
    for eng in ("engine1_mitm", "engine2_hash"):
        new, old = res[eng], p8[eng]
        for key in PHASE8_SAME_NAME:
            if new[key] != old[key]:
                mismatches.append(f"{eng}.{key}")
        for key in PHASE8_BASE_FIELDS:
            if new["base"][key] != old["base"][key]:
                mismatches.append(f"{eng}.base.{key}")
        for key in PHASE8_SEARCH_FIELDS:
            if new["search"][key] != old["search"][key]:
                mismatches.append(f"{eng}.search.{key}")
        for key in PHASE8_MOMENT_FIELDS:
            if new["moments"][key] != old["moments"][key]:
                mismatches.append(f"{eng}.moments.{key}")
        for w in range(1, 8):  # base words: Phase 8 w{j}_accepted and w{j}_harmful, Phase 9 base_words[j - 1]
            if not (new["base_words"][w - 1] == old[f"w{w}_accepted"] == old[f"w{w}_harmful"]):
                mismatches.append(f"{eng}.base_words[{w}]")
        if any(new["stage2"]["canonical_words"]) or any(new["stage2"]["lifts"]) or any(new["stage2"]["accepted"]):
            mismatches.append(f"{eng}.stage2 is not empty")
    if design_sha != p8["design_sha256"]:
        mismatches.append("design_sha256")
    if mismatches:
        raise RuntimeError(f"Phase 8 regression mismatch: {mismatches}")
    per_engine = len(PHASE8_SAME_NAME) + len(PHASE8_BASE_FIELDS) + len(PHASE8_SEARCH_FIELDS) + len(PHASE8_MOMENT_FIELDS) + 7
    return {
        "schema": "msd_phase9_regression_v1",
        **section_header("reg_p8_14094"),
        "phase8_certificate": "data/msd_triorthogonal/phase8/qc-msd-14094-2290-8.json",
        "phase8_certificate_sha256": sha256_file(PHASE8_CERT),
        "design_sha256_equals_phase8_design_sha256": True,
        "fields_compared_by_name": PHASE8_SAME_NAME,
        "base_fields_compared": PHASE8_BASE_FIELDS,
        "search_fields_compared": PHASE8_SEARCH_FIELDS,
        "moment_fields_compared": PHASE8_MOMENT_FIELDS,
        "base_word_counts_compared": "base_words[j - 1] of each Phase 9 engine with w{j}_accepted and w{j}_harmful of the same Phase 8 engine, j = 1..7",
        "fields_compared_per_engine": per_engine,
        "stage2_empty": True,
        "matches_phase8_certificate": True,
        "engine1_mitm": res["engine1_mitm"],
        "engine2_hash": res["engine2_hash"],
        "dual_engine_agreement": True,
    }


def build_section_file(schema: str, steps: list[str], results: dict[str, dict[str, Any]], checker: Any) -> dict[str, Any]:
    out: dict[str, Any] = {"schema": schema, "controls": {}}
    for step in steps:
        if step not in results:
            continue
        res = results[step]
        out["controls"][step] = {
            **section_header(step),
            **checker(step, res["engine1_mitm"], res["engine2_hash"]),
            "engine1_mitm": res["engine1_mitm"],
            "engine2_hash": res["engine2_hash"],
            "dual_engine_agreement": True,
        }
    return out


def load_stored(directory: Path) -> dict[str, dict[str, Any]]:
    """Engine results per step, read back from the result files in ``directory``."""
    out: dict[str, dict[str, Any]] = {}
    for step, name in (("main", CERT_FILE), ("reg_p8_14094", REG_FILE)):
        p = directory / name
        if p.exists():
            c = json.loads(p.read_text(encoding="utf-8"))
            out[step] = {"engine1_mitm": c["engine1_mitm"], "engine2_hash": c["engine2_hash"]}
    for name in (INJ_FILE, CTRL_FILE):
        p = directory / name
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
    if "main" in results:
        dump(directory / CERT_FILE, build_certificate(results["main"]))
        e1 = results["main"]["engine1_mitm"]
        dump(directory / COMP_FILE, compute_phase9_comparisons({"name": FACTORY_META["name"], "n": e1["n"], "k": e1["k"], "d": FACTORY_META["target_d"]}, DATA / "frontier_snapshot.json"))
    if "reg_p8_14094" in results:
        dump(directory / REG_FILE, build_regression(results["reg_p8_14094"]))
    if any(step in results for step in INJECT_STEPS):
        dump(directory / INJ_FILE, build_section_file("msd_phase9_injected_fault_controls_v1", INJECT_STEPS, results, check_injection))
    if any(step in results for step in CONTROL_DESIGN_STEPS):
        dump(directory / CTRL_FILE, build_section_file("msd_phase9_control_designs_v1", CONTROL_DESIGN_STEPS, results, check_control_design))
    summary: dict[str, Any] = {
        "schema": "msd_phase9_summary_v1",
        "compiler_flags": CFLAGS,
        "engine1_source": "scripts/msd_phase9_verify_mitm.c",
        "engine1_source_sha256": sha256_file(ENGINE1_SRC),
        "engine2_source": "scripts/msd_phase9_verify_hash.c",
        "engine2_source_sha256": sha256_file(ENGINE2_SRC),
        "steps_present": [s for s in STEPS if s in results],
        "steps_missing": [s for s in STEPS if s not in results],
        "certified_factories": [],
        "step_seconds": {s: {"engine1_mitm": results[s]["engine1_mitm"]["timings_sec"]["total"], "engine2_hash": results[s]["engine2_hash"]["timings_sec"]["total"]} for s in STEPS if s in results},
        "regression_file": f"data/msd_triorthogonal/phase9/{REG_FILE}",
        "injected_fault_controls_file": f"data/msd_triorthogonal/phase9/{INJ_FILE}",
        "control_designs_file": f"data/msd_triorthogonal/phase9/{CTRL_FILE}",
        "comparisons_file": f"data/msd_triorthogonal/phase9/{COMP_FILE}",
        "prior_art_pin_file": "data/msd_triorthogonal/phase9/prior_art_pin.json",
    }
    if "main" in results:
        cert = json.loads((directory / CERT_FILE).read_text(encoding="utf-8"))
        summary["certified_factories"].append(
            {
                "step": "main",
                "name": cert["name"],
                "role": cert["role"],
                "factory": cert["factory"],
                "cert_file": f"data/msd_triorthogonal/phase9/{CERT_FILE}",
                "cert_sha256": sha256_file(directory / CERT_FILE),
                "design_file": cert["design_file"],
                "design_sha256": cert["design_sha256"],
                "gamma_9dp": cert["gamma_9dp"],
                "gamma_80dp": cert["gamma_80dp"],
            }
        )
    dump(directory / SUMMARY_FILE, summary)


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    grp = ap.add_mutually_exclusive_group(required=True)
    grp.add_argument("--write", action="store_true", help="run the steps and rewrite data/msd_triorthogonal/phase9/")
    grp.add_argument("--replay", type=Path, metavar="DIR", help="run the steps into DIR and compare with the stored files")
    ap.add_argument("--only", action="append", choices=list(STEPS), help="restrict to these steps (repeatable)")
    ap.add_argument("--threads", type=int, default=3)
    ap.add_argument("--progress", action="store_true", help="let the engines print progress lines on stderr")
    args = ap.parse_args()
    if not 1 <= args.threads <= 3:
        raise SystemExit("polite CPU policy: 1 <= threads <= 3")
    steps = args.only or list(STEPS)

    with tempfile.TemporaryDirectory(prefix="msd_phase9_build_") as td:
        tmp = Path(td)
        e1_bin, e2_bin = compile_engines(tmp)
        fresh: dict[str, dict[str, Any]] = {}
        for step in steps:
            fresh[step] = run_step(step, e1_bin, e2_bin, args.threads, tmp, args.progress)
            if args.write:  # keep finished steps even if a later one fails
                results = load_stored(PHASE9_DIR)
                results.update(fresh)
                assemble(PHASE9_DIR, results)

    if args.write:
        print(f"OK: wrote results for {', '.join(steps)}")
        return

    assemble(args.replay, fresh)
    stored = load_stored(PHASE9_DIR)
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
