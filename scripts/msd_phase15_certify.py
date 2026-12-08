r"""Phase 15 certification pipeline: two independent exact C11 engines on the pure-T factory ``[[472457, 51831, 16]]``.

The factory comes from the cubic (u | u+v) parent W = {(a, a + b) : a in RM(7, 18), b in RM(3, 18)} on
2N = 524,288 coordinates (L = 18, r = 7, max(2r + 3, r + 6, 9) = 17 < 18), punctured once on each point
of a set P of 51,831 points contained in the common zero set Z = Z(f_0) \cap Z(f_1) \cap Z(f_2)
(53,656 points, 46 orbits under G = C_{73} \rtimes C_{18} of order 1,314 on GF(2^{18})) of three explicit
degree-4 Frobenius-conjugate trace localization polynomials f_0, f_1, f_2 in RM(4, 18).
Because f_i * RM(3, 18) <= rowspace(A_0) for all i in {0, 1, 2} and d(RM(3, 18)^perp) = 16, every base
codeword y in D = A_0^perp of weight <= 15 is supported inside R = Z \ P = orb(1) U orb(177) U orb(179)
(1,825 points, r_R = 1,811 checks, dim(D_R) = 14).  Exhaustive enumeration of all 2^{14} - 1 = 16,383
nonzero codewords of D_R establishes d(D_R) = 28 >= 16, certifying d_Z = 16 with zero Stage 2 lifts and
an explicit weight-16 affine 4-flat witness in P, breaking the gamma < 0.80 barrier at
gamma in [0.797073974, 0.797073975] < 0.798 < 0.80.

Both engines are compiled with
``-std=c11 -pedantic-errors -O3 -Wall -Wextra -Werror -DNDEBUG -fsanitize=undefined -fno-sanitize-recover=all -pthread``:
  * Engine 1 ``scripts/msd_phase15_engine1.c`` (ascending monomials, parallel forward panel-64 8-bit M4RI
    + packed-64 fast Mobius evaluation, fast Mobius f_i eval, parallel forward row-panel RREF, BFS orbits
    + forward greedy S_0, Gray-code exhaustive D_R enumeration up to dim(D_R) <= 24, open-addressing hash
    Stage 2, stripe-parallel chunked forward 8-bit row-packed M4RM M_2/M_3);
  * Engine 2 ``scripts/msd_phase15_engine2.c`` (descending monomials, parallel reverse-order panel-48 6-bit
    Gray-code RREF + chunked direct monomial evaluation via parallel 6-bit Gray-code M4RM, direct
    monomial-sum f_i eval, parallel reverse row-panel RREF + highest-bit D_R extraction with verified-invertible
    check scramble on high-dim uuv_rm2, Union-Find orbits + reverse greedy S_0, reversed-column binary-counter
    D_R enumeration up to dim(D_R) <= 24, binary-search sorted Stage 2, stripe-parallel chunked reversed 9-bit
    Gray-code row-packed M4RM M_2/M_3).

All runtime invariants are enforced via explicit exceptions (zero ``assert`` statements so ``python3 -O``
enforces every check), strict zero-float JSON parsing (rejecting duplicate keys, CRLF, NUL, floats,
and NaN/Infinity on all Phase 15 artifacts and engine outputs), a closed top-level design schema matching
both C11 engines, a unified read-only ``--check`` evidence validator reused before retaining records, and
symlink-safe atomic output writes (validate-before-write).

Usage:
  uv run --python 3.12 python scripts/msd_phase15_certify.py --check [--phase15-dir DIR]
  uv run --python 3.12 python scripts/msd_phase15_certify.py --write [--only STEP ...] [--threads 3]
  uv run --python 3.12 python scripts/msd_phase15_certify.py --replay DIR [--only STEP ...] [--threads 3]
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
from math import comb
from pathlib import Path
from typing import Any

from qc_lab.msd_uuv import decimal_bounds, gamma_interval

sys.path.insert(0, str(Path(__file__).resolve().parent))
from msd_phase15_designs import expected_files as expected_design_files  # noqa: E402
from msd_phase15_lemma41 import compute_phase15_comparisons, gamma_80dp, load_strict_json, strict_json_equal  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
DATA = ROOT / "data" / "msd_triorthogonal"
PHASE15_DIR = DATA / "phase15"
DESIGNS_DIR = PHASE15_DIR / "designs"
ENGINE1_SRC = ROOT / "scripts" / "msd_phase15_engine1.c"
ENGINE2_SRC = ROOT / "scripts" / "msd_phase15_engine2.c"

MAX_STAGE2_SLACK = 3

CFLAGS = [
    "-std=c11",
    "-pedantic-errors",
    "-O3",
    "-Wall",
    "-Wextra",
    "-Werror",
    "-DNDEBUG",
    "-fsanitize=undefined",
    "-fno-sanitize-recover=all",
    "-pthread",
]

MAIN_DESIGN = "uuv_rm3_l18_r7_gf18_c73x18_s0_472457_51831.json"
COPY0_DESIGN = "control_copy0_472457_51831.json"
CTRL_WEAK_DESIGN = "control_weakened_r1786_copy0_472432_51856.json"

SLACK_KINDS = ["none", "P", "PP", "K", "PPP", "PK"]
SLACK_FIELD = {"none": "none", "P": "one_P", "PP": "two_P", "K": "pair_K", "PPP": "three_P", "PK": "one_P_and_pair_K"}
SLACK_WEIGHT = {"none": 0, "P": 1, "PP": 2, "K": 2, "PPP": 3, "PK": 3}

STEPS: dict[str, dict[str, Any]] = {
    "main": {"design": f"data/msd_triorthogonal/phase15/designs/{MAIN_DESIGN}", "args": ["--max-weight", "15", "--check-moments"]},
    **{
        f"main_inject_{kind}": {
            "design": f"data/msd_triorthogonal/phase15/designs/{MAIN_DESIGN}",
            "args": ["--max-weight", "4", "--tamper-w4", "--tamper-slack", kind],
        }
        for kind in SLACK_KINDS
    },
    "ctrl_copy0_w15": {"design": f"data/msd_triorthogonal/phase15/designs/{COPY0_DESIGN}", "args": ["--max-weight", "15"]},
    "ctrl_weakened_r1786_copy0_w4": {
        "design": f"data/msd_triorthogonal/phase15/designs/{CTRL_WEAK_DESIGN}",
        "args": ["--max-weight", "4"],
    },
    "baseline_phase14_w15": {
        "design": "data/msd_triorthogonal/phase14/designs/uuv_rm3_l16_r6_gf16_c5x16_s0_119072_12000.json",
        "args": ["--max-weight", "15"],
    },
    "baseline_phase13_w15": {
        "design": "data/msd_triorthogonal/phase13/designs/uuv_rm3_l16_r6_s4x4_s0_121536_9536.json",
        "args": ["--max-weight", "15"],
    },
    "baseline_phase12_w4": {
        "design": "data/msd_triorthogonal/phase12/designs/uuv_rm2_l15_r6_hyper14_c86_s0_55904_9632.json",
        "args": ["--max-weight", "4"],
    },
}
INJECT_STEPS = [f"main_inject_{kind}" for kind in SLACK_KINDS]
CONTROL_DESIGN_STEPS = [
    "ctrl_copy0_w15",
    "ctrl_weakened_r1786_copy0_w4",
    "baseline_phase14_w15",
    "baseline_phase13_w15",
    "baseline_phase12_w4",
]

CERT_FILE = "qc-msd-472457-51831-16.json"
INJ_FILE = "injected_fault_controls.json"
CTRL_FILE = "control_designs.json"
COMP_FILE = "phase15_comparisons.json"
SUMMARY_FILE = "phase15_summary.json"

FACTORY_META = {"name": "L18_r7_gf18_c73x18_s0_k51831", "role": "d16_sub080_trace_multi_poly_localized_dimDR14", "target_d": 16}

VOLATILE_KEYS = {"timings_ms", "commands"}

AGREE_TOP_BASE = (
    ["schema", "family", "mode", "L", "r", "s", "deg_B", "n", "k", "r_chk", "n_parent", "dim_A", "dim_B"]
    + ["G1_identity_and_G0_zero_on_punctures", "aut_declared", "aut_group_verified", "aut_mode", "aut_group_order"]
    + ["max_kept_orbit_size", "aut_kept_orbits", "base", "tamper_w4", "tamper_slack", "tamper_base_weight"]
    + ["base_words_all_w1_to_w4", "base_words"]
    + ["explicit_witness_verified", "explicit_witness_weight", "explicit_witness_label_weight", "explicit_witness_cols"]
)
AGREE_SEARCH = [
    "code",
    "method",
    "columns",
    "syndrome_bits",
    "dim_dual",
    "orbit_reduced",
    "anchors",
    "max_weight_requested",
    "anchored_ran",
    "table_set_size",
    "table_items",
    "table_items_expected",
    "dr_min_nonzero_weight",
]
AGREE_STAGE2 = [
    "max_total_weight",
    "max_slack_weight",
    "syndrome_bits",
    "kept_copies_of_P",
    "base_points",
    "localized_base_points",
    "canonical_words",
    "unsearched_slack_words",
    "slack_coverage_complete",
    "lifts",
    "accepted",
    "harmful",
    "accepted_by_slack",
    "least_accepted_weight",
    "least_accepted_cols",
    "least_base_word_weight",
    "least_base_word_points",
]
AGREE_MOMENTS = [
    "passed",
    "rows",
    "singles_checked",
    "singles_bad",
    "pairs_checked",
    "pairs_bad",
    "triples_checked",
    "triples_bad",
    "triples_mode",
    "p_anchors",
    "g0_invariance_verified",
    "g1_equivariance_verified",
]


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def strip_volatile(obj: Any) -> Any:
    if isinstance(obj, dict):
        return {k: strip_volatile(v) for k, v in obj.items() if k not in VOLATILE_KEYS}
    if isinstance(obj, list):
        return [strip_volatile(v) for v in obj]
    return obj


def _reject_symlink_path(target: Path) -> None:
    parts = target.parts
    if not parts:
        raise ValueError("empty path")
    cur = Path(parts[0])
    if cur.is_symlink():
        raise ValueError(f"refusing to traverse or write through symlink: {cur}")
    for part in parts[1:]:
        cur = cur / part
        if cur.is_symlink():
            raise ValueError(f"refusing to traverse or write through symlink: {cur}")


_DESIGN_REQ_STR_FIELDS = ("family", "copies_h_bits")
_DESIGN_OPT_STR_FIELDS = ("schema", "symmetry", "copy_rule", "copy_bits_by_orbit_in_listed_order")
_DESIGN_REQ_INT_FIELDS = ("L", "r")
_DESIGN_OPT_INT_FIELDS = (
    "s",
    "aut_field_bits",
    "gf_poly",
    "aut_mul_g",
    "aut_frobenius",
    "loc_max_deg",
    "loc_poly_count",
    "loc_zero_set_size",
    "n_parent",
    "dim_A",
    "dim_B",
    "k",
    "n",
    "r_chk",
    "delta_A0",
    "n_base",
    "n_loc_base",
    "r_loc_checks",
    "dim_loc_dual",
    "target_d",
)
_DESIGN_REQ_INT_LIST_FIELDS = ("points_P",)
_DESIGN_OPT_INT_LIST_FIELDS = (
    "double_puncture_Q",
    "witness_flat_F",
    "loc_monomials",
    "orbit_sizes_in_listed_order",
    "P_orbit_min_elements",
    "R_orbit_min_elements",
    "R_orbit_sizes_in_listed_order",
    "P_half0_orbit_min_elements",
    "P_half1_orbit_min_elements",
    "R_half0_orbit_min_elements",
    "R_half1_orbit_min_elements",
    "half0_orbit_min_elements",
    "half1_orbit_min_elements",
)
_DESIGN_OPT_STR_LIST_FIELDS = ("loc_trace_terms",)
_DESIGN_OPT_NESTED_INT_LIST_FIELDS = ("aut_bit_gens", "loc_polynomials")
_DESIGN_ALLOWED_KEYS = frozenset(
    _DESIGN_REQ_STR_FIELDS
    + _DESIGN_OPT_STR_FIELDS
    + _DESIGN_REQ_INT_FIELDS
    + _DESIGN_OPT_INT_FIELDS
    + _DESIGN_REQ_INT_LIST_FIELDS
    + _DESIGN_OPT_INT_LIST_FIELDS
    + _DESIGN_OPT_STR_LIST_FIELDS
    + _DESIGN_OPT_NESTED_INT_LIST_FIELDS
)


def _is_exact_int(val: Any) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


def _check_no_float_bool_or_nested_dict(val: Any, ctx: str, *, is_root: bool = False) -> None:
    if isinstance(val, bool):
        raise ValueError(f"design JSON field {ctx} must not be boolean: {val!r}")
    if isinstance(val, float):
        raise ValueError(f"design JSON field {ctx} must not be floating-point: {val!r}")
    if isinstance(val, str):
        if "\x00" in val:
            raise ValueError(f"design JSON field {ctx} must not contain NUL character")
    elif isinstance(val, dict):
        if not is_root:
            raise ValueError(f"design JSON field {ctx} must not be a nested object")
        for k, v in val.items():
            if "\x00" in k:
                raise ValueError(f"design JSON key {k!r} must not contain NUL character")
            _check_no_float_bool_or_nested_dict(v, f"{ctx}.{k}")
    elif isinstance(val, list):
        for idx, item in enumerate(val):
            _check_no_float_bool_or_nested_dict(item, f"{ctx}[{idx}]")


def _require_exact_int_list(val: Any, key: str, design_path: Path) -> None:
    if not isinstance(val, list):
        raise ValueError(f"design JSON field {key!r} must be a list of integers: {design_path}")
    for idx, item in enumerate(val):
        if not _is_exact_int(item):
            raise ValueError(f"design JSON field {key}[{idx}] must be an exact integer, got {item!r}: {design_path}")


def _require_str_list(val: Any, key: str, design_path: Path) -> None:
    if not isinstance(val, list):
        raise ValueError(f"design JSON field {key!r} must be a list of strings: {design_path}")
    for idx, item in enumerate(val):
        if not isinstance(item, str):
            raise ValueError(f"design JSON field {key}[{idx}] must be a string, got {item!r}: {design_path}")


def validate_design_json(design_path: Path) -> dict[str, Any]:
    """Strictly validate a design JSON file (closed top-level schema, symlinks, zero floats/bools) before C11 dispatch."""
    _reject_symlink_path(design_path)
    obj = load_strict_json(design_path)
    if not isinstance(obj, dict):
        raise ValueError(f"design JSON must be a top-level object: {design_path}")
    unknown = sorted(set(obj.keys()) - _DESIGN_ALLOWED_KEYS)
    if unknown:
        raise ValueError(f"design JSON has unknown top-level key(s) {unknown!r}: {design_path}")
    _check_no_float_bool_or_nested_dict(obj, design_path.name, is_root=True)
    for key in _DESIGN_REQ_STR_FIELDS:
        if key not in obj or not isinstance(obj[key], str):
            raise ValueError(f"design JSON missing or non-string field {key!r}: {design_path}")
    for key in _DESIGN_OPT_STR_FIELDS:
        if key in obj and not isinstance(obj[key], str):
            raise ValueError(f"design JSON field {key!r} must be a string: {design_path}")
    for key in _DESIGN_REQ_INT_FIELDS:
        if key not in obj or not _is_exact_int(obj[key]):
            raise ValueError(f"design JSON missing or non-integer field {key!r}: {design_path}")
    for key in _DESIGN_OPT_INT_FIELDS:
        if key in obj and not _is_exact_int(obj[key]):
            raise ValueError(f"design JSON field {key!r} must be an exact integer, got {obj[key]!r}: {design_path}")
    for key in _DESIGN_REQ_INT_LIST_FIELDS:
        if key not in obj:
            raise ValueError(f"design JSON missing required integer array {key!r}: {design_path}")
        _require_exact_int_list(obj[key], key, design_path)
    for key in _DESIGN_OPT_INT_LIST_FIELDS:
        if key in obj:
            _require_exact_int_list(obj[key], key, design_path)
    for key in _DESIGN_OPT_STR_LIST_FIELDS:
        if key in obj:
            _require_str_list(obj[key], key, design_path)
    for key in _DESIGN_OPT_NESTED_INT_LIST_FIELDS:
        if key in obj:
            nested = obj[key]
            if not isinstance(nested, list) or len(nested) == 0:
                raise ValueError(f"design JSON field {key!r} must be a non-empty list of integer lists: {design_path}")
            for idx, sub in enumerate(nested):
                _require_exact_int_list(sub, f"{key}[{idx}]", design_path)
    has_bg = "aut_bit_gens" in obj
    has_af = "aut_field_bits" in obj
    has_af_aux = any(k in obj for k in ("gf_poly", "aut_mul_g", "aut_frobenius"))
    if has_bg and (has_af or has_af_aux):
        raise ValueError(f"conflicting automorphism specifications in {design_path}")
    if not has_af and has_af_aux:
        raise ValueError(f"field automorphism parameters present without aut_field_bits in {design_path}")
    if has_af and ("gf_poly" not in obj or "aut_mul_g" not in obj):
        raise ValueError(f"aut_field_bits requires gf_poly and aut_mul_g in {design_path}")
    has_lm = "loc_monomials" in obj
    has_lp = "loc_polynomials" in obj
    has_ld = "loc_max_deg" in obj
    if has_lm and has_lp:
        raise ValueError(f"conflicting loc_monomials and loc_polynomials in {design_path}")
    if has_ld != (has_lm or has_lp):
        raise ValueError(f"loc_max_deg and localization polynomials must appear together in {design_path}")
    return obj


def safe_atomic_write_json(path: Path, obj: Any) -> None:
    payload = (json.dumps(obj, indent=2, allow_nan=False) + "\n").encode("utf-8")
    if b"\r" in payload:
        raise ValueError("CR byte in serialized JSON")
    _reject_symlink_path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    _reject_symlink_path(path)
    fd, tmp_name = tempfile.mkstemp(prefix=".tmp_", dir=str(path.parent))
    try:
        with os.fdopen(fd, "wb") as fp:
            fp.write(payload)
            fp.flush()
            os.fsync(fp.fileno())
        if path.is_symlink():
            raise ValueError(f"refusing to overwrite symlink: {path}")
        os.replace(tmp_name, path)
    except Exception:
        try:
            os.unlink(tmp_name)
        except OSError:
            pass
        raise


def compile_engines(build_dir: Path) -> tuple[Path, Path]:
    e1 = build_dir / "msd_phase15_engine1"
    e2 = build_dir / "msd_phase15_engine2"
    subprocess.run(["gcc", *CFLAGS, str(ENGINE1_SRC), "-o", str(e1)], check=True)
    subprocess.run(["gcc", *CFLAGS, str(ENGINE2_SRC), "-o", str(e2)], check=True)
    return e1, e2


def lemma1_exact(L: int, r: int, deg_B: int = 3) -> dict[str, Any]:
    max_deg = max(2 * r + deg_B, r + 2 * deg_B, 3 * deg_B)
    if not max_deg < L:
        raise ValueError(f"triorthogonality condition violated: {max_deg} >= {L}")
    if not all((1 << (L - e)) % 2 == 0 for e in range(max_deg + 1)):
        raise ValueError("monomial of degree < L has odd weight")
    return {
        "family": f"uuv_rm{deg_B}",
        "L": L,
        "r": r,
        "deg_B": deg_B,
        "condition": f"max(2r+{deg_B}, r+{2 * deg_B}, {3 * deg_B}) = {max_deg} < L = {L}",
        "max_triple_degree": max_deg,
        "all_monomials_up_to_max_degree_even": True,
    }


def lifts_per_word(n_p: int, n_base: int, w: int, slack: int) -> int:
    placements = sum(comb(n_p, a) * comb(n_base - w, b) for b in range(slack // 2 + 1) for a in range(slack - 2 * b + 1))
    return (1 << w) * placements


def expected_lifts(e: dict[str, Any]) -> list[int]:
    st = e["stage2"]
    top = st["max_total_weight"]
    cap = st["max_slack_weight"]
    arr_len = len(st["canonical_words"])
    return [
        st["canonical_words"][w - 1] * lifts_per_word(st["kept_copies_of_P"], st["base_points"], w, min(top - w, cap))
        if w <= top
        else 0
        for w in range(1, arr_len + 1)
    ]


def expected_unsearched_slack_words(e: dict[str, Any]) -> list[int]:
    st = e["stage2"]
    top = st["max_total_weight"]
    cap = st["max_slack_weight"]
    arr_len = len(st["canonical_words"])
    return [st["canonical_words"][w - 1] if (w <= top and top - w > cap) else 0 for w in range(1, arr_len + 1)]


def check_agreement(e1: dict[str, Any], e2: dict[str, Any]) -> None:
    if not isinstance(e1, dict) or not isinstance(e2, dict):
        raise ValueError("engine outputs must be JSON objects")
    if e1.get("family") != e2.get("family") or e1.get("family") not in ("uuv_rm2", "uuv_rm3"):
        raise ValueError(f"dual-engine mismatch or invalid family: {e1.get('family')!r} vs {e2.get('family')!r}")
    max_j = 17 if e1["family"] == "uuv_rm3" else 9
    agree_top = list(AGREE_TOP_BASE) + [f"d_ge_{j}" for j in range(5, max_j + 1)]
    for key in agree_top:
        if key not in e1 or key not in e2:
            raise ValueError(f"engine output lacks {key!r}")
        if not strict_json_equal(e1[key], e2[key]):
            raise ValueError(f"dual-engine mismatch on {key}: {e1[key]!r} vs {e2[key]!r}")
    for key in AGREE_SEARCH:
        if not strict_json_equal(e1["search"][key], e2["search"][key]):
            raise ValueError(f"dual-engine mismatch on search.{key}: {e1['search'][key]!r} vs {e2['search'][key]!r}")
    for e in (e1, e2):
        if not strict_json_equal(e["search"]["queries"], e["search"]["queries_expected"]):
            raise ValueError(f"search.queries != queries_expected in {e['engine']}")
        tm = e.get("timings_ms")
        if not isinstance(tm, dict) or set(tm.keys()) != {"total", "search", "moments"}:
            raise ValueError(f"missing or malformed timings_ms in {e['engine']}")
        for tk in ("total", "search", "moments"):
            if not _is_exact_int(tm[tk]) or tm[tk] < 0:
                raise ValueError(f"timings_ms.{tk} must be a non-negative integer in {e['engine']}")
    for key in AGREE_STAGE2:
        if key == "harmful" and e1.get("tamper_w4") is True:
            continue
        if not strict_json_equal(e1["stage2"][key], e2["stage2"][key]):
            raise ValueError(f"dual-engine mismatch on stage2.{key}: {e1['stage2'][key]!r} vs {e2['stage2'][key]!r}")
    if (e1["moments"] is None) != (e2["moments"] is None):
        raise ValueError("only one engine reported moments")
    if e1["moments"] is not None:
        for key in AGREE_MOMENTS:
            if not strict_json_equal(e1["moments"][key], e2["moments"][key]):
                raise ValueError(f"dual-engine mismatch on moments.{key}: {e1['moments'][key]!r} vs {e2['moments'][key]!r}")
        for e in (e1, e2):
            m = e["moments"]
            if not _is_exact_int(m["s0_anchors"]) or m["s0_anchors"] <= 0:
                raise ValueError(f"invalid moments.s0_anchors in {e['engine']}")
            exp_dir = m["s0_anchors"] * comb(m["rows"] - 1, 2) + m["p_anchors"] * comb(e["k"] - 1, 2)
            if not strict_json_equal(m["triples_direct"], exp_dir):
                raise ValueError(f"moments.triples_direct mismatch in {e['engine']}: {m['triples_direct']} vs {exp_dir}")
    if e1["engine"] != "msd_phase15_engine1" or e2["engine"] != "msd_phase15_engine2":
        raise ValueError("unexpected engine names")
    if e1["algorithm"] == e2["algorithm"]:
        raise ValueError("engines report identical algorithm tags")
    for e in (e1, e2):
        st = e["stage2"]
        if not strict_json_equal(st["max_slack_weight"], MAX_STAGE2_SLACK):
            raise ValueError(f"unexpected stage2.max_slack_weight={st['max_slack_weight']!r} != {MAX_STAGE2_SLACK} in {e['engine']}")
        if not strict_json_equal(st["lifts"], expected_lifts(e)):
            raise ValueError(f"lift counts disagree with searched closed form in {e['engine']}")
        exp_u = expected_unsearched_slack_words(e)
        if not strict_json_equal(st["unsearched_slack_words"], exp_u):
            raise ValueError(f"unsearched_slack_words mismatch in {e['engine']}")
        if st["slack_coverage_complete"] is not (sum(exp_u) == 0):
            raise ValueError(f"slack_coverage_complete mismatch in {e['engine']}")
        cap = st["max_slack_weight"]
        top = st["max_total_weight"]
        for j in range(5, max_j + 1):
            if e[f"d_ge_{j}"] is True:
                for w in range(1, min(j, top + 1)):
                    if st["canonical_words"][w - 1] > 0 and (j - 1 - w) > cap:
                        raise ValueError(f"false d_ge_{j} with unsearched slack at w={w} in {e['engine']}")


def _engine_sources_pin() -> dict[str, dict[str, str]]:
    return {
        "engine1": {"path": "scripts/msd_phase15_engine1.c", "sha256": sha256_file(ENGINE1_SRC)},
        "engine2": {"path": "scripts/msd_phase15_engine2.c", "sha256": sha256_file(ENGINE2_SRC)},
    }


_HEX40_RE = re.compile(r"^[0-9a-f]{40}$")
_UTC_RE = re.compile(r"^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}Z$")
_BRACKET_RE = re.compile(r"\[\[\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)\s*\]\]")


def _validate_commands(cmds: Any, step: str) -> None:
    if not isinstance(cmds, dict) or set(cmds.keys()) != {"engine1", "engine2"}:
        raise ValueError(f"malformed commands block for step {step}")
    spec = STEPS[step]
    thread_vals: list[str] = []
    for tag in ("engine1", "engine2"):
        cmd = cmds[tag]
        expected_prefix = ["nice", "-n", "15", f"<{tag}>", "--design", spec["design"], *spec["args"], "--threads"]
        if not isinstance(cmd, list) or len(cmd) != len(expected_prefix) + 1 or cmd[:-1] != expected_prefix:
            raise ValueError(f"unexpected command for {step}.{tag}: {cmd!r}")
        t_str = cmd[-1]
        if not isinstance(t_str, str) or not t_str.isdigit() or not (1 <= int(t_str) <= 8):
            raise ValueError(f"invalid --threads token in {step}.{tag}: {t_str!r}")
        thread_vals.append(t_str)
    if thread_vals[0] != thread_vals[1]:
        raise ValueError(f"mismatched --threads in {step}: {thread_vals[0]} vs {thread_vals[1]}")


def validate_cert_record(
    doc: Any,
    *,
    current_pins: dict[str, dict[str, str]],
    current_flags: list[str],
    root: Path | None = None,
) -> None:
    """Strictly validate a main factory certificate record under python -O."""
    repo_root = ROOT if root is None else root
    if not isinstance(doc, dict):
        raise ValueError("certificate record must be a JSON object")
    if doc.get("schema") != "msd_phase15_certificate_v1":
        raise ValueError(f"unexpected certificate schema: {doc.get('schema')!r}")
    if doc.get("name") != FACTORY_META["name"] or doc.get("role") != FACTORY_META["role"]:
        raise ValueError("certificate name/role mismatch")
    if not strict_json_equal(doc.get("compiler_flags"), current_flags):
        raise ValueError("certificate compiler_flags do not match current flags")
    if not strict_json_equal(doc.get("engine_sources"), current_pins):
        raise ValueError("certificate engine_sources do not match current engine sources")
    expected_design_rel = STEPS["main"]["design"]
    if doc.get("design_file") != expected_design_rel:
        raise ValueError(f"unexpected certificate design_file: {doc.get('design_file')!r}")
    design_path = repo_root / expected_design_rel
    validate_design_json(design_path)
    if doc.get("design_sha256") != sha256_file(design_path):
        raise ValueError("certificate design_sha256 does not match design file on disk")
    if doc.get("dual_engine_agreement") is not True:
        raise ValueError("certificate dual_engine_agreement is not True")
    _validate_commands(doc.get("commands"), "main")
    e1, e2 = doc.get("engine1"), doc.get("engine2")
    check_agreement(e1, e2)
    n, k, d = 472457, 51831, FACTORY_META["target_d"]
    expected_params = {"n": n, "k": k, "d": d, "r_chk": 12161, "N_rows": 63992}
    if not strict_json_equal(doc.get("parameters"), expected_params):
        raise ValueError(f"certificate parameters mismatch: {doc.get('parameters')!r}")
    if not strict_json_equal(e1["n"], n) or not strict_json_equal(e1["k"], k) or not strict_json_equal(e1["r_chk"], 12161):
        raise ValueError("certificate engine parameters mismatch")
    glo, ghi = gamma_interval(n, k, d, terms=120)
    if not strict_json_equal(doc.get("gamma_9dp"), list(decimal_bounds(glo, ghi, 9))):
        raise ValueError("certificate gamma_9dp mismatch")
    if not strict_json_equal(doc.get("gamma_80dp"), gamma_80dp(n, k, d)):
        raise ValueError("certificate gamma_80dp mismatch")
    if not strict_json_equal(doc.get("dk_minus_n"), d * k - n):
        raise ValueError("certificate dk_minus_n mismatch")
    if not strict_json_equal(doc.get("triorthogonality_lemma"), lemma1_exact(e1["L"], e1["r"], e1["deg_B"])):
        raise ValueError("certificate triorthogonality_lemma mismatch")
    for e in (e1, e2):
        m = e["moments"]
        if not (
            e["G1_identity_and_G0_zero_on_punctures"] is True
            and e["aut_declared"] is True
            and e["aut_group_verified"] is True
            and strict_json_equal(e["aut_group_order"], 1314)
            and e["base"]["hypotheses_verified"] is True
            and e["base"]["loc_verified"] is True
            and e["base"]["bperp_plotkin_base_verified"] is True
            and e["base"]["bperp_flat_verified"] is True
            and strict_json_equal(e["base"]["double_punctures"], 0)
            and e["d_ge_16"] is True
            and e["d_ge_17"] is False
            and strict_json_equal(e["search"]["dr_min_nonzero_weight"], 28)
            and strict_json_equal(e["search"]["table_items"], 16383)
            and strict_json_equal(e["search"]["table_items_expected"], 16383)
            and e["stage2"]["slack_coverage_complete"] is True
            and sum(e["stage2"]["accepted"]) == 0
            and sum(e["stage2"]["harmful"]) == 0
            and e["explicit_witness_verified"] is True
            and strict_json_equal(e["explicit_witness_weight"], 16)
            and strict_json_equal(e["explicit_witness_label_weight"], 16)
            and len(e["explicit_witness_cols"]) == 16
            and isinstance(m, dict)
            and m["passed"] is True
            and strict_json_equal(m["rows"], 63992)
            and strict_json_equal(m["singles_checked"], 63992)
            and strict_json_equal(m["singles_bad"], 0)
            and strict_json_equal(m["pairs_checked"], comb(63992, 2))
            and strict_json_equal(m["pairs_bad"], 0)
            and strict_json_equal(m["triples_checked"], comb(63992, 3))
            and strict_json_equal(m["triples_bad"], 0)
            and m["g0_invariance_verified"] is True
            and m["g1_equivariance_verified"] is True
        ):
            raise ValueError(f"certificate proof gate failed in {e.get('engine')!r}")


def validate_inject_entry(step: str, entry: Any) -> None:
    if step not in INJECT_STEPS:
        raise ValueError(f"unknown injected-fault step: {step!r}")
    if not isinstance(entry, dict):
        raise ValueError(f"injected-fault entry {step} must be an object")
    kind = step.removeprefix("main_inject_")
    sfield = SLACK_FIELD[kind]
    bw = 4 - SLACK_WEIGHT[kind]
    if not (
        entry.get("step") == step
        and entry.get("slack_kind") == kind
        and entry.get("slack_field") == sfield
        and strict_json_equal(entry.get("slack_weight"), SLACK_WEIGHT[kind])
        and strict_json_equal(entry.get("tamper_base_weight"), bw)
        and entry.get("dual_engine_agreement") is True
        and entry.get("d_ge_5_rejected") is True
    ):
        raise ValueError(f"injected-fault metadata/flags invalid for {step}")
    _validate_commands(entry.get("commands"), step)
    e1, e2 = entry.get("engine1"), entry.get("engine2")
    check_agreement(e1, e2)
    for e in (e1, e2):
        if not (
            e["tamper_w4"] is True
            and e["tamper_slack"] == kind
            and strict_json_equal(e["tamper_base_weight"], bw)
            and e["d_ge_5"] is False
            and e["stage2"]["accepted_by_slack"][sfield] >= 2
        ):
            raise ValueError(f"injected-fault engine gate failed for {step} in {e.get('engine')!r}")


def validate_control_entry(step: str, entry: Any, *, root: Path | None = None) -> None:
    repo_root = ROOT if root is None else root
    if step not in CONTROL_DESIGN_STEPS:
        raise ValueError(f"unknown control-design step: {step!r}")
    if not isinstance(entry, dict):
        raise ValueError(f"control-design entry {step} must be an object")
    design_rel = STEPS[step]["design"]
    if entry.get("step") != step or entry.get("design_file") != design_rel:
        raise ValueError(f"control-design step/design_file mismatch for {step}")
    design_path = repo_root / design_rel
    validate_design_json(design_path)
    if entry.get("design_sha256") != sha256_file(design_path):
        raise ValueError(f"control-design design_sha256 mismatch for {step}")
    if entry.get("dual_engine_agreement") is not True:
        raise ValueError(f"control-design dual_engine_agreement is not True for {step}")
    _validate_commands(entry.get("commands"), step)
    e1, e2 = entry.get("engine1"), entry.get("engine2")
    check_agreement(e1, e2)
    harm = e1["stage2"]["harmful"]
    first_w = next((w for w in range(1, len(harm) + 1) if harm[w - 1] > 0), None)
    if not strict_json_equal(entry.get("least_harmful_weight"), first_w):
        raise ValueError(f"control-design least_harmful_weight mismatch for {step}")
    max_j = 17 if e1["family"] == "uuv_rm3" else 9
    expected_flags = {f"d_ge_{j}": e1[f"d_ge_{j}"] for j in range(5, max_j + 1)}
    if not strict_json_equal(entry.get("d_ge_flags"), expected_flags):
        raise ValueError(f"control-design d_ge_flags mismatch for {step}")
    if step == "ctrl_weakened_r1786_copy0_w4":
        if first_w != 3 or e1["d_ge_5"] is not False:
            raise ValueError("weakened positive control did not catch weight-3 lift")
    elif step == "ctrl_copy0_w15":
        if first_w is not None or e1["d_ge_16"] is not True or e1["d_ge_17"] is not False or e1["search"]["dr_min_nonzero_weight"] != 28:
            raise ValueError("ctrl_copy0_w15 gate failed")
    elif step == "baseline_phase14_w15":
        if first_w is not None or e1["d_ge_16"] is not True or e1["d_ge_17"] is not False or e1["search"]["dr_min_nonzero_weight"] != 16:
            raise ValueError("baseline_phase14_w15 gate failed")
    elif step == "baseline_phase13_w15":
        if first_w is not None or e1["d_ge_16"] is not True or e1["d_ge_17"] is not False or e1["search"]["dr_min_nonzero_weight"] != 72:
            raise ValueError("baseline_phase13_w15 gate failed")
    elif step == "baseline_phase12_w4":
        if first_w is not None or e1["d_ge_5"] is not True:
            raise ValueError("baseline_phase12_w4 gate failed")


def validate_prior_art_pin(
    pin_path: Path,
    *,
    snapshot_path: Path | None = None,
    phase14_pin_path: Path | None = None,
) -> dict[str, Any]:
    """Validate all offline-verifiable internal consistency invariants of prior_art_pin.json."""
    snap_path = (DATA / "frontier_snapshot.json") if snapshot_path is None else snapshot_path
    p14_path = (DATA / "phase14" / "prior_art_pin.json") if phase14_pin_path is None else phase14_pin_path
    pin = load_strict_json(pin_path)
    snap = load_strict_json(snap_path, allow_floats=True)
    p14 = load_strict_json(p14_path)
    if not isinstance(pin, dict) or pin.get("schema") != "msd_phase15_prior_art_pin_v1":
        raise ValueError("unexpected prior_art_pin schema")
    obs = pin.get("observed_utc")
    if not isinstance(obs, str) or not _UTC_RE.match(obs):
        raise ValueError(f"invalid prior_art_pin observed_utc: {obs!r}")

    cat = pin.get("catalogue")
    if not isinstance(cat, dict):
        raise ValueError("missing catalogue block in prior_art_pin")
    refs = cat.get("refs")
    if not isinstance(refs, dict) or not refs:
        raise ValueError("missing catalogue.refs in prior_art_pin")
    for rname, rsha in refs.items():
        if not isinstance(rname, str) or not isinstance(rsha, str) or not _HEX40_RE.match(rsha):
            raise ValueError(f"invalid git ref SHA in prior_art_pin: {rname!r} -> {rsha!r}")
    snap_commit = snap["live_catalog"]["commit"]
    if cat.get("snapshot_commit") != snap_commit:
        raise ValueError("prior_art_pin snapshot_commit != frontier_snapshot commit")
    if cat.get("main_commit") != refs.get("refs/heads/main") or cat.get("main_commit") != refs.get("HEAD"):
        raise ValueError("prior_art_pin main_commit disagrees with catalogue refs")
    if cat.get("main_equals_snapshot_commit") is not (cat.get("main_commit") == snap_commit):
        raise ValueError("prior_art_pin main_equals_snapshot_commit flag inconsistent")
    if cat.get("main_equals_snapshot_commit") is not True:
        raise ValueError("prior_art_pin main_commit does not match snapshot commit")

    prs = pin.get("catalogue_open_pull_requests")
    if not isinstance(prs, dict):
        raise ValueError("missing catalogue_open_pull_requests in prior_art_pin")
    entries = prs.get("entries")
    if not isinstance(entries, list):
        raise ValueError("catalogue_open_pull_requests.entries must be a list")
    recomputed_named: list[list[int]] = []
    for item in entries:
        if not isinstance(item, dict):
            raise ValueError("PR entry must be an object")
        num = item.get("number")
        title = item.get("title")
        created_at = item.get("created_at")
        head_sha = item.get("head_sha")
        if not _is_exact_int(num) or num <= 0:
            raise ValueError(f"invalid PR number: {num!r}")
        if not isinstance(title, str) or not isinstance(created_at, str) or not _UTC_RE.match(created_at):
            raise ValueError(f"invalid PR title/created_at in PR #{num}")
        if not isinstance(head_sha, str) or not _HEX40_RE.match(head_sha):
            raise ValueError(f"invalid PR head_sha in PR #{num}: {head_sha!r}")
        ref_key = f"refs/pull/{num}/head"
        if ref_key not in refs or refs[ref_key] != head_sha:
            raise ValueError(f"PR #{num} head_sha {head_sha!r} does not match catalogue.refs[{ref_key!r}]={refs.get(ref_key)!r}")
        for m in _BRACKET_RE.finditer(title):
            recomputed_named.append([int(m.group(1)), int(m.group(2)), int(m.group(3))])
    if not strict_json_equal(prs.get("factory_parameters_named_in_titles"), recomputed_named):
        raise ValueError("prior_art_pin factory_parameters_named_in_titles does not match PR titles")
    expected_fac = [472457, 51831, 16]
    if not strict_json_equal(prs.get("compared_with_factory"), expected_fac):
        raise ValueError("prior_art_pin compared_with_factory mismatch")
    n_f, k_f, d_f = expected_fac
    recomputed_hits = [triple for triple in recomputed_named if triple[2] >= d_f and triple[0] * k_f <= n_f * triple[1]]
    if not strict_json_equal(prs.get("named_with_d_ge_factory_d_and_ratio_at_or_below"), recomputed_hits):
        raise ValueError("prior_art_pin named_with_d_ge_factory_d_and_ratio_at_or_below mismatch")

    avers = pin.get("arxiv_versions")
    if not isinstance(avers, dict) or set(avers.keys()) != {"2608.24000", "2610.06535"}:
        raise ValueError("prior_art_pin arxiv_versions keys invalid")
    for aid, vlist in avers.items():
        if not isinstance(vlist, list) or not vlist or not all(isinstance(v, str) and v.startswith("[v") for v in vlist):
            raise ValueError(f"invalid arxiv_versions[{aid!r}]")

    if pin.get("phase14_pin_observed_utc") != p14.get("observed_utc"):
        raise ValueError("prior_art_pin phase14_pin_observed_utc mismatch")
    queries = pin.get("arxiv_recent_queries")
    p14_queries = p14.get("arxiv_recent_queries", {})
    if not isinstance(queries, dict) or set(queries.keys()) != set(p14_queries.keys()):
        raise ValueError("prior_art_pin arxiv_recent_queries keys mismatch")
    for q, qdoc in queries.items():
        if not isinstance(qdoc, dict) or not isinstance(qdoc.get("entries"), list):
            raise ValueError(f"invalid arxiv_recent_queries[{q!r}]")
        p14_set = set(p14_queries[q]["entries"])
        exp_absent = [e for e in qdoc["entries"] if e not in p14_set]
        if not strict_json_equal(qdoc.get("absent_from_phase14_pin"), exp_absent):
            raise ValueError(f"prior_art_pin absent_from_phase14_pin mismatch for {q!r}")
    return pin


def verify_committed_evidence(
    phase15_dir: Path | None = None,
    *,
    root: Path | None = None,
) -> dict[str, Any]:
    """Read-only fail-closed verifier binding summary, designs, sources, certificates, controls, comparisons, and prior-art pin."""
    repo_root = ROOT if root is None else root
    p15 = PHASE15_DIR if phase15_dir is None else phase15_dir
    _reject_symlink_path(p15)
    current_pins = _engine_sources_pin()

    designs_dir = p15 / "designs"
    if designs_dir.exists():
        for name, expected_bytes in expected_design_files().items():
            dpath = designs_dir / name
            _reject_symlink_path(dpath)
            if not dpath.exists() or dpath.read_bytes() != expected_bytes:
                raise ValueError(f"Phase 15 design file mismatch: {dpath}")
            validate_design_json(dpath)

    summary = load_strict_json(p15 / SUMMARY_FILE)
    if not isinstance(summary, dict) or summary.get("schema") != "msd_phase15_summary_v1":
        raise ValueError("invalid phase15_summary.json schema")
    if not strict_json_equal(summary.get("compiler_flags"), CFLAGS):
        raise ValueError("summary compiler_flags mismatch")
    if not strict_json_equal(summary.get("engine_sources"), current_pins):
        raise ValueError("summary engine_sources mismatch")
    if set(summary.get("steps_present", [])) != set(STEPS.keys()) or summary.get("steps_missing") != []:
        raise ValueError("summary steps_present/steps_missing incomplete")

    cert = load_strict_json(p15 / CERT_FILE)
    validate_cert_record(cert, current_pins=current_pins, current_flags=CFLAGS, root=repo_root)

    expected_certified_list = [
        {
            "name": FACTORY_META["name"],
            "cert_file": f"data/msd_triorthogonal/phase15/{CERT_FILE}",
            "design_file": cert["design_file"],
            "n": cert["parameters"]["n"],
            "k": cert["parameters"]["k"],
            "d": cert["parameters"]["d"],
            "r_chk": cert["parameters"]["r_chk"],
            "gamma_9dp": cert["gamma_9dp"],
            "dual_engine_agreement": cert["dual_engine_agreement"],
        }
    ]
    if not strict_json_equal(summary.get("certified_factories"), expected_certified_list):
        raise ValueError("summary certified_factories does not match certificate")

    inj_doc = load_strict_json(p15 / INJ_FILE)
    if not isinstance(inj_doc, dict) or inj_doc.get("schema") != "msd_phase15_injected_fault_controls_v1":
        raise ValueError("invalid injected_fault_controls.json schema")
    if not strict_json_equal(inj_doc.get("compiler_flags"), CFLAGS) or not strict_json_equal(inj_doc.get("engine_sources"), current_pins):
        raise ValueError("injected_fault_controls.json provenance mismatch")
    inj_controls = inj_doc.get("controls")
    if not isinstance(inj_controls, dict) or set(inj_controls.keys()) != set(INJECT_STEPS):
        raise ValueError("injected_fault_controls.json missing steps")
    for step in INJECT_STEPS:
        validate_inject_entry(step, inj_controls[step])

    ctrl_doc = load_strict_json(p15 / CTRL_FILE)
    if not isinstance(ctrl_doc, dict) or ctrl_doc.get("schema") != "msd_phase15_control_designs_v1":
        raise ValueError("invalid control_designs.json schema")
    if not strict_json_equal(ctrl_doc.get("compiler_flags"), CFLAGS) or not strict_json_equal(ctrl_doc.get("engine_sources"), current_pins):
        raise ValueError("control_designs.json provenance mismatch")
    ctrl_controls = ctrl_doc.get("controls")
    if not isinstance(ctrl_controls, dict) or set(ctrl_controls.keys()) != set(CONTROL_DESIGN_STEPS):
        raise ValueError("control_designs.json missing steps")
    for step in CONTROL_DESIGN_STEPS:
        validate_control_entry(step, ctrl_controls[step], root=repo_root)

    comp = load_strict_json(p15 / COMP_FILE)
    expected_comp = json.loads(
        json.dumps(
            compute_phase15_comparisons(
                {
                    "name": FACTORY_META["name"],
                    "n": cert["parameters"]["n"],
                    "k": cert["parameters"]["k"],
                    "d": cert["parameters"]["d"],
                },
                repo_root / "data" / "msd_triorthogonal" / "frontier_snapshot.json",
            ),
            allow_nan=False,
        )
    )
    if not strict_json_equal(comp, expected_comp):
        raise ValueError("phase15_comparisons.json does not match recomputed exact comparisons")

    pin = validate_prior_art_pin(
        p15 / "prior_art_pin.json",
        snapshot_path=repo_root / "data" / "msd_triorthogonal" / "frontier_snapshot.json",
        phase14_pin_path=repo_root / "data" / "msd_triorthogonal" / "phase14" / "prior_art_pin.json",
    )
    return {"summary": summary, "cert": cert, "inj": inj_doc, "ctrl": ctrl_doc, "comp": comp, "pin": pin}


def _verify_retained_provenance(
    doc: dict[str, Any],
    path: Path,
    current_pins: dict[str, dict[str, str]],
    current_flags: list[str],
) -> None:
    if not strict_json_equal(doc.get("engine_sources"), current_pins) or not strict_json_equal(doc.get("compiler_flags"), current_flags):
        raise ValueError(
            f"cannot retain records from {path.name} during partial --write --only: "
            "recorded engine_sources or compiler_flags do not match current engine sources/flags; "
            "run a full --write regeneration instead"
        )


def _load_retained_artifacts_for_write(
    phase15_dir: Path,
    selected: list[str],
    current_pins: dict[str, dict[str, str]],
    current_flags: list[str],
) -> tuple[dict[str, Any] | None, dict[str, Any], dict[str, Any]]:
    selected_set = set(selected)
    retained_cert: dict[str, Any] | None = None
    inj_controls: dict[str, Any] = {}
    ctrl_designs: dict[str, Any] = {}

    cert_path = phase15_dir / CERT_FILE
    if "main" not in selected_set and cert_path.exists():
        doc = load_strict_json(cert_path)
        _verify_retained_provenance(doc, cert_path, current_pins, current_flags)
        validate_cert_record(doc, current_pins=current_pins, current_flags=current_flags)
        retained_cert = doc

    inj_path = phase15_dir / INJ_FILE
    if inj_path.exists() and not set(INJECT_STEPS).issubset(selected_set):
        doc = load_strict_json(inj_path)
        existing_controls = doc.get("controls", {})
        if not isinstance(existing_controls, dict):
            raise ValueError(f"malformed controls map in {inj_path}")
        retained = {k: v for k, v in existing_controls.items() if k not in selected_set}
        if retained:
            _verify_retained_provenance(doc, inj_path, current_pins, current_flags)
            for step_k, entry_v in retained.items():
                validate_inject_entry(step_k, entry_v)
            inj_controls = retained

    ctrl_path = phase15_dir / CTRL_FILE
    if ctrl_path.exists() and not set(CONTROL_DESIGN_STEPS).issubset(selected_set):
        doc = load_strict_json(ctrl_path)
        existing_controls = doc.get("controls", {})
        if not isinstance(existing_controls, dict):
            raise ValueError(f"malformed controls map in {ctrl_path}")
        retained = {k: v for k, v in existing_controls.items() if k not in selected_set}
        if retained:
            _verify_retained_provenance(doc, ctrl_path, current_pins, current_flags)
            for step_k, entry_v in retained.items():
                validate_control_entry(step_k, entry_v)
            ctrl_designs = retained

    return retained_cert, inj_controls, ctrl_designs


def run_step(step: str, e1_bin: Path, e2_bin: Path, threads: int, out_dir: Path) -> tuple[dict[str, Any], dict[str, Any], dict[str, Any]]:
    spec = STEPS[step]
    design_rel = spec["design"]
    design_path = ROOT / design_rel
    validate_design_json(design_path)
    outs = []
    cmds = {}
    for tag, exe in (("engine1", e1_bin), ("engine2", e2_bin)):
        jpath = out_dir / f"{step}_{tag}.json"
        cmd = ["nice", "-n", "15", str(exe), "--design", str(design_path), *spec["args"], "--threads", str(threads), "--json-out", str(jpath)]
        subprocess.run(cmd, check=True)
        outs.append(load_strict_json(jpath))
        cmds[tag] = ["nice", "-n", "15", f"<{tag}>", "--design", design_rel, *spec["args"], "--threads", str(threads)]
    check_agreement(outs[0], outs[1])
    return outs[0], outs[1], cmds


def build_cert_record(e1: dict[str, Any], e2: dict[str, Any], cmds: dict[str, Any]) -> dict[str, Any]:
    design_path = DESIGNS_DIR / MAIN_DESIGN
    n, k, d = int(e1["n"]), int(e1["k"]), FACTORY_META["target_d"]
    if not (
        e1["G1_identity_and_G0_zero_on_punctures"] is True
        and e1["base"]["hypotheses_verified"] is True
        and e1["base"]["loc_verified"] is True
        and e1["base"]["bperp_plotkin_base_verified"] is True
        and e1["d_ge_16"] is True
        and e1["d_ge_17"] is False
        and e1["stage2"]["slack_coverage_complete"] is True
        and e1["explicit_witness_verified"] is True
        and e1["explicit_witness_weight"] == 16
        and e1["moments"] is not None
        and e1["moments"]["passed"] is True
    ):
        raise ValueError("main factory failed certification gate")
    glo, ghi = gamma_interval(n, k, d, terms=120)
    return {
        "schema": "msd_phase15_certificate_v1",
        "name": FACTORY_META["name"],
        "role": FACTORY_META["role"],
        "parameters": {"n": n, "k": k, "d": d, "r_chk": e1["r_chk"], "N_rows": k + e1["r_chk"]},
        "gamma_9dp": list(decimal_bounds(glo, ghi, 9)),
        "gamma_80dp": gamma_80dp(n, k, d),
        "dk_minus_n": d * k - n,
        "design_file": f"data/msd_triorthogonal/phase15/designs/{MAIN_DESIGN}",
        "design_sha256": sha256_file(design_path),
        "triorthogonality_lemma": lemma1_exact(e1["L"], e1["r"], e1["deg_B"]),
        "compiler_flags": CFLAGS,
        "engine_sources": _engine_sources_pin(),
        "commands": cmds,
        "dual_engine_agreement": True,
        "engine1": e1,
        "engine2": e2,
    }


def build_inject_entry(step: str, e1: dict[str, Any], e2: dict[str, Any], cmds: dict[str, Any]) -> dict[str, Any]:
    kind = step.removeprefix("main_inject_")
    sfield = SLACK_FIELD[kind]
    bw = 4 - SLACK_WEIGHT[kind]
    if e1["tamper_base_weight"] != bw or e1["stage2"]["accepted_by_slack"][sfield] < 2 or e1["d_ge_5"] is not False:
        raise ValueError(f"injected fault control {step} did not trigger as expected")
    return {
        "step": step,
        "slack_kind": kind,
        "slack_field": sfield,
        "slack_weight": SLACK_WEIGHT[kind],
        "tamper_base_weight": bw,
        "dual_engine_agreement": True,
        "d_ge_5_rejected": (e1["d_ge_5"] is False and e2["d_ge_5"] is False),
        "commands": cmds,
        "engine1": e1,
        "engine2": e2,
    }


def build_control_entry(step: str, e1: dict[str, Any], e2: dict[str, Any], cmds: dict[str, Any]) -> dict[str, Any]:
    design_rel = STEPS[step]["design"]
    harm = e1["stage2"]["harmful"]
    first_w = next((w for w in range(1, len(harm) + 1) if harm[w - 1] > 0), None)
    if step == "ctrl_weakened_r1786_copy0_w4" and first_w != 3:
        raise ValueError(f"positive control design {step} expected harmful weight 3, got {first_w}")
    if step in ("ctrl_copy0_w15", "baseline_phase14_w15", "baseline_phase13_w15", "baseline_phase12_w4") and first_w is not None:
        raise ValueError(f"control design {step} unexpectedly found a harmful lift at w={first_w}")
    max_j = 17 if e1["family"] == "uuv_rm3" else 9
    return {
        "step": step,
        "design_file": design_rel,
        "design_sha256": sha256_file(ROOT / design_rel),
        "dual_engine_agreement": True,
        "least_harmful_weight": first_w,
        "d_ge_flags": {f"d_ge_{j}": e1[f"d_ge_{j}"] for j in range(5, max_j + 1)},
        "commands": cmds,
        "engine1": e1,
        "engine2": e2,
    }


def _fmt_ms(ms: int) -> str:
    return f"{ms // 1000}.{ms % 1000:03d}s"


def main() -> None:
    ap = argparse.ArgumentParser()
    mode = ap.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--write", action="store_true")
    mode.add_argument("--replay", type=Path)
    ap.add_argument("--phase15-dir", type=Path, default=None)
    ap.add_argument("--only", action="append", choices=list(STEPS.keys()))
    ap.add_argument("--threads", type=int, default=3)
    args = ap.parse_args()
    if args.check:
        if args.only:
            raise ValueError("--only is not valid with --check")
        target_dir = PHASE15_DIR if args.phase15_dir is None else args.phase15_dir
        verify_committed_evidence(target_dir)
        print(f"OK: Phase 15 evidence verified ({target_dir})")
        return
    if args.threads < 1 or args.threads > 8:
        raise ValueError("--threads must be in 1..8")

    selected = args.only if args.only else list(STEPS.keys())
    dest = PHASE15_DIR if args.write else args.replay
    if dest is None:
        raise ValueError("missing output destination")
    _reject_symlink_path(dest)
    if not args.write and dest.resolve() == PHASE15_DIR.resolve():
        raise ValueError("refusing --replay into protected Phase 15 evidence directory")
    dest.mkdir(parents=True, exist_ok=True)

    current_pins = _engine_sources_pin()
    retained_cert: dict[str, Any] | None = None
    inj_controls: dict[str, Any] = {}
    ctrl_designs: dict[str, Any] = {}
    if args.write:
        retained_cert, inj_controls, ctrl_designs = _load_retained_artifacts_for_write(
            PHASE15_DIR, selected, current_pins, CFLAGS
        )

    with tempfile.TemporaryDirectory(prefix="msd_p15_build_") as td:
        td_path = Path(td)
        e1_bin, e2_bin = compile_engines(td_path)

        cert_obj: dict[str, Any] | None = None
        for step in selected:
            print(f"Running step {step} on {args.threads} threads...", flush=True)
            e1, e2, cmds = run_step(step, e1_bin, e2_bin, args.threads, td_path)
            print(
                f"  OK {step}: E1={_fmt_ms(e1['timings_ms']['total'])} E2={_fmt_ms(e2['timings_ms']['total'])} (exact match)",
                flush=True,
            )
            if step == "main":
                cert_obj = build_cert_record(e1, e2, cmds)
            elif step in INJECT_STEPS:
                inj_controls[step] = build_inject_entry(step, e1, e2, cmds)
            elif step in CONTROL_DESIGN_STEPS:
                ctrl_designs[step] = build_control_entry(step, e1, e2, cmds)

        if not args.write:
            mismatches: list[str] = []
            if "main" in selected:
                if cert_obj is None:
                    raise ValueError("main step produced no certificate")
                if not strict_json_equal(strip_volatile(load_strict_json(PHASE15_DIR / CERT_FILE)), strip_volatile(cert_obj)):
                    mismatches.append(CERT_FILE)
            for step in selected:
                if step in INJECT_STEPS:
                    if not strict_json_equal(strip_volatile(load_strict_json(PHASE15_DIR / INJ_FILE)["controls"][step]), strip_volatile(inj_controls[step])):
                        mismatches.append(f"{INJ_FILE}:{step}")
                elif step in CONTROL_DESIGN_STEPS:
                    if not strict_json_equal(strip_volatile(load_strict_json(PHASE15_DIR / CTRL_FILE)["controls"][step]), strip_volatile(ctrl_designs[step])):
                        mismatches.append(f"{CTRL_FILE}:{step}")
            if mismatches:
                print("REPLAY MISMATCH: " + ", ".join(mismatches), file=sys.stderr)
                sys.exit(1)

        if cert_obj is not None:
            safe_atomic_write_json(dest / CERT_FILE, cert_obj)

        if inj_controls and (not args.write or any(s in INJECT_STEPS for s in selected)):
            inj_doc = {
                "schema": "msd_phase15_injected_fault_controls_v1",
                "compiler_flags": CFLAGS,
                "engine_sources": current_pins,
                "controls": inj_controls,
            }
            safe_atomic_write_json(dest / INJ_FILE, inj_doc)

        if ctrl_designs and (not args.write or any(s in CONTROL_DESIGN_STEPS for s in selected)):
            ctrl_doc = {
                "schema": "msd_phase15_control_designs_v1",
                "compiler_flags": CFLAGS,
                "engine_sources": current_pins,
                "controls": ctrl_designs,
            }
            safe_atomic_write_json(dest / CTRL_FILE, ctrl_doc)

        if args.write:
            if cert_obj is None:
                cert_obj = retained_cert
            if cert_obj is not None:
                p = cert_obj["parameters"]
                comps = compute_phase15_comparisons(
                    {"name": FACTORY_META["name"], "n": p["n"], "k": p["k"], "d": p["d"]},
                    DATA / "frontier_snapshot.json",
                )
                safe_atomic_write_json(dest / COMP_FILE, comps)
            present: list[str] = []
            if cert_obj is not None:
                present.append("main")
            present.extend(sorted(inj_controls.keys()))
            present.extend(sorted(ctrl_designs.keys()))
            missing = [s for s in STEPS if s not in present]
            certified_list = (
                [
                    {
                        "name": FACTORY_META["name"],
                        "cert_file": f"data/msd_triorthogonal/phase15/{CERT_FILE}",
                        "design_file": cert_obj["design_file"],
                        "n": cert_obj["parameters"]["n"],
                        "k": cert_obj["parameters"]["k"],
                        "d": cert_obj["parameters"]["d"],
                        "r_chk": cert_obj["parameters"]["r_chk"],
                        "gamma_9dp": cert_obj["gamma_9dp"],
                        "dual_engine_agreement": cert_obj["dual_engine_agreement"],
                    }
                ]
                if cert_obj is not None
                else []
            )
            summary = {
                "schema": "msd_phase15_summary_v1",
                "compiler_flags": CFLAGS,
                "engine_sources": current_pins,
                "steps_present": present,
                "steps_missing": missing,
                "certified_factories": certified_list,
            }
            safe_atomic_write_json(dest / SUMMARY_FILE, summary)
            print(f"OK: wrote Phase 15 artifacts (steps present: {len(present)}/{len(STEPS)})")
        else:
            print(f"OK: replay matches the stored results ({len(selected)} steps)")


if __name__ == "__main__":
    main()
