r"""Phase 14 certification pipeline: two independent exact C11 engines on the pure-T factory ``[[119072, 12000, 16]]``.

The factory comes from the cubic (u | u+v) parent W = {(a, a + b) : a in RM(6, 16), b in RM(3, 16)} on
2N = 131,072 coordinates (L = 16, r = 6, max(2r + 3, r + 6, 9) = 15 < 16), punctured once on each point
of a set P of 12,000 points contained in the common zero set Z = Z(f_0) \cap Z(f_1) \cap Z(f_2)
(12,160 points, 152 orbits of size 80 under G = C_5 \rtimes C_{16} on GF(2^{16})) of three explicit
degree-3 trace localization polynomials f_0, f_1, f_2 in RM(3, 16).
Because f_i * RM(3, 16) <= rowspace(A_0) for all i in {0, 1, 2} and d(RM(3, 16)^perp) = 16, every base
codeword y in D = A_0^perp of weight <= 15 is supported inside R = Z \ P = orb(31) U orb(49) (160 points,
r_R = 138 checks, dim(D_R) = 22).  Exhaustive enumeration of all 2^{22} - 1 = 4,194,303 nonzero codewords
of D_R establishes d(D_R) = 16, certifying d_Z = 16 with zero Stage 2 lifts and an explicit weight-16
affine 4-flat witness in P.

Both engines are compiled with
``-std=c11 -O3 -Wall -Wextra -Werror -DNDEBUG -fsanitize=undefined -fno-sanitize-recover=all -pthread``:
  * Engine 1 ``scripts/msd_phase14_engine1.c`` (ascending monomials, forward 8-bit M4RI + packed-64
    Mobius evaluation, fast Mobius f_i eval, forward echelon, BFS orbits + forward greedy S_0,
    Gray-code exhaustive D_R enumeration up to dim(D_R) <= 24, open-addressing hash Stage 2,
    8-bit 1024-col M4RM M_3);
  * Engine 2 ``scripts/msd_phase14_engine2.c`` (descending monomials, reverse-order 6-bit Gray-code
    RREF + direct monomial evaluation via 6-bit M4RM, direct monomial-sum f_i eval, highest-bit echelon
    + verified-invertible check scramble, Union-Find orbits + reverse greedy S_0, reversed-column
    binary-counter D_R enumeration up to dim(D_R) <= 24, binary-search sorted Stage 2, 6-bit 512-col
    Gray-code reversed M4RM M_3).

All runtime invariants are enforced via explicit exceptions (zero ``assert`` statements so ``python3 -O``
enforces every check), strict JSON parsing (rejecting duplicate keys, CRLF, and NaN/Infinity on both
input design files prior to C11 dispatch and engine outputs), and symlink-safe atomic output writes
(validate-before-write).

Usage:
  uv run --python 3.12 python scripts/msd_phase14_certify.py --write [--only STEP ...] [--threads 3]
  uv run --python 3.12 python scripts/msd_phase14_certify.py --replay DIR [--only STEP ...] [--threads 3]
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import subprocess
import sys
import tempfile
from math import comb
from pathlib import Path
from typing import Any

from qc_lab.msd_uuv import decimal_bounds, gamma_interval

sys.path.insert(0, str(Path(__file__).resolve().parent))
from msd_phase14_lemma41 import compute_phase14_comparisons, gamma_80dp, load_strict_json  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
DATA = ROOT / "data" / "msd_triorthogonal"
PHASE14_DIR = DATA / "phase14"
DESIGNS_DIR = PHASE14_DIR / "designs"
ENGINE1_SRC = ROOT / "scripts" / "msd_phase14_engine1.c"
ENGINE2_SRC = ROOT / "scripts" / "msd_phase14_engine2.c"

MAX_STAGE2_SLACK = 3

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

MAIN_DESIGN = "uuv_rm3_l16_r6_gf16_c5x16_s0_119072_12000.json"
COPY0_DESIGN = "control_copy0_119072_12000.json"
CTRL_WEAK_DESIGN = "control_weakened_r125_copy0_119059_12013.json"

SLACK_KINDS = ["none", "P", "PP", "K", "PPP", "PK"]
SLACK_FIELD = {"none": "none", "P": "one_P", "PP": "two_P", "K": "pair_K", "PPP": "three_P", "PK": "one_P_and_pair_K"}
SLACK_WEIGHT = {"none": 0, "P": 1, "PP": 2, "K": 2, "PPP": 3, "PK": 3}

STEPS: dict[str, dict[str, Any]] = {
    "main": {"design": f"data/msd_triorthogonal/phase14/designs/{MAIN_DESIGN}", "args": ["--max-weight", "15", "--check-moments"]},
    **{
        f"main_inject_{kind}": {
            "design": f"data/msd_triorthogonal/phase14/designs/{MAIN_DESIGN}",
            "args": ["--max-weight", "4", "--tamper-w4", "--tamper-slack", kind],
        }
        for kind in SLACK_KINDS
    },
    "ctrl_copy0_w15": {"design": f"data/msd_triorthogonal/phase14/designs/{COPY0_DESIGN}", "args": ["--max-weight", "15"]},
    "ctrl_weakened_r125_copy0_w4": {
        "design": f"data/msd_triorthogonal/phase14/designs/{CTRL_WEAK_DESIGN}",
        "args": ["--max-weight", "4"],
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
CONTROL_DESIGN_STEPS = ["ctrl_copy0_w15", "ctrl_weakened_r125_copy0_w4", "baseline_phase13_w15", "baseline_phase12_w4"]

CERT_FILE = "qc-msd-119072-12000-16.json"
INJ_FILE = "injected_fault_controls.json"
CTRL_FILE = "control_designs.json"
COMP_FILE = "phase14_comparisons.json"
SUMMARY_FILE = "phase14_summary.json"

FACTORY_META = {"name": "L16_r6_gf16_c5x16_s0_k12000", "role": "d16_trace_multi_poly_localized_dimDR22", "target_d": 16}

VOLATILE_KEYS = {"timings_sec", "elapsed_sec", "search_sec", "moments_sec", "commands"}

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
_DESIGN_REQ_INT_FIELDS = ("L", "r")
_DESIGN_OPT_INT_FIELDS = (
    "s",
    "deg_B",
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
_DESIGN_OPT_INT_LIST_FIELDS = ("double_puncture_Q", "witness_flat_F", "loc_monomials")
_DESIGN_OPT_NESTED_INT_LIST_FIELDS = ("aut_bit_gens", "loc_polynomials")


def _is_exact_int(val: Any) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


def _check_no_float_or_bool_in_design(val: Any, ctx: str) -> None:
    if isinstance(val, bool):
        raise ValueError(f"design JSON field {ctx} must not be boolean: {val!r}")
    if isinstance(val, float):
        raise ValueError(f"design JSON field {ctx} must not be floating-point: {val!r}")
    if isinstance(val, dict):
        for k, v in val.items():
            _check_no_float_or_bool_in_design(v, f"{ctx}.{k}")
    elif isinstance(val, list):
        for idx, item in enumerate(val):
            _check_no_float_or_bool_in_design(item, f"{ctx}[{idx}]")


def _require_exact_int_list(val: Any, key: str, design_path: Path) -> None:
    if not isinstance(val, list):
        raise ValueError(f"design JSON field {key!r} must be a list of integers: {design_path}")
    for idx, item in enumerate(val):
        if not _is_exact_int(item):
            raise ValueError(f"design JSON field {key}[{idx}] must be an exact integer, got {item!r}: {design_path}")


def validate_design_json(design_path: Path) -> dict[str, Any]:
    """Strictly validate a design JSON file (symlinks, strict JSON, exact integer typing) before C11 dispatch."""
    _reject_symlink_path(design_path)
    obj = load_strict_json(design_path)
    if not isinstance(obj, dict):
        raise ValueError(f"design JSON must be a top-level object: {design_path}")
    _check_no_float_or_bool_in_design(obj, design_path.name)
    for key in _DESIGN_REQ_STR_FIELDS:
        if key not in obj or not isinstance(obj[key], str):
            raise ValueError(f"design JSON missing or non-string field {key!r}: {design_path}")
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
    for key in _DESIGN_OPT_NESTED_INT_LIST_FIELDS:
        if key in obj:
            nested = obj[key]
            if not isinstance(nested, list):
                raise ValueError(f"design JSON field {key!r} must be a list of integer lists: {design_path}")
            for idx, sub in enumerate(nested):
                _require_exact_int_list(sub, f"{key}[{idx}]", design_path)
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
    e1 = build_dir / "msd_phase14_engine1"
    e2 = build_dir / "msd_phase14_engine2"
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
    if e1.get("family") != e2.get("family"):
        raise ValueError(f"dual-engine mismatch on family: {e1.get('family')!r} vs {e2.get('family')!r}")
    max_j = 17 if e1["family"] == "uuv_rm3" else 9
    agree_top = list(AGREE_TOP_BASE) + [f"d_ge_{j}" for j in range(5, max_j + 1)]
    for key in agree_top:
        if key not in e1 or key not in e2:
            raise ValueError(f"engine output lacks {key!r}")
        if e1[key] != e2[key]:
            raise ValueError(f"dual-engine mismatch on {key}: {e1[key]!r} vs {e2[key]!r}")
    for key in AGREE_SEARCH:
        if e1["search"][key] != e2["search"][key]:
            raise ValueError(f"dual-engine mismatch on search.{key}: {e1['search'][key]!r} vs {e2['search'][key]!r}")
    for e in (e1, e2):
        if e["search"]["queries"] != e["search"]["queries_expected"]:
            raise ValueError(f"search.queries != queries_expected in {e['engine']}")
    for key in AGREE_STAGE2:
        # Synthetic --tamper-w4 mutates syn_G0 without altering G_0, so G_0 e != 0 on the injected vector
        # and G_1 e can depend on the G_1 basis (ascending vs descending monomial order).  Every genuine
        # untampered run has G_0 e = 0 and must match stage2.harmful identically; tampered runs must still
        # match accepted, accepted_by_slack, least_accepted_weight, least_accepted_cols, and d_ge_5.
        if key == "harmful" and e1.get("tamper_w4") is True:
            continue
        if e1["stage2"][key] != e2["stage2"][key]:
            raise ValueError(f"dual-engine mismatch on stage2.{key}: {e1['stage2'][key]!r} vs {e2['stage2'][key]!r}")
    if (e1["moments"] is None) != (e2["moments"] is None):
        raise ValueError("only one engine reported moments")
    if e1["moments"] is not None:
        for key in AGREE_MOMENTS:
            if e1["moments"][key] != e2["moments"][key]:
                raise ValueError(f"dual-engine mismatch on moments.{key}: {e1['moments'][key]!r} vs {e2['moments'][key]!r}")
        for e in (e1, e2):
            m = e["moments"]
            if m["s0_anchors"] <= 0:
                raise ValueError(f"invalid moments.s0_anchors in {e['engine']}")
            exp_dir = m["s0_anchors"] * comb(m["rows"] - 1, 2) + m["p_anchors"] * comb(e["k"] - 1, 2)
            if m["triples_direct"] != exp_dir:
                raise ValueError(f"moments.triples_direct mismatch in {e['engine']}: {m['triples_direct']} vs {exp_dir}")
    if e1["engine"] != "msd_phase14_engine1" or e2["engine"] != "msd_phase14_engine2":
        raise ValueError("unexpected engine names")
    if e1["algorithm"] == e2["algorithm"]:
        raise ValueError("engines report identical algorithm tags")
    for e in (e1, e2):
        st = e["stage2"]
        if st["max_slack_weight"] != MAX_STAGE2_SLACK:
            raise ValueError(f"unexpected stage2.max_slack_weight={st['max_slack_weight']!r} != {MAX_STAGE2_SLACK} in {e['engine']}")
        if st["lifts"] != expected_lifts(e):
            raise ValueError(f"lift counts disagree with searched closed form in {e['engine']}")
        exp_u = expected_unsearched_slack_words(e)
        if st["unsearched_slack_words"] != exp_u:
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
        "engine1": {"path": "scripts/msd_phase14_engine1.c", "sha256": sha256_file(ENGINE1_SRC)},
        "engine2": {"path": "scripts/msd_phase14_engine2.c", "sha256": sha256_file(ENGINE2_SRC)},
    }


def _verify_retained_provenance(
    doc: dict[str, Any],
    path: Path,
    current_pins: dict[str, dict[str, str]],
    current_flags: list[str],
) -> None:
    if doc.get("engine_sources") != current_pins or doc.get("compiler_flags") != current_flags:
        raise ValueError(
            f"cannot retain records from {path.name} during partial --write --only: "
            "recorded engine_sources or compiler_flags do not match current engine sources/flags; "
            "run a full --write regeneration instead"
        )


def _load_retained_artifacts_for_write(
    phase14_dir: Path,
    selected: list[str],
    current_pins: dict[str, dict[str, str]],
    current_flags: list[str],
) -> tuple[dict[str, Any] | None, dict[str, Any], dict[str, Any]]:
    selected_set = set(selected)
    retained_cert: dict[str, Any] | None = None
    inj_controls: dict[str, Any] = {}
    ctrl_designs: dict[str, Any] = {}

    cert_path = phase14_dir / CERT_FILE
    if "main" not in selected_set and cert_path.exists():
        doc = load_strict_json(cert_path)
        _verify_retained_provenance(doc, cert_path, current_pins, current_flags)
        retained_cert = doc

    inj_path = phase14_dir / INJ_FILE
    if inj_path.exists() and not set(INJECT_STEPS).issubset(selected_set):
        doc = load_strict_json(inj_path)
        existing_controls = doc.get("controls", {})
        if not isinstance(existing_controls, dict):
            raise ValueError(f"malformed controls map in {inj_path}")
        retained = {k: v for k, v in existing_controls.items() if k not in selected_set}
        if retained:
            _verify_retained_provenance(doc, inj_path, current_pins, current_flags)
            inj_controls = retained

    ctrl_path = phase14_dir / CTRL_FILE
    if ctrl_path.exists() and not set(CONTROL_DESIGN_STEPS).issubset(selected_set):
        doc = load_strict_json(ctrl_path)
        existing_controls = doc.get("controls", {})
        if not isinstance(existing_controls, dict):
            raise ValueError(f"malformed controls map in {ctrl_path}")
        retained = {k: v for k, v in existing_controls.items() if k not in selected_set}
        if retained:
            _verify_retained_provenance(doc, ctrl_path, current_pins, current_flags)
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
        "schema": "msd_phase14_certificate_v1",
        "name": FACTORY_META["name"],
        "role": FACTORY_META["role"],
        "parameters": {"n": n, "k": k, "d": d, "r_chk": e1["r_chk"], "N_rows": k + e1["r_chk"]},
        "gamma_9dp": list(decimal_bounds(glo, ghi, 9)),
        "gamma_80dp": gamma_80dp(n, k, d),
        "dk_minus_n": d * k - n,
        "design_file": f"data/msd_triorthogonal/phase14/designs/{MAIN_DESIGN}",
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
    if step == "ctrl_weakened_r125_copy0_w4" and first_w != 3:
        raise ValueError(f"positive control design {step} expected harmful weight 3, got {first_w}")
    if step in ("ctrl_copy0_w15", "baseline_phase13_w15", "baseline_phase12_w4") and first_w is not None:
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


def main() -> None:
    ap = argparse.ArgumentParser()
    mode = ap.add_mutually_exclusive_group(required=True)
    mode.add_argument("--write", action="store_true")
    mode.add_argument("--replay", type=Path)
    ap.add_argument("--only", action="append", choices=list(STEPS.keys()))
    ap.add_argument("--threads", type=int, default=3)
    args = ap.parse_args()
    if args.threads < 1 or args.threads > 8:
        raise ValueError("--threads must be in 1..8")

    selected = args.only if args.only else list(STEPS.keys())
    dest = PHASE14_DIR if args.write else args.replay
    if dest is None:
        raise ValueError("missing output destination")
    _reject_symlink_path(dest)
    if not args.write and dest.resolve() == PHASE14_DIR.resolve():
        raise ValueError("refusing --replay into protected Phase 14 evidence directory")
    dest.mkdir(parents=True, exist_ok=True)

    current_pins = _engine_sources_pin()
    retained_cert: dict[str, Any] | None = None
    inj_controls: dict[str, Any] = {}
    ctrl_designs: dict[str, Any] = {}
    if args.write:
        retained_cert, inj_controls, ctrl_designs = _load_retained_artifacts_for_write(
            PHASE14_DIR, selected, current_pins, CFLAGS
        )

    with tempfile.TemporaryDirectory(prefix="msd_p14_build_") as td:
        td_path = Path(td)
        e1_bin, e2_bin = compile_engines(td_path)

        cert_obj: dict[str, Any] | None = None
        for step in selected:
            print(f"Running step {step} on {args.threads} threads...", flush=True)
            e1, e2, cmds = run_step(step, e1_bin, e2_bin, args.threads, td_path)
            print(
                f"  OK {step}: E1={e1['timings_sec']['total']:.2f}s E2={e2['timings_sec']['total']:.2f}s (exact match)",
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
                if strip_volatile(load_strict_json(PHASE14_DIR / CERT_FILE)) != strip_volatile(cert_obj):
                    mismatches.append(CERT_FILE)
            for step in selected:
                if step in INJECT_STEPS:
                    if strip_volatile(load_strict_json(PHASE14_DIR / INJ_FILE)["controls"][step]) != strip_volatile(inj_controls[step]):
                        mismatches.append(f"{INJ_FILE}:{step}")
                elif step in CONTROL_DESIGN_STEPS:
                    if strip_volatile(load_strict_json(PHASE14_DIR / CTRL_FILE)["controls"][step]) != strip_volatile(ctrl_designs[step]):
                        mismatches.append(f"{CTRL_FILE}:{step}")
            if mismatches:
                print("REPLAY MISMATCH: " + ", ".join(mismatches), file=sys.stderr)
                sys.exit(1)

        if cert_obj is not None:
            safe_atomic_write_json(dest / CERT_FILE, cert_obj)

        if inj_controls and (not args.write or any(s in INJECT_STEPS for s in selected)):
            inj_doc = {
                "schema": "msd_phase14_injected_fault_controls_v1",
                "compiler_flags": CFLAGS,
                "engine_sources": current_pins,
                "controls": inj_controls,
            }
            safe_atomic_write_json(dest / INJ_FILE, inj_doc)

        if ctrl_designs and (not args.write or any(s in CONTROL_DESIGN_STEPS for s in selected)):
            ctrl_doc = {
                "schema": "msd_phase14_control_designs_v1",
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
                comps = compute_phase14_comparisons(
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
                        "cert_file": f"data/msd_triorthogonal/phase14/{CERT_FILE}",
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
                "schema": "msd_phase14_summary_v1",
                "compiler_flags": CFLAGS,
                "engine_sources": current_pins,
                "steps_present": present,
                "steps_missing": missing,
                "certified_factories": certified_list,
            }
            safe_atomic_write_json(dest / SUMMARY_FILE, summary)
            print(f"OK: wrote Phase 14 artifacts (steps present: {len(present)}/{len(STEPS)})")
        else:
            print(f"OK: replay matches the stored results ({len(selected)} steps)")


if __name__ == "__main__":
    main()
