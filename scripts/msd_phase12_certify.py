r"""Phase 12 certification pipeline: two independent exact C11 engines on the pure-T factory ``[[55904, 9632, 8]]``.

The factory is the quadratic (u | u+v) parent on RM(6, 15) and RM(2, 15) punctured once on each point of a
set P of 9,632 points contained in the zero set Z(f) (13,072 points) of the degree-4 localization polynomial
f in RM(4, 15), invariant under the hyperplane group C_43 : C_2 (order 86).  Because f * RM(2, 15) lies in
rowspace(A_0) and d(RM(2, 15)^perp) = 8, every base codeword y in D = A_0^perp of weight <= 7 is supported
entirely inside R = Z(f) \ P (3,440 points, r_R = 196 localized base checks).

Both engines are compiled with
``-std=c11 -O3 -Wall -Wextra -Werror -DNDEBUG -fsanitize=undefined -fno-sanitize-recover=all -pthread``:
  * Engine 1 ``scripts/msd_phase12_engine1.c`` (ascending monomials, forward Gauss-Jordan, Mobius f-eval,
    chained pass buckets with L2 max_t1_hi filter, open-addressing hash Stage 2, 8-wide Gray-code w7 scan,
    forward orbit-reduced moments);
  * Engine 2 ``scripts/msd_phase12_engine2.c`` (descending monomials, reverse RREF + point-evaluation A_0,
    direct monomial f-eval, verified-invertible 256-bit GF(2) check scramble, mirrored canonical order with
    flat counting-sorted arrays and min_t3_lo filter, binary-search sorted Stage 2, 4-wide counting-order
    w7 scan, reversed orbit-reduced moments).

All runtime invariants are enforced via explicit exceptions (zero ``assert`` statements so ``python3 -O``
enforces every check), strict JSON parsing (rejecting duplicate keys, CRLF, and NaN/Infinity), and
symlink-safe atomic output writes (validate-before-write).

Usage:
  uv run python scripts/msd_phase12_certify.py --write [--only STEP ...] [--threads 3]
  uv run python scripts/msd_phase12_certify.py --replay DIR [--only STEP ...] [--threads 3]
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
from msd_phase12_lemma41 import compute_phase12_comparisons, gamma_80dp, load_strict_json  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
DATA = ROOT / "data" / "msd_triorthogonal"
PHASE12_DIR = DATA / "phase12"
DESIGNS_DIR = PHASE12_DIR / "designs"
PHASE11_DESIGN_PATH = DATA / "phase11" / "designs" / "uuv_rm2_l13_r5_hyper12_c156_s0_14042_2342.json"
ENGINE1_SRC = ROOT / "scripts" / "msd_phase12_engine1.c"
ENGINE2_SRC = ROOT / "scripts" / "msd_phase12_engine2.c"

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

MAIN_DESIGN = "uuv_rm2_l15_r6_hyper14_c86_s0_55904_9632.json"
COPY0_DESIGN = "control_copy0_55904_9632.json"
CTRL_R36_DESIGN = "control_localized_r36_copy0_55744_9792.json"

SLACK_KINDS = ["none", "P", "PP", "K", "PPP", "PK"]
SLACK_FIELD = {"none": "none", "P": "one_P", "PP": "two_P", "K": "pair_K", "PPP": "three_P", "PK": "one_P_and_pair_K"}
SLACK_WEIGHT = {"none": 0, "P": 1, "PP": 2, "K": 2, "PPP": 3, "PK": 3}

STEPS: dict[str, dict[str, Any]] = {
    "main": {"design": f"data/msd_triorthogonal/phase12/designs/{MAIN_DESIGN}", "args": ["--max-weight", "7", "--check-moments"]},
    **{
        f"main_inject_{kind}": {
            "design": f"data/msd_triorthogonal/phase12/designs/{MAIN_DESIGN}",
            "args": ["--max-weight", "4", "--tamper-w4", "--tamper-slack", kind],
        }
        for kind in SLACK_KINDS
    },
    "ctrl_copy0_w4": {"design": f"data/msd_triorthogonal/phase12/designs/{COPY0_DESIGN}", "args": ["--max-weight", "4"]},
    "ctrl_localized_r36_copy0_w4": {
        "design": f"data/msd_triorthogonal/phase12/designs/{CTRL_R36_DESIGN}",
        "args": ["--max-weight", "4"],
    },
    "baseline_phase11_w4": {
        "design": "data/msd_triorthogonal/phase11/designs/uuv_rm2_l13_r5_hyper12_c156_s0_14042_2342.json",
        "args": ["--max-weight", "4"],
    },
}
INJECT_STEPS = [f"main_inject_{kind}" for kind in SLACK_KINDS]
CONTROL_DESIGN_STEPS = ["ctrl_copy0_w4", "ctrl_localized_r36_copy0_w4", "baseline_phase11_w4"]

CERT_FILE = "qc-msd-55904-9632-8.json"
INJ_FILE = "injected_fault_controls.json"
CTRL_FILE = "control_designs.json"
COMP_FILE = "phase12_comparisons.json"
SUMMARY_FILE = "phase12_summary.json"

FACTORY_META = {"name": "L15_r6_hyper14_c86_s0_k9632", "role": "d8_localized_two_stage_rR196", "target_d": 8}

VOLATILE_KEYS = {"timings_sec", "elapsed_sec", "search_sec", "moments_sec", "commands"}

AGREE_TOP = (
    ["schema", "family", "mode", "L", "r", "s", "n", "k", "r_chk", "n_parent", "dim_A", "dim_B", "G1_identity_and_G0_zero_on_punctures"]
    + ["aut_declared", "aut_group_verified", "aut_field_bits", "aut_group_order", "max_kept_orbit_size", "aut_kept_orbits", "base"]
    + ["tamper_w4", "tamper_w7", "tamper_slack", "tamper_base_weight", "base_words_all_w1_to_w4", "base_words"]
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
    """Reject symlinks at target or any ancestor created/traversed under CWD or ROOT."""
    parts = target.parts
    if not parts:
        raise ValueError("empty path")
    cur = Path(parts[0])
    for part in parts[1:]:
        cur = cur / part
        if cur.is_symlink():
            raise ValueError(f"refusing to traverse or write through symlink: {cur}")


def safe_atomic_write_json(path: Path, obj: Any) -> None:
    """Validate JSON serialization first, check no symlinks, then atomically write."""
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
    e1 = build_dir / "msd_phase12_engine1"
    e2 = build_dir / "msd_phase12_engine2"
    subprocess.run(["gcc", *CFLAGS, str(ENGINE1_SRC), "-o", str(e1)], check=True)
    subprocess.run(["gcc", *CFLAGS, str(ENGINE2_SRC), "-o", str(e2)], check=True)
    return e1, e2


def lemma1_exact(L: int, r: int) -> dict[str, Any]:
    max_deg = max(2 * r + 2, r + 4, 6)
    if not max_deg < L:
        raise ValueError(f"triorthogonality condition violated: {max_deg} >= {L}")
    if not all((1 << (L - e)) % 2 == 0 for e in range(max_deg + 1)):
        raise ValueError("monomial of degree < L has odd weight")
    return {
        "family": "uuv_rm2",
        "L": L,
        "r": r,
        "condition": f"2r + 2 = {2 * r + 2} < L = {L}",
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
    return [
        st["canonical_words"][w - 1] * lifts_per_word(st["kept_copies_of_P"], st["base_points"], w, min(top - w, cap))
        if w <= top
        else 0
        for w in range(1, 8)
    ]


def expected_unsearched_slack_words(e: dict[str, Any]) -> list[int]:
    st = e["stage2"]
    top = st["max_total_weight"]
    cap = st["max_slack_weight"]
    return [st["canonical_words"][w - 1] if (w <= top and top - w > cap) else 0 for w in range(1, 8)]


def check_agreement(e1: dict[str, Any], e2: dict[str, Any]) -> None:
    for key in AGREE_TOP:
        if key not in e1 or key not in e2:
            raise ValueError(f"engine output lacks {key!r}")
        if e1[key] != e2[key]:
            raise ValueError(f"dual-engine mismatch on {key}: {e1[key]!r} vs {e2[key]!r}")
    for key in AGREE_SEARCH:
        if e1["search"][key] != e2["search"][key]:
            raise ValueError(f"dual-engine mismatch on search.{key}: {e1['search'][key]!r} vs {e2['search'][key]!r}")
    for key in AGREE_STAGE2:
        if e1["stage2"][key] != e2["stage2"][key]:
            raise ValueError(f"dual-engine mismatch on stage2.{key}: {e1['stage2'][key]!r} vs {e2['stage2'][key]!r}")
    if (e1["moments"] is None) != (e2["moments"] is None):
        raise ValueError("only one engine reported moments")
    if e1["moments"] is not None:
        for key in AGREE_MOMENTS:
            if e1["moments"][key] != e2["moments"][key]:
                raise ValueError(f"dual-engine mismatch on moments.{key}: {e1['moments'][key]!r} vs {e2['moments'][key]!r}")
        if e1["moments"]["triples_direct"] != e2["moments"]["triples_direct"]:
            raise ValueError(
                f"dual-engine mismatch on moments.triples_direct: {e1['moments']['triples_direct']} vs {e2['moments']['triples_direct']}"
            )
    if e1["engine"] != "msd_phase12_engine1" or e2["engine"] != "msd_phase12_engine2":
        raise ValueError("unexpected engine names")
    if e1["algorithm"] == e2["algorithm"]:
        raise ValueError("engines report identical algorithm tags")
    for e in (e1, e2):
        st = e["stage2"]
        if st["lifts"] != expected_lifts(e):
            raise ValueError(f"lift counts disagree with searched closed form in {e['engine']}")
        exp_u = expected_unsearched_slack_words(e)
        if st["unsearched_slack_words"] != exp_u:
            raise ValueError(f"unsearched_slack_words mismatch in {e['engine']}")
        if st["slack_coverage_complete"] is not (sum(exp_u) == 0):
            raise ValueError(f"slack_coverage_complete mismatch in {e['engine']}")
        cap = st["max_slack_weight"]
        top = st["max_total_weight"]
        for j in range(5, 10):
            if e[f"d_ge_{j}"] is True:
                for w in range(1, min(j, top + 1)):
                    if st["canonical_words"][w - 1] > 0 and (j - 1 - w) > cap:
                        raise ValueError(f"false d_ge_{j} with unsearched slack at w={w} in {e['engine']}")


def run_step(step: str, e1_bin: Path, e2_bin: Path, threads: int, progress: bool, out_dir: Path) -> tuple[dict[str, Any], dict[str, Any], dict[str, Any]]:
    spec = STEPS[step]
    design_rel = spec["design"]
    design_path = ROOT / design_rel
    extra = ["--progress"] if progress else []
    outs = []
    cmds = {}
    for tag, exe in (("engine1", e1_bin), ("engine2", e2_bin)):
        jpath = out_dir / f"{step}_{tag}.json"
        cmd = ["nice", "-n", "15", str(exe), "--design", str(design_path), *spec["args"], "--threads", str(threads), *extra, "--json-out", str(jpath)]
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
        and e1["d_ge_8"] is True
        and e1["d_ge_9"] is False
        and e1["stage2"]["slack_coverage_complete"] is True
        and e1["explicit_witness_verified"] is True
        and e1["moments"] is not None
        and e1["moments"]["passed"] is True
    ):
        raise ValueError("main factory failed certification gate")
    glo, ghi = gamma_interval(n, k, d, terms=120)
    return {
        "schema": "msd_phase12_certificate_v1",
        "name": FACTORY_META["name"],
        "role": FACTORY_META["role"],
        "parameters": {"n": n, "k": k, "d": d, "r_chk": e1["r_chk"], "N_rows": k + e1["r_chk"]},
        "gamma_9dp": list(decimal_bounds(glo, ghi, 9)),
        "gamma_80dp": gamma_80dp(n, k, d),
        "dk_minus_n": d * k - n,
        "design_file": f"data/msd_triorthogonal/phase12/designs/{MAIN_DESIGN}",
        "design_sha256": sha256_file(design_path),
        "triorthogonality_lemma": lemma1_exact(e1["L"], e1["r"]),
        "compiler_flags": CFLAGS,
        "engine_sources": {
            "engine1": {"path": "scripts/msd_phase12_engine1.c", "sha256": sha256_file(ENGINE1_SRC)},
            "engine2": {"path": "scripts/msd_phase12_engine2.c", "sha256": sha256_file(ENGINE2_SRC)},
        },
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
    first_w = next((w for w in range(1, 8) if harm[w - 1] > 0), None)
    if step == "ctrl_localized_r36_copy0_w4" and first_w is None:
        raise ValueError(f"positive control design {step} found no harmful lift")
    if step in ("ctrl_copy0_w4", "baseline_phase11_w4") and first_w is not None:
        raise ValueError(f"control design {step} unexpectedly found a harmful lift at w={first_w}")
    return {
        "step": step,
        "design_file": design_rel,
        "design_sha256": sha256_file(ROOT / design_rel),
        "dual_engine_agreement": True,
        "least_harmful_weight": first_w,
        "d_ge_flags": {f"d_ge_{j}": e1[f"d_ge_{j}"] for j in range(5, 10)},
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
    ap.add_argument("--progress", action="store_true")
    args = ap.parse_args()
    if args.threads < 1 or args.threads > 8:
        raise ValueError("--threads must be in 1..8")

    selected = args.only if args.only else list(STEPS.keys())
    dest = PHASE12_DIR if args.write else args.replay
    if dest is None:
        raise ValueError("missing output destination")
    _reject_symlink_path(dest)
    if not args.write and dest.resolve() == PHASE12_DIR.resolve():
        raise ValueError("refusing --replay into protected Phase 12 evidence directory")
    dest.mkdir(parents=True, exist_ok=True)

    with tempfile.TemporaryDirectory(prefix="msd_p12_build_") as td:
        td_path = Path(td)
        e1_bin, e2_bin = compile_engines(td_path)

        inj_controls: dict[str, Any] = {}
        ctrl_designs: dict[str, Any] = {}
        if args.write:
            if (PHASE12_DIR / INJ_FILE).exists():
                inj_controls = load_strict_json(PHASE12_DIR / INJ_FILE).get("controls", {})
            if (PHASE12_DIR / CTRL_FILE).exists():
                ctrl_designs = load_strict_json(PHASE12_DIR / CTRL_FILE).get("controls", {})

        cert_obj: dict[str, Any] | None = None
        for step in selected:
            print(f"Running step {step} on {args.threads} threads...", flush=True)
            e1, e2, cmds = run_step(step, e1_bin, e2_bin, args.threads, args.progress, td_path)
            print(
                f"  OK {step}: E1={e1['timings_sec']['elapsed_sec']:.2f}s E2={e2['timings_sec']['elapsed_sec']:.2f}s (exact match)",
                flush=True,
            )
            if step == "main":
                cert_obj = build_cert_record(e1, e2, cmds)
            elif step in INJECT_STEPS:
                inj_controls[step] = build_inject_entry(step, e1, e2, cmds)
            elif step in CONTROL_DESIGN_STEPS:
                ctrl_designs[step] = build_control_entry(step, e1, e2, cmds)

        if not args.write:
            # Validate BEFORE writing replay files!
            mismatches: list[str] = []
            if "main" in selected:
                if cert_obj is None:
                    raise ValueError("main step produced no certificate")
                s_old = strip_volatile(load_strict_json(PHASE12_DIR / CERT_FILE))
                s_new = strip_volatile(cert_obj)
                if s_old != s_new:
                    mismatches.append(CERT_FILE)
            for step in selected:
                if step in INJECT_STEPS:
                    old_c = strip_volatile(load_strict_json(PHASE12_DIR / INJ_FILE)["controls"][step])
                    new_c = strip_volatile(inj_controls[step])
                    if old_c != new_c:
                        mismatches.append(f"{INJ_FILE}:{step}")
                elif step in CONTROL_DESIGN_STEPS:
                    old_c = strip_volatile(load_strict_json(PHASE12_DIR / CTRL_FILE)["controls"][step])
                    new_c = strip_volatile(ctrl_designs[step])
                    if old_c != new_c:
                        mismatches.append(f"{CTRL_FILE}:{step}")
            if mismatches:
                print("REPLAY MISMATCH: " + ", ".join(mismatches), file=sys.stderr)
                sys.exit(1)

        if cert_obj is not None:
            safe_atomic_write_json(dest / CERT_FILE, cert_obj)

        if inj_controls:
            inj_doc = {
                "schema": "msd_phase12_injected_fault_controls_v1",
                "compiler_flags": CFLAGS,
                "engine_sources": {
                    "engine1": {"path": "scripts/msd_phase12_engine1.c", "sha256": sha256_file(ENGINE1_SRC)},
                    "engine2": {"path": "scripts/msd_phase12_engine2.c", "sha256": sha256_file(ENGINE2_SRC)},
                },
                "controls": inj_controls,
            }
            safe_atomic_write_json(dest / INJ_FILE, inj_doc)

        if ctrl_designs:
            ctrl_doc = {
                "schema": "msd_phase12_control_designs_v1",
                "compiler_flags": CFLAGS,
                "engine_sources": {
                    "engine1": {"path": "scripts/msd_phase12_engine1.c", "sha256": sha256_file(ENGINE1_SRC)},
                    "engine2": {"path": "scripts/msd_phase12_engine2.c", "sha256": sha256_file(ENGINE2_SRC)},
                },
                "controls": ctrl_designs,
            }
            safe_atomic_write_json(dest / CTRL_FILE, ctrl_doc)

        if args.write:
            if cert_obj is None and (PHASE12_DIR / CERT_FILE).exists():
                cert_obj = load_strict_json(PHASE12_DIR / CERT_FILE)
            if cert_obj is not None:
                p = cert_obj["parameters"]
                comps = compute_phase12_comparisons(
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
                        "cert_file": f"data/msd_triorthogonal/phase12/{CERT_FILE}",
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
                "schema": "msd_phase12_summary_v1",
                "steps_present": present,
                "steps_missing": missing,
                "certified_factories": certified_list,
            }
            safe_atomic_write_json(dest / SUMMARY_FILE, summary)
            print(f"OK: wrote Phase 12 artifacts (steps present: {len(present)}/{len(STEPS)})")
        else:
            print(f"OK: replay matches the stored results ({len(selected)} steps)")


if __name__ == "__main__":
    main()
