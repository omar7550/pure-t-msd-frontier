"""Phase 11 certification pipeline: two independent exact C11 engines on the pure-T factory ``[[14042, 2342, 8]]``.

The factory is the quadratic (u | u+v) parent on RM(5, 13) and RM(2, 13) punctured once on each point of a
set P of 2,342 points invariant under the hyperplane group C_13 : C_12 (order 156).  Its base code D (5,850
points, r_D = 38 checks) has words of weights 4, 5, 6 and 7 (including over 1.1 billion canonical weight-7
base words).  Both engines run the full two-stage reduction (stage 1 enumerates all words of D up to weight 7
up to the verified group; stage 2 streams every lift of weight <= 7 against G_0 e = 0 on the reconstructed
130-check factory matrix).

Both engines are compiled with
``-std=c11 -O3 -Wall -Wextra -Werror -DNDEBUG -fsanitize=undefined -fno-sanitize-recover=all -pthread``:
  * Engine 1 ``scripts/msd_phase11_engine1.c`` (forward row Gauss-Jordan, chained pass buckets with
    L2-resident max_t1_hi filter, open-addressing hash Stage 2, 8-wide Gray-code weight-7 scan);
  * Engine 2 ``scripts/msd_phase11_engine2.c`` (reverse RREF + point-evaluation reduction, invertible GF(2)
    basis scramble, mirrored canonical order with flat counting-sorted arrays and min_t3_lo filter,
    binary-search sorted Stage 2, 4-wide counting-order weight-7 scan).

Usage:
  uv run python scripts/msd_phase11_certify.py --write [--only STEP ...]
  uv run python scripts/msd_phase11_certify.py --replay DIR [--only STEP ...]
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
from msd_phase11_lemma41 import compute_phase11_comparisons  # noqa: E402
from msd_phase9_lemma41 import gamma_80dp  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
DATA = ROOT / "data" / "msd_triorthogonal"
PHASE11_DIR = DATA / "phase11"
DESIGNS_DIR = PHASE11_DIR / "designs"
ENGINE1_SRC = ROOT / "scripts" / "msd_phase11_engine1.c"
ENGINE2_SRC = ROOT / "scripts" / "msd_phase11_engine2.c"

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

MAIN_DESIGN = "uuv_rm2_l13_r5_hyper12_c156_s0_14042_2342.json"
COPY0_DESIGN = "control_copy0_14042_2342.json"
FIXED_DESIGN = "control_fixed_points_14042_2342.json"

SLACK_KINDS = ["none", "P", "PP", "K", "PPP", "PK"]
SLACK_FIELD = {"none": "none", "P": "one_P", "PP": "two_P", "K": "pair_K", "PPP": "three_P", "PK": "one_P_and_pair_K"}
SLACK_WEIGHT = {"none": 0, "P": 1, "PP": 2, "K": 2, "PPP": 3, "PK": 3}

STEPS: dict[str, dict[str, Any]] = {
    "main": {"design": MAIN_DESIGN, "args": ["--max-weight", "7", "--check-moments"]},
    **{
        f"main_inject_{kind}": {"design": MAIN_DESIGN, "args": ["--max-weight", "4", "--tamper-w4", "--tamper-slack", kind]}
        for kind in SLACK_KINDS
    },
    "ctrl_copy0_w4": {"design": COPY0_DESIGN, "args": ["--max-weight", "4"]},
    "ctrl_fixed_points_w5": {"design": FIXED_DESIGN, "args": ["--max-weight", "5"]},
}
INJECT_STEPS = [f"main_inject_{kind}" for kind in SLACK_KINDS]
CONTROL_DESIGN_STEPS = ["ctrl_copy0_w4", "ctrl_fixed_points_w5"]

CERT_FILE = "qc-msd-14042-2342-8.json"
INJ_FILE = "injected_fault_controls.json"
CTRL_FILE = "control_designs.json"
COMP_FILE = "phase11_comparisons.json"
SUMMARY_FILE = "phase11_summary.json"

FACTORY_META = {"name": "L13_r5_hyper12_c156_s0_k2342", "role": "d8_two_stage_reduction_rD38", "target_d": 8}

VOLATILE_KEYS = {"timings_sec", "elapsed_sec", "search_sec", "moments_sec"}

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


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def strip_volatile(obj: Any) -> Any:
    if isinstance(obj, dict):
        return {k: strip_volatile(v) for k, v in obj.items() if k not in VOLATILE_KEYS}
    if isinstance(obj, list):
        return [strip_volatile(v) for v in obj]
    return obj


def compile_engines(build_dir: Path) -> tuple[Path, Path]:
    e1 = build_dir / "msd_phase11_engine1"
    e2 = build_dir / "msd_phase11_engine2"
    subprocess.run(["gcc", *CFLAGS, str(ENGINE1_SRC), "-o", str(e1)], check=True)
    subprocess.run(["gcc", *CFLAGS, str(ENGINE2_SRC), "-o", str(e2)], check=True)
    return e1, e2


def lemma1_exact(L: int, r: int) -> dict[str, Any]:
    max_deg = max(2 * r + 2, r + 4, 6)
    if not max_deg < L:
        raise ValueError(f"triorthogonality condition violated: {max_deg} >= {L}")
    if not all((1 << (L - e)) % 2 == 0 for e in range(max_deg + 1)):
        raise RuntimeError("monomial of degree < L has odd weight")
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
    if e1["engine"] != "msd_phase11_engine1" or e2["engine"] != "msd_phase11_engine2":
        raise RuntimeError("unexpected engine names")
    if e1["algorithm"] == e2["algorithm"]:
        raise RuntimeError("engines report identical algorithm tags")
    for e in (e1, e2):
        if e["stage2"]["lifts"] != expected_lifts(e):
            raise RuntimeError(f"lift counts disagree with closed form in {e['engine']}")


def run_step(step: str, e1_bin: Path, e2_bin: Path, threads: int, progress: bool, out_dir: Path) -> tuple[dict[str, Any], dict[str, Any], dict[str, Any]]:
    spec = STEPS[step]
    design_path = DESIGNS_DIR / spec["design"]
    extra = ["--progress"] if progress else []
    outs = []
    cmds = {}
    for tag, exe in (("engine1", e1_bin), ("engine2", e2_bin)):
        jpath = out_dir / f"{step}_{tag}.json"
        cmd = ["nice", "-n", "15", str(exe), "--design", str(design_path), *spec["args"], "--threads", str(threads), *extra, "--json-out", str(jpath)]
        subprocess.run(cmd, check=True)
        outs.append(json.loads(jpath.read_text(encoding="utf-8")))
        cmds[tag] = ["nice", "-n", "15", f"<{tag}>", "--design", f"data/msd_triorthogonal/phase11/designs/{spec['design']}", *spec["args"], "--threads", str(threads)]
    check_agreement(outs[0], outs[1])
    return outs[0], outs[1], cmds


def build_cert_record(e1: dict[str, Any], e2: dict[str, Any], cmds: dict[str, Any]) -> dict[str, Any]:
    design_path = DESIGNS_DIR / MAIN_DESIGN
    n, k, d = e1["n"], e1["k"], FACTORY_META["target_d"]
    if not (e1["G1_identity_and_G0_zero_on_punctures"] and e1["base"]["hypotheses_verified"] and e1["d_ge_8"] is True and e1["d_ge_9"] is False and e1["explicit_witness_verified"] and e1["moments"]["passed"]):
        raise RuntimeError("main factory failed certification gate")
    glo, ghi = gamma_interval(n, k, d, terms=120)
    return {
        "schema": "msd_phase11_certificate_v1",
        "name": FACTORY_META["name"],
        "role": FACTORY_META["role"],
        "parameters": {"n": n, "k": k, "d": d, "r_chk": e1["r_chk"], "N_rows": k + e1["r_chk"]},
        "gamma_9dp": list(decimal_bounds(glo, ghi, 9)),
        "gamma_80dp": gamma_80dp(n, k, d),
        "dk_minus_n": d * k - n,
        "design_file": f"data/msd_triorthogonal/phase11/designs/{MAIN_DESIGN}",
        "design_sha256": sha256_file(design_path),
        "triorthogonality_lemma": lemma1_exact(e1["L"], e1["r"]),
        "compiler_flags": CFLAGS,
        "engine_sources": {
            "engine1": {"path": "scripts/msd_phase11_engine1.c", "sha256": sha256_file(ENGINE1_SRC)},
            "engine2": {"path": "scripts/msd_phase11_engine2.c", "sha256": sha256_file(ENGINE2_SRC)},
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
        raise RuntimeError(f"injected fault control {step} did not trigger as expected")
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
    design_name = STEPS[step]["design"]
    harm = e1["stage2"]["harmful"]
    first_w = next((w for w in range(1, 8) if harm[w - 1] > 0), None)
    if first_w is None:
        raise RuntimeError(f"control design {step} found no harmful lift")
    return {
        "step": step,
        "design_file": f"data/msd_triorthogonal/phase11/designs/{design_name}",
        "design_sha256": sha256_file(DESIGNS_DIR / design_name),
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

    selected = args.only if args.only else list(STEPS.keys())
    dest = PHASE11_DIR if args.write else args.replay
    dest.mkdir(parents=True, exist_ok=True)

    with tempfile.TemporaryDirectory(prefix="msd_p11_build_") as td:
        td_path = Path(td)
        e1_bin, e2_bin = compile_engines(td_path)

        # Load existing stored JSONs when doing partial --write
        inj_controls: dict[str, Any] = {}
        ctrl_designs: dict[str, Any] = {}
        if args.write:
            if (PHASE11_DIR / INJ_FILE).exists():
                inj_controls = json.loads((PHASE11_DIR / INJ_FILE).read_text(encoding="utf-8")).get("controls", {})
            if (PHASE11_DIR / CTRL_FILE).exists():
                ctrl_designs = json.loads((PHASE11_DIR / CTRL_FILE).read_text(encoding="utf-8")).get("controls", {})

        cert_obj = None
        for step in selected:
            print(f"Running step {step} on {args.threads} threads...", flush=True)
            e1, e2, cmds = run_step(step, e1_bin, e2_bin, args.threads, args.progress, td_path)
            print(f"  OK {step}: E1={e1['timings_sec']['elapsed_sec']:.2f}s E2={e2['timings_sec']['elapsed_sec']:.2f}s (exact match)", flush=True)
            if step == "main":
                cert_obj = build_cert_record(e1, e2, cmds)
                (dest / CERT_FILE).write_text(json.dumps(cert_obj, indent=2) + "\n", encoding="utf-8")
            elif step in INJECT_STEPS:
                inj_controls[step] = build_inject_entry(step, e1, e2, cmds)
            elif step in CONTROL_DESIGN_STEPS:
                ctrl_designs[step] = build_control_entry(step, e1, e2, cmds)

        if inj_controls:
            inj_doc = {
                "schema": "msd_phase11_injected_fault_controls_v1",
                "compiler_flags": CFLAGS,
                "engine_sources": {
                    "engine1": {"path": "scripts/msd_phase11_engine1.c", "sha256": sha256_file(ENGINE1_SRC)},
                    "engine2": {"path": "scripts/msd_phase11_engine2.c", "sha256": sha256_file(ENGINE2_SRC)},
                },
                "controls": inj_controls,
            }
            (dest / INJ_FILE).write_text(json.dumps(inj_doc, indent=2) + "\n", encoding="utf-8")

        if ctrl_designs:
            ctrl_doc = {
                "schema": "msd_phase11_control_designs_v1",
                "compiler_flags": CFLAGS,
                "engine_sources": {
                    "engine1": {"path": "scripts/msd_phase11_engine1.c", "sha256": sha256_file(ENGINE1_SRC)},
                    "engine2": {"path": "scripts/msd_phase11_engine2.c", "sha256": sha256_file(ENGINE2_SRC)},
                },
                "controls": ctrl_designs,
            }
            (dest / CTRL_FILE).write_text(json.dumps(ctrl_doc, indent=2) + "\n", encoding="utf-8")

        if args.write:
            if cert_obj is None and (PHASE11_DIR / CERT_FILE).exists():
                cert_obj = json.loads((PHASE11_DIR / CERT_FILE).read_text(encoding="utf-8"))
            if cert_obj is not None:
                p = cert_obj["parameters"]
                comps = compute_phase11_comparisons(
                    {"name": FACTORY_META["name"], "n": p["n"], "k": p["k"], "d": p["d"]},
                    DATA / "frontier_snapshot.json",
                )
                (dest / COMP_FILE).write_text(json.dumps(comps, indent=2) + "\n", encoding="utf-8")
            present = []
            if cert_obj is not None:
                present.append("main")
            present.extend(sorted(inj_controls.keys()))
            present.extend(sorted(ctrl_designs.keys()))
            missing = [s for s in STEPS if s not in present]
            summary = {
                "schema": "msd_phase11_summary_v1",
                "steps_present": present,
                "steps_missing": missing,
                "certified_factories": (
                    [
                        {
                            "name": FACTORY_META["name"],
                            "cert_file": f"data/msd_triorthogonal/phase11/{CERT_FILE}",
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
                ),
            }
            (dest / SUMMARY_FILE).write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
            print(f"OK: wrote Phase 11 artifacts (steps present: {len(present)}/{len(STEPS)})")
        else:
            # Replay comparison against stored files
            mismatches = []
            if "main" in selected:
                s_old = strip_volatile(json.loads((PHASE11_DIR / CERT_FILE).read_text(encoding="utf-8")))
                s_new = strip_volatile(json.loads((dest / CERT_FILE).read_text(encoding="utf-8")))
                if s_old != s_new:
                    mismatches.append(CERT_FILE)
            for step in selected:
                if step in INJECT_STEPS:
                    old_c = strip_volatile(json.loads((PHASE11_DIR / INJ_FILE).read_text(encoding="utf-8"))["controls"][step])
                    new_c = strip_volatile(inj_controls[step])
                    if old_c != new_c:
                        mismatches.append(f"{INJ_FILE}:{step}")
                elif step in CONTROL_DESIGN_STEPS:
                    old_c = strip_volatile(json.loads((PHASE11_DIR / CTRL_FILE).read_text(encoding="utf-8"))["controls"][step])
                    new_c = strip_volatile(ctrl_designs[step])
                    if old_c != new_c:
                        mismatches.append(f"{CTRL_FILE}:{step}")
            if mismatches:
                print("REPLAY MISMATCH: " + ", ".join(mismatches), file=sys.stderr)
                sys.exit(1)
            print(f"OK: replay matches the stored results ({len(selected)} steps)")


if __name__ == "__main__":
    main()
