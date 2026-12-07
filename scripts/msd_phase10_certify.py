"""Phase 10 certification pipeline: two exact C11 engines on three n <= 1000 pure-T factories.

Factories (all punctured RM(3, 10), L = 10, r = 3, 3r = 9 < 10):
  * ``[[948, 76, 8]]``: C_15 : C_4 symmetry (order 60, 25 kept orbits), exact direct search w <= 7.
  * ``[[969, 55, 9]]``: C_17 : C_2 symmetry (order 34, 57 kept orbits), exact direct search w <= 8.
  * ``[[990, 34, 10]]``: C_11 : C_2 symmetry (order 22, 59 kept orbits), exact direct search w <= 9
    via the separated anchor-annihilator self-join.

Both engines are compiled with
``-std=c11 -O3 -Wall -Wextra -Werror -DNDEBUG -fsanitize=undefined -fno-sanitize-recover=all -pthread``:
  * Engine 1 ``scripts/msd_phase10_verify_mitm.c`` (row Gauss-Jordan builder, sorted prefix-bucket
    arrays with binary search, separated P_anch/P_rest sorted anchor-annihilator self-join);
  * Engine 2 ``scripts/msd_phase10_verify_hash.c`` (reverse-order RREF builder, blocked Bloom filters
    and reversed-candidate open-addressing hash table, mirrored P_rest/P_anch chained hash
    anchor-annihilator self-join).

Steps (each runs both engines, one after the other):
  d8_main, d9_main, d10_main, reg_p8_976 (the Phase 8 ``[[976, 48, 9]]`` design replayed by the
  Phase 10 engines), d8_tamper_w4, d8_tamper_w7, d9_tamper_w4, d9_tamper_w8, d10_tamper_w4,
  d10_tamper_w9.

Usage:
  uv run python scripts/msd_phase10_certify.py --write [--only STEP ...]
      runs the steps and rewrites the files under data/msd_triorthogonal/phase10/ (steps not selected
      keep the results already stored there);
  uv run python scripts/msd_phase10_certify.py --replay DIR [--only STEP ...]
      runs the steps again, writes their results into DIR and compares every deterministic field with
      the stored files; nothing under data/ is modified.  Exit status 1 on any difference.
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

sys.path.insert(0, str(Path(__file__).resolve().parent))
from msd_phase10_lemma41 import compute_phase10_comparisons, gamma_9dp, gamma_80dp  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
DATA = ROOT / "data" / "msd_triorthogonal"
PHASE10_DIR = DATA / "phase10"
DESIGNS_DIR = PHASE10_DIR / "designs"
ENGINE1_SRC = ROOT / "scripts" / "msd_phase10_verify_mitm.c"
ENGINE2_SRC = ROOT / "scripts" / "msd_phase10_verify_hash.c"
PREV_P8_CERT = DATA / "phase8" / "qc-msd-976-48-9.json"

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

D8_DESIGN = "punctured_rm3_l10_c15c4_948_76_d8.json"
D9_DESIGN = "punctured_rm3_l10_c17c2_969_55_d9.json"
D10_DESIGN = "punctured_rm3_l10_c11c2_990_34_d10.json"
REG_DESIGN = "regression_p8_976_48.json"

STEPS: dict[str, dict[str, Any]] = {
    "d8_main": {"design": D8_DESIGN, "args": ["--max-weight", "7", "--check-moments"]},
    "d9_main": {"design": D9_DESIGN, "args": ["--max-weight", "8", "--check-moments"]},
    "d10_main": {"design": D10_DESIGN, "args": ["--max-weight", "9", "--check-moments"]},
    "reg_p8_976": {"design": REG_DESIGN, "args": ["--max-weight", "8", "--check-moments"]},
    "d8_tamper_w4": {"design": D8_DESIGN, "args": ["--max-weight", "4", "--tamper-w4"]},
    "d8_tamper_w7": {"design": D8_DESIGN, "args": ["--max-weight", "7", "--tamper-w7", "--count-all"]},
    "d9_tamper_w4": {"design": D9_DESIGN, "args": ["--max-weight", "4", "--tamper-w4"]},
    "d9_tamper_w8": {"design": D9_DESIGN, "args": ["--max-weight", "8", "--tamper-w8", "--count-all"]},
    "d10_tamper_w4": {"design": D10_DESIGN, "args": ["--max-weight", "4", "--tamper-w4"]},
    "d10_tamper_w9": {"design": D10_DESIGN, "args": ["--max-weight", "9", "--tamper-w9", "--count-all"]},
}
TAMPER_STEPS = [
    "d8_tamper_w4",
    "d8_tamper_w7",
    "d9_tamper_w4",
    "d9_tamper_w8",
    "d10_tamper_w4",
    "d10_tamper_w9",
]

CERT_FILES = {
    "d8_main": "qc-msd-948-76-8.json",
    "d9_main": "qc-msd-969-55-9.json",
    "d10_main": "qc-msd-990-34-10.json",
}
REG_FILE = "regression_p8_976_48.json"
NEG_FILE = "negative_controls.json"
COMP_FILE = "phase10_comparisons.json"
SUMMARY_FILE = "phase10_summary.json"
OUTPUT_FILES = (*CERT_FILES.values(), REG_FILE, NEG_FILE, COMP_FILE, SUMMARY_FILE)

FACTORY_META: dict[str, dict[str, Any]] = {
    "d8_main": {
        "name": "RM3_10_C15C4_k76_d8",
        "role": "d8_direct_n_le_1000",
        "target_d": 8,
        "n_cap": 1000,
    },
    "d9_main": {
        "name": "RM3_10_C17C2_k55_d9",
        "role": "d9_direct_n_le_1000",
        "target_d": 9,
        "n_cap": 1000,
    },
    "d10_main": {
        "name": "RM3_10_C11C2_k34_d10",
        "role": "d10_direct_n_le_1000",
        "target_d": 10,
        "n_cap": 1000,
    },
}

VOLATILE_KEYS = {"timings_sec", "elapsed_sec", "first_harmful_cols"}

AGREE_TOP = (
    [
        "schema",
        "family",
        "L",
        "r",
        "s",
        "n",
        "k",
        "r_chk",
        "n_parent",
        "dim_A",
        "G1_identity_and_G0_zero_on_punctures",
        "aut_declared",
        "aut_group_verified",
        "aut_generators_count",
        "aut_group_order",
        "max_kept_orbit_size",
        "aut_kept_orbits",
        "tamper_w4",
        "tamper_w7",
        "tamper_w8",
        "tamper_w9",
    ]
    + [f"w{w}_{kind}" for w in range(1, 10) for kind in ("accepted", "harmful")]
    + [f"d_ge_{j}" for j in range(5, 11)]
    + [
        "first_harmful_weight",
        "explicit_witness_verified",
        "explicit_witness_weight",
        "explicit_witness_label_weight",
        "explicit_witness_cols",
    ]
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
    "annihilator_ran",
    "annihilator_rest_cols",
    "annihilator_key_bits",
    "annihilator_null_dim",
    "annihilator_table_items",
    "annihilator_table_items_expected",
    "annihilator_rest_queries",
    "annihilator_rest_queries_expected",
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
    "triples_exhaustive",
]

P8_SHARED = (
    [
        "n",
        "k",
        "r_chk",
        "L",
        "r",
        "s",
        "aut_declared",
        "aut_group_verified",
        "aut_group_order",
        "max_kept_orbit_size",
        "aut_kept_orbits",
    ]
    + [f"w{w}_{kind}" for w in range(1, 9) for kind in ("accepted", "harmful")]
    + [f"d_ge_{j}" for j in range(5, 10)]
    + [
        "explicit_witness_verified",
        "explicit_witness_weight",
        "explicit_witness_label_weight",
        "explicit_witness_cols",
    ]
)
P8_SHARED_MOMENTS = AGREE_MOMENTS


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _unique_object_pairs(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for key, val in pairs:
        if key in out:
            raise ValueError(f"duplicate JSON key: {key!r}")
        out[key] = val
    return out


def load_json_strict(path: Path) -> Any:
    raw = path.read_bytes()
    if b"\r" in raw:
        raise ValueError(f"CRLF line endings are not permitted in {path}")
    return json.loads(raw.decode("utf-8"), object_pairs_hook=_unique_object_pairs)


def _is_protected_path(path: Path) -> bool:
    resolved = path.resolve()
    for protected in (DATA.resolve(), PHASE10_DIR.resolve()):
        if resolved == protected or resolved.is_relative_to(protected) or protected.is_relative_to(resolved):
            return True
    return False


def validate_replay_dir(replay_dir: Path) -> Path:
    if _is_protected_path(replay_dir):
        raise SystemExit(
            f"refusing --replay into protected data directory {replay_dir} "
            "(choose a separate output directory outside data/msd_triorthogonal/)"
        )
    if replay_dir.exists() and not replay_dir.is_dir():
        raise SystemExit(f"refusing --replay: destination {replay_dir} exists and is not a directory")
    if replay_dir.exists():
        entries: set[Path] = set(replay_dir.iterdir())
        for name in OUTPUT_FILES:
            entries.add(replay_dir / name)
        for entry in sorted(entries):
            if entry.is_symlink():
                raise SystemExit(
                    f"refusing --replay into directory containing symlink {entry} "
                    "(remove symlinks or choose a clean output directory)"
                )
            if entry.exists() and _is_protected_path(entry):
                raise SystemExit(
                    f"refusing --replay: entry {entry} resolves into protected data directory"
                )
    return replay_dir


def strip_volatile(obj: Any) -> Any:
    if isinstance(obj, dict):
        return {k: strip_volatile(v) for k, v in obj.items() if k not in VOLATILE_KEYS}
    if isinstance(obj, list):
        return [strip_volatile(v) for v in obj]
    return obj


def compile_engines(build_dir: Path) -> tuple[Path, Path]:
    e1 = build_dir / "msd_phase10_verify_mitm"
    e2 = build_dir / "msd_phase10_verify_hash"
    subprocess.run(["gcc", *CFLAGS, str(ENGINE1_SRC), "-o", str(e1)], check=True)
    subprocess.run(["gcc", *CFLAGS, str(ENGINE2_SRC), "-o", str(e2)], check=True)
    return e1, e2


def lemma1_exact(family: str, L: int, r: int) -> dict[str, Any]:
    if family != "punctured_rm":
        raise ValueError(f"unsupported family: {family}")
    max_deg = 3 * r
    if not max_deg < L:
        raise ValueError(f"triorthogonality condition violated: 3r = {max_deg} is not below L = {L}")
    if not all((1 << (L - e)) % 2 == 0 for e in range(max_deg + 1)):
        raise RuntimeError("a monomial of degree below L has an odd number of ones")
    return {
        "family": family,
        "L": L,
        "r": r,
        "condition": f"3r = {max_deg} < L = {L}",
        "max_triple_degree": max_deg,
        "all_monomials_up_to_max_degree_even": True,
    }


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
    if e1["engine"] != "msd_phase10_verify_mitm" or e2["engine"] != "msd_phase10_verify_hash":
        raise RuntimeError("unexpected engine names")


def check_main(step: str, e: dict[str, Any]) -> None:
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
    if d == 10:
        if not st["annihilator_ran"]:
            raise RuntimeError(f"{step}: separated anchor-annihilator stage did not run")
        if (
            st["annihilator_table_items"] != st["annihilator_table_items_expected"]
            or st["annihilator_rest_queries"] != st["annihilator_rest_queries_expected"]
        ):
            raise RuntimeError(f"{step}: annihilator enumeration totals differ from binomial totals")
    if not e["aut_group_verified"] or not st["orbit_reduced"]:
        raise RuntimeError(f"{step}: expected verified orbit-reduced automorphism search")


def check_tamper(step: str, e1: dict[str, Any], e2: dict[str, Any]) -> dict[str, Any]:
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
    return load_json_strict(out_json)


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
        "design_file": f"data/msd_triorthogonal/phase10/designs/{spec['design']}",
        "design_sha256": sha256_file(DESIGNS_DIR / spec["design"]),
        "engine_args": spec["args"],
        "engine1_source_sha256": sha256_file(ENGINE1_SRC),
        "engine2_source_sha256": sha256_file(ENGINE2_SRC),
        "compiler_flags": CFLAGS,
    }


def build_certificate(step: str, res: dict[str, Any]) -> dict[str, Any]:
    meta = FACTORY_META[step]
    e1 = res["engine1_mitm"]
    design = load_json_strict(DESIGNS_DIR / STEPS[step]["design"])
    n, k, d = e1["n"], e1["k"], meta["target_d"]
    if (n, k) != (design["n"], design["k"]) or d != design["target_d"]:
        raise RuntimeError(f"{step}: engine parameters differ from the design file")
    return {
        "schema": "msd_phase10_certificate_v1",
        "name": meta["name"],
        "role": meta["role"],
        "factory": f"[[{n},{k},{d}]]",
        "n": n,
        "k": k,
        "d_Z": d,
        "family": e1["family"],
        "L": e1["L"],
        "r": e1["r"],
        "s": e1["s"],
        "symmetry": design["symmetry"],
        "r_chk": e1["r_chk"],
        "N_rows": k + e1["r_chk"],
        "n_parent": e1["n_parent"],
        "scope_n_cap": meta["n_cap"],
        "gamma_9dp": gamma_9dp(n, k, d),
        "gamma_80dp": gamma_80dp(n, k, d),
        "sublinear_n_lt_dk": n < d * k,
        "dk_minus_n": d * k - n,
        **section_header(step),
        "lemma1_triorthogonality": lemma1_exact(e1["family"], e1["L"], e1["r"]),
        "engine1_mitm": e1,
        "engine2_hash": res["engine2_hash"],
        "dual_engine_agreement": True,
    }


def build_regression(res: dict[str, Any]) -> dict[str, Any]:
    p8 = load_json_strict(PREV_P8_CERT)
    design_sha = sha256_file(DESIGNS_DIR / REG_DESIGN)
    mismatches = []
    for eng10, eng8 in (("engine1_mitm", "engine1_mitm"), ("engine2_hash", "engine2_hash")):
        for key in P8_SHARED:
            if res[eng10][key] != p8[eng8][key]:
                mismatches.append(f"{eng10}.{key}")
        for key in P8_SHARED_MOMENTS:
            if res[eng10]["moments"][key] != p8[eng8]["moments"][key]:
                mismatches.append(f"{eng10}.moments.{key}")
    if design_sha != p8["design_sha256"]:
        mismatches.append("design_sha256")
    if mismatches:
        raise RuntimeError(f"Phase 8 regression mismatch: {mismatches}")
    return {
        "schema": "msd_phase10_regression_v1",
        **section_header("reg_p8_976"),
        "reference_certificate": "data/msd_triorthogonal/phase8/qc-msd-976-48-9.json",
        "reference_certificate_sha256": sha256_file(PREV_P8_CERT),
        "design_sha256_equals_reference_design_sha256": True,
        "fields_compared_with_reference_certificate": P8_SHARED,
        "moment_fields_compared_with_reference_certificate": P8_SHARED_MOMENTS,
        "matches_reference_certificate": True,
        "engine1_mitm": res["engine1_mitm"],
        "engine2_hash": res["engine2_hash"],
        "dual_engine_agreement": True,
    }


def build_negative_controls(results: dict[str, dict[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {"schema": "msd_phase10_negative_controls_v1", "controls": {}}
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
    out: dict[str, dict[str, Any]] = {}
    for step, name in CERT_FILES.items():
        p = directory / name
        if p.exists():
            c = load_json_strict(p)
            out[step] = {"engine1_mitm": c["engine1_mitm"], "engine2_hash": c["engine2_hash"]}
    p = directory / REG_FILE
    if p.exists():
        c = load_json_strict(p)
        out["reg_p8_976"] = {"engine1_mitm": c["engine1_mitm"], "engine2_hash": c["engine2_hash"]}
    p = directory / NEG_FILE
    if p.exists():
        c = load_json_strict(p)
        for step, sec in c["controls"].items():
            out[step] = {"engine1_mitm": sec["engine1_mitm"], "engine2_hash": sec["engine2_hash"]}
    return out


def dump(path: Path, obj: Any) -> None:
    if path.is_symlink():
        raise SystemExit(f"refusing to write through symlink {path}")
    payload = (json.dumps(obj, indent=2) + "\n").encode("utf-8")
    tmp_path: Path | None = None
    try:
        with tempfile.NamedTemporaryFile(
            mode="wb",
            dir=path.parent,
            prefix=f".{path.name}.",
            suffix=".tmp",
            delete=False,
        ) as fp:
            tmp_path = Path(fp.name)
            fp.write(payload)
            fp.flush()
        os.replace(tmp_path, path)
        tmp_path = None
    finally:
        if tmp_path is not None and tmp_path.exists():
            tmp_path.unlink()


def assemble(directory: Path, results: dict[str, dict[str, Any]]) -> None:
    directory.mkdir(parents=True, exist_ok=True)
    for step, name in CERT_FILES.items():
        if step in results:
            dump(directory / name, build_certificate(step, results[step]))
    if "reg_p8_976" in results:
        dump(directory / REG_FILE, build_regression(results["reg_p8_976"]))
    if any(step in results for step in TAMPER_STEPS):
        dump(directory / NEG_FILE, build_negative_controls(results))
    present = [s for s in FACTORY_META if s in results]
    if present:
        factories = [
            {
                "name": FACTORY_META[s]["name"],
                "n": results[s]["engine1_mitm"]["n"],
                "k": results[s]["engine1_mitm"]["k"],
                "d": FACTORY_META[s]["target_d"],
                "n_cap": FACTORY_META[s]["n_cap"],
            }
            for s in present
        ]
        dump(directory / COMP_FILE, compute_phase10_comparisons(factories, DATA / "frontier_snapshot.json"))
    summary: dict[str, Any] = {
        "schema": "msd_phase10_summary_v1",
        "compiler_flags": CFLAGS,
        "engine1_source": "scripts/msd_phase10_verify_mitm.c",
        "engine1_source_sha256": sha256_file(ENGINE1_SRC),
        "engine2_source": "scripts/msd_phase10_verify_hash.c",
        "engine2_source_sha256": sha256_file(ENGINE2_SRC),
        "steps_present": [s for s in STEPS if s in results],
        "steps_missing": [s for s in STEPS if s not in results],
        "certified_factories": [],
        "step_seconds": {
            s: {
                "engine1_mitm": results[s]["engine1_mitm"]["timings_sec"]["total"],
                "engine2_hash": results[s]["engine2_hash"]["timings_sec"]["total"],
            }
            for s in STEPS
            if s in results
        },
        "regression_file": f"data/msd_triorthogonal/phase10/{REG_FILE}",
        "negative_controls_file": f"data/msd_triorthogonal/phase10/{NEG_FILE}",
        "comparisons_file": f"data/msd_triorthogonal/phase10/{COMP_FILE}",
        "prior_art_pin_file": "data/msd_triorthogonal/phase10/prior_art_pin.json",
    }
    for step, name in CERT_FILES.items():
        if step not in results:
            continue
        cert = load_json_strict(directory / name)
        summary["certified_factories"].append(
            {
                "step": step,
                "name": cert["name"],
                "role": cert["role"],
                "factory": cert["factory"],
                "cert_file": f"data/msd_triorthogonal/phase10/{name}",
                "cert_sha256": sha256_file(directory / name),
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
    grp.add_argument("--write", action="store_true", help="run the steps and rewrite data/msd_triorthogonal/phase10/")
    grp.add_argument("--replay", type=Path, metavar="DIR", help="run the steps into DIR and compare with the stored files")
    ap.add_argument("--only", action="append", choices=list(STEPS), help="restrict to these steps (repeatable)")
    ap.add_argument("--threads", type=int, default=3)
    ap.add_argument("--progress", action="store_true", help="let the engines print progress lines on stderr")
    args = ap.parse_args()
    if not 1 <= args.threads <= 3:
        raise SystemExit("polite CPU policy: 1 <= threads <= 3")
    if args.replay is not None:
        validate_replay_dir(args.replay)
    steps = args.only or list(STEPS)

    with tempfile.TemporaryDirectory(prefix="msd_phase10_build_") as td:
        tmp = Path(td)
        e1_bin, e2_bin = compile_engines(tmp)
        fresh = {step: run_step(step, e1_bin, e2_bin, args.threads, tmp, args.progress) for step in steps}

    if args.write:
        results = load_stored(PHASE10_DIR)
        results.update(fresh)
        assemble(PHASE10_DIR, results)
        print(f"OK: wrote results for {', '.join(steps)}")
        return

    stored = load_stored(PHASE10_DIR)
    bad = []
    summary_path = PHASE10_DIR / SUMMARY_FILE
    if summary_path.exists():
        summary = load_json_strict(summary_path)
        if summary.get("engine1_source_sha256") != sha256_file(ENGINE1_SRC):
            bad.append("phase10_summary.json: engine1_source_sha256 does not match current source")
        if summary.get("engine2_source_sha256") != sha256_file(ENGINE2_SRC):
            bad.append("phase10_summary.json: engine2_source_sha256 does not match current source")
    for step in steps:
        if step not in stored:
            bad.append(f"{step}: no stored result")
        elif strip_volatile(stored[step]) != strip_volatile(fresh[step]):
            bad.append(f"{step}: deterministic fields differ from the stored result")
    if bad:
        print("REPLAY MISMATCH:\n  " + "\n  ".join(bad), file=sys.stderr)
        sys.exit(1)
    validate_replay_dir(args.replay)
    assemble(args.replay, fresh)
    print(f"OK: replay of {', '.join(steps)} matches the stored results on every deterministic field")


if __name__ == "__main__":
    main()
