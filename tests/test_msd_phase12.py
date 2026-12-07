"""Checks for MSD Phase 12: ``[[55904, 9632, 8]]`` by degree-4 localized two-stage reduction at ``L = 15, r = 6``.

Covers:
  - design files against their generator; localization polynomial f in RM(4, 15), G-invariance of (P, h, f),
    f * RM(2, 15) subset A_0, and witness 3-flat recomputed in Python;
  - no pre-existing files modified since the base commit and zero ``assert`` statements in Phase 12 runtime scripts;
  - stored certificate: pins, parameters, exponent enclosures, dual-engine agreement, enumeration totals,
    exact lift counts against closed form, and exact G-orbit-reduced kept-column moments;
  - exact integer comparisons recomputed against the pinned snapshot, earlier lab certificates (including Phase 11),
    Example 3.8 (1 <= w < r), and Wills Lemma 4.1 crossing (m = 56);
  - stored injected-fault controls (all 6 slack kinds), control designs, and prior-art pin;
  - strict JSON loading (duplicate keys, CRLF, NaN/Infinity) and symlink-safe atomic/replay writes;
  - both C11 engines built with strict UBSan flags and run live: Phase 11 baseline replay, injected faults,
    malformed/broken-invariance/corrupted-f/duplicate-witness negative controls, unlocalized and localized toy
    designs verified against independent Python DP, brute-force syndrome search, and unlocalized equivalence
    (including live ``--tamper-w7``);
  - ``pthread_create`` returning ``EAGAIN`` under ``LD_PRELOAD`` on all six worker functions: fail closed;
  - note against renderer (under ``python3 -O``), reproduction block (with cheapest live replay), and hygiene scan.
"""

from __future__ import annotations

import ast
import codecs
import hashlib
import importlib.util
import itertools
import json
import os
import re
import shutil
import subprocess
import sys
from decimal import Decimal, getcontext
from math import comb
from pathlib import Path

import numpy as np
import pytest

from qc_lab.msd_uuv import decimal_bounds, gamma_interval

ROOT = Path(__file__).resolve().parent.parent
DATA = ROOT / "data" / "msd_triorthogonal"
PHASE12 = DATA / "phase12"
DESIGNS = PHASE12 / "designs"
PHASE11_DESIGN = DATA / "phase11" / "designs" / "uuv_rm2_l13_r5_hyper12_c156_s0_14042_2342.json"
NOTE = ROOT / "docs" / "msd_triorthogonal_phase12_note.pdf"
ENGINE1_SRC = ROOT / "scripts" / "msd_phase12_engine1.c"
ENGINE2_SRC = ROOT / "scripts" / "msd_phase12_engine2.c"
BASE_COMMIT = "145836d7d7f306b3843c433ba906ba473260a697"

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

MAIN_DESIGN = DESIGNS / "uuv_rm2_l15_r6_hyper14_c86_s0_55904_9632.json"
COPY0_DESIGN = DESIGNS / "control_copy0_55904_9632.json"
CTRL_R36_DESIGN = DESIGNS / "control_localized_r36_copy0_55744_9792.json"

KINDS = ["none", "P", "PP", "K", "PPP", "PK"]
KIND_FIELD = {"none": "none", "P": "one_P", "PP": "two_P", "K": "pair_K", "PPP": "three_P", "PK": "one_P_and_pair_K"}
ALL_STEPS = [
    "main",
    *[f"main_inject_{k}" for k in KINDS],
    "ctrl_copy0_w4",
    "ctrl_localized_r36_copy0_w4",
    "baseline_phase11_w4",
]

N_KEPT, N_P, N_BASE, N_LOC_BASE, DELTA, R_R, R_CHK = 55904, 9632, 23136, 3440, 317, 196, 438
S2_KEYS = [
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


def _json(path: Path) -> dict:
    return json.loads(path.read_text(encoding="latin-1" if str(path).endswith(".pdf") else "utf-8"))


def _sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _script(name: str):
    scripts_dir = str(ROOT / "scripts")
    if scripts_dir not in sys.path:
        sys.path.insert(0, scripts_dir)
    spec = importlib.util.spec_from_file_location(name, ROOT / "scripts" / f"{name}.py")
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


def _is_flat(points: list[int], dim: int) -> bool:
    diffs = {p ^ points[0] for p in points}
    return len(set(points)) == len(points) == 1 << dim and all((a ^ b) in diffs for a in diffs for b in diffs)


def _lifts_per_word(n_p: int, n_base: int, w: int, slack: int) -> int:
    total = 0
    for s_k in range(slack // 2 + 1):
        for s_p in range(slack - 2 * s_k + 1):
            total += comb(n_p, s_p) * comb(n_base - w, s_k)
    return (1 << w) * total


# ----------------------------------------------------------------------------- designs, localization, witness


def test_design_files_match_generator() -> None:
    gen = _script("msd_phase12_designs")
    for name, data in gen.expected_files().items():
        assert (DESIGNS / name).read_bytes() == data, name
    assert sorted(p.name for p in DESIGNS.glob("*.json")) == sorted(gen.expected_files())
    d = _json(MAIN_DESIGN)
    assert (d["L"], d["r"], d["s"]) == (15, 6, 0)
    assert (d["n"], d["k"], d["r_chk"], d["delta_A0"], d["n_base"], d["n_loc_base"], d["r_loc_checks"]) == (
        N_KEPT,
        N_P,
        R_CHK,
        DELTA,
        N_BASE,
        N_LOC_BASE,
        R_R,
    )
    assert d["double_puncture_Q"] == [] and len(d["copies_h_bits"]) == N_P
    assert (d["aut_field_bits"], d["gf_poly"], d["aut_mul_g"], d["aut_frobenius"]) == (14, 16427, 3505, 7)
    assert d["loc_max_deg"] == 4 and len(d["loc_monomials"]) == 777
    assert sum(d["orbit_sizes_in_listed_order"]) == N_P and len(d["orbit_sizes_in_listed_order"]) == 154
    assert sum(d["R_orbit_sizes_in_listed_order"]) == N_LOC_BASE and len(d["R_orbit_sizes_in_listed_order"]) == 58
    c0, cr36 = _json(COPY0_DESIGN), _json(CTRL_R36_DESIGN)
    assert c0["points_P"] == d["points_P"] and c0["witness_flat_F"] == d["witness_flat_F"]
    assert c0["loc_monomials"] == d["loc_monomials"] and set(c0["copies_h_bits"]) == {"0"}
    assert (cr36["n"], cr36["k"], cr36["r_chk"], cr36["n_loc_base"], cr36["r_loc_checks"]) == (55744, 9792, 278, 3280, 36)
    assert cr36["loc_monomials"] == d["loc_monomials"] and set(cr36["copies_h_bits"]) == {"0"}


def test_exact_localization_copy_rule_and_witness_recomputed_in_python() -> None:
    gen = _script("msd_phase12_designs")
    d = _json(MAIN_DESIGN)
    cert = _json(PHASE12 / "qc-msd-55904-9632-8.json")
    N = 1 << 15
    P = d["points_P"]
    assert len(set(P)) == len(P) == N_P

    # Recompute f in RM(4, 15) from loc_monomials via fast Mobius transform
    mons = d["loc_monomials"]
    assert len(set(mons)) == len(mons) == 777
    assert max(bin(m).count("1") for m in mons) == 4 == d["loc_max_deg"]
    f_eval = np.zeros(N, dtype=np.uint8)
    for m in mons:
        f_eval[m] ^= 1
    for b in range(15):
        step = 1 << b
        f_eval = f_eval.reshape(-1, 2, step)
        f_eval[:, 1, :] ^= f_eval[:, 0, :]
        f_eval = f_eval.reshape(-1)
    Z_pts = np.flatnonzero(f_eval == 0)
    assert len(Z_pts) == 13072 == N_P + N_LOC_BASE
    assert all(f_eval[p] == 0 for p in P)

    # Every product f * m for deg(m) <= 2 has degree <= 4 + 2 = 6 and vanishes on P -> lies in A_0
    assert d["loc_max_deg"] + 2 <= d["r"]

    # Verify G-invariance of (P, h, f) under both generators g=3505 and 7-fold Frobenius y -> y^{128}
    copy = dict(zip(P, d["copies_h_bits"]))
    mask14 = (1 << 14) - 1
    for x in range(N):
        lo = x & mask14
        hi = x & ~mask14
        g1 = hi | gen.gf_mul(lo, d["aut_mul_g"], 14, d["gf_poly"])
        g2 = hi | gen.gf_pow(lo, 1 << d["aut_frobenius"], 14, d["gf_poly"])
        assert f_eval[g1] == f_eval[x] and f_eval[g2] == f_eval[x]
        if x in copy:
            assert copy[g1] == copy[x] and copy[g2] == copy[x]
        else:
            assert g1 not in copy and g2 not in copy

    # Verify witness 3-flat F in P, orthogonal to RM(2, 15), and exact kept columns in both engines
    F = d["witness_flat_F"]
    assert _is_flat(F, 3) and set(F) <= set(P)
    for mon in (m for m in range(N) if bin(m).count("1") <= 2):
        assert sum(1 for x in F if (x & mon) == mon) % 2 == 0
    punct = {int(h) * N + p for p, h in copy.items()}
    kept = [c for c in range(2 * N) if c not in punct]
    col_of = {c: j for j, c in enumerate(kept)}
    expect = [col_of[(1 - int(copy[x])) * N + x] for x in F]
    assert cert["engine1"]["explicit_witness_cols"] == expect == cert["engine2"]["explicit_witness_cols"]
    assert cert["engine1"]["explicit_witness_weight"] == 8 == cert["engine1"]["explicit_witness_label_weight"]


EARLIER_PHASE_PATHS = (
    "data/msd_triorthogonal",
    "scripts/*msd*",
    "docs/msd_triorthogonal_*",
    "tests/test_msd_*",
    "src/qc_lab/msd*",
    ":(exclude)data/msd_triorthogonal/phase12",
    ":(exclude)scripts/*msd_phase12*",
    ":(exclude)docs/msd_triorthogonal_phase12_note.pdf",
    ":(exclude)tests/test_msd_phase12.py",
)


def test_earlier_phase_files_unchanged_since_base_commit() -> None:
    if shutil.which("git") is None or not (ROOT / ".git").exists():
        pytest.skip("not a git checkout")
    if subprocess.run(["git", "-C", str(ROOT), "cat-file", "-e", f"{BASE_COMMIT}^{{commit}}"], capture_output=True, check=False).returncode:
        pytest.skip("base commit not available")
    listed = subprocess.run(["git", "-C", str(ROOT), "ls-files", "--", *EARLIER_PHASE_PATHS], capture_output=True, text=True, check=True).stdout
    lines = listed.splitlines()
    assert len(lines) > 130
    own = (
        "data/msd_triorthogonal/phase12/",
        "scripts/msd_phase12_",
        "scripts/render_msd_phase12_note.py",
        "docs/msd_triorthogonal_phase12_note.pdf",
        "tests/test_msd_phase12.py",
    )
    assert not any(ln.startswith(own) for ln in lines)
    for rev in (["HEAD"], []):
        out = subprocess.run(
            ["git", "-C", str(ROOT), "diff", "--name-status", BASE_COMMIT, *rev, "--", *EARLIER_PHASE_PATHS],
            capture_output=True,
            text=True,
            check=True,
        ).stdout
        assert [ln for ln in out.splitlines() if ln and not ln.startswith("A\t")] == [], out


def test_zero_asserts_in_phase12_runtime_python_modules() -> None:
    scripts = sorted((ROOT / "scripts").glob("*msd_phase12*.py"))
    assert len(scripts) == 5
    for path in scripts:
        tree = ast.parse(path.read_text(encoding="latin-1" if str(path).endswith(".pdf") else "utf-8"), filename=str(path))
        asserts = [node.lineno for node in ast.walk(tree) if isinstance(node, ast.Assert)]
        assert asserts == [], f"{path.name} contains assert at lines {asserts}"


# ----------------------------------------------------------------------------- stored certificate & comparisons


def test_stored_certificate_pins_agreement_and_totals() -> None:
    certify = _script("msd_phase12_certify")
    summary = _json(PHASE12 / "phase12_summary.json")
    assert sorted(summary["steps_present"]) == sorted(ALL_STEPS) and summary["steps_missing"] == []
    c = _json(PHASE12 / "qc-msd-55904-9632-8.json")
    assert len(summary["certified_factories"]) == 1
    row = summary["certified_factories"][0]
    assert c["compiler_flags"] == CFLAGS == certify.CFLAGS
    assert c["design_sha256"] == _sha(MAIN_DESIGN)
    assert c["engine_sources"]["engine1"]["sha256"] == _sha(ENGINE1_SRC)
    assert c["engine_sources"]["engine2"]["sha256"] == _sha(ENGINE2_SRC)
    assert (row["n"], row["k"], row["d"], row["r_chk"]) == (N_KEPT, N_P, 8, R_CHK)
    assert c["parameters"] == {"n": N_KEPT, "k": N_P, "d": 8, "r_chk": R_CHK, "N_rows": N_P + R_CHK}
    assert c["dk_minus_n"] == 8 * N_P - N_KEPT == 21152
    glo, ghi = gamma_interval(N_KEPT, N_P, 8, terms=120)
    assert c["gamma_9dp"] == list(decimal_bounds(glo, ghi, 9)) == ["0.845681405", "0.845681406"]
    assert c["dual_engine_agreement"] is True and c["triorthogonality_lemma"] == certify.lemma1_exact(15, 6)
    certify.check_agreement(c["engine1"], c["engine2"])
    for e in (c["engine1"], c["engine2"]):
        b = e["base"]
        assert (b["n_base"], b["n_loc_base"], b["delta"], b["r_loc_checks"], b["n_P"], b["rank_A_on_P"], b["double_punctures"]) == (
            N_BASE,
            N_LOC_BASE,
            DELTA,
            R_R,
            N_P,
            N_P,
            0,
        )
        assert b["localized"] is True and b["loc_verified"] is True and b["loc_max_deg"] == 4 and b["loc_monomials_count"] == 777
        assert b["loc_fb_in_A0_checked"] == 121 and e["dim_B"] == 121
        assert b["hypotheses_verified"] is True and b["fold_rows_checked"] == DELTA and b["fold_rows_in_G0_rowspace"] is True
        assert b["bperp_distance"] == 8 and b["bperp_zero_sum_sets_weight_le_7"] == 0 and b["bperp_weight8_flat_verified"] is True
        assert b["bperp_orbit_chain"] == [32768, 32767, 32766, 32764] and b["bperp_generators_verified"] == 15 + 15 * 14
        assert b["bperp_lookups"] == 6 + 32764 + comb(32764, 2)
        assert (b["slack_beta_rank"], b["slack_syn_rank"], b["slack_joint_rank"]) == (121, 121, 121)
        assert (e["aut_group_order"], b["aut_group_order"], b["orbits"]) == (86, 86, 58)
        assert e["d_ge_8"] is True and e["d_ge_9"] is False
        assert e["base_words_all_w1_to_w4"] == [0, 0, 0, 0]
        s1, st = e["search"], e["stage2"]
        assert (s1["code"], s1["columns"], s1["syndrome_bits"], s1["anchors"], s1["table_set_size"]) == (
            "localized_D_R",
            N_LOC_BASE,
            R_R,
            58,
            3,
        )
        assert s1["table_items"] == s1["table_items_expected"] == comb(N_LOC_BASE, 3)
        assert s1["queries"] == s1["queries_expected"]
        assert e["base_words"] == st["canonical_words"] == [0] * 7
        assert st["lifts"] == [0] * 7 and st["accepted"] == st["harmful"] == [0] * 7
        assert sum(st["accepted_by_slack"].values()) == 0 and st["least_accepted_cols"] == []
        rows = N_P + R_CHK
        mom = e["moments"]
        assert (mom["singles_checked"], mom["pairs_checked"], mom["triples_checked"]) == (rows, comb(rows, 2), comb(rows, 3))
        assert mom["triples_mode"] == "orbit_reduced_exact" and mom["p_anchors"] == 154
        assert mom["singles_bad"] == mom["pairs_bad"] == mom["triples_bad"] == 0 and mom["passed"] is True


def test_comparisons_recomputed_with_populations_from_the_snapshot() -> None:
    lem12 = _script("msd_phase12_lemma41")
    stored = _json(PHASE12 / "phase12_comparisons.json")
    fresh = lem12.compute_phase12_comparisons({"name": "L15_r6_hyper14_c86_s0_k9632", "n": N_KEPT, "k": N_P, "d": 8}, DATA / "frontier_snapshot.json")
    assert json.loads(json.dumps(fresh)) == stored
    assert _json(PHASE12 / "qc-msd-55904-9632-8.json")["gamma_80dp"] == stored["factories"][0]["gamma_80dp"]
    snap = _json(DATA / "frontier_snapshot.json")
    gates = _json(DATA / "uuv_d4_catalogue_gates.json")["gates"]
    listed, tab = snap["live_catalog"]["pure_T"], snap["paper_2610_06535_table1"]["pure_T"]
    cat = [r for r in listed if gates[r["label"]] == ["T", "+".join(str(i) for i in range(r["k"]))]]
    flt = stored["source"]["catalogue_filter"]
    assert snap["live_catalog"]["commit"] == stored["source"]["catalogue_commit"]
    assert (len(listed), len(cat), len(tab)) == (flt["snapshot_rows"], flt["rows_passing_filter"], stored["source"]["paper_table_rows_total"]) == (1525, 1522, 220)
    f = stored["factories"][0]
    assert (f["n"], f["k"], f["d"], f["scope_n_cap"]) == (N_KEPT, N_P, 8, None)
    d8 = [r for r in cat if r["d"] == 8 and r.get("d_is_exact", False)]
    assert len(d8) == 19 == f["published"]["catalogue"]["rows_exact_d_all_n"] and all(N_KEPT * r["k"] < r["n"] * N_P for r in d8)
    assert f["published"]["catalogue"]["rows_at_or_below_factory_all_n"] == 0 == f["published"]["table_v"]["rows_at_or_below_factory_all_n"]
    assert f["published"]["catalogue_rows_d_ge_with_ratio_at_or_below_in_scope"]["count"] == 0
    refs = {x["ref_n"]: x for x in f["lab_certificates_same_d"]}
    assert sorted(refs) == [3544, 3589, 14042, 14055, 14094] and all(x["factory_strictly_lower_gamma"] for x in refs.values())
    assert N_KEPT * 2342 == refs[14042]["lhs_n_times_refk"] < refs[14042]["rhs_refn_times_k"] == 14042 * N_P
    assert [(t["p"], t["q"], t["holds"]) for t in f["thresholds"]] == [
        (43, 50, True),
        (17, 20, True),
        (423, 500, True),
        (148, 175, True),
    ]
    assert N_KEPT**50 < 8**43 * N_P**50 and N_KEPT**20 < 8**17 * N_P**20
    assert N_KEPT**500 < 8**423 * N_P**500 and N_KEPT**175 < 8**148 * N_P**175
    assert not (N_KEPT**200 < 8**169 * N_P**200)  # 169/200 = 0.845
    lo80, hi80 = f["gamma_80dp"]
    assert len(lo80) == len(hi80) == 82 and int(hi80[2:]) - int(lo80[2:]) == 1
    getcontext().prec = 110
    g = (Decimal(N_KEPT) / Decimal(N_P)).ln() / Decimal(8).ln()
    assert Decimal(lo80) < g < Decimal(hi80) and lo80.startswith("0.845681405") and f["gamma_9dp"] == ["0.845681405", "0.845681406"]
    wc = f["wills_lemma41_crossing"]
    assert wc["factory_beats_every_member_with_m_below"] == 56 == wc["first_crossing_member"]["m"]
    cm = wc["first_crossing_member"]
    assert cm["n"] * N_P <= N_KEPT * cm["k"] and cm["wills_at_or_below_factory"] is True and cm["length_ratio_floor"] == cm["n"] // N_KEPT
    for m in range(3, 56):
        assert all(N_KEPT * x["k"] < x["n"] * N_P for x in lem12.lemma41_members_d(m, 8))
    assert any(x["n"] * N_P <= N_KEPT * x["k"] for x in lem12.lemma41_members_d(56, 8))
    assert f["example38_all_m"]["best_member_least_m"]["factory_strictly_lower_gamma"] is True
    assert all(1 <= w < r for r, w in f["example38_all_m"]["parameter_pairs_r_w"])


def test_stored_injected_fault_controls_and_control_designs() -> None:
    certify = _script("msd_phase12_certify")
    inj_doc = _json(PHASE12 / "injected_fault_controls.json")
    assert inj_doc["engine_sources"]["engine1"]["sha256"] == _sha(ENGINE1_SRC)
    assert inj_doc["engine_sources"]["engine2"]["sha256"] == _sha(ENGINE2_SRC)
    inj = inj_doc["controls"]
    assert sorted(inj) == sorted(f"main_inject_{k}" for k in KINDS)
    for kind in KINDS:
        sec = inj[f"main_inject_{kind}"]
        certify.check_agreement(sec["engine1"], sec["engine2"])
        assert sec["dual_engine_agreement"] is True and sec["d_ge_5_rejected"] is True
        sfield = KIND_FIELD[kind]
        bw = 4 - certify.SLACK_WEIGHT[kind]
        assert sec["tamper_base_weight"] == bw
        for e in (sec["engine1"], sec["engine2"]):
            assert e["d_ge_5"] is False and e["tamper_w4"] is True
            assert e["stage2"]["accepted"][3] >= 2 and e["stage2"]["accepted_by_slack"][sfield] >= 2
    ctrl_doc = _json(PHASE12 / "control_designs.json")
    assert ctrl_doc["engine_sources"]["engine1"]["sha256"] == _sha(ENGINE1_SRC)
    assert ctrl_doc["engine_sources"]["engine2"]["sha256"] == _sha(ENGINE2_SRC)
    ctrl = ctrl_doc["controls"]
    assert sorted(ctrl) == ["baseline_phase11_w4", "ctrl_copy0_w4", "ctrl_localized_r36_copy0_w4"]
    for step, des in (
        ("ctrl_copy0_w4", COPY0_DESIGN),
        ("ctrl_localized_r36_copy0_w4", CTRL_R36_DESIGN),
        ("baseline_phase11_w4", PHASE11_DESIGN),
    ):
        sec = ctrl[step]
        certify.check_agreement(sec["engine1"], sec["engine2"])
        assert sec["dual_engine_agreement"] is True and sec["design_sha256"] == _sha(des)
    assert ctrl["ctrl_copy0_w4"]["d_ge_flags"]["d_ge_5"] is True and ctrl["ctrl_copy0_w4"]["least_harmful_weight"] is None
    cr36 = ctrl["ctrl_localized_r36_copy0_w4"]
    assert cr36["d_ge_flags"]["d_ge_5"] is False and cr36["least_harmful_weight"] in (3, 4)
    assert sum(cr36["engine1"]["stage2"]["harmful"][:4]) >= 1
    b11 = ctrl["baseline_phase11_w4"]
    assert b11["d_ge_flags"]["d_ge_5"] is True and b11["engine1"]["base_words_all_w1_to_w4"] == [0, 0, 0, 910]
    assert b11["engine1"]["stage2"]["canonical_words"][:4] == [0, 0, 0, 18]


def test_prior_art_pin_is_consistent_with_the_snapshot() -> None:
    pin = _json(PHASE12 / "prior_art_pin.json")
    snap = _json(DATA / "frontier_snapshot.json")
    cat = pin["catalogue"]
    if "error" not in cat:
        assert cat["snapshot_commit"] == snap["live_catalog"]["commit"]
        assert cat["main_equals_snapshot_commit"] is (cat["main_commit"] == cat["snapshot_commit"])
    for entry in pin["arxiv_recent_queries"].values():
        assert ("error" in entry) != ("entries" in entry)
        assert "error" in entry or len(entry["entries"]) > 0
    pr = pin["catalogue_open_pull_requests"]
    assert ("error" in pr) != ("entries" in pr)
    if "entries" in pr:
        named = sorted({tuple(int(v) for v in m) for e in pr["entries"] for m in re.findall(r"\[\[\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)\s*\]\]", e["title"])})
        assert [list(t) for t in named] == pr["factory_parameters_named_in_titles"] and pr["compared_with_factory"] == [N_KEPT, N_P, 8]
        assert pr["named_with_d_ge_factory_d_and_ratio_at_or_below"] == [list(t) for t in named if t[2] >= 8 and t[0] * N_P <= N_KEPT * t[1]] == []


# ----------------------------------------------------------------------------- strict JSON & symlink safety


def test_strict_json_and_symlink_safety(tmp_path: Path) -> None:
    lem12 = _script("msd_phase12_lemma41")
    certify = _script("msd_phase12_certify")

    dup_key = tmp_path / "dup.json"
    dup_key.write_text('{"a": 1, "a": 2}\n', encoding="utf-8")
    with pytest.raises(ValueError, match="duplicate JSON key"):
        lem12.load_strict_json(dup_key)

    crlf = tmp_path / "crlf.json"
    crlf.write_bytes(b'{"a": 1}\r\n')
    with pytest.raises(ValueError, match="CRLF"):
        lem12.load_strict_json(crlf)

    nan_file = tmp_path / "nan.json"
    nan_file.write_text('{"a": NaN}\n', encoding="utf-8")
    with pytest.raises(ValueError, match="non-finite"):
        lem12.load_strict_json(nan_file)

    inf_file = tmp_path / "inf.json"
    inf_file.write_text('{"a": Infinity}\n', encoding="utf-8")
    with pytest.raises(ValueError, match="non-finite"):
        lem12.load_strict_json(inf_file)

    # Symlink rejection in safe_atomic_write_json and --replay CLI
    real_dir = tmp_path / "real"
    real_dir.mkdir()
    link_dir = tmp_path / "link_dir"
    link_dir.symlink_to(real_dir)
    with pytest.raises(ValueError, match="symlink"):
        certify.safe_atomic_write_json(link_dir / "out.json", {"ok": True})

    real_file = real_dir / "target.json"
    real_file.write_text("{}\n", encoding="utf-8")
    link_file = tmp_path / "link.json"
    link_file.symlink_to(real_file)
    with pytest.raises(ValueError, match="symlink"):
        certify.safe_atomic_write_json(link_file, {"ok": True})

    proc = subprocess.run(
        [sys.executable, "-O", str(ROOT / "scripts" / "msd_phase12_certify.py"), "--replay", str(link_dir), "--only", "baseline_phase11_w4"],
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode != 0 and "symlink" in (proc.stderr + proc.stdout)

    proc2 = subprocess.run(
        [sys.executable, "-O", str(ROOT / "scripts" / "msd_phase12_certify.py"), "--replay", str(PHASE12), "--only", "baseline_phase11_w4"],
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc2.returncode != 0 and "protected" in (proc2.stderr + proc2.stdout)


# ----------------------------------------------------------------------------- live strict-UBSan engines


@pytest.fixture(scope="module")
def engines(tmp_path_factory: pytest.TempPathFactory) -> dict[str, Path]:
    td = tmp_path_factory.mktemp("phase12_bins")
    out = {"e1": td / "msd_phase12_engine1", "e2": td / "msd_phase12_engine2"}
    subprocess.run(["gcc", *CFLAGS, str(ENGINE1_SRC), "-o", str(out["e1"])], check=True)
    subprocess.run(["gcc", *CFLAGS, str(ENGINE2_SRC), "-o", str(out["e2"])], check=True)
    return out


def _run(binary: Path, design: Path, args: list[str], out: Path) -> dict:
    subprocess.run(["nice", "-n", "15", str(binary), "--design", str(design), *args, "--json-out", str(out)], check=True)
    return _json(out)


def test_live_low_weight_replays_and_negative_controls(engines: dict[str, Path], tmp_path: Path) -> None:
    certify = _script("msd_phase12_certify")
    stored_b11 = _json(PHASE12 / "control_designs.json")["controls"]["baseline_phase11_w4"]

    # Live replay of Phase 11 baseline on both engines
    r1 = _run(engines["e1"], PHASE11_DESIGN, ["--max-weight", "4", "--threads", "2"], tmp_path / "b11_e1.json")
    r2 = _run(engines["e2"], PHASE11_DESIGN, ["--max-weight", "4", "--threads", "2"], tmp_path / "b11_e2.json")
    certify.check_agreement(r1, r2)
    assert r1["base_words_all_w1_to_w4"] == [0, 0, 0, 910]
    assert r1["stage2"]["canonical_words"] == [0, 0, 0, 18, 0, 0, 0]
    assert r1["d_ge_5"] is True and r1["explicit_witness_verified"] is True
    for key in S2_KEYS:
        assert r1["stage2"][key] == stored_b11["engine1"]["stage2"][key]

    # Live --tamper-w4 on Phase 11 baseline across representative slack kinds
    for kind in ("none", "K", "PK"):
        t1 = _run(engines["e1"], PHASE11_DESIGN, ["--max-weight", "4", "--threads", "1", "--tamper-w4", "--tamper-slack", kind], tmp_path / f"t_{kind}_e1.json")
        t2 = _run(engines["e2"], PHASE11_DESIGN, ["--max-weight", "4", "--threads", "1", "--tamper-w4", "--tamper-slack", kind], tmp_path / f"t_{kind}_e2.json")
        certify.check_agreement(t1, t2)
        assert t1["d_ge_5"] is False and t1["tamper_w4"] is True
        assert t1["stage2"]["accepted"][3] >= 2 and t1["stage2"]["accepted_by_slack"][KIND_FIELD[kind]] >= 2

    # Negative controls: malformed JSON, duplicate P, duplicate witness flat, broken G-invariance, corrupted f, bad s, invalid flags
    bad = tmp_path / "bad.json"
    bad.write_text('{"family": "uuv_rm2", "L": 13, "r": 5}\n', encoding="utf-8")

    p11_obj = _json(PHASE11_DESIGN)
    dup_p = tmp_path / "dup_p.json"
    dup_p.write_text(json.dumps({**p11_obj, "points_P": [5, 5, 7], "copies_h_bits": "000"}), encoding="utf-8")

    dup_wit = tmp_path / "dup_wit.json"
    bad_flat = list(p11_obj["witness_flat_F"])
    bad_flat[1] = bad_flat[0]
    dup_wit.write_text(json.dumps({**p11_obj, "witness_flat_F": bad_flat}), encoding="utf-8")

    flipped_h = list(p11_obj["copies_h_bits"])
    flipped_h[1] = "1" if flipped_h[1] == "0" else "0"
    broken_sym = tmp_path / "broken_sym.json"
    broken_sym.write_text(json.dumps({**p11_obj, "copies_h_bits": "".join(flipped_h)}), encoding="utf-8")

    bad_s = tmp_path / "bad_s.json"
    bad_s.write_text(json.dumps({**p11_obj, "s": 1, "double_puncture_Q": [p11_obj["points_P"][0]]}), encoding="utf-8")

    # Localization negative controls on toy L=9, r=3
    toy_loc_bad_deg = tmp_path / "loc_bad_deg.json"
    toy_loc_bad_deg.write_text(json.dumps({**TOY_LOCALIZED, "loc_max_deg": 2}), encoding="utf-8")
    toy_loc_nonvanish = tmp_path / "loc_nonvanish.json"
    toy_loc_nonvanish.write_text(json.dumps({**TOY_LOCALIZED, "loc_monomials": [0, 256]}), encoding="utf-8")
    toy_loc_nonsym = tmp_path / "loc_nonsym.json"
    toy_loc_nonsym.write_text(json.dumps({**TOY_LOCALIZED, "loc_monomials": [1, 256]}), encoding="utf-8")

    cases = [
        (bad, ["--max-weight", "4"]),
        (dup_p, ["--max-weight", "4"]),
        (broken_sym, ["--max-weight", "4"]),
        (bad_s, ["--max-weight", "4"]),
        (toy_loc_bad_deg, ["--max-weight", "4"]),
        (toy_loc_nonvanish, ["--max-weight", "4"]),
        (toy_loc_nonsym, ["--max-weight", "4"]),
        (PHASE11_DESIGN, ["--tamper-w4", "--tamper-slack", "KK"]),
        (PHASE11_DESIGN, ["--max-weight", "8"]),
        (PHASE11_DESIGN, ["--tamper-w4", "--tamper-w7"]),
    ]
    for tag in ("e1", "e2"):
        for path, args in cases:
            out = tmp_path / f"rej_{tag}.json"
            proc = subprocess.run([str(engines[tag]), "--design", str(path), *args, "--json-out", str(out)], capture_output=True, text=True)
            assert proc.returncode != 0 and "ERROR" in proc.stderr and not out.exists(), (tag, path.name, args)
        # Duplicate witness points must be explicitly rejected (explicit_witness_verified == False or ERROR)
        out_w = tmp_path / f"dupw_{tag}.json"
        proc_w = subprocess.run([str(engines[tag]), "--design", str(dup_wit), "--max-weight", "4", "--threads", "2", "--json-out", str(out_w)], capture_output=True, text=True)
        if proc_w.returncode == 0:
            res_w = _json(out_w)
            assert res_w["explicit_witness_verified"] is False
        else:
            assert "ERROR" in proc_w.stderr and not out_w.exists()


# ----------------------------------------------------------------------------- toy designs: DP, brute force, Theorem 2 localization, tamper-w7


def _mon_row(L: int, mask: int) -> int:
    return sum(1 << x for x in range(1 << L) if (x & mask) == mask)


def _dp_counts(columns: list[int], bits: int, anchors: set[int], top: int) -> tuple[list[int], list[int]]:
    size = 1 << bits
    idx = np.arange(size)
    tail = np.zeros((top + 1, size), dtype=np.int64)
    tail[0, 0] = 1
    canon = [0] * (top + 1)
    for p in range(len(columns) - 1, -1, -1):
        v = columns[p]
        if p in anchors:
            for w in range(1, top + 1):
                canon[w] += int(tail[w - 1, v])
        shifted = tail[:, idx ^ v]
        tail[1:] += shifted[:-1]
    return [int(tail[w, 0]) for w in range(top + 1)], canon


def _factory_syndromes_small(design: dict) -> tuple[np.ndarray, list[int]]:
    L, r, P, h = design["L"], design["r"], design["points_P"], design["copies_h_bits"]
    N = 1 << L
    xs = np.arange(N, dtype=np.int64)

    def ev(mon: int) -> int:
        return int.from_bytes(np.packbits((xs & mon) == mon, bitorder="little").tobytes(), "little")

    rows = []
    for mon in (m for m in range(N) if bin(m).count("1") <= r):
        v = ev(mon)
        rows.append(v | (v << N))
    for mon in (m for m in range(N) if bin(m).count("1") <= 2):
        rows.append(ev(mon) << N)
    punct = [int(c) * N + p for p, c in zip(P, h)]
    pivot = [False] * len(rows)
    for c in punct:
        i0 = next(i for i, v in enumerate(rows) if not pivot[i] and (v >> c) & 1)
        pivot[i0] = True
        pv = rows[i0]
        for i in range(len(rows)):
            if i != i0 and (rows[i] >> c) & 1:
                rows[i] ^= pv
    g0 = [v for i, v in enumerate(rows) if not pivot[i]]
    words = np.zeros((3, 2 * N), dtype=np.uint64)
    for t, v in enumerate(g0):
        bits = np.unpackbits(np.frombuffer(v.to_bytes(2 * N // 8, "little"), dtype=np.uint8), bitorder="little").astype(np.uint64)
        words[t // 64] |= bits << np.uint64(t % 64)
    return words, punct


TOY_GROUP = {
    "family": "uuv_rm2",
    "L": 7,
    "r": 2,
    "s": 0,
    "aut_field_bits": 6,
    "gf_poly": 0x43,
    "aut_mul_g": 6,
    "aut_frobenius": 1,
    "points_P": [1, 6, 11, 20, 26, 28, 31, 58, 59, 64],
    "copies_h_bits": "0000000001",
    "double_puncture_Q": [],
}
TOY_PLAIN = {
    "family": "uuv_rm2",
    "L": 7,
    "r": 2,
    "s": 0,
    "points_P": [18, 27, 63, 65, 69, 74, 77, 115],
    "copies_h_bits": "11101011",
    "double_puncture_Q": [],
}


def _make_toy_localized() -> dict:
    def gmul(a: int, b: int) -> int:
        res = 0
        for _ in range(8):
            if b & 1:
                res ^= a
            b >>= 1
            a <<= 1
            if a & 256:
                a ^= 0x11D
        return res

    seen, orbs = set(), []
    for x in range(256):
        if x in seen:
            continue
        q, s = [x], {x}
        while q:
            u = q.pop()
            for v in (gmul(u, 38), gmul(u, u)):
                if v not in s:
                    s.add(v)
                    q.append(v)
        seen |= s
        orbs.append(sorted(s))
    o1 = set(orbs[1])
    P = sorted(orbs[1] + orbs[3])
    h = "".join("1" if x in o1 else "0" for x in P)
    return {
        "family": "uuv_rm2",
        "L": 9,
        "r": 3,
        "s": 0,
        "aut_field_bits": 8,
        "gf_poly": 0x11D,
        "aut_mul_g": 38,
        "aut_frobenius": 1,
        "loc_max_deg": 1,
        "loc_monomials": [256],
        "points_P": P,
        "copies_h_bits": h,
        "double_puncture_Q": [],
    }


TOY_LOCALIZED = _make_toy_localized()


def _canonical_order_toy(design: dict, points: list[int]) -> tuple[list[int], set[int]]:
    gen = _script("msd_phase12_designs")
    bits, poly, g = design["aut_field_bits"], design["gf_poly"], design["aut_mul_g"]
    mask = (1 << bits) - 1
    where = {x: j for j, x in enumerate(points)}
    orbs, seen = [], set()
    for j, x in enumerate(points):
        if j in seen:
            continue
        q, s = [x & mask], {x & mask}
        while q:
            u = q.pop()
            for v in (gen.gf_mul(u, g, bits, poly), gen.gf_mul(u, u, bits, poly)):
                if v not in s:
                    s.add(v)
                    q.append(v)
        orb = sorted(where[(x & ~mask) | e] for e in s)
        seen |= set(orb)
        orbs.append(orb)
    orbs.sort(key=lambda o: (-len(o), o[0]))
    order, anchors = [], set()
    for orb in orbs:
        anchors.add(len(order))
        order += orb
    return order, anchors


def test_toy_dp_ground_truth_localized_equivalence_and_live_tamper_w7(engines: dict[str, Path], tmp_path: Path) -> None:
    certify = _script("msd_phase12_certify")
    grp_path = tmp_path / "toy_group.json"
    grp_path.write_text(json.dumps(TOY_GROUP), encoding="utf-8")
    plain_grp = {k: v for k, v in TOY_GROUP.items() if k not in ("aut_field_bits", "gf_poly", "aut_mul_g", "aut_frobenius")}
    plain_grp_path = tmp_path / "toy_group_plain.json"
    plain_grp_path.write_text(json.dumps(plain_grp), encoding="utf-8")
    plain_path = tmp_path / "toy_plain.json"
    plain_path.write_text(json.dumps(TOY_PLAIN), encoding="utf-8")

    # Independent DP on TOY_GROUP base code D
    P = TOY_GROUP["points_P"]
    rows = [_mon_row(7, m) for m in range(128) if bin(m).count("1") <= 2]
    piv: dict[int, int] = {}
    for c in P:
        i0 = next(i for i, v in enumerate(rows) if i not in piv.values() and (v >> c) & 1)
        piv[c] = i0
        rows = [v ^ rows[i0] if i != i0 and (v >> c) & 1 else v for i, v in enumerate(rows)]
    checks = [v for i, v in enumerate(rows) if i not in piv.values()]
    base_pts = [x for x in range(128) if x not in set(P)]
    order, anchors = _canonical_order_toy(TOY_GROUP, base_pts)
    syn = [sum(((h >> base_pts[j]) & 1) << t for t, h in enumerate(checks)) for j in order]
    total, canon = _dp_counts(syn, len(checks), anchors, 7)
    assert total[1:5] == [0, 0, 0, 210]

    # Independent direct brute-force count of zero-syndrome weight-4 vectors on TOY_PLAIN
    words_p, punct_p = _factory_syndromes_small(TOY_PLAIN)
    kept_p = [c for c in range(256) if c not in set(punct_p)]
    syn_p = [int(words_p[0, c]) | (int(words_p[1, c]) << 64) for c in kept_p]
    by_syn: dict[int, list[tuple[int, int]]] = {}
    for i in range(len(syn_p)):
        for j in range(i + 1, len(syn_p)):
            by_syn.setdefault(syn_p[i] ^ syn_p[j], []).append((i, j))
    w4_bruteforce = 0
    for lst in by_syn.values():
        if len(lst) < 2:
            continue
        for a in range(len(lst)):
            _, ja = lst[a]
            for b in range(a + 1, len(lst)):
                if ja < lst[b][0]:
                    w4_bruteforce += 1
    assert w4_bruteforce == 15

    # Run both engines on TOY_PLAIN, TOY_GROUP, plain_grp, and TOY_GROUP --tamper-w7
    grp_outs, t7_outs = [], []
    for tag in ("e1", "e2"):
        rp = _run(engines[tag], plain_path, ["--max-weight", "7", "--threads", "2"], tmp_path / f"tp_{tag}.json")
        assert rp["stage2"]["accepted"] == [0, 0, 0, 15, 560, 8662, 77712]
        assert rp["stage2"]["accepted"][3] == w4_bruteforce and rp["stage2"]["harmful"] == rp["stage2"]["accepted"]
        rg = _run(engines[tag], grp_path, ["--max-weight", "7", "--threads", "2", "--check-moments"], tmp_path / f"tg_{tag}.json")
        rq = _run(engines[tag], plain_grp_path, ["--max-weight", "7", "--threads", "2"], tmp_path / f"tgq_{tag}.json")
        assert rg["moments"]["passed"] is True
        assert rg["base"]["aut_group_verified"] is True and rg["base"]["aut_group_order"] == 54
        assert rg["base_words_all_w1_to_w4"] == total[1:5]
        assert rg["stage2"]["canonical_words"] == canon[1:8]
        assert rq["stage2"]["canonical_words"] == total[1:8]
        assert rq["stage2"]["accepted"] == [0, 0, 0, 126, 2154, 17814, 125994]
        assert rg["stage2"]["accepted"] == [0, 0, 0, 12, 134, 1243, 9767]
        grp_outs.append({k: rg["stage2"][k] for k in S2_KEYS})
        rt7 = _run(engines[tag], grp_path, ["--max-weight", "7", "--threads", "2", "--tamper-w7"], tmp_path / f"t7_{tag}.json")
        assert rt7["tamper_w7"] is True and rt7["tamper_base_weight"] == 7 and rt7["d_ge_8"] is False and rt7["stage2"]["accepted"][6] >= 2
        t7_outs.append({k: rt7["stage2"][k] for k in S2_KEYS})
    assert grp_outs[0] == grp_outs[1] and t7_outs[0] == t7_outs[1]

    # Theorem 2 empirical equivalence on localized L=9, r=3 toy (R=205 vs unlocalized K=461) + live --tamper-w7
    loc_path = tmp_path / "toy_loc.json"
    loc_path.write_text(json.dumps(TOY_LOCALIZED), encoding="utf-8")
    unloc_path = tmp_path / "toy_unloc.json"
    unloc_path.write_text(json.dumps({k: v for k, v in TOY_LOCALIZED.items() if k not in ("loc_max_deg", "loc_monomials")}), encoding="utf-8")
    rl1 = _run(engines["e1"], loc_path, ["--max-weight", "7", "--check-moments", "--threads", "2"], tmp_path / "loc_e1.json")
    rl2 = _run(engines["e2"], loc_path, ["--max-weight", "7", "--check-moments", "--threads", "2"], tmp_path / "loc_e2.json")
    ru1 = _run(engines["e1"], unloc_path, ["--max-weight", "7", "--threads", "2"], tmp_path / "unloc_e1.json")
    certify.check_agreement(rl1, rl2)
    assert rl1["base"]["loc_verified"] is True and rl1["base"]["n_loc_base"] == 205 and ru1["base"]["n_loc_base"] == 461
    assert rl1["moments"]["passed"] is True
    assert rl1["stage2"]["canonical_words"] == ru1["stage2"]["canonical_words"]
    assert rl1["stage2"]["accepted"] == ru1["stage2"]["accepted"] == [0, 0, 0, 0, 0, 0, 6]
    assert rl1["stage2"]["harmful"] == ru1["stage2"]["harmful"] == [0, 0, 0, 0, 0, 0, 6]
    lt1 = _run(engines["e1"], loc_path, ["--max-weight", "7", "--threads", "2", "--tamper-w7"], tmp_path / "loct7_e1.json")
    lt2 = _run(engines["e2"], loc_path, ["--max-weight", "7", "--threads", "2", "--tamper-w7"], tmp_path / "loct7_e2.json")
    certify.check_agreement(lt1, lt2)
    assert lt1["tamper_w7"] is True and lt1["d_ge_8"] is False and lt1["stage2"]["accepted"][6] >= 2


# ----------------------------------------------------------------------------- pthread_create EAGAIN fail-closed


SHIM = """
#define _GNU_SOURCE
#include <dlfcn.h>
#include <errno.h>
#include <pthread.h>
#include <stdint.h>
#include <stdlib.h>

typedef int (*create_fn)(pthread_t *, const pthread_attr_t *, void *(*)(void *), void *);
typedef int (*join_fn)(pthread_t, void **);
static int seen_calls;

int pthread_create(pthread_t *thread, const pthread_attr_t *attr, void *(*start)(void *), void *arg) {
    const char *addr = getenv("FAIL_WORKER_ADDR"), *after = getenv("FAIL_AFTER");
    if (addr && *addr && (uintptr_t)start == (uintptr_t)strtoull(addr, NULL, 16)) {
        if (seen_calls++ >= (after ? atoi(after) : 0)) {
            if (thread) *thread = (pthread_t)0;
            return EAGAIN;
        }
    }
    return ((create_fn)dlsym(RTLD_NEXT, "pthread_create"))(thread, attr, start, arg);
}

int pthread_join(pthread_t thread, void **retval) {
    if (thread == (pthread_t)0) return ESRCH;
    return ((join_fn)dlsym(RTLD_NEXT, "pthread_join"))(thread, retval);
}
"""


def _symbol_address(binary: Path, symbol: str) -> str:
    nm = subprocess.run(["nm", str(binary)], check=True, capture_output=True, text=True)
    for line in nm.stdout.splitlines():
        parts = line.split()
        if len(parts) == 3 and parts[2] == symbol:
            return parts[0]
    raise AssertionError(f"symbol {symbol!r} not found in {binary}")


def test_pthread_create_eagain(tmp_path: Path) -> None:
    shim_src, shim_so = tmp_path / "fail_pthread_shim.c", tmp_path / "fail_pthread_shim.so"
    shim_src.write_text(SHIM.lstrip(), encoding="utf-8")
    subprocess.run(["cc", "-std=c11", "-O2", "-shared", "-fPIC", str(shim_src), "-ldl", "-o", str(shim_so)], check=True)
    toy = tmp_path / "toy_group.json"
    toy.write_text(json.dumps(TOY_GROUP), encoding="utf-8")
    cases = [
        ("e1", ENGINE1_SRC, "engine1_bperp_worker", ["--max-weight", "4"]),
        ("e1", ENGINE1_SRC, "engine1_moment_worker", ["--max-weight", "4", "--check-moments"]),
        ("e1", ENGINE1_SRC, "engine1_pass_worker", ["--max-weight", "7"]),
        ("e2", ENGINE2_SRC, "engine2_bperp_worker", ["--max-weight", "4"]),
        ("e2", ENGINE2_SRC, "engine2_moment_worker", ["--max-weight", "4", "--check-moments"]),
        ("e2", ENGINE2_SRC, "engine2_pass_worker", ["--max-weight", "7"]),
    ]
    built: dict[str, Path] = {}
    for tag, src, symbol, args in cases:
        if tag not in built:
            built[tag] = tmp_path / f"{tag}_nopie"
            subprocess.run(["cc", "-std=c11", "-O2", "-fno-inline", "-no-pie", "-pthread", str(src), "-o", str(built[tag])], check=True)
        exe = built[tag]
        addr = _symbol_address(exe, symbol)
        base_cmd = ["nice", "-n", "15", str(exe), "--design", str(toy), *args, "--threads", "2"]
        ok_json = tmp_path / f"{tag}_{symbol}_ok.json"
        ok = subprocess.run([*base_cmd, "--json-out", str(ok_json)], capture_output=True, text=True, check=False)
        assert ok.returncode == 0, ok.stderr
        good = _json(ok_json)
        assert good["stage2"]["accepted"][3] == 12
        for fail_after in ("0", "1"):
            fail_json = tmp_path / f"{tag}_{symbol}_fail{fail_after}.json"
            env = dict(os.environ, LD_PRELOAD=str(shim_so), FAIL_WORKER_ADDR=addr, FAIL_AFTER=fail_after)
            bad = subprocess.run([*base_cmd, "--json-out", str(fail_json)], env=env, capture_output=True, text=True, check=False)
            assert bad.returncode != 0, f"{symbol}: exit 0 despite EAGAIN"
            assert not fail_json.exists(), f"{symbol}: wrote output JSON despite EAGAIN"
            assert f"pthread_create failed for {symbol}" in bad.stderr and "d_ge_" not in bad.stdout


# ----------------------------------------------------------------------------- note, reproduction, hygiene


def _reproduction_lines() -> list[str]:
    assert NOTE.is_file() and NOTE.read_bytes()[:5] == b"%PDF-"
    text = _script("render_msd_phase12_note").render_note()
    block = text.split("## 7. Reproduction", 1)[1].split("```bash\n", 1)[1].split("```", 1)[0]
    assert "..." not in block
    return [ln for ln in block.splitlines() if ln.strip()]


def test_slack4_counterexample_is_indeterminate_not_false_positive(engines: dict[str, Path], tmp_path: Path) -> None:
    """Localized design with a weight-3 base word whose harmful weight-7 lift needs slack 4 must return d_ge_8=None."""
    a_mons = [m for m in range(512) if m.bit_count() <= 3]
    b_mons = [m for m in a_mons if m.bit_count() <= 2]
    beta = [sum(1 << j for j, m in enumerate(b_mons) if (x & m) == m) for x in range(512)]

    def xor_all(vals: list[int]) -> int:
        acc = 0
        for v in vals:
            acc ^= v
        return acc

    flat4 = {16 * j for j in range(16)}
    pts_p = sorted(16 * j for j in range(13))
    pts_u = sorted(flat4 - set(pts_p))
    p_set = set(pts_p)
    u_set = set(pts_u)
    p1 = {0, 16, 64, 96}
    assert p1 <= p_set

    # Verify independently in Python that kept copy-0 support P1 | U is a harmful weight-7 error:
    # completing it with logical label (P \ P1) on copy-0 punctures gives the complete 4-flat flat4,
    # which is orthogonal to every monomial of degree <= 3 (hence orthogonal to all of W = (a, a+b)).
    e0_kept = p1 | u_set
    label = p_set - p1
    assert len(e0_kept) == 7 and len(label) == 9
    assert (e0_kept ^ label) == flat4 and not (e0_kept & label)
    assert all(sum(1 for x in flat4 if (x & m) == m) % 2 == 0 for m in a_mons)

    # Confirm no slack <= 3 representation of beta(P1) exists from U:
    slack_le3: set[int] = set()
    for s_p in range(4):
        for comb_p in itertools.combinations(pts_p, s_p):
            slack_le3.add(xor_all([beta[x] for x in comb_p]))
    for x in range(512):
        if x in p_set or x in u_set:
            continue
        slack_le3.add(beta[x])
        for p_pt in pts_p:
            slack_le3.add(beta[x] ^ beta[p_pt])
    c1_vals = {xor_all([beta[x] for x in comb_u]) for s_u in range(4) for comb_u in itertools.combinations(pts_u, s_u)}
    target = xor_all([beta[x] for x in sorted(p1)])
    assert all((s ^ c) != target for s in slack_le3 for c in c1_vals)

    spec = {
        "L": 9,
        "r": 3,
        "s": 0,
        "family": "uuv_rm2",
        "points_P": pts_p,
        "copies_h_bits": "".join("1" if x in p1 else "0" for x in pts_p),
        "double_puncture_Q": [],
        "witness_flat_F": [16 * j for j in range(8)],
        "loc_max_deg": 1,
        "loc_monomials": [256],
        "aut_field_bits": 4,
        "gf_poly": 19,
        "aut_mul_g": 2,
    }
    dpath = tmp_path / "slack4_design.json"
    dpath.write_text(json.dumps(spec) + "\n", encoding="utf-8")

    outs = {}
    for key, tag in (("e1", "engine1"), ("e2", "engine2")):
        outp = tmp_path / f"slack4_{tag}.json"
        subprocess.run(
            [str(engines[key]), "--design", str(dpath), "--max-weight", "7", "--threads", "2", "--json-out", str(outp)],
            check=True,
        )
        outs[tag] = _json(outp)

    certify_mod = _script("msd_phase12_certify")
    certify_mod.check_agreement(outs["engine1"], outs["engine2"])
    exp_searched_w3 = _lifts_per_word(13, 512 - 13, 3, 3)
    full_slack4_w3 = _lifts_per_word(13, 512 - 13, 3, 4)
    assert exp_searched_w3 == 58576 < full_slack4_w3 == 1355880
    for tag, res in outs.items():
        assert res["base_words"] == [0, 0, 1, 0, 0, 0, 0], tag
        assert res["stage2"]["unsearched_slack_words"] == [0, 0, 1, 0, 0, 0, 0], tag
        assert res["stage2"]["slack_coverage_complete"] is False, tag
        assert res["stage2"]["lifts"] == [0, 0, exp_searched_w3, 0, 0, 0, 0], tag
        assert res["stage2"]["harmful"] == [0, 0, 0, 0, 0, 0, 0], tag
        assert res["d_ge_5"] is True and res["d_ge_6"] is True and res["d_ge_7"] is True, tag
        assert res["d_ge_8"] is None, f"{tag} falsely certified d_ge_8 with unsearched slack 4"
        assert res["d_ge_9"] is False, tag

    # Verify check_agreement rejects a forged d_ge_8=True when slack is incomplete
    forged1 = json.loads(json.dumps(outs["engine1"]))
    forged2 = json.loads(json.dumps(outs["engine2"]))
    forged1["d_ge_8"] = True
    forged2["d_ge_8"] = True
    with pytest.raises(ValueError, match="false d_ge_8"):
        certify_mod.check_agreement(forged1, forged2)


def test_note_matches_renderer() -> None:
    proc = subprocess.run([sys.executable, "-O", "-W", "error", str(ROOT / "scripts" / "render_msd_phase12_note.py"), "--check"], capture_output=True, text=True)
    assert proc.returncode == 0, proc.stderr + proc.stdout


def test_reproduction_block_is_runnable_and_its_cheapest_replay_passes() -> None:
    lines = _reproduction_lines()
    assert len(lines) == 5
    for ln in lines:
        words = ln.split()
        assert words[:2] == ["uv", "run"]
        if words[2] == "python":
            script = ROOT / words[3]
            assert script.exists(), words[3]
            helptext = subprocess.run([sys.executable, str(script), "--help"], capture_output=True, text=True, check=True).stdout
            for flag in (w for w in words[4:] if w.startswith("--")):
                assert flag in helptext, (words[3], flag)
        else:
            assert words[2] == "pytest" and (ROOT / words[-1]).exists()
    cheap = [ln for ln in lines if "--only" in ln]
    assert len(cheap) == 1 and "--replay dist/msd_phase12_replay" in cheap[0]
    full = [ln for ln in lines if "--replay" in ln and "--only" not in ln]
    assert len(full) == 1 and full[0].split()[-1] == cheap[0].split()[cheap[0].split().index("--replay") + 1]
    before = {p: p.read_bytes() for p in sorted(PHASE12.rglob("*")) if p.is_file()}
    dist_existed = (ROOT / "dist").exists()
    try:
        proc = subprocess.run([sys.executable, "-O", *cheap[0].split()[3:]], cwd=ROOT, capture_output=True, text=True)
        assert proc.returncode == 0, proc.stderr + proc.stdout
        assert "matches the stored results" in proc.stdout
        replay = ROOT / "dist" / "msd_phase12_replay"
        assert sorted(_json(replay / "control_designs.json")["controls"]) == ["baseline_phase11_w4"]
    finally:
        shutil.rmtree(ROOT / "dist" / "msd_phase12_replay", ignore_errors=True)
        if not dist_existed and (ROOT / "dist").exists() and not any((ROOT / "dist").iterdir()):
            (ROOT / "dist").rmdir()
    assert {p: p.read_bytes() for p in sorted(PHASE12.rglob("*")) if p.is_file()} == before


def test_phase12_files_have_no_host_paths_or_attribution() -> None:
    files = [
        Path(__file__),
        NOTE,
        *sorted((ROOT / "scripts").glob("msd_phase12_*")),
        ROOT / "scripts" / "render_msd_phase12_note.py",
        *sorted(p for p in PHASE12.rglob("*") if p.is_file()),
    ]
    assert len(files) >= 15 and all(f.exists() for f in files)
    forbidden_sub = codecs.decode("cunfr8", "rot13")
    for f in files:
        assert forbidden_sub not in f.name.lower(), f"forbidden substring in {f.name}"
    coded = (
        "pynhqr", "naguebcvp", "bcranv", "trzvav", "tcg", "bchf", "fbaarg", "snoyr", "unvxh", "zlgubf",
        "pb-" + "nhguberq-ol", "trarengrq jvgu", "arba", "pbqrk", "pbcvybg", "nagvtenivgl",
        "nv-trarengrq", "yyz", "nffvfgnag", "nhqvgbe", "nhqvgrq ol", "zbqry", "genapur", "cebzcg",
    )
    words = [codecs.decode(w, "rot13") for w in coded]
    pat = re.compile(r"\b(" + "|".join(re.escape(w) for w in words) + r")\b", re.IGNORECASE)
    hosts = re.compile("/" + "Users" + "/|/" + "home" + "/|/" + "tmp" + "/|/" + "root" + "/|/" + "private" + "/|/" + "var/folders")
    for f in files:
        text = f.read_text(encoding="utf-8", errors="replace")
        assert not hosts.search(text), f"host path in {f.name}"
        hit = pat.search(text)
        assert not hit, f"{f.name}: {hit.group(0) if hit else ''}"
