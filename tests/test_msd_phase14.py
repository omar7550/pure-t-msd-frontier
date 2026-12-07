"""Checks for MSD Phase 14: ``[[119072, 12000, 16]]`` by trace multi-polynomial degree-3 localization on GF(2^{16}).

Covers:
  - design files against their generator; 3 trace localization polynomials f_0, f_1, f_2 in RM(3, 16),
    C_5 x| C_16 invariance of (Z, P, h) on GF(2^{16}), and affine 4-flat witness F in P recomputed in Python;
  - no pre-existing files modified since the base commit and zero ``assert`` statements in Phase 14 runtime scripts;
  - stored certificate: pins, parameters, exponent enclosures, dual-engine agreement, exhaustive D_R
    enumeration (2^{22} - 1 nonzero codewords, d(D_R) = 16), exact lift counts against closed form, and
    exact Proposition 3' orbit-reduced moments;
  - exact integer & rational-enclosure comparisons recomputed against the pinned snapshot (d = 16, d >= 9,
    and all-distance d >= 2 exact & reported-floor populations), all earlier lab certificates, Example 3.8,
    and Wills Lemma 4.1 crossing (both d = 16 and all d >= 2);
  - stored injected-fault controls (all 6 slack kinds), control designs (copy0, weakened r_R=125, Phase 13 &
    Phase 12 baselines), and prior-art pin;
  - strict JSON loading (duplicate keys, CRLF, NaN/Infinity) and symlink-safe atomic/replay writes;
  - both C11 engines built with strict UBSan flags and run live: Phase 13 & Phase 11 replays, injected faults,
    malformed/broken-invariance/corrupted-f/duplicate-witness negative controls, unlocalized and localized toy
    designs (both uuv_rm2 and multi-poly uuv_rm3) verified against independent Python DP and brute-force checks;
  - live slack-4 counterexample fail-closed check (d_ge_8=None + check_agreement rejects both forged d_ge_8=True
    and jointly inflated max_slack_weight > 3);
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
PHASE14 = DATA / "phase14"
DESIGNS = PHASE14 / "designs"
PHASE13_DESIGN = DATA / "phase13" / "designs" / "uuv_rm3_l16_r6_s4x4_s0_121536_9536.json"
PHASE12_DESIGN = DATA / "phase12" / "designs" / "uuv_rm2_l15_r6_hyper14_c86_s0_55904_9632.json"
PHASE11_DESIGN = DATA / "phase11" / "designs" / "uuv_rm2_l13_r5_hyper12_c156_s0_14042_2342.json"
NOTE = ROOT / "docs" / "msd_triorthogonal_phase14_note.pdf"
ENGINE1_SRC = ROOT / "scripts" / "msd_phase14_engine1.c"
ENGINE2_SRC = ROOT / "scripts" / "msd_phase14_engine2.c"
BASE_COMMIT = "fd54f390352387374e930c054505555c98172ebe"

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

MAIN_DESIGN = DESIGNS / "uuv_rm3_l16_r6_gf16_c5x16_s0_119072_12000.json"
COPY0_DESIGN = DESIGNS / "control_copy0_119072_12000.json"
CTRL_WEAK_DESIGN = DESIGNS / "control_weakened_r125_copy0_119059_12013.json"

KINDS = ["none", "P", "PP", "K", "PPP", "PK"]
KIND_FIELD = {"none": "none", "P": "one_P", "PP": "two_P", "K": "pair_K", "PPP": "three_P", "PK": "one_P_and_pair_K"}
ALL_STEPS = [
    "main",
    *[f"main_inject_{k}" for k in KINDS],
    "ctrl_copy0_w15",
    "ctrl_weakened_r125_copy0_w4",
    "baseline_phase13_w15",
    "baseline_phase12_w4",
]

N_KEPT, N_P, N_BASE, N_LOC_BASE, DELTA, R_R, R_CHK, DIM_DR = 119072, 12000, 53536, 160, 2893, 138, 3590, 22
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
    return json.loads(path.read_text(encoding="utf-8"))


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


def _gf16_mul_direct(a: int, b: int, poly: int = 0x1002D) -> int:
    res = 0
    while b:
        if b & 1:
            res ^= a
        b >>= 1
        a <<= 1
        if a & 0x10000:
            a ^= poly
    return res


# ----------------------------------------------------------------------------- designs, localization, witness


def test_design_files_match_generator() -> None:
    gen = _script("msd_phase14_designs")
    for name, data in gen.expected_files().items():
        assert (DESIGNS / name).read_bytes() == data, name
    assert sorted(p.name for p in DESIGNS.glob("*.json")) == sorted(gen.expected_files())
    d = _json(MAIN_DESIGN)
    assert (d["family"], d["L"], d["r"], d["s"]) == ("uuv_rm3", 16, 6, 0)
    assert (
        d["n"],
        d["k"],
        d["r_chk"],
        d["delta_A0"],
        d["n_base"],
        d["n_loc_base"],
        d["r_loc_checks"],
        d["dim_loc_dual"],
    ) == (N_KEPT, N_P, R_CHK, DELTA, N_BASE, N_LOC_BASE, R_R, DIM_DR)
    assert d["double_puncture_Q"] == [] and len(d["copies_h_bits"]) == N_P
    assert d["loc_max_deg"] == 3 and d["loc_poly_count"] == 3 and len(d["loc_polynomials"]) == 3
    assert [len(p) for p in d["loc_polynomials"]] == [350, 342, 319]
    assert sum(d["orbit_sizes_in_listed_order"]) == N_P and len(d["orbit_sizes_in_listed_order"]) == 150
    assert set(d["orbit_sizes_in_listed_order"]) == {80}
    assert sum(d["R_orbit_sizes_in_listed_order"]) == N_LOC_BASE and d["R_orbit_sizes_in_listed_order"] == [80, 80]
    assert d["R_orbit_min_elements"] == [31, 49]
    c0, cw = _json(COPY0_DESIGN), _json(CTRL_WEAK_DESIGN)
    assert c0["points_P"] == d["points_P"] and c0["witness_flat_F"] == d["witness_flat_F"]
    assert c0["loc_polynomials"] == d["loc_polynomials"] and set(c0["copies_h_bits"]) == {"0"}
    assert (cw["n"], cw["k"], cw["n_loc_base"], cw["r_loc_checks"], cw["dim_loc_dual"]) == (119059, 12013, 147, 125, 22)
    assert cw["loc_polynomials"] == d["loc_polynomials"] and set(cw["copies_h_bits"]) == {"0"}


def test_exact_localization_copy_rule_and_witness_recomputed_in_python() -> None:
    d = _json(MAIN_DESIGN)
    cert = _json(PHASE14 / "qc-msd-119072-12000-16.json")
    N = 1 << 16
    P = d["points_P"]
    assert len(set(P)) == len(P) == N_P
    assert (d["aut_field_bits"], d["gf_poly"], d["aut_mul_g"], d["aut_frobenius"]) == (16, 0x1002D, 34554, 1)

    # Recompute Z = Z(f_0) cap Z(f_1) cap Z(f_2) via fast Mobius transform
    in_z = np.ones(N, dtype=np.uint8)
    evals: list[np.ndarray] = []
    for poly, elen in zip(d["loc_polynomials"], (350, 342, 319)):
        assert len(set(poly)) == len(poly) == elen
        assert max(bin(m).count("1") for m in poly) == 3 == d["loc_max_deg"]
        f_eval = np.zeros(N, dtype=np.uint8)
        for m in poly:
            f_eval[m] ^= 1
        for b in range(16):
            step = 1 << b
            f_eval = f_eval.reshape(-1, 2, step)
            f_eval[:, 1, :] ^= f_eval[:, 0, :]
            f_eval = f_eval.reshape(-1)
        assert all(f_eval[p] == 0 for p in P)
        in_z &= (f_eval == 0).astype(np.uint8)
        evals.append(f_eval)
    z_pts = np.flatnonzero(in_z == 1)
    assert len(z_pts) == 12160 == N_P + N_LOC_BASE
    assert d["loc_max_deg"] + 3 <= d["r"]

    # Independently verify C_5 x| C_16 invariance of (Z, P, h) and f_0(g(x))=f_0(x), f_2(x)=f_1(x^2)
    g5 = d["aut_mul_g"]
    mul_map = np.array([_gf16_mul_direct(x, g5) for x in range(N)], dtype=np.int32)
    frob_map = np.array([_gf16_mul_direct(x, x) for x in range(N)], dtype=np.int32)
    assert np.array_equal(evals[0][mul_map], evals[0]) and np.array_equal(evals[0][frob_map], evals[0])
    assert np.array_equal(evals[2], evals[1][frob_map]) and np.array_equal(evals[1], evals[2][frob_map])
    assert np.array_equal(in_z[mul_map], in_z) and np.array_equal(in_z[frob_map], in_z)

    copy = dict(zip(P, d["copies_h_bits"]))
    for mapped in (mul_map, frob_map):
        for p, ch in copy.items():
            assert copy.get(int(mapped[p])) == ch

    # Verify affine 4-flat witness F in P, orthogonal to RM(3, 16), and exact kept columns in both engines
    F = d["witness_flat_F"]
    assert _is_flat(F, 4) and set(F) <= set(P)
    for mon in (m for m in range(N) if bin(m).count("1") <= 3):
        assert sum(1 for x in F if (x & mon) == mon) % 2 == 0
    punct = {int(h) * N + p for p, h in copy.items()}
    kept = [c for c in range(2 * N) if c not in punct]
    col_of = {c: j for j, c in enumerate(kept)}
    expect = sorted(col_of[(1 - int(copy[x])) * N + x] for x in F)
    assert cert["engine1"]["explicit_witness_cols"] == expect == cert["engine2"]["explicit_witness_cols"]
    assert cert["engine1"]["explicit_witness_weight"] == 16 == cert["engine1"]["explicit_witness_label_weight"]


EARLIER_PHASE_PATHS = (
    "data/msd_triorthogonal",
    "scripts/*msd*",
    "docs/msd_triorthogonal_*",
    "tests/test_msd_*",
    "src/qc_lab/msd*",
    ":(exclude)data/msd_triorthogonal/phase14",
    ":(exclude)scripts/*msd_phase14*",
    ":(exclude)docs/msd_triorthogonal_phase14_note.pdf",
    ":(exclude)tests/test_msd_phase14.py",
)


def test_earlier_phase_files_unchanged_since_base_commit() -> None:
    if shutil.which("git") is None or not (ROOT / ".git").exists():
        pytest.skip("not a git checkout")
    if subprocess.run(["git", "-C", str(ROOT), "cat-file", "-e", f"{BASE_COMMIT}^{{commit}}"], capture_output=True, check=False).returncode:
        pytest.skip("base commit not available")
    listed = subprocess.run(["git", "-C", str(ROOT), "ls-files", "--", *EARLIER_PHASE_PATHS], capture_output=True, text=True, check=True).stdout
    lines = listed.splitlines()
    assert len(lines) > 155
    own = (
        "data/msd_triorthogonal/phase14/",
        "scripts/msd_phase14_",
        "scripts/render_msd_phase14_note.py",
        "docs/msd_triorthogonal_phase14_note.pdf",
        "tests/test_msd_phase14.py",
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


def test_zero_asserts_in_phase14_runtime_python_modules() -> None:
    scripts = sorted((ROOT / "scripts").glob("*msd_phase14*.py"))
    assert len(scripts) == 5
    for path in scripts:
        tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
        asserts = [node.lineno for node in ast.walk(tree) if isinstance(node, ast.Assert)]
        assert asserts == [], f"{path.name} contains assert at lines {asserts}"


# ----------------------------------------------------------------------------- stored certificate & comparisons


def test_stored_certificate_pins_agreement_and_totals() -> None:
    certify = _script("msd_phase14_certify")
    summary = _json(PHASE14 / "phase14_summary.json")
    assert sorted(summary["steps_present"]) == sorted(ALL_STEPS) and summary["steps_missing"] == []
    assert summary["compiler_flags"] == CFLAGS == certify.CFLAGS
    assert summary["engine_sources"]["engine1"]["sha256"] == _sha(ENGINE1_SRC)
    assert summary["engine_sources"]["engine2"]["sha256"] == _sha(ENGINE2_SRC)
    c = _json(PHASE14 / "qc-msd-119072-12000-16.json")
    assert len(summary["certified_factories"]) == 1
    row = summary["certified_factories"][0]
    assert c["compiler_flags"] == CFLAGS == certify.CFLAGS
    assert c["design_sha256"] == _sha(MAIN_DESIGN)
    assert c["engine_sources"]["engine1"]["sha256"] == _sha(ENGINE1_SRC)
    assert c["engine_sources"]["engine2"]["sha256"] == _sha(ENGINE2_SRC)
    assert (row["n"], row["k"], row["d"], row["r_chk"]) == (N_KEPT, N_P, 16, R_CHK)
    assert c["parameters"] == {"n": N_KEPT, "k": N_P, "d": 16, "r_chk": R_CHK, "N_rows": N_P + R_CHK}
    assert c["dk_minus_n"] == 16 * N_P - N_KEPT == 72928
    glo, ghi = gamma_interval(N_KEPT, N_P, 16, terms=120)
    assert c["gamma_9dp"] == list(decimal_bounds(glo, ghi, 9)) == ["0.827681972", "0.827681973"]
    assert c["dual_engine_agreement"] is True and c["triorthogonality_lemma"] == certify.lemma1_exact(16, 6, 3)
    certify.check_agreement(c["engine1"], c["engine2"])
    for e in (c["engine1"], c["engine2"]):
        b = e["base"]
        assert (
            b["n_base"],
            b["n_loc_base"],
            b["delta"],
            b["r_loc_checks"],
            b["dim_loc_dual"],
            b["n_P"],
            b["rank_A_on_P"],
            b["double_punctures"],
        ) == (N_BASE, N_LOC_BASE, DELTA, R_R, DIM_DR, N_P, N_P, 0)
        assert b["localized"] is True and b["loc_verified"] is True and b["loc_max_deg"] == 3 and b["loc_poly_count"] == 3
        assert b["loc_monomials_total"] == 1011 and b["loc_fb_in_A0_checked"] == 3 * 697 and e["dim_B"] == 697
        assert b["hypotheses_verified"] is True
        assert b["bperp_distance"] == 16 and b["bperp_plotkin_base_verified"] is True and b["bperp_flat_verified"] is True
        assert b["bperp_zero_sum_sets"] == 0
        assert (b["slack_beta_rank"], b["slack_syn_rank"], b["slack_joint_rank"]) == (697, 697, 697)
        assert (e["aut_group_order"], b["aut_group_order"], b["orbits"]) == (80, 80, 2)
        assert e["d_ge_16"] is True and e["d_ge_17"] is False
        assert e["base_words_all_w1_to_w4"] == [0, 0, 0, 0]
        s1, st = e["search"], e["stage2"]
        assert (s1["code"], s1["method"], s1["columns"], s1["syndrome_bits"], s1["dim_dual"], s1["dr_min_nonzero_weight"]) == (
            "localized_D_R",
            "exhaustive_dual_enumeration",
            N_LOC_BASE,
            R_R,
            DIM_DR,
            16,
        )
        assert s1["table_items"] == s1["table_items_expected"] == (1 << 22) - 1 == 4194303
        assert e["base_words"] == st["canonical_words"] == [0] * 15
        assert st["max_slack_weight"] == 3 and st["slack_coverage_complete"] is True
        assert st["lifts"] == [0] * 15 and st["accepted"] == st["harmful"] == [0] * 15
        assert sum(st["accepted_by_slack"].values()) == 0 and st["least_accepted_cols"] == []
        rows = N_P + R_CHK
        mom = e["moments"]
        assert (mom["singles_checked"], mom["pairs_checked"], mom["triples_checked"]) == (rows, comb(rows, 2), comb(rows, 3))
        assert mom["triples_mode"] == "orbit_reduced_exact_s0_and_p" and mom["p_anchors"] == 150
        assert mom["s0_anchors"] > 0 and mom["g0_invariance_verified"] is True and mom["g1_equivariance_verified"] is True
        assert mom["singles_bad"] == mom["pairs_bad"] == mom["triples_bad"] == 0 and mom["passed"] is True


def test_comparisons_recomputed_with_populations_from_the_snapshot() -> None:
    lem14 = _script("msd_phase14_lemma41")
    stored = _json(PHASE14 / "phase14_comparisons.json")
    fresh = lem14.compute_phase14_comparisons({"name": "L16_r6_gf16_c5x16_s0_k12000", "n": N_KEPT, "k": N_P, "d": 16}, DATA / "frontier_snapshot.json")
    assert json.loads(json.dumps(fresh)) == stored
    assert _json(PHASE14 / "qc-msd-119072-12000-16.json")["gamma_80dp"] == stored["factories"][0]["gamma_80dp"]
    snap = _json(DATA / "frontier_snapshot.json")
    gates = _json(DATA / "uuv_d4_catalogue_gates.json")["gates"]
    listed, tab = snap["live_catalog"]["pure_T"], snap["paper_2610_06535_table1"]["pure_T"]
    cat = [r for r in listed if gates[r["label"]] == ["T", "+".join(str(i) for i in range(r["k"]))]]
    flt = stored["source"]["catalogue_filter"]
    assert snap["live_catalog"]["commit"] == stored["source"]["catalogue_commit"]
    assert (len(listed), len(cat), len(tab)) == (flt["snapshot_rows"], flt["rows_passing_filter"], stored["source"]["paper_table_rows_total"]) == (1525, 1522, 220)
    f = stored["factories"][0]
    assert (f["n"], f["k"], f["d"], f["scope_n_cap"], f["sublinear_n_lt_dk"]) == (N_KEPT, N_P, 16, None, True)
    d16 = [r for r in cat if r["d"] == 16 and r.get("d_is_exact", False)]
    assert len(d16) == f["published"]["catalogue"]["rows_exact_d_all_n"] and all(N_KEPT * r["k"] < r["n"] * N_P for r in d16)
    assert f["published"]["catalogue"]["rows_at_or_below_factory_all_n"] == 0
    assert f["published"]["catalogue_all_d_exact"]["rows_total"] == 1489
    assert f["published"]["catalogue_all_d_exact"]["rows_with_gamma_at_or_below_factory"] == 0
    assert f["published"]["table_v_all_d_exact"]["rows_total"] == 205
    assert f["published"]["table_v_all_d_exact"]["rows_with_gamma_at_or_below_factory"] == 0
    assert f["published"]["catalogue_all_d_ge_9_exact"]["rows_with_gamma_at_or_below_factory"] == 0
    assert f["published"]["table_v_all_d_ge_9_exact"]["rows_with_gamma_at_or_below_factory"] == 0
    lb_all = f["published"]["catalogue_all_d_including_lb"]
    assert (lb_all["rows_total"], lb_all["rows_exact"], lb_all["rows_lower_bound_only"]) == (1522, 1489, 33)
    assert lb_all["comparison_basis"] == "reported_distance_floor"
    assert lb_all["rows_with_reported_floor_gamma_at_or_below_factory"] == 0
    best_lb = lb_all["best_by_reported_floor_gamma"]
    assert (best_lb["label"], best_lb["d_floor"], best_lb["d_is_exact"], best_lb["d_upper"]) == ("4578.180.29.a", 29, False, None)
    assert best_lb["factory_strictly_lower_than_reported_floor_gamma"] is True
    assert all(x["factory_strictly_lower_gamma"] for x in f["lab_certificates"])
    assert len(f["lab_certificates"]) == 5
    assert [(t["p"], t["q"], t["holds"]) for t in f["thresholds"]] == [
        (1, 1, True),
        (9, 10, True),
        (17, 20, True),
        (169, 200, True),
        (83, 100, True),
        (207, 250, True),
    ]
    assert N_KEPT < 16 * N_P and N_KEPT**200 < 16**169 * N_P**200 and N_KEPT**250 < 16**207 * N_P**250
    assert not (N_KEPT**1000 < 16**827 * N_P**1000)  # 0.827
    lo80, hi80 = f["gamma_80dp"]
    assert len(lo80) == len(hi80) == 82 and int(hi80[2:]) - int(lo80[2:]) == 1
    getcontext().prec = 110
    g = (Decimal(N_KEPT) / Decimal(N_P)).ln() / Decimal(16).ln()
    assert Decimal(lo80) < g < Decimal(hi80) and lo80.startswith("0.827681972") and f["gamma_9dp"] == ["0.827681972", "0.827681973"]
    wc = f["wills_lemma41_crossing"]
    assert wc["factory_beats_every_member_with_m_below"] == 33 == wc["first_crossing_member"]["m"]
    cm = wc["first_crossing_member"]
    assert cm["n"] * N_P <= N_KEPT * cm["k"] and cm["wills_at_or_below_factory"] is True and cm["length_ratio_floor"] == cm["n"] // N_KEPT
    for m in range(3, 33):
        assert all(N_KEPT * x["k"] < x["n"] * N_P for x in lem14.lemma41_members_d(m, 16))
    assert any(x["n"] * N_P <= N_KEPT * x["k"] for x in lem14.lemma41_members_d(33, 16))
    wca = f["wills_lemma41_crossing_all_d"]
    assert wca["factory_beats_every_member_with_m_below"] == 33 == wca["first_crossing_member"]["m"]
    assert wca["first_crossing_member"]["d"] == 16 and wca["first_crossing_member"]["wills_at_or_below_factory"] is True
    for m in range(3, 33):
        assert all(lem14.strict_gamma_lt(N_KEPT, N_P, 16, x["n"], x["k"], x["d"]) for x in lem14.lemma41_members_any_d(m))
    if f["example38_all_m"]["members_exist"]:
        assert f["example38_all_m"]["r_upper_bound_exact"] == 14
        assert f["example38_all_m"]["parameter_pairs_r_w"] == [[4, 2], [14, 13]]
        assert f["example38_all_m"]["best_member_least_m"]["factory_strictly_lower_gamma"] is True
    precs = {(x["m"], x["h"], x["w"], x["r"]): x for x in f["wills_lemma41_sub1_precedents_d_ge_9"]}
    assert sorted(precs) == [(27, 5, 8, 10), (27, 8, 10, 11), (33, 11, 13, 14)]
    assert precs[(27, 8, 10, 11)]["factory_strictly_lower_gamma"] is True
    assert precs[(27, 5, 8, 10)]["factory_strictly_lower_gamma"] is True
    assert precs[(33, 11, 13, 14)]["factory_strictly_lower_gamma"] is False


def test_stored_injected_fault_controls_and_control_designs() -> None:
    certify = _script("msd_phase14_certify")
    inj_doc = _json(PHASE14 / "injected_fault_controls.json")
    assert inj_doc["compiler_flags"] == CFLAGS == certify.CFLAGS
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
    ctrl_doc = _json(PHASE14 / "control_designs.json")
    assert ctrl_doc["compiler_flags"] == CFLAGS == certify.CFLAGS
    assert ctrl_doc["engine_sources"]["engine1"]["sha256"] == _sha(ENGINE1_SRC)
    assert ctrl_doc["engine_sources"]["engine2"]["sha256"] == _sha(ENGINE2_SRC)
    ctrl = ctrl_doc["controls"]
    assert sorted(ctrl) == ["baseline_phase12_w4", "baseline_phase13_w15", "ctrl_copy0_w15", "ctrl_weakened_r125_copy0_w4"]
    for step, des in (
        ("ctrl_copy0_w15", COPY0_DESIGN),
        ("ctrl_weakened_r125_copy0_w4", CTRL_WEAK_DESIGN),
        ("baseline_phase13_w15", PHASE13_DESIGN),
        ("baseline_phase12_w4", PHASE12_DESIGN),
    ):
        sec = ctrl[step]
        certify.check_agreement(sec["engine1"], sec["engine2"])
        assert sec["dual_engine_agreement"] is True and sec["design_sha256"] == _sha(des)
    assert ctrl["ctrl_copy0_w15"]["d_ge_flags"]["d_ge_16"] is True and ctrl["ctrl_copy0_w15"]["d_ge_flags"]["d_ge_17"] is False
    assert ctrl["ctrl_copy0_w15"]["engine1"]["search"]["dr_min_nonzero_weight"] == 16
    cw = ctrl["ctrl_weakened_r125_copy0_w4"]
    assert cw["d_ge_flags"]["d_ge_5"] is False and cw["least_harmful_weight"] == 3
    assert cw["engine1"]["search"]["dr_min_nonzero_weight"] == 3 and cw["engine1"]["stage2"]["harmful"][2] == 1
    b13 = ctrl["baseline_phase13_w15"]
    assert b13["d_ge_flags"]["d_ge_16"] is True and b13["d_ge_flags"]["d_ge_17"] is False
    assert b13["engine1"]["search"]["dr_min_nonzero_weight"] == 72
    b12 = ctrl["baseline_phase12_w4"]
    assert b12["d_ge_flags"]["d_ge_5"] is True and b12["engine1"]["base_words_all_w1_to_w4"] == [0, 0, 0, 0]


def test_prior_art_pin_is_consistent_with_the_snapshot() -> None:
    pin = _json(PHASE14 / "prior_art_pin.json")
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
        assert [list(t) for t in named] == pr["factory_parameters_named_in_titles"] and pr["compared_with_factory"] == [N_KEPT, N_P, 16]
        assert pr["named_with_d_ge_factory_d_and_ratio_at_or_below"] == [list(t) for t in named if t[2] >= 16 and t[0] * N_P <= N_KEPT * t[1]] == []


# ----------------------------------------------------------------------------- strict JSON & symlink safety


def test_strict_json_and_symlink_safety(tmp_path: Path) -> None:
    lem14 = _script("msd_phase14_lemma41")
    certify = _script("msd_phase14_certify")

    dup_key = tmp_path / "dup.json"
    dup_key.write_text('{"a": 1, "a": 2}\n', encoding="utf-8")
    with pytest.raises(ValueError, match="duplicate JSON key"):
        lem14.load_strict_json(dup_key)

    crlf = tmp_path / "crlf.json"
    crlf.write_bytes(b'{"a": 1}\r\n')
    with pytest.raises(ValueError, match="CRLF"):
        lem14.load_strict_json(crlf)

    nan_file = tmp_path / "nan.json"
    nan_file.write_text('{"a": NaN}\n', encoding="utf-8")
    with pytest.raises(ValueError, match="non-finite"):
        lem14.load_strict_json(nan_file)

    inf_file = tmp_path / "inf.json"
    inf_file.write_text('{"a": Infinity}\n', encoding="utf-8")
    with pytest.raises(ValueError, match="non-finite"):
        lem14.load_strict_json(inf_file)

    pin_mod = _script("msd_phase14_prior_art_pin")
    for label, payload in (("pos_overflow", '{"x": 1e400}\n'), ("neg_overflow", '{"x": -1e400}\n')):
        ovf = tmp_path / f"{label}.json"
        ovf.write_text(payload, encoding="utf-8")
        with pytest.raises(ValueError, match="non-finite"):
            lem14.load_strict_json(ovf)
        with pytest.raises(ValueError, match="non-finite"):
            pin_mod.load_strict_json(ovf)

    finite_telemetry = tmp_path / "telemetry.json"
    finite_telemetry.write_text('{"elapsed_sec": 980.02, "neg": -0.25}\n', encoding="utf-8")
    assert lem14.load_strict_json(finite_telemetry) == {"elapsed_sec": 980.02, "neg": -0.25}
    assert pin_mod.load_strict_json(finite_telemetry) == {"elapsed_sec": 980.02, "neg": -0.25}

    # N1: design writer rejects dangling leaf symlinks and leading directory symlinks
    designs_mod = _script("msd_phase14_designs")
    dangling_target = tmp_path / "absent_design_target.json"
    dangling_link = tmp_path / "dangling_design.json"
    dangling_link.symlink_to(dangling_target)
    assert dangling_link.is_symlink() and not dangling_link.exists()
    with pytest.raises(ValueError, match="symlink"):
        designs_mod.atomic_write_bytes(dangling_link, b'{"ok": 1}\n', tmp_path)
    assert dangling_link.is_symlink() and not dangling_target.exists()

    design_real_dir = tmp_path / "design_real"
    design_real_dir.mkdir()
    design_link_dir = tmp_path / "design_link_dir"
    design_link_dir.symlink_to(design_real_dir)
    with pytest.raises(ValueError, match="symlink"):
        designs_mod.atomic_write_bytes(design_link_dir / "out.json", b'{"ok": 1}\n', tmp_path)
    assert not (design_real_dir / "out.json").exists()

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
        [sys.executable, "-O", str(ROOT / "scripts" / "msd_phase14_certify.py"), "--replay", str(link_dir), "--only", "baseline_phase13_w15"],
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode != 0 and "symlink" in (proc.stderr + proc.stdout)

    proc2 = subprocess.run(
        [sys.executable, "-O", str(ROOT / "scripts" / "msd_phase14_certify.py"), "--replay", str(PHASE14), "--only", "baseline_phase13_w15"],
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc2.returncode != 0 and "protected" in (proc2.stderr + proc2.stdout)


def test_relative_leading_symlink_and_run_step_strict_json_prevalidation(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    certify = _script("msd_phase14_certify")

    actual_dir = tmp_path / "actual"
    actual_dir.mkdir()
    alias_dir = tmp_path / "alias"
    alias_dir.symlink_to(actual_dir)
    monkeypatch.chdir(tmp_path)
    with pytest.raises(ValueError, match="symlink"):
        certify._reject_symlink_path(Path("alias"))
    with pytest.raises(ValueError, match="symlink"):
        certify._reject_symlink_path(Path("alias/proof.json"))
    with pytest.raises(ValueError, match="symlink"):
        certify.safe_atomic_write_json(Path("alias/proof.json"), {"ok": True})
    assert not (actual_dir / "proof.json").exists()

    dup_design = tmp_path / "dup_design.json"
    dup_design.write_text(
        '{"family":"uuv_rm3","L":12,"r":4,"r":5,"points_P":[0],"copies_h_bits":"0"}\n',
        encoding="utf-8",
    )
    nan_design = tmp_path / "nan_design.json"
    nan_design.write_text(
        '{"family":"uuv_rm3","L":12,"r":4,"unused":NaN,"points_P":[0],"copies_h_bits":"0"}\n',
        encoding="utf-8",
    )
    dummy_bin = tmp_path / "nonexistent_engine_binary"
    monkeypatch.setattr(certify, "ROOT", tmp_path)
    monkeypatch.setitem(certify.STEPS, "_test_dup_design", {"design": "dup_design.json", "args": ["--max-weight", "4"]})
    monkeypatch.setitem(certify.STEPS, "_test_nan_design", {"design": "nan_design.json", "args": ["--max-weight", "4"]})
    with pytest.raises(ValueError, match="duplicate JSON key"):
        certify.run_step("_test_dup_design", dummy_bin, dummy_bin, 1, tmp_path)
    with pytest.raises(ValueError, match="non-finite JSON constant"):
        certify.run_step("_test_nan_design", dummy_bin, dummy_bin, 1, tmp_path)

    # B1: Python prevalidation rejects fractional floats, scientific notation, and booleans in design integer fields
    base_design = {
        "family": "uuv_rm3",
        "L": 12,
        "r": 4,
        "points_P": [0],
        "copies_h_bits": "0",
        "loc_max_deg": 1,
        "loc_polynomials": [[128], [256], [512], [1024], [2048]],
    }
    bad_design_payloads = [
        ("frac_loc_max_deg", '{"family":"uuv_rm3","L":12,"r":4,"points_P":[0],"copies_h_bits":"0","loc_max_deg":1.5,"loc_polynomials":[[128]]}\n'),
        ("sci_loc_max_deg", '{"family":"uuv_rm3","L":12,"r":4,"points_P":[0],"copies_h_bits":"0","loc_max_deg":1e0,"loc_polynomials":[[128]]}\n'),
        ("bool_loc_max_deg", '{"family":"uuv_rm3","L":12,"r":4,"points_P":[0],"copies_h_bits":"0","loc_max_deg":true,"loc_polynomials":[[128]]}\n'),
        ("bool_s", '{"family":"uuv_rm3","L":12,"r":4,"s":false,"points_P":[0],"copies_h_bits":"0"}\n'),
        ("frac_points_p", json.dumps({**base_design, "points_P": [0.5]}) + "\n"),
        ("frac_loc_poly", json.dumps({**base_design, "loc_polynomials": [[128.5]]}) + "\n"),
        ("overflow_float", '{"family":"uuv_rm3","L":12,"r":4,"points_P":[0],"copies_h_bits":"0","loc_max_deg":1e400}\n'),
    ]
    for label, text in bad_design_payloads:
        p = tmp_path / f"bad_{label}.json"
        p.write_text(text, encoding="utf-8")
        with pytest.raises(ValueError):
            certify.validate_design_json(p)
        monkeypatch.setitem(certify.STEPS, f"_test_{label}", {"design": p.name, "args": ["--max-weight", "4"]})
        with pytest.raises(ValueError):
            certify.run_step(f"_test_{label}", dummy_bin, dummy_bin, 1, tmp_path)


def test_partial_write_only_rejects_mismatched_engine_provenance(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """N2: --write --only refuses to retain records when engine sources or compiler flags changed."""
    certify = _script("msd_phase14_certify")
    old_pins = certify._engine_sources_pin()
    old_flags = list(certify.CFLAGS)

    edited_e1 = tmp_path / "msd_phase14_engine1_edited.c"
    edited_e1.write_bytes(ENGINE1_SRC.read_bytes() + b"\n/* comment-only source edit */\n")
    assert _sha(edited_e1) != _sha(ENGINE1_SRC)

    def _run_partial(stage_dir: Path, only_step: str, *, flags: list[str] = old_flags, src1: Path = edited_e1) -> None:
        monkeypatch.setattr(certify, "PHASE14_DIR", stage_dir)
        monkeypatch.setattr(certify, "ENGINE1_SRC", src1)
        monkeypatch.setattr(certify, "CFLAGS", flags)
        monkeypatch.setattr(sys, "argv", ["msd_phase14_certify.py", "--write", "--only", only_step, "--threads", "1"])
        before = {p.name: p.read_bytes() for p in stage_dir.glob("*.json")}
        with pytest.raises(ValueError, match="full --write"):
            certify.main()
        after = {p.name: p.read_bytes() for p in stage_dir.glob("*.json")}
        assert after == before

    # 1. Retained control_designs.json with comment-only Engine 1 edit
    d_ctrl = tmp_path / "stage_ctrl"
    d_ctrl.mkdir()
    (d_ctrl / certify.CTRL_FILE).write_text(
        json.dumps(
            {
                "schema": "msd_phase14_control_designs_v1",
                "compiler_flags": old_flags,
                "engine_sources": old_pins,
                "controls": {"ctrl_copy0_w15": {"retained": True}},
            }
        )
        + "\n",
        encoding="utf-8",
    )
    _run_partial(d_ctrl, "baseline_phase13_w15")

    # 2. Retained injected_fault_controls.json with comment-only Engine 1 edit
    d_inj = tmp_path / "stage_inj"
    d_inj.mkdir()
    (d_inj / certify.INJ_FILE).write_text(
        json.dumps(
            {
                "schema": "msd_phase14_injected_fault_controls_v1",
                "compiler_flags": old_flags,
                "engine_sources": old_pins,
                "controls": {"main_inject_P": {"retained": True}},
            }
        )
        + "\n",
        encoding="utf-8",
    )
    _run_partial(d_inj, "main_inject_none")

    # 3. Retained main certificate qc-msd-119072-12000-16.json with comment-only Engine 1 edit AND with compiler_flags mismatch
    d_cert = tmp_path / "stage_cert"
    d_cert.mkdir()
    (d_cert / certify.CERT_FILE).write_text(
        json.dumps(
            {
                "schema": "msd_phase14_certificate_v1",
                "compiler_flags": old_flags,
                "engine_sources": old_pins,
            }
        )
        + "\n",
        encoding="utf-8",
    )
    _run_partial(d_cert, "baseline_phase13_w15")
    _run_partial(d_cert, "baseline_phase13_w15", flags=[*old_flags, "-O2"], src1=ENGINE1_SRC)


# ----------------------------------------------------------------------------- live strict-UBSan engines


@pytest.fixture(scope="module")
def engines(tmp_path_factory: pytest.TempPathFactory) -> dict[str, Path]:
    td = tmp_path_factory.mktemp("phase14_bins")
    out = {"e1": td / "msd_phase14_engine1", "e2": td / "msd_phase14_engine2"}
    subprocess.run(["gcc", *CFLAGS, str(ENGINE1_SRC), "-o", str(out["e1"])], check=True)
    subprocess.run(["gcc", *CFLAGS, str(ENGINE2_SRC), "-o", str(out["e2"])], check=True)
    return out


def _run(binary: Path, design: Path, args: list[str], out: Path) -> dict:
    subprocess.run(["nice", "-n", "15", str(binary), "--design", str(design), *args, "--json-out", str(out)], check=True)
    return _json(out)


def test_live_low_weight_replays_and_negative_controls(engines: dict[str, Path], tmp_path: Path) -> None:
    certify = _script("msd_phase14_certify")
    stored_b13 = _json(PHASE14 / "control_designs.json")["controls"]["baseline_phase13_w15"]

    # Live replay of Phase 13 baseline on both engines
    r1 = _run(engines["e1"], PHASE13_DESIGN, ["--max-weight", "15", "--threads", "2"], tmp_path / "b13_e1.json")
    r2 = _run(engines["e2"], PHASE13_DESIGN, ["--max-weight", "15", "--threads", "2"], tmp_path / "b13_e2.json")
    certify.check_agreement(r1, r2)
    assert r1["search"]["dr_min_nonzero_weight"] == 72 and r1["d_ge_16"] is True and r1["d_ge_17"] is False
    for key in S2_KEYS:
        assert r1["stage2"][key] == stored_b13["engine1"]["stage2"][key]

    # Live --tamper-w4 on Phase 11 baseline across representative slack kinds
    for kind in ("none", "K", "PK"):
        t1 = _run(engines["e1"], PHASE11_DESIGN, ["--max-weight", "4", "--threads", "1", "--tamper-w4", "--tamper-slack", kind], tmp_path / f"t_{kind}_e1.json")
        t2 = _run(engines["e2"], PHASE11_DESIGN, ["--max-weight", "4", "--threads", "1", "--tamper-w4", "--tamper-slack", kind], tmp_path / f"t_{kind}_e2.json")
        for key in ("d_ge_5", "tamper_w4", "tamper_slack", "tamper_base_weight", "base_words_all_w1_to_w4"):
            assert t1[key] == t2[key], (kind, key)
        for skey in ("canonical_words", "lifts", "accepted", "accepted_by_slack", "least_accepted_weight", "least_accepted_cols"):
            assert t1["stage2"][skey] == t2["stage2"][skey], (kind, skey)
        assert t1["d_ge_5"] is False and t1["tamper_w4"] is True
        assert t1["stage2"]["accepted"][3] >= 2 and t1["stage2"]["accepted_by_slack"][KIND_FIELD[kind]] >= 2

    # Negative controls: malformed JSON, duplicate P, duplicate witness, broken G-invariance, corrupted f, bad s, invalid flags
    bad = tmp_path / "bad.json"
    bad.write_text('{"family": "uuv_rm3", "L": 16, "r": 6}\n', encoding="utf-8")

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
    ]
    for tag in ("e1", "e2"):
        for path, args in cases:
            out = tmp_path / f"rej_{tag}.json"
            proc = subprocess.run([str(engines[tag]), "--design", str(path), *args, "--json-out", str(out)], capture_output=True, text=True)
            assert proc.returncode != 0 and "ERROR" in proc.stderr and not out.exists(), (tag, path.name, args)
        out_w = tmp_path / f"dupw_{tag}.json"
        proc_w = subprocess.run([str(engines[tag]), "--design", str(dup_wit), "--max-weight", "4", "--threads", "2", "--json-out", str(out_w)], capture_output=True, text=True)
        assert proc_w.returncode != 0 and "ERROR" in proc_w.stderr and not out_w.exists(), tag


def test_high_dim_mitm_max_weight_and_loc_max_deg_overflow_fail_closed(engines: dict[str, Path], tmp_path: Path) -> None:
    """Both strict-UBSan engines fail closed with zero UB on high-dim (dim(D_R)=29>24) --max-weight 8 and loc_max_deg=INT_MAX."""
    repro = {
        "family": "uuv_rm3",
        "L": 12,
        "r": 4,
        "points_P": [0],
        "copies_h_bits": "0",
        "loc_max_deg": 1,
        "loc_polynomials": [[128], [256], [512], [1024], [2048]],
    }
    w8_path = tmp_path / "repro_highdim_w8.json"
    w8_path.write_text(json.dumps(repro) + "\n", encoding="utf-8")

    ovf_path = tmp_path / "repro_loc_max_deg_overflow.json"
    ovf_path.write_text(json.dumps({**repro, "loc_max_deg": 2147483647}) + "\n", encoding="utf-8")

    for tag in ("e1", "e2"):
        for label, dpath, extra in (
            ("w8", w8_path, ["--max-weight", "8", "--threads", "1"]),
            ("overflow", ovf_path, ["--max-weight", "4", "--threads", "1"]),
        ):
            out = tmp_path / f"b3_{tag}_{label}.json"
            proc = subprocess.run(
                [str(engines[tag]), "--design", str(dpath), *extra, "--json-out", str(out)],
                capture_output=True,
                text=True,
                check=False,
            )
            assert proc.returncode != 0, (tag, label, proc.stdout, proc.stderr)
            assert "ERROR:" in proc.stderr, (tag, label, proc.stderr)
            assert "runtime error" not in proc.stderr.lower(), (tag, label, proc.stderr)
            assert "undefined" not in proc.stderr.lower(), (tag, label, proc.stderr)
            assert not out.exists(), (tag, label)


def test_c_engines_reject_fractional_boolean_and_overflow_json_and_cli_ints(engines: dict[str, Path], tmp_path: Path) -> None:
    """B1: Both strict-UBSan C11 engines reject fractional/bool/scientific JSON ints and malformed/overflow CLI ints."""
    valid_repro = {
        "family": "uuv_rm3",
        "L": 12,
        "r": 4,
        "points_P": [0],
        "copies_h_bits": "0",
        "loc_max_deg": 1,
        "loc_polynomials": [[128], [256], [512], [1024], [2048]],
    }
    valid_path = tmp_path / "valid_small.json"
    valid_path.write_text(json.dumps(valid_repro) + "\n", encoding="utf-8")

    bad_json_cases = [
        ("frac_loc_max_deg", '{"family":"uuv_rm3","L":12,"r":4,"points_P":[0],"copies_h_bits":"0","loc_max_deg":1.5,"loc_polynomials":[[128],[256],[512],[1024],[2048]]}\n'),
        ("sci_loc_max_deg", '{"family":"uuv_rm3","L":12,"r":4,"points_P":[0],"copies_h_bits":"0","loc_max_deg":1e0,"loc_polynomials":[[128],[256],[512],[1024],[2048]]}\n'),
        ("bool_loc_max_deg", '{"family":"uuv_rm3","L":12,"r":4,"points_P":[0],"copies_h_bits":"0","loc_max_deg":true,"loc_polynomials":[[128],[256],[512],[1024],[2048]]}\n'),
        ("bool_s", '{"family":"uuv_rm3","L":12,"r":4,"s":false,"points_P":[0],"copies_h_bits":"0","loc_max_deg":1,"loc_polynomials":[[128],[256],[512],[1024],[2048]]}\n'),
        ("frac_L", '{"family":"uuv_rm3","L":12.5,"r":4,"points_P":[0],"copies_h_bits":"0","loc_max_deg":1,"loc_polynomials":[[128],[256],[512],[1024],[2048]]}\n'),
        ("frac_array_elem", '{"family":"uuv_rm3","L":12,"r":4,"points_P":[0.5],"copies_h_bits":"0","loc_max_deg":1,"loc_polynomials":[[128],[256],[512],[1024],[2048]]}\n'),
        ("frac_nested_elem", '{"family":"uuv_rm3","L":12,"r":4,"points_P":[0],"copies_h_bits":"0","loc_max_deg":1,"loc_polynomials":[[128.5],[256],[512],[1024],[2048]]}\n'),
        ("int_overflow_json", '{"family":"uuv_rm3","L":12,"r":4,"points_P":[0],"copies_h_bits":"0","loc_max_deg":2147483648,"loc_polynomials":[[128],[256],[512],[1024],[2048]]}\n'),
    ]
    bad_cli_cases = [
        ("mw_frac", ["--max-weight", "4.5", "--threads", "1"]),
        ("mw_sci", ["--max-weight", "4e0", "--threads", "1"]),
        ("mw_lead_ws", ["--max-weight", " 4", "--threads", "1"]),
        ("mw_trail_ws", ["--max-weight", "4 ", "--threads", "1"]),
        ("mw_empty", ["--max-weight", "", "--threads", "1"]),
        ("mw_int32_ovf", ["--max-weight", "2147483648", "--threads", "1"]),
        ("mw_i64_ovf", ["--max-weight", "99999999999999999999999", "--threads", "1"]),
        ("th_frac", ["--max-weight", "4", "--threads", "1.5"]),
        ("th_ovf", ["--max-weight", "4", "--threads", "2147483648"]),
        ("th_i64_ovf", ["--max-weight", "4", "--threads", "99999999999999999999999"]),
    ]

    for tag in ("e1", "e2"):
        for label, payload in bad_json_cases:
            dpath = tmp_path / f"b1_{label}.json"
            dpath.write_text(payload, encoding="utf-8")
            out = tmp_path / f"b1_{tag}_{label}.json"
            proc = subprocess.run(
                [str(engines[tag]), "--design", str(dpath), "--max-weight", "4", "--threads", "1", "--json-out", str(out)],
                capture_output=True,
                text=True,
                check=False,
            )
            assert proc.returncode != 0, (tag, label, proc.stdout, proc.stderr)
            assert "ERROR:" in proc.stderr, (tag, label, proc.stderr)
            assert "runtime error" not in proc.stderr.lower(), (tag, label, proc.stderr)
            assert "undefined" not in proc.stderr.lower(), (tag, label, proc.stderr)
            assert not out.exists(), (tag, label)

        for label, extra in bad_cli_cases:
            out = tmp_path / f"b1_cli_{tag}_{label}.json"
            proc = subprocess.run(
                [str(engines[tag]), "--design", str(valid_path), *extra, "--json-out", str(out)],
                capture_output=True,
                text=True,
                check=False,
            )
            assert proc.returncode != 0, (tag, label, proc.stdout, proc.stderr)
            assert "ERROR:" in proc.stderr, (tag, label, proc.stderr)
            assert "runtime error" not in proc.stderr.lower(), (tag, label, proc.stderr)
            assert "undefined" not in proc.stderr.lower(), (tag, label, proc.stderr)
            assert not out.exists(), (tag, label)


# ----------------------------------------------------------------------------- toy designs: DP, brute force, Theorem 2/2M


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


def _make_toy_uuv_rm3_multipoly() -> dict:
    """Small L=12, r=4, B=RM(3,12) design localized by 6 hyperplanes (|Z|=64, |P|=54, |R|=10, dim(D_R)=7)."""
    L, r = 12, 4
    z_pts = list(range(64))
    a_mons = [m for m in range(64) if bin(m).count("1") <= 4]
    basis: dict[int, int] = {}
    P: list[int] = []
    for x in z_pts:
        v = sum(1 << j for j, m in enumerate(a_mons) if (x & m) == m)
        cur = v
        while cur:
            lb = cur & -cur
            if lb in basis:
                cur ^= basis[lb]
            else:
                basis[lb] = cur
                P.append(x)
                break
        if len(P) == 54:
            break
    P.sort()
    wit = list(range(16)) if all(x in set(P) for x in range(16)) else []
    return {
        "family": "uuv_rm3",
        "L": L,
        "r": r,
        "s": 0,
        "loc_max_deg": 1,
        "loc_polynomials": [[1 << (6 + i)] for i in range(6)],
        "points_P": P,
        "copies_h_bits": "".join(str(i & 1) for i in range(len(P))),
        "double_puncture_Q": [],
        "witness_flat_F": wit,
    }


def test_toy_dp_ground_truth_and_localized_equivalence(engines: dict[str, Path], tmp_path: Path) -> None:
    certify = _script("msd_phase14_certify")
    plain_path = tmp_path / "toy_plain.json"
    plain_path.write_text(json.dumps(TOY_PLAIN), encoding="utf-8")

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

    rp1 = _run(engines["e1"], plain_path, ["--max-weight", "7", "--threads", "2"], tmp_path / "tp_e1.json")
    rp2 = _run(engines["e2"], plain_path, ["--max-weight", "7", "--threads", "2"], tmp_path / "tp_e2.json")
    certify.check_agreement(rp1, rp2)
    assert rp1["stage2"]["accepted"] == [0, 0, 0, 15, 560, 8662, 77712]
    assert rp1["stage2"]["accepted"][3] == w4_bruteforce and rp1["stage2"]["harmful"] == rp1["stage2"]["accepted"]

    # Theorem 2 empirical equivalence on localized L=9, r=3 toy (with G-symmetry, |R|=205 vs |K|=461)
    loc_path = tmp_path / "toy_loc.json"
    loc_path.write_text(json.dumps(TOY_LOCALIZED), encoding="utf-8")
    unloc_path = tmp_path / "toy_unloc.json"
    unloc_path.write_text(json.dumps({k: v for k, v in TOY_LOCALIZED.items() if k not in ("loc_max_deg", "loc_monomials")}), encoding="utf-8")
    rl1 = _run(engines["e1"], loc_path, ["--max-weight", "7", "--check-moments", "--threads", "2"], tmp_path / "loc_e1.json")
    rl2 = _run(engines["e2"], loc_path, ["--max-weight", "7", "--check-moments", "--threads", "2"], tmp_path / "loc_e2.json")
    ru1 = _run(engines["e1"], unloc_path, ["--max-weight", "7", "--threads", "2"], tmp_path / "unloc_e1.json")
    assert rl1["base"]["loc_verified"] is True and rl1["base"]["n_loc_base"] == 205 and ru1["base"]["n_loc_base"] == 461
    assert rl2["base"]["loc_verified"] is True and rl2["base"]["n_loc_base"] == 205
    assert rl1["moments"]["passed"] is True and rl2["moments"]["passed"] is True
    assert rl1["stage2"]["canonical_words"] == ru1["stage2"]["canonical_words"]
    assert rl1["stage2"]["accepted"] == ru1["stage2"]["accepted"]
    assert rl1["stage2"]["harmful"] == ru1["stage2"]["harmful"]
    assert rl1["stage2"]["accepted"][:6] == [0] * 6 and rl2["stage2"]["accepted"][:6] == [0] * 6
    assert rl1["d_ge_8"] is False and rl2["d_ge_8"] is False
    assert rl1["stage2"]["harmful"][6] > 0 and rl2["stage2"]["harmful"][6] > 0

    # Theorem 2M multi-polynomial uuv_rm3 toy (L=12, r=4, 6 hyperplanes, |Z|=64, |P|=54, |R|=10, dim(D_R)=7)
    rm3_toy = _make_toy_uuv_rm3_multipoly()
    rm3_path = tmp_path / "toy_rm3.json"
    rm3_path.write_text(json.dumps(rm3_toy), encoding="utf-8")
    r3_1 = _run(engines["e1"], rm3_path, ["--max-weight", "15", "--check-moments", "--threads", "2"], tmp_path / "rm3_e1.json")
    r3_2 = _run(engines["e2"], rm3_path, ["--max-weight", "15", "--check-moments", "--threads", "2"], tmp_path / "rm3_e2.json")
    certify.check_agreement(r3_1, r3_2)
    assert r3_1["base"]["loc_verified"] is True and r3_1["base"]["loc_poly_count"] == 6
    assert r3_1["base"]["n_loc_base"] == 10 and r3_1["base"]["dim_loc_dual"] == 7
    assert r3_1["search"]["table_items"] == 127 and r3_1["moments"]["passed"] is True
    # Independently verify D_R weight distribution in Python
    P_set = set(rm3_toy["points_P"])
    R_pts = [x for x in range(64) if x not in P_set]
    a_mons6 = [m for m in range(64) if bin(m).count("1") <= 4]
    M_all = np.array([[(1 if (x & m) == m else 0) for x in range(64)] for m in a_mons6], dtype=np.uint8)
    P_list = rm3_toy["points_P"]
    M = M_all.copy()
    piv_rows = set()
    for p in P_list:
        r0 = next(i for i in range(len(M)) if i not in piv_rows and M[i, p])
        piv_rows.add(r0)
        for i in range(len(M)):
            if i != r0 and M[i, p]:
                M[i] ^= M[r0]
    a0_R = M[[i for i in range(len(M)) if i not in piv_rows]][:, R_pts]
    py_cw = [0] * 15
    for mask in range(1, 1 << len(R_pts)):
        vec = np.array([(mask >> j) & 1 for j in range(len(R_pts))], dtype=np.uint8)
        if not np.any((a0_R @ vec) & 1):
            py_cw[mask.bit_count() - 1] += 1
    assert r3_1["stage2"]["canonical_words"] == py_cw


# ----------------------------------------------------------------------------- slack-4 fail-closed counterexample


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
    p_set, u_set = set(pts_p), set(pts_u)
    p1 = {0, 16, 64, 96}
    assert p1 <= p_set

    e0_kept = p1 | u_set
    label = p_set - p1
    assert len(e0_kept) == 7 and len(label) == 9
    assert (e0_kept ^ label) == flat4 and not (e0_kept & label)
    assert all(sum(1 for x in flat4 if (x & m) == m) % 2 == 0 for m in a_mons)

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

    certify_mod = _script("msd_phase14_certify")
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

    forged1 = json.loads(json.dumps(outs["engine1"]))
    forged2 = json.loads(json.dumps(outs["engine2"]))
    forged1["d_ge_8"] = True
    forged2["d_ge_8"] = True
    with pytest.raises(ValueError, match="false d_ge_8"):
        certify_mod.check_agreement(forged1, forged2)

    infl1 = json.loads(json.dumps(outs["engine1"]))
    infl2 = json.loads(json.dumps(outs["engine2"]))
    infl1["stage2"]["max_slack_weight"] = 4
    infl2["stage2"]["max_slack_weight"] = 4
    with pytest.raises(ValueError, match="max_slack_weight"):
        certify_mod.check_agreement(infl1, infl2)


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
        ("e1", ENGINE1_SRC, "engine1_search_worker", ["--max-weight", "7"]),
        ("e2", ENGINE2_SRC, "engine2_bperp_worker", ["--max-weight", "4"]),
        ("e2", ENGINE2_SRC, "engine2_moment_worker", ["--max-weight", "4", "--check-moments"]),
        ("e2", ENGINE2_SRC, "engine2_search_worker", ["--max-weight", "7"]),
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
    text = _script("render_msd_phase14_note").render_note()
    block = text.split("## 7. Reproduction", 1)[1].split("```bash\n", 1)[1].split("```", 1)[0]
    assert "..." not in block
    return [ln for ln in block.splitlines() if ln.strip()]


def test_note_matches_renderer() -> None:
    proc = subprocess.run([sys.executable, "-O", "-W", "error", str(ROOT / "scripts" / "render_msd_phase14_note.py"), "--check"], capture_output=True, text=True)
    assert proc.returncode == 0, proc.stderr + proc.stdout


def test_reproduction_block_is_runnable_and_its_cheapest_replay_passes() -> None:
    lines = _reproduction_lines()
    assert len(lines) == 5
    for ln in lines:
        words = ln.split()
        assert words[:4] == ["uv", "run", "--python", "3.12"]
        if words[4] == "python":
            script = ROOT / words[5]
            assert script.exists(), words[5]
            helptext = subprocess.run([sys.executable, str(script), "--help"], capture_output=True, text=True, check=True).stdout
            for flag in (w for w in words[6:] if w.startswith("--")):
                assert flag in helptext, (words[5], flag)
        else:
            assert words[4] == "pytest" and (ROOT / words[-1]).exists()
    cheap = [ln for ln in lines if "--only" in ln]
    assert len(cheap) == 1 and "--replay dist/msd_phase14_replay" in cheap[0]
    full = [ln for ln in lines if "--replay" in ln and "--only" not in ln]
    assert len(full) == 1 and full[0].split()[-1] == cheap[0].split()[cheap[0].split().index("--replay") + 1]
    before = {p: p.read_bytes() for p in sorted(PHASE14.rglob("*")) if p.is_file()}
    dist_existed = (ROOT / "dist").exists()
    try:
        proc = subprocess.run([sys.executable, "-O", *cheap[0].split()[5:]], cwd=ROOT, capture_output=True, text=True)
        assert proc.returncode == 0, proc.stderr + proc.stdout
        assert "matches the stored results" in proc.stdout
        replay = ROOT / "dist" / "msd_phase14_replay"
        assert sorted(_json(replay / "control_designs.json")["controls"]) == ["baseline_phase13_w15"]
    finally:
        shutil.rmtree(ROOT / "dist" / "msd_phase14_replay", ignore_errors=True)
        if not dist_existed and (ROOT / "dist").exists() and not any((ROOT / "dist").iterdir()):
            (ROOT / "dist").rmdir()
    assert {p: p.read_bytes() for p in sorted(PHASE14.rglob("*")) if p.is_file()} == before


def test_phase14_files_have_no_host_paths_or_attribution() -> None:
    files = [
        Path(__file__),
        NOTE,
        *sorted((ROOT / "scripts").glob("msd_phase14_*")),
        ROOT / "scripts" / "render_msd_phase14_note.py",
        *sorted(p for p in PHASE14.rglob("*") if p.is_file()),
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
        text = f.read_text(encoding="latin-1" if f.suffix == ".pdf" else "utf-8", errors="replace")
        assert not hosts.search(text), f"host path in {f.name}"
        hit = pat.search(text)
        assert not hit, f"{f.name}: {hit.group(0) if hit else ''}"
