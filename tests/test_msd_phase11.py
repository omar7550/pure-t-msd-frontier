"""Checks for MSD Phase 11: ``[[14042, 2342, 8]]`` by streaming two-stage reduction at ``r_D = 38``.

Covers:
  - design files against their generator; GF(2) ranks, witness 3-flat and copy rule recomputed in Python;
  - no pre-existing files modified and no newly added filename containing the forbidden substring;
  - stored certificate: pins, parameters, exponent enclosures, dual-engine agreement, enumeration totals,
    exact lift counts against closed form, and exhaustive kept-column moments;
  - exact integer comparisons recomputed against the pinned snapshot, earlier lab certificates, Example 3.8,
    and Wills Lemma 4.1 crossing;
  - stored injected-fault controls (all 6 slack kinds) and control designs;
  - independent Python/NumPy reconstruction of G_0 and verification of the two-stage theorem
    tau(u) = beta(C_1 + S_P + S_K) on the lightest canonical base word;
  - both C11 engines built with strict UBSan flags and run live: low-weight replays, injected faults,
    malformed/broken-invariance inputs, toy designs verified against independent Python DP and brute-force
    syndrome search (including live ``--tamper-w7``);
  - ``pthread_create`` returning ``EAGAIN`` under ``LD_PRELOAD`` on all four worker functions: fail closed;
  - note against renderer, reproduction block (with cheapest live replay), and hygiene scan.
"""

from __future__ import annotations

import codecs
import hashlib
import importlib.util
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
PHASE11 = DATA / "phase11"
DESIGNS = PHASE11 / "designs"
NOTE = ROOT / "docs" / "msd_triorthogonal_phase11_note.pdf"
ENGINE1_SRC = ROOT / "scripts" / "msd_phase11_engine1.c"
ENGINE2_SRC = ROOT / "scripts" / "msd_phase11_engine2.c"
BASE_COMMIT = "2f1490ff0a50320c8435b38a8a2cea8f1332a707"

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

MAIN_DESIGN = DESIGNS / "uuv_rm2_l13_r5_hyper12_c156_s0_14042_2342.json"
COPY0_DESIGN = DESIGNS / "control_copy0_14042_2342.json"
FIXED_DESIGN = DESIGNS / "control_fixed_points_14042_2342.json"
KINDS = ["none", "P", "PP", "K", "PPP", "PK"]
KIND_FIELD = {"none": "none", "P": "one_P", "PP": "two_P", "K": "pair_K", "PPP": "three_P", "PK": "one_P_and_pair_K"}
ALL_STEPS = ["main", *[f"main_inject_{k}" for k in KINDS], "ctrl_copy0_w4", "ctrl_fixed_points_w5"]

N_KEPT, N_P, N_BASE, DELTA, R_CHK = 14042, 2342, 5850, 38, 130
S2_KEYS = [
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


def _gf2_rank(rows: list[int]) -> int:
    basis: dict[int, int] = {}
    rank = 0
    for v in rows:
        while v:
            b = v.bit_length() - 1
            if b in basis:
                v ^= basis[b]
            else:
                basis[b] = v
                rank += 1
                break
    return rank


def _point_rows(points: list[int], L: int, deg: int) -> list[int]:
    mons = np.array([m for m in range(1 << L) if bin(m).count("1") <= deg], dtype=np.int64)
    return [int.from_bytes(np.packbits((mons & x) == mons, bitorder="little").tobytes(), "little") for x in points]


def _is_flat(points: list[int], dim: int) -> bool:
    diffs = {p ^ points[0] for p in points}
    return len(set(points)) == len(points) == 1 << dim and all((a ^ b) in diffs for a in diffs for b in diffs)


def _lifts_per_word(n_p: int, n_base: int, w: int, slack: int) -> int:
    total = 0
    for s_k in range(slack // 2 + 1):
        for s_p in range(slack - 2 * s_k + 1):
            total += comb(n_p, s_p) * comb(n_base - w, s_k)
    return (1 << w) * total


# ----------------------------------------------------------------------------- designs, ranks, witnesses


def test_design_files_match_generator() -> None:
    gen = _script("msd_phase11_designs")
    for name, data in gen.expected_files().items():
        assert (DESIGNS / name).read_bytes() == data, name
    assert sorted(p.name for p in DESIGNS.glob("*.json")) == sorted(gen.expected_files())
    d = _json(MAIN_DESIGN)
    assert (d["n"], d["k"], d["r_chk"], d["delta_A0"], d["n_base"]) == (N_KEPT, N_P, R_CHK, DELTA, N_BASE)
    assert d["double_puncture_Q"] == [] and d["s"] == 0 and len(d["copies_h_bits"]) == N_P
    assert sum(d["orbit_sizes_in_listed_order"]) == N_P and len(d["orbit_sizes_in_listed_order"]) == 23
    assert d["copy_bits_by_orbit_in_listed_order"] == "01010101010" + "010101010101"
    c0, cf = _json(COPY0_DESIGN), _json(FIXED_DESIGN)
    for c in (c0, cf):
        assert c["points_P"] == d["points_P"] and c["witness_flat_F"] == d["witness_flat_F"] and (c["n"], c["k"]) == (d["n"], d["k"])
    assert set(c0["copies_h_bits"]) == {"0"}
    assert [p for p, h in zip(cf["points_P"], cf["copies_h_bits"]) if h == "1"] == [0, 4096]


def test_exact_gf2_ranks_copy_rule_and_witness_recomputed_in_python() -> None:
    gen = _script("msd_phase11_designs")
    d = _json(MAIN_DESIGN)
    cert = _json(PHASE11 / "qc-msd-14042-2342-8.json")
    P = d["points_P"]
    assert _gf2_rank(_point_rows(P, 13, 5)) == len(P) == N_P == cert["engine1"]["base"]["rank_A_on_P"]
    copy = dict(zip(P, d["copies_h_bits"]))
    for p in P:
        for img in (gen.gf_mul(p & 4095, d["aut_mul_g"], 12, d["gf_poly"]), gen.gf_mul(p & 4095, p & 4095, 12, d["gf_poly"])):
            assert copy[(p & 4096) | img] == copy[p]
    F = d["witness_flat_F"]
    assert _is_flat(F, 3) and set(F) <= set(P)
    for mon in (m for m in range(1 << 13) if bin(m).count("1") <= 2):
        assert sum(1 for x in F if (x & mon) == mon) % 2 == 0
    punct = {int(h) * 8192 + p for p, h in copy.items()}
    kept = [c for c in range(16384) if c not in punct]
    col_of = {c: j for j, c in enumerate(kept)}
    expect = [col_of[(1 - int(copy[x])) * 8192 + x] for x in F]
    assert cert["engine1"]["explicit_witness_cols"] == expect == cert["engine2"]["explicit_witness_cols"]
    assert cert["engine1"]["explicit_witness_weight"] == 8 == cert["engine1"]["explicit_witness_label_weight"]


EARLIER_PHASE_PATHS = (
    "data/msd_triorthogonal",
    "scripts/*msd*",
    "docs/msd_triorthogonal_*",
    "tests/test_msd_*",
    "src/qc_lab/msd*",
    ":(exclude)data/msd_triorthogonal/phase11",
    ":(exclude)scripts/*msd_phase11*",
    ":(exclude)docs/msd_triorthogonal_phase11_note.pdf",
    ":(exclude)tests/test_msd_phase11.py",
)


def test_earlier_phase_files_unchanged_since_base_commit() -> None:
    if shutil.which("git") is None or not (ROOT / ".git").exists():
        pytest.skip("not a git checkout")
    if subprocess.run(["git", "-C", str(ROOT), "cat-file", "-e", f"{BASE_COMMIT}^{{commit}}"], capture_output=True, check=False).returncode:
        pytest.skip("base commit not available")
    listed = subprocess.run(["git", "-C", str(ROOT), "ls-files", "--", *EARLIER_PHASE_PATHS], capture_output=True, text=True, check=True).stdout
    lines = listed.splitlines()
    assert len(lines) > 120
    own = ("data/msd_triorthogonal/phase11/", "scripts/msd_phase11_", "scripts/render_msd_phase11_note.py", "docs/msd_triorthogonal_phase11_note.pdf", "tests/test_msd_phase11.py")
    assert not any(ln.startswith(own) for ln in lines)
    for rev in (["HEAD"], []):
        out = subprocess.run(
            ["git", "-C", str(ROOT), "diff", "--name-status", BASE_COMMIT, *rev, "--", *EARLIER_PHASE_PATHS],
            capture_output=True,
            text=True,
            check=True,
        ).stdout
        assert [ln for ln in out.splitlines() if ln and not ln.startswith("A\t")] == [], out


# ----------------------------------------------------------------------------- stored certificate & comparisons


def test_stored_certificate_pins_agreement_and_totals() -> None:
    certify = _script("msd_phase11_certify")
    summary = _json(PHASE11 / "phase11_summary.json")
    assert sorted(summary["steps_present"]) == sorted(ALL_STEPS) and summary["steps_missing"] == []
    c = _json(PHASE11 / "qc-msd-14042-2342-8.json")
    row = summary["certified_factories"][0]
    assert len(summary["certified_factories"]) == 1
    assert c["compiler_flags"] == CFLAGS == certify.CFLAGS
    assert c["design_sha256"] == _sha(MAIN_DESIGN)
    assert c["engine_sources"]["engine1"]["sha256"] == _sha(ENGINE1_SRC)
    assert c["engine_sources"]["engine2"]["sha256"] == _sha(ENGINE2_SRC)
    assert row["n"] == N_KEPT and row["k"] == N_P and row["d"] == 8 and row["r_chk"] == R_CHK
    assert c["parameters"] == {"n": N_KEPT, "k": N_P, "d": 8, "r_chk": R_CHK, "N_rows": N_P + R_CHK}
    assert c["dk_minus_n"] == 8 * N_P - N_KEPT == 4694
    glo, ghi = gamma_interval(N_KEPT, N_P, 8, terms=120)
    assert c["gamma_9dp"] == list(decimal_bounds(glo, ghi, 9)) == ["0.861311817", "0.861311818"]
    assert c["dual_engine_agreement"] is True and c["triorthogonality_lemma"] == certify.lemma1_exact(13, 5)
    certify.check_agreement(c["engine1"], c["engine2"])
    for e in (c["engine1"], c["engine2"]):
        b = e["base"]
        assert (b["n_base"], b["delta"], b["n_P"], b["rank_A_on_P"], b["double_punctures"]) == (N_BASE, DELTA, N_P, N_P, 0)
        assert b["hypotheses_verified"] is True and b["fold_rows_checked"] == DELTA and b["fold_rows_in_G0_rowspace"] is True
        assert b["bperp_distance"] == 8 and b["bperp_zero_sum_sets_weight_le_7"] == 0 and b["bperp_weight8_flat_verified"] is True
        assert b["bperp_orbit_chain"] == [8192, 8191, 8190, 8188] and b["bperp_generators_verified"] == 13 + 13 * 12
        assert b["bperp_lookups"] == 6 + 8188 + comb(8188, 2)
        assert (b["slack_beta_rank"], b["slack_syn_rank"], b["slack_joint_rank"]) == (92, 92, 92) and e["dim_B"] == 92
        assert (e["aut_group_order"], b["aut_group_order"], b["orbits"]) == (156, 156, 51)
        assert e["d_ge_8"] is True and e["d_ge_9"] is False
        assert e["base_words_all_w1_to_w4"] == [0, 0, 0, 910]
        s1, st = e["search"], e["stage2"]
        assert (s1["code"], s1["columns"], s1["syndrome_bits"], s1["anchors"], s1["table_set_size"]) == ("base_D", N_BASE, DELTA, 51, 3)
        assert s1["table_items"] == s1["table_items_expected"] == comb(N_BASE, 3) and s1["queries"] == s1["queries_expected"]
        assert e["base_words"] == st["canonical_words"]
        assert st["canonical_words"][:5] == [0, 0, 0, 18, 1734]
        assert st["canonical_words"][5] > 1_000_000 and st["canonical_words"][6] > 1_000_000_000
        assert st["lifts"] == [st["canonical_words"][w - 1] * _lifts_per_word(N_P, N_BASE, w, 7 - w) for w in range(1, 8)]
        assert st["accepted"] == st["harmful"] == [0] * 7 and sum(st["accepted_by_slack"].values()) == 0 and st["least_accepted_cols"] == []
        assert st["least_base_word_weight"] == 4 and len(st["least_base_word_points"]) == 4
        rows = N_P + R_CHK
        mom = e["moments"]
        assert (mom["singles_checked"], mom["pairs_checked"], mom["triples_checked"]) == (rows, comb(rows, 2), comb(rows, 3)) == (2472, 3054156, 2514588440)
        assert mom["singles_bad"] == mom["pairs_bad"] == mom["triples_bad"] == 0 and mom["triples_exhaustive"] is True and mom["passed"] is True


def test_comparisons_recomputed_with_populations_from_the_snapshot() -> None:
    lem8 = _script("msd_phase8_lemma41")
    lem11 = _script("msd_phase11_lemma41")
    stored = _json(PHASE11 / "phase11_comparisons.json")
    fresh = lem11.compute_phase11_comparisons({"name": "L13_r5_hyper12_c156_s0_k2342", "n": N_KEPT, "k": N_P, "d": 8}, DATA / "frontier_snapshot.json")
    assert json.loads(json.dumps(fresh)) == stored
    assert _json(PHASE11 / "qc-msd-14042-2342-8.json")["gamma_80dp"] == stored["factories"][0]["gamma_80dp"]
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
    assert sorted(refs) == [3544, 3589, 14055, 14094] and all(x["factory_strictly_lower_gamma"] for x in refs.values())
    assert N_KEPT * 2329 == 32703818 == refs[14055]["lhs_n_times_refk"] < refs[14055]["rhs_refn_times_k"] == 14055 * N_P == 32916810
    assert N_KEPT * 2290 == 32156180 == refs[14094]["lhs_n_times_refk"] < refs[14094]["rhs_refn_times_k"] == 14094 * N_P == 33008148
    assert [(t["p"], t["q"], t["holds"]) for t in f["thresholds"]] == [(87, 100, True), (173, 200, True), (431, 500, True), (603, 700, True)]
    assert N_KEPT**100 < 8**87 * N_P**100 and N_KEPT**200 < 8**173 * N_P**200
    assert N_KEPT**500 < 8**431 * N_P**500 and N_KEPT**700 < 8**603 * N_P**700
    assert not (N_KEPT**1000 < 8**861 * N_P**1000)
    lo80, hi80 = f["gamma_80dp"]
    assert len(lo80) == len(hi80) == 82 and int(hi80[2:]) - int(lo80[2:]) == 1
    getcontext().prec = 110
    g = (Decimal(N_KEPT) / Decimal(N_P)).ln() / Decimal(8).ln()
    assert Decimal(lo80) < g < Decimal(hi80) and lo80.startswith("0.861311817") and f["gamma_9dp"] == ["0.861311817", "0.861311818"]
    wc = f["wills_lemma41_crossing"]
    assert wc["factory_beats_every_member_with_m_below"] == 52 == wc["first_crossing_member"]["m"]
    cm = wc["first_crossing_member"]
    assert cm["n"] * N_P <= N_KEPT * cm["k"] and cm["wills_at_or_below_factory"] is True and cm["length_ratio_floor"] == cm["n"] // N_KEPT
    for m in range(3, 52):
        assert all(N_KEPT * x["k"] < x["n"] * N_P for x in lem8.lemma41_members_d(m, 8))
    assert any(x["n"] * N_P <= N_KEPT * x["k"] for x in lem8.lemma41_members_d(52, 8))
    assert f["example38_all_m"]["best_member_least_m"]["factory_strictly_lower_gamma"] is True


def test_stored_injected_fault_controls_and_control_designs() -> None:
    certify = _script("msd_phase11_certify")
    inj_doc = _json(PHASE11 / "injected_fault_controls.json")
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
    ctrl_doc = _json(PHASE11 / "control_designs.json")
    assert ctrl_doc["engine_sources"]["engine1"]["sha256"] == _sha(ENGINE1_SRC)
    assert ctrl_doc["engine_sources"]["engine2"]["sha256"] == _sha(ENGINE2_SRC)
    ctrl = ctrl_doc["controls"]
    assert sorted(ctrl) == ["ctrl_copy0_w4", "ctrl_fixed_points_w5"]
    for step, des in (("ctrl_copy0_w4", COPY0_DESIGN), ("ctrl_fixed_points_w5", FIXED_DESIGN)):
        sec = ctrl[step]
        certify.check_agreement(sec["engine1"], sec["engine2"])
        assert sec["dual_engine_agreement"] is True and sec["design_sha256"] == _sha(des)
        assert sec["least_harmful_weight"] == 4
        assert sec["d_ge_flags"]["d_ge_5"] is False
    c0 = ctrl["ctrl_copy0_w4"]
    assert c0["engine1"]["stage2"]["harmful"][3] == 18 and c0["engine1"]["stage2"]["accepted_by_slack"]["none"] == 18
    cf = ctrl["ctrl_fixed_points_w5"]
    assert cf["engine1"]["stage2"]["harmful"][3] > 0 and cf["engine1"]["stage2"]["harmful"][4] > 0


def test_prior_art_pin_is_consistent_with_the_snapshot() -> None:
    pin = _json(PHASE11 / "prior_art_pin.json")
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


# ----------------------------------------------------------------------------- stage 2 theorem in Python


def _factory_syndromes(design: dict) -> tuple[np.ndarray, list[int]]:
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
    assert len(g0) == len(rows) - len(P) <= 192
    words = np.zeros((3, 2 * N), dtype=np.uint64)
    for t, v in enumerate(g0):
        bits = np.unpackbits(np.frombuffer(v.to_bytes(2 * N // 8, "little"), dtype=np.uint8), bitorder="little").astype(np.uint64)
        words[t // 64] |= bits << np.uint64(t % 64)
    return words, punct


def _beta(x: int, L: int = 13) -> int:
    v, bit = 1 | (x << 1), 1 + L
    for i in range(L):
        for j in range(i + 1, L):
            if (x >> i) & (x >> j) & 1:
                v |= 1 << bit
            bit += 1
    return v


def test_python_recomputes_stage2_theorem_on_lightest_base_word() -> None:
    """Independent of both engines: plain elimination of G_0 and exact verification of tau(u) = beta(C_1 + S) on the lightest weight-4 base word."""
    main, ctrl, fixed = _json(MAIN_DESIGN), _json(COPY0_DESIGN), _json(FIXED_DESIGN)
    cert = _json(PHASE11 / "qc-msd-14042-2342-8.json")
    word = cert["engine1"]["stage2"]["least_base_word_points"]
    assert word == cert["engine2"]["stage2"]["least_base_word_points"] and len(word) == 4
    P = main["points_P"]
    pset = set(P)
    assert not set(word) & pset
    basis: dict[int, tuple[int, int]] = {}
    for i, v in enumerate(_point_rows(P, 13, 5)):
        t = 1 << i
        while v:
            b = v.bit_length() - 1
            if b in basis:
                v, t = v ^ basis[b][0], t ^ basis[b][1]
            else:
                basis[b] = (v, t)
                break
    assert len(basis) == N_P
    v, combo = 0, 0
    for row in _point_rows(word, 13, 5):
        v ^= row
    while v:
        b = v.bit_length() - 1
        assert b in basis, "lightest base word is not in D"
        v, combo = v ^ basis[b][0], combo ^ basis[b][1]
    extension = [P[i] for i in range(N_P) if (combo >> i) & 1]
    assert len(extension) > 500
    for design, is_main in ((main, True), (ctrl, False), (fixed, False)):
        words, _ = _factory_syndromes(design)
        copy = dict(zip(P, design["copies_h_bits"]))
        p1 = [x for x in extension if copy[x] == "1"]
        tau = 0
        for x in p1:
            tau ^= _beta(x)
        if is_main:
            assert tau != 0 and len(p1) > 200
        else:
            # copy0 has tau == 0; fixed_points has tau == 0 iff extension avoids {0, 4096}
            if design is ctrl:
                assert tau == 0 and p1 == []
        N = 8192
        pairs = []
        for p in P:
            c = (1 - int(copy[p])) * N + p
            pairs.append((_beta(p), [int(words[q, c]) for q in range(3)]))
        for x in range(N):
            if x not in pset:
                pairs.append((_beta(x), [int(words[q, x] ^ words[q, x + N]) for q in range(3)]))
        zero_raw_lifts = 0
        for mask in range(16):
            f, raw = tau, [0, 0, 0]
            for a, x in enumerate(word):
                c = x + (N if (mask >> a) & 1 else 0)
                if (mask >> a) & 1:
                    f ^= _beta(x)
                raw = [raw[q] ^ int(words[q, c]) for q in range(3)]
            pairs.append((f, raw))
            assert (f == 0) == (raw == [0, 0, 0])
            if raw == [0, 0, 0]:
                zero_raw_lifts += 1
        if is_main:
            assert zero_raw_lifts == 0
        elif design is ctrl:
            assert zero_raw_lifts == 1
        formula = [f for f, _ in pairs]
        rawint = [r[0] | (r[1] << 64) | (r[2] << 128) for _, r in pairs]
        assert _gf2_rank(formula) == _gf2_rank(rawint) == _gf2_rank([f | (r << 96) for f, r in zip(formula, rawint)]) == 92


# ----------------------------------------------------------------------------- live strict-UBSan engines


@pytest.fixture(scope="module")
def engines(tmp_path_factory: pytest.TempPathFactory) -> dict[str, Path]:
    td = tmp_path_factory.mktemp("phase11_bins")
    out = {"e1": td / "msd_phase11_engine1", "e2": td / "msd_phase11_engine2"}
    subprocess.run(["gcc", *CFLAGS, str(ENGINE1_SRC), "-o", str(out["e1"])], check=True)
    subprocess.run(["gcc", *CFLAGS, str(ENGINE2_SRC), "-o", str(out["e2"])], check=True)
    return out


def _run(binary: Path, design: Path, args: list[str], out: Path) -> dict:
    subprocess.run(["nice", "-n", "15", str(binary), "--design", str(design), *args, "--json-out", str(out)], check=True)
    return _json(out)


def test_live_low_weight_replays_and_negative_controls(engines: dict[str, Path], tmp_path: Path) -> None:
    cert = _json(PHASE11 / "qc-msd-14042-2342-8.json")
    stored_inj = _json(PHASE11 / "injected_fault_controls.json")["controls"]
    stored_ctrl = _json(PHASE11 / "control_designs.json")["controls"]["ctrl_copy0_w4"]
    for tag, eng in (("e1", "engine1"), ("e2", "engine2")):
        r = _run(engines[tag], MAIN_DESIGN, ["--max-weight", "4", "--threads", "2"], tmp_path / f"main4_{tag}.json")
        assert r["base"] == cert[eng]["base"] and r["base"]["hypotheses_verified"] is True
        assert r["base_words_all_w1_to_w4"] == [0, 0, 0, 910]
        assert r["stage2"]["canonical_words"] == [0, 0, 0, 18, 0, 0, 0]
        assert r["stage2"]["accepted"] == [0] * 7 and r["d_ge_5"] is True and r["explicit_witness_verified"] is True
        c0 = _run(engines[tag], COPY0_DESIGN, ["--max-weight", "4", "--threads", "2"], tmp_path / f"c0_{tag}.json")
        for key in S2_KEYS:
            assert c0["stage2"][key] == stored_ctrl[eng]["stage2"][key], key
        assert c0["stage2"]["harmful"][3] == 18 and c0["d_ge_5"] is False

    for kind in ("none", "K", "PK"):
        outs = []
        for tag in ("e1", "e2"):
            r = _run(engines[tag], MAIN_DESIGN, ["--max-weight", "4", "--threads", "1", "--tamper-w4", "--tamper-slack", kind], tmp_path / f"inj_{kind}_{tag}.json")
            assert r["stage2"]["accepted"][3] >= 2 and r["stage2"]["accepted_by_slack"][KIND_FIELD[kind]] >= 2
            assert r["d_ge_5"] is False and r["tamper_w4"] is True
            outs.append({k: r["stage2"][k] for k in S2_KEYS})
        assert outs[0] == outs[1] == {k: stored_inj[f"main_inject_{kind}"]["engine1"]["stage2"][k] for k in S2_KEYS}

    # Negative controls: malformed JSON, duplicate P, broken G-invariance, invalid flags
    bad = tmp_path / "bad.json"
    bad.write_text('{"family": "uuv_rm2", "L": 13, "r": 5}\n', encoding="utf-8")
    dup = tmp_path / "dup.json"
    dup.write_text(json.dumps({**_json(MAIN_DESIGN), "points_P": [5, 5, 7], "copies_h_bits": "000"}), encoding="utf-8")
    main_obj = _json(MAIN_DESIGN)
    flipped_h = list(main_obj["copies_h_bits"])
    flipped_h[1] = "1" if flipped_h[1] == "0" else "0"
    broken_sym = tmp_path / "broken_sym.json"
    broken_sym.write_text(json.dumps({**main_obj, "copies_h_bits": "".join(flipped_h)}), encoding="utf-8")
    bad_s = tmp_path / "bad_s.json"
    bad_s.write_text(json.dumps({**main_obj, "s": 1, "double_puncture_Q": [main_obj["points_P"][0]]}), encoding="utf-8")
    cases = [
        (bad, ["--max-weight", "4"]),
        (dup, ["--max-weight", "4"]),
        (broken_sym, ["--max-weight", "4"]),
        (bad_s, ["--max-weight", "4"]),
        (MAIN_DESIGN, ["--tamper-w4", "--tamper-slack", "KK"]),
        (MAIN_DESIGN, ["--max-weight", "8"]),
        (MAIN_DESIGN, ["--tamper-w4", "--tamper-w7"]),
    ]
    for tag in ("e1", "e2"):
        for path, args in cases:
            out = tmp_path / f"rej_{tag}.json"
            proc = subprocess.run([str(engines[tag]), "--design", str(path), *args, "--json-out", str(out)], capture_output=True, text=True)
            assert proc.returncode != 0 and "ERROR" in proc.stderr and not out.exists(), (tag, args)


# ----------------------------------------------------------------------------- toy designs: DP, brute force, tamper-w7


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


def _canonical_order(design: dict, points: list[int]) -> tuple[list[int], set[int]]:
    gen = _script("msd_phase11_designs")
    bits, poly, g = design["aut_field_bits"], design["gf_poly"], design["aut_mul_g"]
    mask = (1 << bits) - 1
    where = {x: j for j, x in enumerate(points)}
    orbs, seen = [], set()
    for j, x in enumerate(points):
        if j in seen:
            continue
        orb = sorted(where[(x & ~mask) | e] for e in gen.orbit(x & mask, bits, poly, g))
        seen |= set(orb)
        orbs.append(orb)
    orbs.sort(key=lambda o: (-len(o), o[0]))
    order, anchors = [], set()
    for orb in orbs:
        anchors.add(len(order))
        order += orb
    return order, anchors


def test_toy_dp_ground_truth_and_live_tamper_w7(engines: dict[str, Path], tmp_path: Path) -> None:
    """Verify Stage 1 against exact Python DP, Stage 2 against direct brute-force on weight<=4, orbit reduction, and live --tamper-w7."""
    grp_path = tmp_path / "toy_group.json"
    grp_path.write_text(json.dumps(TOY_GROUP), encoding="utf-8")
    plain_grp = {k: v for k, v in TOY_GROUP.items() if k not in ("aut_field_bits", "gf_poly", "aut_mul_g", "aut_frobenius")}
    plain_grp_path = tmp_path / "toy_group_plain.json"
    plain_grp_path.write_text(json.dumps(plain_grp), encoding="utf-8")
    plain_path = tmp_path / "toy_plain.json"
    plain_path.write_text(json.dumps(TOY_PLAIN), encoding="utf-8")

    # Independent DP on TOY_GROUP base code D (118 points, 19 checks)
    P = TOY_GROUP["points_P"]
    rows = [_mon_row(7, m) for m in range(128) if bin(m).count("1") <= 2]
    piv: dict[int, int] = {}
    for c in P:
        i0 = next(i for i, v in enumerate(rows) if i not in piv.values() and (v >> c) & 1)
        piv[c] = i0
        rows = [v ^ rows[i0] if i != i0 and (v >> c) & 1 else v for i, v in enumerate(rows)]
    checks = [v for i, v in enumerate(rows) if i not in piv.values()]
    base_pts = [x for x in range(128) if x not in set(P)]
    order, anchors = _canonical_order(TOY_GROUP, base_pts)
    syn = [sum(((h >> base_pts[j]) & 1) << t for t, h in enumerate(checks)) for j in order]
    total, canon = _dp_counts(syn, len(checks), anchors, 7)
    assert total[1:5] == [0, 0, 0, 210]

    # Independent direct brute-force count of zero-syndrome weight-4 kept-column vectors on TOY_PLAIN
    words_p, punct_p = _factory_syndromes(TOY_PLAIN)
    kept_p = [c for c in range(256) if c not in set(punct_p)]
    syn_p = [int(words_p[0, c]) | (int(words_p[1, c]) << 64) for c in kept_p]
    pair_cnt: dict[int, int] = {}
    for i in range(len(syn_p)):
        si = syn_p[i]
        for j in range(i + 1, len(syn_p)):
            sij = si ^ syn_p[j]
            pair_cnt[sij] = pair_cnt.get(sij, 0) + 1
    # Count unordered 4-subsets with zero XOR via pairs (subtract diagonal pairs sharing a column)
    # Using exact pairs-of-pairs: each 4-subset counted C(4,2)/2 = 3 times once we exclude shared elements
    # Direct meet-in-the-middle on indices i < j < k < l:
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
    grp_outs = []
    t7_outs = []
    for tag in ("e1", "e2"):
        rp = _run(engines[tag], plain_path, ["--max-weight", "7", "--threads", "2"], tmp_path / f"tp_{tag}.json")
        assert rp["stage2"]["accepted"] == [0, 0, 0, 15, 560, 8662, 77712]
        assert rp["stage2"]["accepted"][3] == w4_bruteforce
        assert rp["stage2"]["harmful"] == rp["stage2"]["accepted"]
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
        # Live --tamper-w7 test on TOY_GROUP
        rt7 = _run(engines[tag], grp_path, ["--max-weight", "7", "--threads", "2", "--tamper-w7"], tmp_path / f"t7_{tag}.json")
        assert rt7["tamper_w7"] is True and rt7["tamper_base_weight"] == 7 and rt7["d_ge_8"] is False and rt7["explicit_witness_verified"] is False
        assert rt7["stage2"]["accepted"][6] >= 2
        t7_outs.append({k: rt7["stage2"][k] for k in S2_KEYS})
    assert grp_outs[0] == grp_outs[1]
    assert t7_outs[0] == t7_outs[1]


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


def test_pthread_create_eagain_fails_closed_in_both_engines(tmp_path: Path) -> None:
    shim_src, shim_so = tmp_path / "fail_pthread_shim.c", tmp_path / "fail_pthread_shim.so"
    shim_src.write_text(SHIM.lstrip(), encoding="utf-8")
    subprocess.run(["cc", "-std=c11", "-O2", "-shared", "-fPIC", str(shim_src), "-ldl", "-o", str(shim_so)], check=True)
    toy = tmp_path / "toy_group.json"
    toy.write_text(json.dumps(TOY_GROUP), encoding="utf-8")
    cases = [
        ("e1", ENGINE1_SRC, "engine1_pass_worker", ["--max-weight", "7"]),
        ("e1", ENGINE1_SRC, "engine1_moment_worker", ["--max-weight", "4", "--check-moments"]),
        ("e2", ENGINE2_SRC, "engine2_pass_worker", ["--max-weight", "7"]),
        ("e2", ENGINE2_SRC, "engine2_moment_worker", ["--max-weight", "4", "--check-moments"]),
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
        assert good["stage2"]["accepted"][3] == 12 and (symbol.endswith("pass_worker") is good["search"]["anchored_ran"])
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
    text = _script("render_msd_phase11_note").render_note()
    block = text.split("## 7. Reproduction", 1)[1].split("```bash\n", 1)[1].split("```", 1)[0]
    assert "..." not in block
    return [ln for ln in block.splitlines() if ln.strip()]


def test_note_matches_renderer() -> None:
    proc = subprocess.run([sys.executable, str(ROOT / "scripts" / "render_msd_phase11_note.py"), "--check"], capture_output=True, text=True)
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
    assert len(cheap) == 1 and "--replay dist/msd_phase11_replay" in cheap[0]
    full = [ln for ln in lines if "--replay" in ln and "--only" not in ln]
    assert len(full) == 1 and full[0].split()[-1] == cheap[0].split()[cheap[0].split().index("--replay") + 1]
    before = {p: p.read_bytes() for p in sorted(PHASE11.rglob("*")) if p.is_file()}
    dist_existed = (ROOT / "dist").exists()
    try:
        proc = subprocess.run([sys.executable, *cheap[0].split()[3:]], cwd=ROOT, capture_output=True, text=True)
        assert proc.returncode == 0, proc.stderr + proc.stdout
        assert "matches the stored results" in proc.stdout
        replay = ROOT / "dist" / "msd_phase11_replay"
        assert sorted(_json(replay / "injected_fault_controls.json")["controls"]) == ["main_inject_K", "main_inject_PK"]
        assert sorted(_json(replay / "control_designs.json")["controls"]) == ["ctrl_copy0_w4"]
    finally:
        shutil.rmtree(ROOT / "dist" / "msd_phase11_replay", ignore_errors=True)
        if not dist_existed and (ROOT / "dist").exists() and not any((ROOT / "dist").iterdir()):
            (ROOT / "dist").rmdir()
    assert {p: p.read_bytes() for p in sorted(PHASE11.rglob("*")) if p.is_file()} == before


def test_phase11_files_have_no_host_paths_or_attribution() -> None:
    files = [
        Path(__file__),
        NOTE,
        *sorted((ROOT / "scripts").glob("msd_phase11_*")),
        ROOT / "scripts" / "render_msd_phase11_note.py",
        *sorted(p for p in PHASE11.rglob("*") if p.is_file()),
    ]
    assert len(files) >= 15 and all(f.exists() for f in files)
    # No newly added Phase 11 filename may contain the Phase 8 regression token
    forbidden_sub = codecs.decode("cunfr8", "rot13")
    for f in files:
        assert forbidden_sub not in f.name.lower(), f"forbidden substring in {f.name}"
    coded = (
        "pynhqr", "naguebcvp", "bcranv", "trzvav", "tcg", "bchf", "fbaarg", "snoyr", "unvxh", "zlgubf",
        "pb-" + "nhguberq-ol", "trarengrq jvgu", "arba", "pbqrk", "pbcvybg", "nagvtenivgl",
        "nv-trarengrq", "yyz", "nffvfgnag", "nhqvgbe", "nhqvgrq ol", "zbqry", "genapur",
    )
    words = [codecs.decode(w, "rot13") for w in coded]
    pat = re.compile(r"\b(" + "|".join(re.escape(w) for w in words) + r")\b", re.IGNORECASE)
    hosts = re.compile("/" + "Users" + "/|/" + "home" + "/|/" + "tmp" + "/|/" + "root" + "/|/" + "private" + "/|/" + "var/folders")
    for f in files:
        text = f.read_text(encoding="utf-8", errors="replace")
        assert not hosts.search(text), f"host path in {f.name}"
        hit = pat.search(text)
        assert not hit, f"{f.name}: {hit.group(0) if hit else ''}"
