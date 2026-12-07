"""Checks for MSD Phase 9: ``[[14055, 2329, 8]]`` by the two-stage reduction (base words, then every lift).

Covers:
  - design files against their generator; GF(2) ranks, the witness and the copy rule recomputed in Python;
  - files of earlier phases unchanged since the base commit (path-restricted, merge-safe);
  - stored certificate: pins, parameters, exponent enclosures, dual-engine agreement, enumeration totals and
    the number of lifts examined against the closed form;
  - exact integer comparisons recomputed, with the population counts taken from the snapshot;
  - the stored regression on the Phase 8 design, the injected-fault controls and the control designs;
  - the theorem behind stage 2 on the real factory, in Python and independently of both engines: the
    syndromes of G_0 from a plain elimination, every lift of the lightest base word enumerated with numpy,
    and the closed formula tau(u) = beta(C_1 + S_P + S_K) compared with those syndromes;
  - both C11 engines built with the certification flags and run live: low-weight replays, injected faults of
    three slack kinds, malformed input, and toy designs on which the two-stage counts are compared with a
    direct exhaustive search of the same factory and with an independent dynamic-programming count;
  - ``pthread_create`` returning ``EAGAIN`` under ``LD_PRELOAD``: both engines fail closed;
  - the documented replay path on its cheapest steps, the note against its renderer, the reproduction
    block, and hygiene of every Phase 9 file.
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
from fractions import Fraction
from math import comb
from pathlib import Path

import numpy as np
import pytest

from qc_lab.msd_uuv import decimal_bounds, gamma_interval

ROOT = Path(__file__).resolve().parent.parent
DATA = ROOT / "data" / "msd_triorthogonal"
PHASE9 = DATA / "phase9"
DESIGNS = PHASE9 / "designs"
NOTE = ROOT / "docs" / "msd_triorthogonal_phase9_note.pdf"
ENGINE1_SRC = ROOT / "scripts" / "msd_phase9_verify_mitm.c"
ENGINE2_SRC = ROOT / "scripts" / "msd_phase9_verify_hash.c"
BASE_COMMIT = "3fc16aec83a1965adf2791ea7131b314596cadeb"

CFLAGS = ["-std=c11", "-O3", "-Wall", "-Wextra", "-Werror", "-DNDEBUG", "-fsanitize=undefined", "-fno-sanitize-recover=all", "-pthread"]
MAIN_DESIGN = DESIGNS / "uuv_rm2_l13_r5_hyper12_c156_s0_14055_2329.json"
COPY0_DESIGN = DESIGNS / "control_copy0_14055_2329.json"
FIXED_DESIGN = DESIGNS / "control_fixed_points_14055_2329.json"
REG_DESIGN = DESIGNS / "regression_p8_14094_2290.json"
KINDS = ["none", "P", "PP", "K", "PPP", "PK"]
KIND_FIELD = {"none": "none", "P": "one_P", "PP": "two_P", "K": "pair_K", "PPP": "three_P", "PK": "one_P_and_pair_K"}
ALL_STEPS = ["main", "reg_p8_14094", "main_tamper_w7", *[f"main_inject_{k}" for k in KINDS], "ctrl_copy0_w5", "ctrl_fixed_points_w7"]
N_P, N_BASE, DELTA, R_CHK = 2329, 5863, 51, 143
BASE_WORDS = [0, 0, 0, 0, 2, 379, 154021]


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
    """2^w copy choices times the placements of s_P kept copies of P and s_K further base points, s_P + 2 s_K <= slack."""
    total = 0
    for s_k in range(slack // 2 + 1):
        for s_p in range(slack - 2 * s_k + 1):
            total += comb(n_p, s_p) * comb(n_base - w, s_k)
    return (1 << w) * total


# ----------------------------------------------------------------------------- designs, ranks, witnesses


def test_design_files_match_generator_and_phase8_copy() -> None:
    gen = _script("msd_phase9_designs")
    for name, data in gen.expected_files().items():
        assert (DESIGNS / name).read_bytes() == data, name
    assert sorted(p.name for p in DESIGNS.glob("*.json")) == sorted(gen.expected_files())
    assert _sha(REG_DESIGN) == _json(DATA / "phase8" / "qc-msd-14094-2290-8.json")["design_sha256"]
    d = _json(MAIN_DESIGN)
    assert (d["n"], d["k"], d["r_chk"], d["delta_A0"], d["n_base"]) == (14055, N_P, R_CHK, DELTA, N_BASE)
    assert d["double_puncture_Q"] == [] and d["s"] == 0 and len(d["copies_h_bits"]) == N_P
    assert sum(d["orbit_sizes_in_listed_order"]) == N_P and len(d["orbit_sizes_in_listed_order"]) == 23
    assert d["copy_bits_by_orbit_in_listed_order"] == "0101010101" + "0101010101010"
    # the control designs have the same P, the same witness and other copy bits
    c0, cf = _json(COPY0_DESIGN), _json(FIXED_DESIGN)
    for c in (c0, cf):
        assert c["points_P"] == d["points_P"] and c["witness_flat_F"] == d["witness_flat_F"] and (c["n"], c["k"]) == (d["n"], d["k"])
    assert set(c0["copies_h_bits"]) == {"0"}
    assert [p for p, h in zip(cf["points_P"], cf["copies_h_bits"]) if h == "1"] == [0, 4096]


def test_exact_gf2_ranks_copy_rule_and_witness_recomputed_in_python() -> None:
    gen = _script("msd_phase9_designs")
    d = _json(MAIN_DESIGN)
    cert = _json(PHASE9 / "qc-msd-14055-2329-8.json")
    P = d["points_P"]
    # (H1): RM(5, 13) restricted to P has rank |P|
    assert _gf2_rank(_point_rows(P, 13, 5)) == len(P) == N_P == cert["engine1_mitm"]["base"]["rank_A_on_P"]
    # P is a union of orbits of the declared group and the copy bits are constant on them
    copy = dict(zip(P, d["copies_h_bits"]))
    for p in P:
        for img in (gen.gf_mul(p & 4095, d["aut_mul_g"], 12, d["gf_poly"]), gen.gf_mul(p & 4095, p & 4095, 12, d["gf_poly"])):
            assert copy[(p & 4096) | img] == copy[p]
    # weight-8 witness: an affine 3-flat inside P whose indicator is orthogonal to RM(2, 13)
    F = d["witness_flat_F"]
    assert _is_flat(F, 3) and set(F) <= set(P)
    for mon in (m for m in range(1 << 13) if bin(m).count("1") <= 2):
        assert sum(1 for x in F if (x & mon) == mon) % 2 == 0
    punct = {int(h) * 8192 + p for p, h in copy.items()}
    kept = [c for c in range(16384) if c not in punct]
    col_of = {c: j for j, c in enumerate(kept)}
    expect = [col_of[(1 - int(copy[x])) * 8192 + x] for x in F]
    assert cert["engine1_mitm"]["explicit_witness_cols"] == expect == cert["engine2_hash"]["explicit_witness_cols"]
    assert cert["engine1_mitm"]["explicit_witness_weight"] == 8 == cert["engine1_mitm"]["explicit_witness_label_weight"]


# Files of the earlier MSD phases.  On the phase branch nothing under these paths changed; later merges may
# add files of later phases, so additions are ignored and the check is on these paths only.
EARLIER_PHASE_PATHS = (
    "data/msd_triorthogonal",
    "scripts/*msd*",
    "docs/msd_triorthogonal_*",
    "tests/test_msd_*",
    "src/qc_lab/msd*",
    ":(exclude)data/msd_triorthogonal/phase9",
    ":(exclude)scripts/*msd_phase9*",
    ":(exclude)docs/msd_triorthogonal_phase9_note.pdf",
    ":(exclude)tests/test_msd_phase9.py",
)


def test_earlier_phase_files_unchanged_since_the_base_commit() -> None:
    if shutil.which("git") is None or not (ROOT / ".git").exists():
        pytest.skip("not a git checkout")
    if subprocess.run(["git", "-C", str(ROOT), "cat-file", "-e", f"{BASE_COMMIT}^{{commit}}"], capture_output=True, check=False).returncode:
        pytest.skip("base commit not available")
    listed = subprocess.run(["git", "-C", str(ROOT), "ls-files", "--", *EARLIER_PHASE_PATHS], capture_output=True, text=True, check=True).stdout
    lines = listed.splitlines()
    assert len(lines) > 120  # the path filters match the files they are meant to match
    # none of this phase's own files is among them (exact locations, so that later phases may name files after this one)
    own = ("data/msd_triorthogonal/phase9/", "scripts/msd_phase9_", "scripts/render_msd_phase9_note.py", "docs/msd_triorthogonal_phase9_note.pdf", "tests/test_msd_phase9.py")
    assert not any(ln.startswith(own) for ln in lines)
    assert any(ln.startswith("data/msd_triorthogonal/phase8/") for ln in lines) and "tests/test_msd_phase8.py" in lines
    for rev in (["HEAD"], []):  # the committed tree, then the working tree
        out = subprocess.run(
            ["git", "-C", str(ROOT), "diff", "--name-status", BASE_COMMIT, *rev, "--", *EARLIER_PHASE_PATHS], capture_output=True, text=True, check=True
        ).stdout
        assert [ln for ln in out.splitlines() if ln and not ln.startswith("A\t")] == [], out


# ----------------------------------------------------------------------------- stored certificate


def test_stored_certificate_pins_agreement_and_totals() -> None:
    certify = _script("msd_phase9_certify")
    summary = _json(PHASE9 / "phase9_summary.json")
    assert summary["steps_present"] == list(certify.STEPS) and sorted(summary["steps_present"]) == sorted(ALL_STEPS) and summary["steps_missing"] == []
    assert summary["compiler_flags"] == CFLAGS == certify.CFLAGS
    assert summary["engine1_source_sha256"] == _sha(ENGINE1_SRC) and summary["engine2_source_sha256"] == _sha(ENGINE2_SRC)
    stored = certify.load_stored(PHASE9)
    assert sorted(stored) == sorted(ALL_STEPS)
    for step in ALL_STEPS:  # dual-engine agreement on every compared field, and lifts against the closed form, recomputed
        certify.check_agreement(stored[step]["engine1_mitm"], stored[step]["engine2_hash"])
    c = _json(PHASE9 / "qc-msd-14055-2329-8.json")
    row = summary["certified_factories"][0]
    assert len(summary["certified_factories"]) == 1 and row["step"] == "main"
    assert row["cert_sha256"] == _sha(PHASE9 / "qc-msd-14055-2329-8.json") and row["design_sha256"] == _sha(MAIN_DESIGN) == c["design_sha256"]
    assert c["engine1_source_sha256"] == _sha(ENGINE1_SRC) and c["engine2_source_sha256"] == _sha(ENGINE2_SRC)
    assert (c["n"], c["k"], c["d_Z"], c["r_chk"], c["mode"], c["L"], c["r"], c["s"]) == (14055, N_P, 8, R_CHK, "two-stage", 13, 5, 0)
    assert c["factory"] == "[[14055,2329,8]]" and c["N_rows"] == 2472 == N_P + R_CHK and c["dk_minus_n"] == 8 * N_P - 14055 == 4577
    glo, ghi = gamma_interval(14055, N_P, 8, terms=120)
    assert c["gamma_9dp"] == list(decimal_bounds(glo, ghi, 9)) == ["0.864433636", "0.864433637"]
    assert c["dual_engine_agreement"] is True and c["lemma1_triorthogonality"] == certify.lemma1_exact(13, 5)
    for e in (c["engine1_mitm"], c["engine2_hash"]):
        certify.check_d8("main", e)  # hypotheses, coverage of weights 1..7, no accepted lift, witness, exhaustive moments
        b = e["base"]
        assert (b["n_base"], b["delta"], b["n_P"], b["rank_A_on_P"], b["double_punctures"]) == (N_BASE, DELTA, N_P, N_P, 0)
        assert b["hypotheses_verified"] and b["fold_rows_checked"] == DELTA and b["fold_rows_in_G0_rowspace"]
        assert b["bperp_distance"] == 8 and b["bperp_zero_sum_sets_weight_le_7"] == 0 and b["bperp_weight8_flat_verified"]
        assert b["bperp_orbit_chain"] == [8192, 8191, 8190, 8188] and b["bperp_generators_verified"] == 13 + 13 * 12
        assert b["bperp_lookups"] == 1 + 8188 + comb(8188, 2)
        assert (b["slack_rank_RM2_points"], b["slack_rank_columns"], b["slack_rank_joint"]) == (92, 92, 92) and e["dim_B"] == 92
        assert (e["aut_group_order"], b["aut_group_order"], b["orbits"]) == (156, 156, 51)
        assert e["d_ge_8"] is True and e["d_ge_9"] is False
        st, s1 = e["stage2"], e["search"]
        assert (s1["code"], s1["columns"], s1["syndrome_bits"], s1["anchors"], s1["table_set_size"]) == ("base_code_D", N_BASE, DELTA, 51, 3)
        assert s1["table_items"] == s1["table_items_expected"] == comb(N_BASE, 3) and s1["queries"] == s1["queries_expected"]
        assert e["base_words"] == BASE_WORDS == st["canonical_words"]
        assert (st["max_total_weight"], st["max_slack_weight"], st["syndrome_bits"], st["kept_copies_of_P"], st["base_points"]) == (7, 3, R_CHK, N_P, N_BASE)
        # every lift of every canonical base word: closed form recomputed here
        expect = [0, 0, 0, 0, 2 * _lifts_per_word(N_P, N_BASE, 5, 2), 379 * _lifts_per_word(N_P, N_BASE, 6, 1), 154021 * _lifts_per_word(N_P, N_BASE, 7, 0)]
        assert st["lifts"] == expect == [0, 0, 0, 0, 174025216, 56516480, 19714688]
        assert _lifts_per_word(N_P, N_BASE, 5, 2) == 32 * (1 + N_P + comb(N_P, 2) + (N_BASE - 5)) and _lifts_per_word(N_P, N_BASE, 6, 1) == 64 * (1 + N_P)
        assert st["accepted"] == st["harmful"] == [0] * 7 and sum(st["accepted_by_slack"].values()) == 0 and st["least_accepted_cols"] == []
        assert st["least_base_word_weight"] == 5 and len(st["least_base_word_points"]) == 5
        rows = N_P + R_CHK
        mom = e["moments"]
        assert (mom["singles_checked"], mom["pairs_checked"], mom["triples_checked"]) == (rows, comb(rows, 2), comb(rows, 3)) == (2472, 3054156, 2514588440)
        assert mom["singles_bad"] == mom["pairs_bad"] == mom["triples_bad"] == 0 and mom["triples_exhaustive"] is True
    assert c["engine1_mitm"]["stage2"]["pair_table_entries"] == comb(N_P, 2) and c["engine1_mitm"]["stage2"]["triples_of_P"] == comb(N_P, 3)
    t = c["two_stage_reduction"]
    assert t["base_words_by_weight"] == BASE_WORDS and t["base_code_minimum_weight"] == 5 and t["lifts_with_zero_syndrome"] == 0
    assert t["lifts_examined_total"] == 174025216 + 56516480 + 19714688 == 250256384 and t["d_Z_lower_bound"] == 8
    assert t["lifts_per_canonical_word_by_base_weight"] == {str(w): _lifts_per_word(N_P, N_BASE, w, 7 - w) for w in (4, 5, 6, 7)}
    assert [t["lifts_per_canonical_word_by_base_weight"][w] for w in ("5", "6", "7")] == [87012608, 149120, 128]
    assert t["copies_h_bits_copy1_count"] == _json(MAIN_DESIGN)["copies_h_bits"].count("1")


def test_comparisons_recomputed_with_populations_from_the_snapshot() -> None:
    lem8 = _script("msd_phase8_lemma41")
    lem = _script("msd_phase9_lemma41")
    stored = _json(PHASE9 / "phase9_comparisons.json")
    fresh = lem.compute_phase9_comparisons({"name": "L13_r5_hyper12_c156_s0_k2329", "n": 14055, "k": N_P, "d": 8}, DATA / "frontier_snapshot.json")
    assert json.loads(json.dumps(fresh)) == stored
    assert _json(PHASE9 / "qc-msd-14055-2329-8.json")["gamma_80dp"] == stored["factories"][0]["gamma_80dp"]
    snap = _json(DATA / "frontier_snapshot.json")
    gates = _json(DATA / "uuv_d4_catalogue_gates.json")["gates"]
    listed, tab = snap["live_catalog"]["pure_T"], snap["paper_2610_06535_table1"]["pure_T"]
    # the pure-T filter as the note words it: gate_family == 'T' and gate == '0+1+...+(k-1)'
    cat = [r for r in listed if gates[r["label"]] == ["T", "+".join(str(i) for i in range(r["k"]))]]
    flt = stored["source"]["catalogue_filter"]
    assert snap["live_catalog"]["commit"] == stored["source"]["catalogue_commit"]
    assert (len(listed), len(cat), len(tab)) == (flt["snapshot_rows"], flt["rows_passing_filter"], stored["source"]["paper_table_rows_total"]) == (1525, 1522, 220)
    f = stored["factories"][0]
    assert (f["n"], f["k"], f["d"], f["scope_n_cap"]) == (14055, N_P, 8, None)
    d8 = [r for r in cat if r["d"] == 8 and r.get("d_is_exact", False)]
    assert len(d8) == 19 == f["published"]["catalogue"]["rows_exact_d_all_n"] and all(14055 * r["k"] < r["n"] * N_P for r in d8)
    assert f["published"]["catalogue"]["rows_at_or_below_factory_all_n"] == 0 == f["published"]["table_v"]["rows_at_or_below_factory_all_n"]
    assert not [r for r in cat if r["d"] >= 8 and r["n"] * N_P <= 14055 * r["k"]]
    assert f["published"]["catalogue_rows_d_ge_with_ratio_at_or_below_in_scope"]["count"] == 0
    assert [r for r in tab if r["d"] == 8 and not r.get("d_lower_bound_only", False)] == [r for r in tab if (r["n"], r["k"], r["d"]) == (742, 36, 8)]
    # lab certificates: strict integer cross-multiplications n * k' < n' * k
    refs = {x["ref_n"]: x for x in f["lab_certificates_same_d"]}
    assert sorted(refs) == [3544, 3589, 14094] and all(x["factory_strictly_lower_gamma"] for x in refs.values())
    assert 14055 * 2290 == 32185950 == refs[14094]["lhs_n_times_refk"] < refs[14094]["rhs_refn_times_k"] == 14094 * N_P == 32824926
    assert 14055 * 552 == 7758360 < 3544 * N_P == 8253976 and 14055 * 507 == 7125885 < 3589 * N_P == 8358781
    for ref in f["lab_certificates_same_d"]:  # the references are the parameters of the lab's own certificates
        cert = _json(ROOT / ref["certificate"])
        assert (cert["n"], cert["k"], cert["d_Z"]) == (ref["n"], ref["k"], 8)
    # thresholds: gamma < p/q is the integer statement n^q < d^p * k^q
    assert [(t["p"], t["q"], t["holds"]) for t in f["thresholds"]] == [(87, 100, True), (217, 250, True), (173, 200, True)]
    assert 14055**100 < 8**87 * N_P**100 and 14055**250 < 8**217 * N_P**250 and 14055**200 < 8**173 * N_P**200
    assert not 14055**1000 < 8**864 * N_P**1000  # and gamma is above 0.864
    # 80-digit enclosure against an independent evaluation with the decimal module
    lo80, hi80 = f["gamma_80dp"]
    assert len(lo80) == len(hi80) == 82 and int(hi80[2:]) - int(lo80[2:]) == 1
    getcontext().prec = 110
    g = (Decimal(14055) / Decimal(N_P)).ln() / Decimal(8).ln()
    assert Decimal(lo80) < g < Decimal(hi80) and lo80.startswith("0.864433636") and f["gamma_9dp"] == ["0.864433636", "0.864433637"]
    # Lemma 4.1 crossing: every distance-8 member below m = 52 has the strictly larger exponent
    wc = f["wills_lemma41_crossing"]
    assert wc["factory_beats_every_member_with_m_below"] == 52 == wc["first_crossing_member"]["m"] == wc["members_enumerated_for_m_from_3_to"] and wc["first_admissible_m"] == 14
    cm = wc["first_crossing_member"]
    assert cm["n"] * N_P <= 14055 * cm["k"] and cm["wills_at_or_below_factory"] is True and cm["length_ratio_floor"] == cm["n"] // 14055
    members_below = 0
    for m in range(3, 52):
        mem = lem8.lemma41_members_d(m, 8)
        members_below += len(mem)
        assert all(14055 * x["k"] < x["n"] * N_P for x in mem)
    assert members_below > 0 and any(x["n"] * N_P <= 14055 * x["k"] for x in lem8.lemma41_members_d(52, 8))
    assert f["example38_all_m"]["best_member_least_m"]["factory_strictly_lower_gamma"] is True


def test_stored_regression_on_the_phase8_design() -> None:
    certify = _script("msd_phase9_certify")
    reg = _json(PHASE9 / "regression_p8_14094_2290.json")
    p8 = _json(DATA / "phase8" / "qc-msd-14094-2290-8.json")
    assert reg["matches_phase8_certificate"] is True and reg["design_sha256"] == p8["design_sha256"] == _sha(REG_DESIGN)
    assert reg["phase8_certificate_sha256"] == _sha(DATA / "phase8" / "qc-msd-14094-2290-8.json")
    assert reg["engine1_source_sha256"] == _sha(ENGINE1_SRC) and reg["engine2_source_sha256"] == _sha(ENGINE2_SRC)
    compared = 0
    for eng in ("engine1_mitm", "engine2_hash"):
        e, old = reg[eng], p8[eng]
        certify.check_d8("reg_p8_14094", e)
        for key in reg["fields_compared_by_name"]:
            assert e[key] == old[key], key
        for key in reg["base_fields_compared"]:
            assert e["base"][key] == old["base"][key], key
        for key in reg["search_fields_compared"]:
            assert e["search"][key] == old["search"][key], key
        for key in reg["moment_fields_compared"]:
            assert e["moments"][key] == old["moments"][key], key
        for w in range(1, 8):
            assert e["base_words"][w - 1] == old[f"w{w}_accepted"] == old[f"w{w}_harmful"] == 0
        compared = len(reg["fields_compared_by_name"]) + len(reg["base_fields_compared"]) + len(reg["search_fields_compared"]) + len(reg["moment_fields_compared"]) + 7
        st = e["stage2"]
        assert st["canonical_words"] == st["lifts"] == st["accepted"] == [0] * 7 and st["least_base_word_points"] == []
        assert (e["n"], e["k"], e["r_chk"], e["base"]["n_base"], e["base"]["delta"], e["base"]["orbits"]) == (14094, 2290, 182, 5902, 90, 52)
        assert e["d_ge_8"] is True and e["search"]["columns"] == 5902 and e["explicit_witness_cols"] == [107, 600, 9014, 2451, 11061, 11448, 12779, 13055]
        assert e["base"]["slack_columns_equivalent_to_RM2_points"] is True  # a check the Phase 8 engines did not make
    assert reg["fields_compared_per_engine"] == compared == 77


def test_stored_injected_fault_controls_and_control_designs() -> None:
    certify = _script("msd_phase9_certify")
    inj = _json(PHASE9 / "injected_fault_controls.json")["controls"]
    assert sorted(inj) == sorted(["main_tamper_w7", *[f"main_inject_{k}" for k in KINDS]])
    for step, sec in inj.items():
        fresh = certify.check_injection(step, sec["engine1_mitm"], sec["engine2_hash"])
        assert {k: sec[k] for k in fresh} == fresh and sec["rejected_by_both"] is True
        assert sec["engine1_source_sha256"] == _sha(ENGINE1_SRC) and sec["engine2_source_sha256"] == _sha(ENGINE2_SRC) and sec["design_sha256"] == _sha(MAIN_DESIGN)
        tw, kind = sec["injected_fault_weight"], sec["injected_slack_kind"]
        assert tw == (7 if step == "main_tamper_w7" else 4) and sec["injected_base_word_weight"] == tw - certify.SLACK_WEIGHT[kind]
        for eng in ("engine1_mitm", "engine2_hash"):
            e = sec[eng]
            assert e["stage2"]["accepted"][tw - 1] >= 2 and e["stage2"]["accepted_by_slack"][KIND_FIELD[kind]] >= 2
            assert e[f"d_ge_{max(tw + 1, 5)}"] is False and e["explicit_witness_verified"] is False
    for kind in KINDS:  # the weight-4 injections show the injected fault (its two lifts) and nothing else
        sec = inj[f"main_inject_{kind}"]
        assert sec["injected_slack_kind"] == kind and sec["only_the_injected_fault"] is True
        assert sec["accepted_lifts_by_weight"] == [0, 0, 0, 2, 0, 0, 0]
        assert sec["accepted_lifts_by_slack_kind"] == {v: (2 if k == kind else 0) for k, v in KIND_FIELD.items()}
        bw = sec["injected_base_word_weight"]
        assert sec["base_words_by_weight"] == [1 if w == bw else 0 for w in range(1, 8)]
    w7 = inj["main_tamper_w7"]
    assert w7["injected_slack_kind"] == "none" and w7["injected_base_word_weight"] == 7 and w7["accepted_lifts_by_weight"][6] >= 2
    assert w7["base_words_by_weight"][:4] == [0, 0, 0, 0] and w7["base_words_by_weight"][6] >= 1 and w7["accepted_lifts_by_slack_kind"]["none"] >= 2
    ctrl = _json(PHASE9 / "control_designs.json")["controls"]
    assert sorted(ctrl) == ["ctrl_copy0_w5", "ctrl_fixed_points_w7"]
    for step, sec in ctrl.items():
        fresh = certify.check_control_design(step, sec["engine1_mitm"], sec["engine2_hash"])
        assert {k: sec[k] for k in fresh} == fresh and sec["caught_by_both"] is True
        assert sec["engine1_source_sha256"] == _sha(ENGINE1_SRC) and sec["engine2_source_sha256"] == _sha(ENGINE2_SRC)
        assert sec["accepted_lifts_by_weight"] == sec["harmful_lifts_by_weight"] and sec["least_harmful_weight"] == 5
    c0, cf = ctrl["ctrl_copy0_w5"], ctrl["ctrl_fixed_points_w7"]
    assert c0["design_sha256"] == _sha(COPY0_DESIGN) and cf["design_sha256"] == _sha(FIXED_DESIGN)
    # every puncture on copy 0: each canonical base word of weight 5 lifts, on copy 0 and without slack, to a harmful vector
    assert c0["base_words_by_weight"] == [0, 0, 0, 0, 2, 0, 0] == c0["accepted_lifts_by_weight"] and c0["accepted_lifts_by_slack_kind"]["none"] == 2
    assert c0["d_ge_flags"] == {"d_ge_5": True, "d_ge_6": False, "d_ge_7": False, "d_ge_8": False, "d_ge_9": False}
    # only the two fixed points on copy 1: the base code is the same, and each canonical base word has exactly one
    # lift with zero syndrome (every point on copy 0, plus the kept copies of the fixed points in its extension)
    assert cf["base_words_by_weight"] == BASE_WORDS == cf["canonical_words_lifted_by_weight"]
    by_slack, acc = cf["accepted_lifts_by_slack_kind"], cf["accepted_lifts_by_weight"]
    assert acc == [0, 0, 0, 0, 2, 119, 39249]
    assert by_slack == {"none": 39182, "one_P": 188, "two_P": 0, "pair_K": 0, "three_P": 0, "one_P_and_pair_K": 0}
    # at most one such lift per canonical base word, and none of the base words of weight 5 needs a slack column
    assert sum(acc) == 39370 <= sum(BASE_WORDS) and acc[4] == BASE_WORDS[4] and acc[5] <= BASE_WORDS[5] and cf["d_ge_flags"]["d_ge_5"] is True and cf["d_ge_flags"]["d_ge_6"] is False


def test_prior_art_pin_is_consistent_with_the_snapshot() -> None:
    pin = _json(PHASE9 / "prior_art_pin.json")
    snap = _json(DATA / "frontier_snapshot.json")
    cat = pin["catalogue"]
    if "error" not in cat:
        assert cat["snapshot_commit"] == snap["live_catalog"]["commit"]
        assert cat["main_equals_snapshot_commit"] is (cat["main_commit"] == cat["snapshot_commit"])
    for entry in pin["arxiv_recent_queries"].values():  # a failed request is stored as an error, never as an empty list
        assert ("error" in entry) != ("entries" in entry)
        assert "error" in entry or len(entry["entries"]) > 0
    pr = pin["catalogue_open_pull_requests"]
    assert ("error" in pr) != ("entries" in pr)
    if "entries" in pr:  # factory parameters named in the titles, and none of them at distance >= 8 with a ratio at or below the factory's
        named = sorted({tuple(int(v) for v in m) for e in pr["entries"] for m in re.findall(r"\[\[\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)\s*\]\]", e["title"])})
        assert [list(t) for t in named] == pr["factory_parameters_named_in_titles"] and pr["compared_with_factory"] == [14055, N_P, 8]
        assert pr["named_with_d_ge_factory_d_and_ratio_at_or_below"] == [list(t) for t in named if t[2] >= 8 and t[0] * N_P <= 14055 * t[1]] == []


# ----------------------------------------------------------------------------- the theorem on the real factory, in Python


def _factory_syndromes(design: dict) -> tuple[np.ndarray, list[int]]:
    """Syndromes of G_0 by coordinate (three 64-bit words each) and the punctured coordinates, by plain elimination."""
    L, r, P, h = design["L"], design["r"], design["points_P"], design["copies_h_bits"]
    N = 1 << L
    xs = np.arange(N, dtype=np.int64)

    def ev(mon: int) -> int:
        return int.from_bytes(np.packbits((xs & mon) == mon, bitorder="little").tobytes(), "little")

    rows = []
    for mon in (m for m in range(N) if bin(m).count("1") <= r):
        v = ev(mon)
        rows.append(v | (v << N))  # (a | a)
    for mon in (m for m in range(N) if bin(m).count("1") <= 2):
        rows.append(ev(mon) << N)  # (0 | b)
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
    assert len(g0) == len(rows) - len(P) <= 192 and all(not (v >> c) & 1 for v in g0 for c in punct[:50])
    words = np.zeros((3, 2 * N), dtype=np.uint64)
    for t, v in enumerate(g0):
        bits = np.unpackbits(np.frombuffer(v.to_bytes(2 * N // 8, "little"), dtype=np.uint8), bitorder="little").astype(np.uint64)
        words[t // 64] |= bits << np.uint64(t % 64)
    return words, punct


def _enumerate_lifts(words: np.ndarray, design: dict, word: list[int], top: int) -> tuple[int, list[list[int]]]:
    """Every kept-coordinate vector of weight <= top whose fold is ``word``: (number examined, zero-syndrome ones)."""
    N = 1 << design["L"]
    P, h = design["points_P"], design["copies_h_bits"]
    pset, w = set(P), len(word)
    slack = top - w
    assert 0 <= slack <= 2
    kept_p = np.array([(1 - int(c)) * N + p for p, c in zip(P, h)])
    s_p = words[:, kept_p]
    others = np.array([x for x in range(N) if x not in pset and x not in word])
    s_k = words[:, others] ^ words[:, others + N]
    examined, found = 0, []
    for mask in range(1 << w):
        coords = [(N if (mask >> a) & 1 else 0) + x for a, x in enumerate(word)]
        t = np.bitwise_xor.reduce(words[:, coords], axis=1)
        examined += 1
        if not t.any():
            found.append(sorted(coords))
        if slack >= 1:
            examined += s_p.shape[1]
            for i in np.nonzero((s_p == t[:, None]).all(axis=0))[0]:
                found.append(sorted([*coords, int(kept_p[i])]))
        if slack >= 2:
            for i in range(s_p.shape[1] - 1):
                u = t ^ s_p[:, i]
                eq = (s_p[:, i + 1 :] == u[:, None]).all(axis=0)
                examined += s_p.shape[1] - 1 - i
                for j in np.nonzero(eq)[0]:
                    found.append(sorted([*coords, int(kept_p[i]), int(kept_p[i + 1 + j])]))
            examined += s_k.shape[1]
            for j in np.nonzero((s_k == t[:, None]).all(axis=0))[0]:
                found.append(sorted([*coords, int(others[j]), int(others[j]) + N]))
    return examined, found


def _beta(x: int, L: int = 13) -> int:
    """Evaluation vector of RM(2, L) at x: the constant, the L coordinates, the products of two coordinates."""
    v, bit = 1 | (x << 1), 1 + L
    for i in range(L):
        for j in range(i + 1, L):
            if (x >> i) & (x >> j) & 1:
                v |= 1 << bit
            bit += 1
    return v


def test_python_recomputes_every_lift_of_the_lightest_base_word_and_the_closed_formula() -> None:
    """Independent of both engines: G_0 by plain elimination, every lift of one base word, and the theorem's formula.

    The word is the least canonical base word reported by the engines (weight 5).  Its 87,012,608 lifts of weight
    at most 7 are enumerated here with numpy on the syndromes of this test's own G_0: none has zero syndrome on
    the factory, and exactly one (every point on copy 0) on each of the two control designs.
    The closed formula of the theorem, tau(u) = beta(C_1 + S_P + S_K), is then compared with these syndromes.
    """
    main, ctrl, fixed = _json(MAIN_DESIGN), _json(COPY0_DESIGN), _json(FIXED_DESIGN)
    cert = _json(PHASE9 / "qc-msd-14055-2329-8.json")
    word = cert["engine1_mitm"]["stage2"]["least_base_word_points"]
    assert word == cert["engine2_hash"]["stage2"]["least_base_word_points"] and len(word) == 5
    P = main["points_P"]
    pset = set(P)
    assert not set(word) & pset
    # the word lies in D: the sum of the RM(5, 13) evaluation vectors of its points is in the span of those of P;
    # the combination found is its unique extension to a word of RM(5, 13)^perp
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
        assert b in basis, "the word is not in the base code"
        v, combo = v ^ basis[b][0], combo ^ basis[b][1]
    extension = [P[i] for i in range(N_P) if (combo >> i) & 1]
    assert len(extension) > 500  # the extension is a heavy word of RM(7, 13), not a flat
    per_word = _lifts_per_word(N_P, N_BASE, 5, 2)
    assert per_word == 87012608 and cert["engine1_mitm"]["stage2"]["lifts"][4] == 2 * per_word
    for design, expect_found, step in ((main, 0, None), (ctrl, 1, "ctrl_copy0_w5"), (fixed, 1, "ctrl_fixed_points_w7")):
        words, punct = _factory_syndromes(design)
        examined, found = _enumerate_lifts(words, design, word, 7)
        assert examined == per_word and len(found) == expect_found
        copy = dict(zip(P, design["copies_h_bits"]))
        p1 = [x for x in extension if copy[x] == "1"]
        tau = 0
        for x in p1:
            tau ^= _beta(x)
        if expect_found:
            # control designs: no point of the extension is punctured on copy 1 (the extension avoids the two fixed
            # points), so tau = 0 and the only lift with zero syndrome is the word itself on copy 0
            assert tau == 0 and p1 == [] and found == [sorted(word)] and not {0, 4096} & set(extension)
            col_of = {c: j for j, c in enumerate(c for c in range(16384) if c not in set(punct))}
            stored = _json(PHASE9 / "control_designs.json")["controls"][step]
            assert [col_of[c] for c in found[0]] == stored["least_harmful_cols"] == stored["engine2_hash"]["stage2"]["least_accepted_cols"]
        else:
            assert tau != 0 and len(p1) > 200
        # closed formula against the raw syndromes: over the 32 copy choices of the word and every slack column,
        # formula value tau + beta(C_1 + S) and raw syndrome G_0 e are linear images of each other (equal ranks),
        # so one vanishes exactly when the other does on every lift of this word
        N = 8192
        pairs = []
        for p in P:
            c = (1 - int(copy[p])) * N + p
            pairs.append((_beta(p), [int(words[q, c]) for q in range(3)]))
        for x in range(N):
            if x not in pset:
                pairs.append((_beta(x), [int(words[q, x] ^ words[q, x + N]) for q in range(3)]))
        for mask in range(32):
            f, raw = tau, [0, 0, 0]
            for a, x in enumerate(word):
                c = x + (N if (mask >> a) & 1 else 0)
                if (mask >> a) & 1:
                    f ^= _beta(x)
                raw = [raw[q] ^ int(words[q, c]) for q in range(3)]
            pairs.append((f, raw))
        formula = [f for f, _ in pairs]
        rawint = [r[0] | (r[1] << 64) | (r[2] << 128) for _, r in pairs]
        assert _gf2_rank(formula) == _gf2_rank(rawint) == _gf2_rank([f | (r << 96) for f, r in zip(formula, rawint)]) == 92
        assert sum(1 for f in formula if f == 0) == sum(1 for r in rawint if r == 0) == expect_found


# ----------------------------------------------------------------------------- live engines


@pytest.fixture(scope="module")
def engines(tmp_path_factory: pytest.TempPathFactory) -> dict[str, Path]:
    td = tmp_path_factory.mktemp("phase9_bins")
    out = {"e1": td / "msd_phase9_verify_mitm", "e2": td / "msd_phase9_verify_hash"}
    subprocess.run(["gcc", *CFLAGS, str(ENGINE1_SRC), "-o", str(out["e1"])], check=True)
    subprocess.run(["gcc", *CFLAGS, str(ENGINE2_SRC), "-o", str(out["e2"])], check=True)
    return out


def _run(binary: Path, design: Path, args: list[str], out: Path) -> dict:
    subprocess.run(["nice", "-n", "15", str(binary), "--design", str(design), *args, "--json-out", str(out)], check=True)
    return _json(out)


S2_KEYS = ["canonical_words", "lifts", "accepted", "harmful", "accepted_by_slack", "least_accepted_weight", "least_accepted_cols", "least_base_word_weight", "least_base_word_points"]


def test_live_low_weight_replay_on_the_designs(engines: dict[str, Path], tmp_path: Path) -> None:
    cert = _json(PHASE9 / "qc-msd-14055-2329-8.json")
    p8 = _json(DATA / "phase8" / "qc-msd-14094-2290-8.json")
    ctrl = _json(PHASE9 / "control_designs.json")["controls"]["ctrl_copy0_w5"]
    for tag, eng in (("e1", "engine1_mitm"), ("e2", "engine2_hash")):
        # the factory: every hypothesis, base words and lifts up to weight 5, the witness
        r = _run(engines[tag], MAIN_DESIGN, ["--mode", "two-stage", "--max-weight", "5", "--threads", "2"], tmp_path / f"main_{tag}.json")
        assert r["base"] == cert[eng]["base"] and r["base"]["hypotheses_verified"] is True
        assert (r["n"], r["k"], r["r_chk"], r["aut_group_order"], r["aut_kept_orbits"]) == (14055, N_P, R_CHK, 156, cert[eng]["aut_kept_orbits"])
        assert r["base_words"] == [0, 0, 0, 0, 2, 0, 0] == r["stage2"]["canonical_words"]
        assert r["stage2"]["lifts"] == [0, 0, 0, 0, 2 * 32, 0, 0] and r["stage2"]["accepted"] == [0] * 7
        assert r["stage2"]["least_base_word_points"] == cert[eng]["stage2"]["least_base_word_points"]
        assert r["d_ge_6"] is True and r["d_ge_7"] is False and r["d_ge_8"] is False
        assert r["explicit_witness_verified"] is True and r["explicit_witness_cols"] == cert[eng]["explicit_witness_cols"]
        assert r["search"]["table_items"] == comb(N_BASE, 2) and r["search"]["queries"] == r["search"]["queries_expected"]
        # the Phase 8 design: the same hypotheses as in the Phase 8 certificate and no base word
        r = _run(engines[tag], REG_DESIGN, ["--mode", "two-stage", "--max-weight", "5", "--threads", "2"], tmp_path / f"reg_{tag}.json")
        for key in p8[eng]["base"]:
            assert r["base"][key] == p8[eng]["base"][key], key
        assert r["base_words"] == [0] * 7 and r["stage2"]["lifts"] == [0] * 7 and r["d_ge_6"] is True
        assert r["explicit_witness_cols"] == p8[eng]["explicit_witness_cols"]
        # the copy-0 control design: the two base words of weight 5 lift to harmful vectors
        r = _run(engines[tag], COPY0_DESIGN, ["--mode", "two-stage", "--max-weight", "5", "--threads", "2"], tmp_path / f"copy0_{tag}.json")
        for key in S2_KEYS:
            assert r["stage2"][key] == ctrl[eng]["stage2"][key], key
        assert r["stage2"]["accepted"] == r["stage2"]["harmful"] == [0, 0, 0, 0, 2, 0, 0] and r["d_ge_5"] is True and r["d_ge_6"] is False


def test_live_injected_faults_and_malformed_input(engines: dict[str, Path], tmp_path: Path) -> None:
    stored = _json(PHASE9 / "injected_fault_controls.json")["controls"]
    for kind in ("none", "K", "PK"):
        outs = []
        for tag in ("e1", "e2"):
            r = _run(engines[tag], MAIN_DESIGN, ["--mode", "two-stage", "--max-weight", "4", "--threads", "1", "--tamper-w4", "--tamper-slack", kind], tmp_path / f"inj_{kind}_{tag}.json")
            assert r["stage2"]["accepted"] == [0, 0, 0, 2, 0, 0, 0] and r["stage2"]["accepted_by_slack"][KIND_FIELD[kind]] == 2
            assert r["d_ge_5"] is False and r["explicit_witness_verified"] is False and r["tamper_slack"] == kind
            outs.append({k: r["stage2"][k] for k in S2_KEYS} | {"base_words": r["base_words"]})
        assert outs[0] == outs[1]
        assert outs[0] == {k: stored[f"main_inject_{kind}"]["engine1_mitm"]["stage2"][k] for k in S2_KEYS} | {"base_words": stored[f"main_inject_{kind}"]["base_words_by_weight"]}
    bad = tmp_path / "bad.json"
    bad.write_text('{"family": "uuv_rm2", "L": 13, "r": 5}\n', encoding="utf-8")
    worse = tmp_path / "worse.json"
    worse.write_text(json.dumps({**_json(MAIN_DESIGN), "points_P": [5, 5, 7], "copies_h_bits": "000"}), encoding="utf-8")
    not_uuv = tmp_path / "prm.json"
    not_uuv.write_text(json.dumps({"family": "punctured_rm", "L": 6, "r": 1, "s": 0, "points_P": [5]}), encoding="utf-8")
    cases = [
        (bad, ["--mode", "two-stage"]),
        (worse, ["--mode", "two-stage"]),
        (not_uuv, ["--mode", "two-stage"]),  # two-stage mode needs the (u | u+v) family
        (not_uuv, ["--mode", "base"]),  # the Phase 8 mode name is not accepted
        (MAIN_DESIGN, ["--mode", "two-stage", "--tamper-slack", "K"]),  # slack selection without a tamper weight
        (MAIN_DESIGN, ["--mode", "two-stage", "--tamper-w4", "--tamper-slack", "KK"]),
        (MAIN_DESIGN, ["--mode", "two-stage", "--max-weight", "8"]),
        (MAIN_DESIGN, ["--mode", "direct", "--max-weight", "4"]),  # 143 checks exceed the direct mode's 128-bit syndromes
    ]
    for tag in ("e1", "e2"):
        for path, args in cases:
            out = tmp_path / f"reject_{tag}.json"
            proc = subprocess.run([str(engines[tag]), "--design", str(path), *args, "--json-out", str(out)], capture_output=True, text=True)
            assert proc.returncode != 0 and "ERROR" in proc.stderr and not out.exists(), (tag, args)


# --- toy designs with independent counts


def _mon_row(L: int, mask: int) -> int:
    return sum(1 << x for x in range(1 << L) if (x & mask) == mask)


def _toy_direct_columns(design: dict) -> list[tuple[int, int]]:
    """(syndrome, label) of every kept column of a punctured-RM design, by plain elimination on integers."""
    L, r, P = design["L"], design["r"], design["points_P"]
    rows = [_mon_row(L, m) for m in range(1 << L) if bin(m).count("1") <= r]
    piv: dict[int, int] = {}
    for c in P:
        idx = next(i for i, v in enumerate(rows) if i not in piv.values() and (v >> c) & 1)
        piv[c] = idx
        rows = [v ^ rows[idx] if i != idx and (v >> c) & 1 else v for i, v in enumerate(rows)]
    g1 = [rows[piv[c]] for c in P]
    g0 = [v for i, v in enumerate(rows) if i not in piv.values()]
    kept = [x for x in range(1 << L) if x not in set(P)]
    return [(sum(((g >> x) & 1) << t for t, g in enumerate(g0)), sum(((g >> x) & 1) << t for t, g in enumerate(g1))) for x in kept]


def _dp_counts(columns: list[int], bits: int, anchors: set[int], top: int) -> tuple[list[int], list[int]]:
    """Zero-sum subsets by weight: all of them, and those whose first position is an anchor.

    ``tail[w][s]`` counts the w-subsets of the positions already processed (from the last one) with XOR s.
    """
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


# (u | u+v) on RM(2, 7) and RM(2, 7).  P is an orbit of nine points of C_9 : C_6 on GF(64) in the half x_6 = 0,
# punctured on copy 0, and the zero vector of the other half, punctured on copy 1.
TOY_GROUP = {"family": "uuv_rm2", "L": 7, "r": 2, "s": 0, "aut_field_bits": 6, "gf_poly": 0x43, "aut_mul_g": 6, "aut_frobenius": 1,
             "points_P": [1, 6, 11, 20, 26, 28, 31, 58, 59, 64], "copies_h_bits": "0000000001", "double_puncture_Q": []}
# The same parent with eight unstructured punctures and mixed copy bits; no group.
TOY_PLAIN = {"family": "uuv_rm2", "L": 7, "r": 2, "s": 0, "points_P": [18, 27, 63, 65, 69, 74, 77, 115], "copies_h_bits": "11101011", "double_puncture_Q": []}


def _canonical_order(design: dict, points: list[int]) -> tuple[list[int], set[int]]:
    """Positions (orbits by decreasing size, then least element; increasing inside an orbit) and anchor positions."""
    gen = _script("msd_phase9_designs")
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


def test_toy_direct_counts_match_independent_dynamic_programming(engines: dict[str, Path], tmp_path: Path) -> None:
    # RM(1, 6) punctured on one point: 63 columns, 6 checks, no group; every weight from 1 to 8 in direct mode
    toy = {"family": "punctured_rm", "L": 6, "r": 1, "s": 0, "points_P": [5]}
    path = tmp_path / "toy_rm.json"
    path.write_text(json.dumps(toy), encoding="utf-8")
    cols = _toy_direct_columns(toy)
    assert len(cols) == 63
    clean, _ = _dp_counts([s for s, _ in cols], 6, set(), 8)  # zero syndrome, any label
    harmless, _ = _dp_counts([s | (lab << 6) for s, lab in cols], 7, set(), 8)  # zero syndrome and zero label
    for tag in ("e1", "e2"):
        r = _run(engines[tag], path, ["--max-weight", "8", "--threads", "2", "--pass-bits", "1", "--count-all", "--check-moments"], tmp_path / f"toy_rm_{tag}.json")
        assert r["moments"]["passed"] is True and r["search"]["orbit_reduced"] is False and "stage2" not in r
        for w in range(1, 9):
            assert r[f"w{w}_accepted"] == clean[w], (tag, w)
            assert r[f"w{w}_harmful"] == clean[w] - harmless[w], (tag, w)
    assert clean[8] == 60544953 and clean[3] == 651 and harmless[3] == 0


def test_toy_two_stage_counts_match_the_direct_search_of_the_same_factory(engines: dict[str, Path], tmp_path: Path) -> None:
    """Ground truth for stage 2.  Without a declared group every base word is canonical, so the lifts with zero
    syndrome are all the kept-column vectors e with G_0 e = 0 of weight at most 7 (d(RM(2, 7)^perp) = 8 excludes a
    zero fold); the direct mode finds the same vectors by searching the factory itself."""
    plain_group = {k: v for k, v in TOY_GROUP.items() if k not in ("aut_field_bits", "gf_poly", "aut_mul_g", "aut_frobenius")}
    seen_kinds: dict[str, int] = {v: 0 for v in KIND_FIELD.values()}
    for name, toy, expect in (("plain", TOY_PLAIN, [0, 0, 0, 15, 560, 8662, 77712]), ("orbit", plain_group, [0, 0, 0, 126, 2154, 17814, 125994])):
        path = tmp_path / f"toy_{name}.json"
        path.write_text(json.dumps(toy), encoding="utf-8")
        n_p, n_base = len(toy["points_P"]), 128 - len(toy["points_P"])
        results = []
        for tag in ("e1", "e2"):
            two = _run(engines[tag], path, ["--mode", "two-stage", "--max-weight", "7", "--threads", "2"], tmp_path / f"two_{name}_{tag}.json")
            direct = _run(engines[tag], path, ["--mode", "direct", "--max-weight", "7", "--threads", "2", "--count-all"], tmp_path / f"dir_{name}_{tag}.json")
            st = two["stage2"]
            assert two["base"]["hypotheses_verified"] is True and two["base"]["bperp_distance"] == 8 and two["search"]["orbit_reduced"] is False
            assert st["canonical_words"] == two["base_words"]  # no group: every base word is lifted
            assert st["accepted"] == [direct[f"w{w}_accepted"] for w in range(1, 8)] == expect, (name, tag)
            assert st["harmful"] == [direct[f"w{w}_harmful"] for w in range(1, 8)] == expect, (name, tag)
            assert st["lifts"] == [st["canonical_words"][w - 1] * _lifts_per_word(n_p, n_base, w, 7 - w) for w in range(1, 8)]
            assert min(w for w in range(1, 8) if two["base_words"][w - 1]) == 4  # slack weight 3 is exercised
            assert sum(st["accepted_by_slack"].values()) == sum(expect) and two["d_ge_5"] is False
            results.append({k: st[k] for k in S2_KEYS} | {"base_words": two["base_words"]})
        assert results[0] == results[1]
        for kind, cnt in results[0]["accepted_by_slack"].items():
            seen_kinds[kind] += cnt
    # these two factories contain surviving lifts without slack and with one, two and three kept copies of P
    assert all(seen_kinds[k] > 0 for k in ("none", "one_P", "two_P", "three_P")) and seen_kinds["pair_K"] == seen_kinds["one_P_and_pair_K"] == 0


def test_toy_orbit_reduction_and_base_words_against_dynamic_programming(engines: dict[str, Path], tmp_path: Path) -> None:
    path = tmp_path / "toy_group.json"
    path.write_text(json.dumps(TOY_GROUP), encoding="utf-8")
    plain = tmp_path / "toy_group_plain.json"
    plain.write_text(json.dumps({k: v for k, v in TOY_GROUP.items() if k not in ("aut_field_bits", "gf_poly", "aut_mul_g", "aut_frobenius")}), encoding="utf-8")
    # base code by plain elimination: checks = functions of RM(2, 7) vanishing on P, on the 118 points outside P
    P = TOY_GROUP["points_P"]
    rows = [_mon_row(7, m) for m in range(128) if bin(m).count("1") <= 2]
    piv: dict[int, int] = {}
    for c in P:
        i0 = next(i for i, v in enumerate(rows) if i not in piv.values() and (v >> c) & 1)
        piv[c] = i0
        rows = [v ^ rows[i0] if i != i0 and (v >> c) & 1 else v for i, v in enumerate(rows)]
    checks = [v for i, v in enumerate(rows) if i not in piv.values()]
    base_pts = [x for x in range(128) if x not in set(P)]
    delta = len(checks)
    assert delta == 29 - len(P) == 19
    order, anchors = _canonical_order(TOY_GROUP, base_pts)
    syn = [sum(((h >> base_pts[j]) & 1) << t for t, h in enumerate(checks)) for j in order]
    total, canon = _dp_counts(syn, delta, anchors, 7)
    assert total[1:4] == [0, 0, 0] and total[4] == 210
    outs = []
    for tag in ("e1", "e2"):
        r = _run(engines[tag], path, ["--mode", "two-stage", "--max-weight", "7", "--threads", "2"], tmp_path / f"grp_{tag}.json")
        q = _run(engines[tag], plain, ["--mode", "two-stage", "--max-weight", "7", "--threads", "2"], tmp_path / f"grp_plain_{tag}.json")
        assert r["base"]["aut_group_verified"] is True and r["base"]["aut_group_order"] == 54 and r["base"]["orbits"] == len(anchors)
        # stage 1 against the independent count: all words for weights 1..4, canonical words from weight 5 on
        assert r["base_words"] == [total[w] if w <= 4 else canon[w] for w in range(1, 8)], tag
        assert q["base_words"] == total[1:8], tag
        # stage 2 lifts canonical words only (for weight 4: those among all words)
        assert r["stage2"]["canonical_words"] == canon[1:8], tag
        # orbit reduction: a weight has no surviving lift over canonical words exactly when it has none at all,
        # and each orbit of surviving lifts (at most 54 of them) contains one over a canonical word
        acc_c, acc_all = r["stage2"]["accepted"], q["stage2"]["accepted"]
        assert acc_all == [0, 0, 0, 126, 2154, 17814, 125994]
        for w in range(7):
            assert (acc_c[w] == 0) == (acc_all[w] == 0) and acc_c[w] <= acc_all[w] <= 54 * acc_c[w], (tag, w)
        outs.append({k: r["stage2"][k] for k in S2_KEYS} | {"base_words": r["base_words"]})
    assert outs[0] == outs[1] and outs[0]["accepted"] == [0, 0, 0, 12, 134, 1243, 9767]


# ----------------------------------------------------------------------------- thread start failure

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
    two = ["--mode", "two-stage"]
    cases = [
        ("mitm", ENGINE1_SRC, "mitm_pass_worker", [*two, "--max-weight", "7"]),
        ("mitm", ENGINE1_SRC, "mitm_moment_worker", [*two, "--max-weight", "4", "--check-moments"]),
        ("hash", ENGINE2_SRC, "hash_pass_worker", [*two, "--max-weight", "7"]),
        ("hash", ENGINE2_SRC, "hash_moment_worker", [*two, "--max-weight", "4", "--check-moments"]),
    ]
    built: dict[str, Path] = {}
    for tag, src, symbol, args in cases:
        if tag not in built:
            built[tag] = tmp_path / f"{tag}_nopie"
            subprocess.run(["cc", "-std=c11", "-O2", "-fno-inline", "-no-pie", "-pthread", str(src), "-o", str(built[tag])], check=True)
        exe = built[tag]
        addr = _symbol_address(exe, symbol)
        base_cmd = ["nice", "-n", "10", str(exe), "--design", str(toy), *args, "--threads", "2"]
        ok_json = tmp_path / f"{tag}_{symbol}_ok.json"
        ok = subprocess.run([*base_cmd, "--json-out", str(ok_json)], capture_output=True, text=True, check=False)
        assert ok.returncode == 0, ok.stderr
        good = _json(ok_json)
        assert good["stage2"]["accepted"][3] == 12 and (symbol.endswith("pass_worker") is good["search"]["anchored_ran"])
        for fail_after in ("0", "1"):  # the first start fails; the first succeeds and the second fails
            fail_json = tmp_path / f"{tag}_{symbol}_fail{fail_after}.json"
            env = dict(os.environ, LD_PRELOAD=str(shim_so), FAIL_WORKER_ADDR=addr, FAIL_AFTER=fail_after)
            bad = subprocess.run([*base_cmd, "--json-out", str(fail_json)], env=env, capture_output=True, text=True, check=False)
            assert bad.returncode != 0, f"{symbol}: exit status 0 although pthread_create returned EAGAIN"
            assert not fail_json.exists(), f"{symbol}: a result file was written although a worker did not start"
            assert f"pthread_create failed for {symbol}" in bad.stderr and "d_ge_" not in bad.stdout


# ----------------------------------------------------------------------------- note, reproduction, hygiene


def _reproduction_lines() -> list[str]:
    assert NOTE.is_file() and NOTE.read_bytes()[:5] == b"%PDF-"
    text = _script("render_msd_phase9_note").render_note()
    block = text.split("## 8. Reproduction", 1)[1].split("```bash\n", 1)[1].split("```", 1)[0]
    assert "..." not in block
    return [ln for ln in block.splitlines() if ln.strip()]


def test_note_matches_renderer() -> None:
    proc = subprocess.run([sys.executable, str(ROOT / "scripts" / "render_msd_phase9_note.py"), "--check"], capture_output=True, text=True)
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
    # Run the cheapest replay line exactly as written (from the repository root), then remove its output folder.
    cheap = [ln for ln in lines if "--only" in ln]
    assert len(cheap) == 1 and "--replay dist/msd_phase9_replay" in cheap[0]
    full = [ln for ln in lines if "--replay" in ln and "--only" not in ln]
    assert len(full) == 1 and full[0].split()[-1] == cheap[0].split()[cheap[0].split().index("--replay") + 1]
    before = {p: p.read_bytes() for p in sorted(PHASE9.rglob("*")) if p.is_file()}
    dist_existed = (ROOT / "dist").exists()
    try:
        proc = subprocess.run([sys.executable, *cheap[0].split()[3:]], cwd=ROOT, capture_output=True, text=True)
        assert proc.returncode == 0, proc.stderr + proc.stdout
        assert "matches the stored results" in proc.stdout
        replay = ROOT / "dist" / "msd_phase9_replay"
        assert sorted(_json(replay / "injected_fault_controls.json")["controls"]) == ["main_inject_K", "main_inject_PK"]
        assert sorted(_json(replay / "control_designs.json")["controls"]) == ["ctrl_copy0_w5"]
    finally:
        shutil.rmtree(ROOT / "dist" / "msd_phase9_replay", ignore_errors=True)
        if not dist_existed and (ROOT / "dist").exists() and not any((ROOT / "dist").iterdir()):
            (ROOT / "dist").rmdir()
    assert {p: p.read_bytes() for p in sorted(PHASE9.rglob("*")) if p.is_file()} == before  # the replay leaves data/ untouched


def test_phase9_files_have_no_host_paths_or_attribution() -> None:
    files = [
        Path(__file__),
        NOTE,
        *sorted((ROOT / "scripts").glob("msd_phase9_*")),
        ROOT / "scripts" / "render_msd_phase9_note.py",
        *sorted(p for p in PHASE9.rglob("*") if p.is_file()),
    ]
    assert len(files) >= 20 and all(f.exists() for f in files)
    coded = ("pynhqr", "naguebcvp", "bcranv", "trzvav", "tcg", "bchf", "fbaarg", "snoyr", "unvxh", "zlgubf", "pb-nhguberq-ol", "trarengrq jvgu",
             "arba", "pbqrk", "pbcvybg", "nagvtenivgl", "nv-trarengrq", "yyz", "nffvfgnag", "nhqvgbe", "nhqvgrq ol", "zbqry")
    words = [codecs.decode(w, "rot13") for w in coded]
    pat = re.compile(r"\b(" + "|".join(re.escape(w) for w in words) + r")\b", re.IGNORECASE)
    hosts = re.compile("/" + "Users" + "/|/" + "home" + "/|/" + "tmp" + "/|/" + "root" + "/|/" + "private" + "/|/" + "var/folders")
    for f in files:
        text = f.read_text(encoding="utf-8", errors="replace")
        assert not hosts.search(text), f"host path in {f.name}"
        hit = pat.search(text)
        assert not hit, f"{f.name}: {hit.group(0) if hit else ''}"
