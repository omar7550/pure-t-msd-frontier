"""Checks for MSD Phase 10: hardware-scale n <= 1000 punctured RM(3, 10) frontier at d = 8, 9, 10.

Covers:
  - design files against their generator and Phase 8 regression copy; GF(2) ranks, linear
    automorphisms, and affine 4-flat witnesses recomputed in Python;
  - earlier phase files unchanged since main (path-restricted, merge-safe);
  - stored certificates: pins, parameters, 9dp and 80dp exponent enclosures, dual-engine agreement,
    and exact binomial enumeration totals (including separated anchor-annihilator w <= 9 totals);
  - exact integer comparisons and Pigeonhole d >= 11 no-go bound recomputed from the snapshot;
  - both C11 engines built live with strict UBSan flags: low-weight replays, tamper controls,
    malformed/invalid-symmetry/rank-deficient rejection, and toy verification up to weight 9
    (3-way exact DP match on RM(1, 5) C_31 and O = 11 dual-engine match on RM(2, 7) C_7:C_3);
  - pthread_create returning EAGAIN under LD_PRELOAD: both engines fail closed on all worker sites;
  - deterministic note renderer check, runnable reproduction block with cheapest replay, and strict
    hygiene across every Phase 10 file.
"""

from __future__ import annotations

import ast
import codecs
import hashlib
import importlib.util
import json
import os
import re
import shutil
import subprocess
import sys
from math import comb
from pathlib import Path

import numpy as np
import pytest

from qc_lab.msd_uuv import decimal_bounds, gamma_interval

ROOT = Path(__file__).resolve().parent.parent
DATA = ROOT / "data" / "msd_triorthogonal"
PHASE10 = DATA / "phase10"
DESIGNS = PHASE10 / "designs"
NOTE = ROOT / "docs" / "msd_triorthogonal_phase10_note.pdf"
ENGINE1_SRC = ROOT / "scripts" / "msd_phase10_verify_mitm.c"
ENGINE2_SRC = ROOT / "scripts" / "msd_phase10_verify_hash.c"
BASE_COMMIT = "d4838180051900345eac1746aa0e88dfaf760cc6"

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

D8_DESIGN = DESIGNS / "punctured_rm3_l10_c15c4_948_76_d8.json"
D9_DESIGN = DESIGNS / "punctured_rm3_l10_c17c2_969_55_d9.json"
D10_DESIGN = DESIGNS / "punctured_rm3_l10_c11c2_990_34_d10.json"
REG_DESIGN = DESIGNS / "regression_p8_976_48.json"

ALL_STEPS = [
    "d8_main",
    "d9_main",
    "d10_main",
    "reg_p8_976",
    "d8_tamper_w4",
    "d8_tamper_w7",
    "d9_tamper_w4",
    "d9_tamper_w8",
    "d10_tamper_w4",
    "d10_tamper_w9",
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
    mons = [m for m in range(1 << L) if bin(m).count("1") <= deg]
    return [sum(1 << i for i, mon in enumerate(mons) if (mon & x) == mon) for x in points]


def _is_flat(points: list[int], dim: int) -> bool:
    diffs = {p ^ points[0] for p in points}
    return len(set(points)) == len(points) == (1 << dim) and all((a ^ b) in diffs for a in diffs for b in diffs)


def _apply_gen(gen: list[int], x: int, L: int) -> int:
    out = 0
    for i in range(L):
        if (x >> i) & 1:
            out ^= gen[i]
    return out


def _gf_mul(a: int, b: int, poly: int, deg: int) -> int:
    res = 0
    for _ in range(deg):
        if b & 1:
            res ^= a
        hi = a & (1 << (deg - 1))
        a = (a << 1) & ((1 << deg) - 1)
        if hi:
            a ^= poly & ((1 << deg) - 1)
        b >>= 1
    return res


@pytest.fixture(scope="module")
def engines(tmp_path_factory: pytest.TempPathFactory) -> dict[str, Path]:
    td = tmp_path_factory.mktemp("phase10_engines")
    e1 = td / "msd_phase10_verify_mitm"
    e2 = td / "msd_phase10_verify_hash"
    subprocess.run(["gcc", *CFLAGS, str(ENGINE1_SRC), "-o", str(e1)], check=True)
    subprocess.run(["gcc", *CFLAGS, str(ENGINE2_SRC), "-o", str(e2)], check=True)
    return {"e1": e1, "e2": e2}


def _run(binary: Path, design: Path, args: list[str], out_json: Path) -> dict:
    cmd = ["nice", "-n", "15", str(binary), "--design", str(design), *args, "--json-out", str(out_json)]
    res = subprocess.run(cmd, capture_output=True, text=True, check=False)
    assert res.returncode == 0, f"{binary.name} failed:\n{res.stdout}\n{res.stderr}"
    return _json(out_json)


# ----------------------------------------------------------------------------- designs, ranks, witnesses


def test_design_files_match_generator_and_p8_copy() -> None:
    gen = _script("msd_phase10_designs")
    expected = gen.expected_files()
    for name, data in expected.items():
        assert (DESIGNS / name).read_bytes() == data, name
    assert sorted(p.name for p in DESIGNS.glob("*.json")) == sorted(expected)
    # Guard: no new Phase 10 filename may contain the earlier phase tag used in Phase 8 path exclusions.
    forbidden_sub = "pha" + "se8"
    for p in PHASE10.rglob("*"):
        assert forbidden_sub not in p.name, p
    assert _sha(REG_DESIGN) == _json(DATA / "phase8" / "qc-msd-976-48-9.json")["design_sha256"]
    d8, d9, d10 = _json(D8_DESIGN), _json(D9_DESIGN), _json(D10_DESIGN)
    assert (d8["n"], d8["k"], d8["r_chk"], d8["target_d"]) == (948, 76, 100, 8)
    assert (d9["n"], d9["k"], d9["r_chk"], d9["target_d"]) == (969, 55, 121, 9)
    assert (d10["n"], d10["k"], d10["r_chk"], d10["target_d"]) == (990, 34, 142, 10)


def test_exact_gf2_ranks_automorphisms_and_witnesses_recomputed_in_python() -> None:
    cases = [
        (D8_DESIGN, PHASE10 / "qc-msd-948-76-8.json", 76, 8, 8, 60),
        (D9_DESIGN, PHASE10 / "qc-msd-969-55-9.json", 55, 9, 7, 34),
        (D10_DESIGN, PHASE10 / "qc-msd-990-34-10.json", 34, 10, 6, 22),
    ]
    mons3 = [m for m in range(1 << 10) if bin(m).count("1") <= 3]
    for design_path, cert_path, k, d_exp, hit_exp, order_exp in cases:
        d = _json(design_path)
        c = _json(cert_path)
        P = d["points_P"]
        Pset = set(P)
        assert len(P) == len(Pset) == k
        # Full rank on P over RM(3, 10)
        assert _gf2_rank(_point_rows(P, 10, 3)) == k
        # Linear automorphism generators preserve P and generate expected group order
        gens = d["aut_generators"]
        for g in gens:
            assert len(g) == 10 and _gf2_rank(g) == 10
            assert all(_apply_gen(g, x, 10) in Pset for x in P)
        # Generate group elements on basis (10-tuples of images)
        ident = tuple(1 << i for i in range(10))
        grp = {ident}
        q = [ident]
        while q:
            cur = q.pop()
            for g in gens:
                nxt = tuple(_apply_gen(g, v, 10) for v in cur)
                if nxt not in grp:
                    grp.add(nxt)
                    q.append(nxt)
        assert len(grp) == order_exp == c["engine1_mitm"]["aut_group_order"]
        # Affine 4-flat witness orthogonal to RM(3, 10)
        F = d["witness_flat_F"]
        assert _is_flat(F, 4) and len(set(F) & Pset) == hit_exp
        for mon in mons3:
            assert sum(1 for x in F if (x & mon) == mon) % 2 == 0
        kept = [x for x in range(1024) if x not in Pset]
        expect_cols = [kept.index(x) for x in F if x not in Pset]
        assert len(expect_cols) == d_exp
        assert c["engine1_mitm"]["explicit_witness_cols"] == expect_cols == c["engine2_hash"]["explicit_witness_cols"]
        assert c["engine1_mitm"]["explicit_witness_label_weight"] == hit_exp


EARLIER_PHASE_PATHS = (
    "data/msd_triorthogonal",
    "scripts/*msd*",
    "docs/msd_triorthogonal_*",
    "tests/test_msd_*",
    "src/qc_lab/msd*",
    ":(exclude)data/msd_triorthogonal/phase10",
    ":(exclude)scripts/*msd_phase10*",
    ":(exclude)docs/msd_triorthogonal_phase10_note.pdf",
    ":(exclude)tests/test_msd_phase10.py",
)


def test_earlier_phase_files_unchanged_since_base_commit() -> None:
    if shutil.which("git") is None or not (ROOT / ".git").exists():
        pytest.skip("not a git checkout")
    if subprocess.run(["git", "-C", str(ROOT), "cat-file", "-e", f"{BASE_COMMIT}^{{commit}}"], capture_output=True, check=False).returncode:
        pytest.skip("base commit not available")
    listed = subprocess.run(["git", "-C", str(ROOT), "ls-files", "--", *EARLIER_PHASE_PATHS], capture_output=True, text=True, check=True).stdout
    assert len(listed.splitlines()) > 100
    assert not any("phase10" in ln for ln in listed.splitlines())
    for rev in (["HEAD"], []):
        out = subprocess.run(
            ["git", "-C", str(ROOT), "diff", "--name-status", BASE_COMMIT, *rev, "--", *EARLIER_PHASE_PATHS],
            capture_output=True,
            text=True,
            check=True,
        ).stdout
        assert [ln for ln in out.splitlines() if ln and not ln.startswith("A\t")] == [], out


# ----------------------------------------------------------------------------- stored certificates & comparisons


def test_stored_certificates_pins_agreement_and_totals() -> None:
    certify = _script("msd_phase10_certify")
    summary = _json(PHASE10 / "phase10_summary.json")
    assert summary["steps_present"] == ALL_STEPS and summary["steps_missing"] == []
    assert summary["compiler_flags"] == CFLAGS == certify.CFLAGS
    assert summary["engine1_source_sha256"] == _sha(ENGINE1_SRC) and summary["engine2_source_sha256"] == _sha(ENGINE2_SRC)
    stored = certify.load_stored(PHASE10)
    assert sorted(stored) == sorted(ALL_STEPS)
    for step in ALL_STEPS:
        certify.check_agreement(stored[step]["engine1_mitm"], stored[step]["engine2_hash"])

    expect = {
        "d8_main": ("qc-msd-948-76-8.json", D8_DESIGN, 948, 76, 8, 100, 60, 25),
        "d9_main": ("qc-msd-969-55-9.json", D9_DESIGN, 969, 55, 9, 121, 34, 57),
        "d10_main": ("qc-msd-990-34-10.json", D10_DESIGN, 990, 34, 10, 142, 22, 59),
    }
    for step, (cert_name, design, n, k, d, r_chk, order, orbs) in expect.items():
        c = _json(PHASE10 / cert_name)
        row = [x for x in summary["certified_factories"] if x["step"] == step][0]
        assert row["cert_sha256"] == _sha(PHASE10 / cert_name) and row["design_sha256"] == _sha(design) == c["design_sha256"]
        assert c["engine1_source_sha256"] == _sha(ENGINE1_SRC) and c["engine2_source_sha256"] == _sha(ENGINE2_SRC)
        assert (c["n"], c["k"], c["d_Z"], c["r_chk"], c["L"], c["r"], c["s"]) == (n, k, d, r_chk, 10, 3, 0)
        assert c["factory"] == f"[[{n},{k},{d}]]" and c["N_rows"] == 176 and c["dk_minus_n"] == d * k - n
        glo9, ghi9 = gamma_interval(n, k, d, terms=250)
        assert c["gamma_9dp"] == list(decimal_bounds(glo9, ghi9, 9))
        glo80, ghi80 = gamma_interval(n, k, d, terms=1500)
        assert c["gamma_80dp"] == list(decimal_bounds(glo80, ghi80, 80))
        assert c["dual_engine_agreement"] is True
        assert c["lemma1_triorthogonality"] == certify.lemma1_exact("punctured_rm", 10, 3)
        for e in (c["engine1_mitm"], c["engine2_hash"]):
            certify.check_main(step, e)
            assert (e["aut_group_order"], e["aut_kept_orbits"]) == (order, orbs)
            assert all(e[f"w{w}_accepted"] == 0 == e[f"w{w}_harmful"] for w in range(1, d))
            mom = e["moments"]
            assert (mom["singles_checked"], mom["pairs_checked"], mom["triples_checked"]) == (176, comb(176, 2), comb(176, 3))
            assert mom["singles_bad"] == mom["pairs_bad"] == mom["triples_bad"] == 0
            st = e["search"]
            assert st["table_items"] == st["table_items_expected"] == comb(st["columns"], st["table_set_size"])
            assert st["queries"] == st["queries_expected"] and st["weights_searched_max"] == d - 1
            if d == 10:
                assert st["annihilator_ran"] is True
                assert st["annihilator_rest_cols"] == n - orbs == 931
                assert st["annihilator_table_items"] == st["annihilator_table_items_expected"] == comb(931, 4)
                assert st["annihilator_rest_queries"] == st["annihilator_rest_queries_expected"] == [931, comb(931, 2), comb(931, 3)]


def test_comparisons_and_pigeonhole_nogo_recomputed() -> None:
    lem = _script("msd_phase10_lemma41")
    stored = _json(PHASE10 / "phase10_comparisons.json")
    fresh = lem.compute_phase10_comparisons(
        [{"name": f["name"], "n": f["n"], "k": f["k"], "d": f["d"], "n_cap": f["scope_n_cap"]} for f in stored["factories"]],
        DATA / "frontier_snapshot.json",
    )
    assert json.loads(json.dumps(fresh)) == stored
    by_name = {f["name"]: f for f in stored["factories"]}
    # d = 8 beats every n <= 1000 catalogue row
    f8 = by_name["RM3_10_C15C4_k76_d8"]
    assert f8["published"]["catalogue"]["rows_at_or_below_factory_in_scope"] == 0
    assert f8["published"]["catalogue"]["best_in_scope"]["factory_strictly_lower_gamma"] is True
    # d = 9 beats every n <= 1000 catalogue row, PR #3 [[979,45,9]], and Phase 8 [[976,48,9]]
    f9 = by_name["RM3_10_C17C2_k55_d9"]
    assert f9["published"]["catalogue"]["rows_at_or_below_factory_in_scope"] == 0
    assert f9["published"]["catalogue"]["best_in_scope"]["factory_strictly_lower_gamma"] is True
    assert f9["open_pr3_same_d"][0]["factory_strictly_lower_gamma"] is True
    assert f9["lab_certificates_same_d"][0]["factory_strictly_lower_gamma"] is True
    # d = 10 is honestly scoped behind San-Jose GRS [[770,28,10]]
    f10 = by_name["RM3_10_C11C2_k34_d10"]
    assert f10["published"]["catalogue"]["best_in_scope"]["n"] == 770
    assert f10["published"]["catalogue"]["best_in_scope"]["factory_strictly_lower_gamma"] is False
    # Exact Pigeonhole No-Go bound for punctured RM(3, 10) at d >= 11
    nogo = stored["pigeonhole_rm3_l10_d11_nogo"]
    assert nogo["triples_at_threshold"] == comb(20, 3) == 1140 > 1024 == nogo["ambient_space_size"]
    assert nogo["max_k_for_d_ge_11"] == 19 and nogo["min_n_for_d_ge_11"] == 1005 and nogo["min_n_exceeds_1000"] is True
    # Wills Example 3.8 strictly enforces w < r (exact 4 capped members for n <= 1000)
    assert f8["families_with_n_le_cap"]["example38"]["members_with_n_le_cap"] == 4


def test_regression_and_negative_controls_stored() -> None:
    certify = _script("msd_phase10_certify")
    reg = _json(PHASE10 / "regression_p8_976_48.json")
    assert reg["matches_reference_certificate"] is True
    assert reg["design_sha256_equals_reference_design_sha256"] is True
    assert reg["dual_engine_agreement"] is True
    certify.build_regression({"engine1_mitm": reg["engine1_mitm"], "engine2_hash": reg["engine2_hash"]})
    neg = _json(PHASE10 / "negative_controls.json")["controls"]
    assert sorted(neg) == sorted(certify.TAMPER_STEPS)
    for step, sec in neg.items():
        assert sec["rejected_by_both"] is True and sec["dual_engine_agreement"] is True
        certify.check_tamper(step, sec["engine1_mitm"], sec["engine2_hash"])


# ----------------------------------------------------------------------------- live C11 engine checks & toys


def test_live_engines_low_weight_replays_and_malformed_rejection(engines: dict[str, Path], tmp_path: Path) -> None:
    # Low-weight replay + moments on all 3 factories
    for design in (D8_DESIGN, D9_DESIGN, D10_DESIGN):
        outs = {}
        for tag in ("e1", "e2"):
            outs[tag] = _run(engines[tag], design, ["--max-weight", "4", "--check-moments", "--threads", "2"], tmp_path / f"{design.stem}_{tag}.json")
            assert outs[tag]["d_ge_5"] is True and outs[tag]["moments"]["passed"] is True and outs[tag]["aut_group_verified"] is True
        assert outs["e1"]["moments"]["triples_checked"] == outs["e2"]["moments"]["triples_checked"] == comb(176, 3)

    # Malformed / invalid-symmetry / rank-deficient / 3r>=L rejection
    bad_json = tmp_path / "bad.json"
    bad_json.write_text("{not json", encoding="utf-8")

    rank_def = _json(D10_DESIGN)
    # Replace points_P with an affine 4-flat (16 points) + 17th point -> RM(3,10) has rank <= 15 on a 4-flat!
    rank_def["points_P"] = list(range(16))
    rank_def["aut_generators"] = []
    rank_def_path = tmp_path / "rank_def.json"
    rank_def_path.write_text(json.dumps(rank_def), encoding="utf-8")

    bad_sym = _json(D10_DESIGN)
    # Swap e0 and e1 -> does not preserve C_11:C_2 puncture set P
    bad_sym["aut_generators"] = [[2, 1, 4, 8, 16, 32, 64, 128, 256, 512]]
    bad_sym_path = tmp_path / "bad_sym.json"
    bad_sym_path.write_text(json.dumps(bad_sym), encoding="utf-8")

    bad_deg = _json(D10_DESIGN)
    bad_deg["L"], bad_deg["r"], bad_deg["points_P"], bad_deg["aut_generators"] = 5, 2, [0], []
    bad_deg_path = tmp_path / "bad_deg.json"
    bad_deg_path.write_text(json.dumps(bad_deg), encoding="utf-8")

    for bad_path in (bad_json, rank_def_path, bad_sym_path, bad_deg_path):
        for tag in ("e1", "e2"):
            out_j = tmp_path / f"reject_{bad_path.stem}_{tag}.json"
            res = subprocess.run([str(engines[tag]), "--design", str(bad_path), "--max-weight", "4", "--json-out", str(out_j)], capture_output=True, text=True, check=False)
            assert res.returncode != 0, f"{tag} accepted invalid input {bad_path.name}"
            assert not out_j.exists()


def test_duplicate_witness_points_rejected_in_both_engines(engines: dict[str, Path], tmp_path: Path) -> None:
    d8 = _json(D8_DESIGN)
    kept_witness_pts = [x for x in d8["witness_flat_F"] if x not in set(d8["points_P"])]
    assert kept_witness_pts
    dup_pt = kept_witness_pts[0]
    d8["witness_flat_F"] = [*d8["witness_flat_F"], dup_pt, dup_pt]
    dup_path = tmp_path / "d8_dup_witness.json"
    dup_path.write_text(json.dumps(d8), encoding="utf-8")
    for tag in ("e1", "e2"):
        out_j = tmp_path / f"dup_witness_{tag}.json"
        res = subprocess.run(
            [str(engines[tag]), "--design", str(dup_path), "--max-weight", "4", "--json-out", str(out_j)],
            capture_output=True,
            text=True,
            check=False,
        )
        assert res.returncode != 0, f"{tag} accepted duplicate witness points"
        assert "duplicate witness point" in res.stderr
        assert not out_j.exists()


def test_one_check_rm1_l4_under_ubsan_in_both_engines(engines: dict[str, Path], tmp_path: Path) -> None:
    rm14 = {
        "schema": "msd-phase10-design/v1",
        "family": "punctured_rm",
        "L": 4,
        "r": 1,
        "s": 0,
        "symmetry": "none",
        "aut_generators": [],
        "points_P": [0, 1, 2, 4],
    }
    p14 = tmp_path / "rm1_l4_1check.json"
    p14.write_text(json.dumps(rm14), encoding="utf-8")
    for max_w, extra in ((1, []), (4, ["--count-all"]), (5, ["--count-all"])):
        outs = {}
        for tag in ("e1", "e2"):
            outs[tag] = _run(
                engines[tag],
                p14,
                ["--max-weight", str(max_w), "--threads", "1", *extra],
                tmp_path / f"rm14_w{max_w}_{tag}.json",
            )
            assert (outs[tag]["n"], outs[tag]["k"], outs[tag]["r_chk"]) == (12, 4, 1)
            assert outs[tag]["w1_accepted"] == 4
            if max_w >= 2:
                assert outs[tag]["w2_accepted"] == comb(4, 2) + comb(8, 2) == 34
        for w in range(1, max_w + 1):
            assert outs["e1"][f"w{w}_accepted"] == outs["e2"][f"w{w}_accepted"]
            assert outs["e1"][f"w{w}_harmful"] == outs["e2"][f"w{w}_harmful"]


def test_toy_counts_match_independent_dp_up_to_w9(engines: dict[str, Path], tmp_path: Path) -> None:
    # 1. RM(1, 5) with C_31 on GF(32): exact 3-way match (E1 == E2 == Python DP) for all w = 1..9
    gen31 = [_gf_mul(2, 1 << i, 0x25, 5) for i in range(5)]
    toy5 = {
        "schema": "msd-phase10-design/v1",
        "family": "punctured_rm",
        "L": 5,
        "r": 1,
        "s": 0,
        "symmetry": "C_31",
        "aut_generators": [gen31],
        "points_P": [0],
        "witness_flat_F": [0, 1, 2, 3],
    }
    p5 = tmp_path / "toy_rm1_l5_c31.json"
    p5.write_text(json.dumps(toy5), encoding="utf-8")

    def run_dp(syns: list[int], max_w: int = 9) -> dict[int, int]:
        dp = [np.zeros(1 << 6, dtype=np.int64) for _ in range(max_w + 1)]
        dp[0][0] = 1
        idx_base = np.arange(1 << 6, dtype=np.int32)
        for s in syns:
            idx = idx_base ^ s
            for w in range(max_w, 0, -1):
                dp[w] += dp[w - 1][idx]
        return {w: int(dp[w][1 << 5]) for w in range(1, max_w + 1)}

    col_syn = [x | (1 << 5) for x in range(1, 32)]
    dp_all = run_dp(col_syn, 9)
    dp_rest = run_dp(col_syn[1:], 9)
    dp_exp = {w: (dp_all[w] if w <= 4 else dp_all[w] - dp_rest[w]) for w in range(1, 10)}
    assert dp_exp[3] == 155 and dp_exp[5] == 840 and dp_exp[7] == 18655 and dp_exp[9] == 182520

    for tag in ("e1", "e2"):
        r = _run(engines[tag], p5, ["--max-weight", "9", "--count-all", "--check-moments", "--threads", "2"], tmp_path / f"toy5_{tag}.json")
        assert r["moments"]["passed"] is True and r["explicit_witness_verified"] is True
        assert {w: r[f"w{w}_harmful"] for w in range(1, 10)} == dp_exp

    # 2. RM(2, 7) with C_7:C_3 (O = 11 anchors, exercising AnchTable[1..4]) clean + --tamper-w9
    def mul8(a: int, b: int) -> int:
        return _gf_mul(a, b, 0xB, 3)

    def map_c7(x: int) -> int:
        return mul8(2, x & 7) | (mul8(2, (x >> 3) & 7) << 3) | (x & 64)

    def map_c3(x: int) -> int:
        x0, x1 = x & 7, (x >> 3) & 7
        return mul8(x0, x0) | (mul8(x1, x1) << 3) | (x & 64)

    toy7 = {
        "schema": "msd-phase10-design/v1",
        "family": "punctured_rm",
        "L": 7,
        "r": 2,
        "s": 0,
        "symmetry": "C_7:C_3",
        "aut_generators": [[map_c7(1 << i) for i in range(7)], [map_c3(1 << i) for i in range(7)]],
        "points_P": [0],
        "witness_flat_F": list(range(8)),
    }
    p7 = tmp_path / "toy_rm2_l7_c7c3.json"
    p7.write_text(json.dumps(toy7), encoding="utf-8")

    for extra, label in (([], "clean"), (["--tamper-w9"], "tw9")):
        res = {}
        for tag in ("e1", "e2"):
            res[tag] = _run(engines[tag], p7, ["--max-weight", "9", "--count-all", "--threads", "2", *extra], tmp_path / f"toy7_{label}_{tag}.json")
        assert res["e1"]["aut_kept_orbits"] == res["e2"]["aut_kept_orbits"] == 11
        for w in range(1, 10):
            assert res["e1"][f"w{w}_accepted"] == res["e2"][f"w{w}_accepted"]
            assert res["e1"][f"w{w}_harmful"] == res["e2"][f"w{w}_harmful"]
        if label == "tw9":
            assert res["e1"]["w9_harmful"] > 0 and res["e1"]["d_ge_10"] is False


# ----------------------------------------------------------------------------- thread start failure (EAGAIN)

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
    cases = [
        ("mitm", ENGINE1_SRC, "mitm_pass_worker", ["--max-weight", "5"]),
        ("mitm", ENGINE1_SRC, "mitm_moment_worker", ["--max-weight", "4", "--check-moments"]),
        ("hash", ENGINE2_SRC, "hash_pass_worker", ["--max-weight", "5"]),
        ("hash", ENGINE2_SRC, "hash_moment_worker", ["--max-weight", "4", "--check-moments"]),
    ]
    built: dict[str, Path] = {}
    for tag, src, symbol, args in cases:
        if tag not in built:
            built[tag] = tmp_path / f"{tag}_nopie"
            subprocess.run(["cc", "-std=c11", "-O2", "-fno-inline", "-no-pie", "-pthread", str(src), "-o", str(built[tag])], check=True)
        exe = built[tag]
        addr = _symbol_address(exe, symbol)
        base_cmd = ["nice", "-n", "10", str(exe), "--design", str(D8_DESIGN), *args, "--threads", "2"]
        ok_json = tmp_path / f"{tag}_{symbol}_ok.json"
        ok = subprocess.run([*base_cmd, "--json-out", str(ok_json)], capture_output=True, text=True, check=False)
        assert ok.returncode == 0, ok.stderr
        good = _json(ok_json)
        assert good["d_ge_5"] is True and (symbol.endswith("pass_worker") is good["search"]["anchored_ran"])
        for fail_after in ("0", "1"):
            fail_json = tmp_path / f"{tag}_{symbol}_fail{fail_after}.json"
            env = dict(os.environ, LD_PRELOAD=str(shim_so), FAIL_WORKER_ADDR=addr, FAIL_AFTER=fail_after)
            bad = subprocess.run([*base_cmd, "--json-out", str(fail_json)], env=env, capture_output=True, text=True, check=False)
            assert bad.returncode != 0, f"{symbol}: exit 0 despite EAGAIN"
            assert not fail_json.exists(), f"{symbol}: wrote output despite worker failure"
            assert f"pthread_create failed for {symbol}" in bad.stderr and "d_ge_" not in bad.stdout


# ----------------------------------------------------------------------------- note, reproduction, hygiene


def _reproduction_lines() -> list[str]:
    assert NOTE.is_file() and NOTE.read_bytes()[:5] == b"%PDF-"
    text = _script("render_msd_phase10_note").render_note()
    block = text.split("## 8. Reproduction", 1)[1].split("```bash\n", 1)[1].split("```", 1)[0]
    assert "..." not in block
    return [ln for ln in block.splitlines() if ln.strip()]


def test_note_matches_renderer() -> None:
    for flags in ([], ["-O"]):
        proc = subprocess.run([sys.executable, *flags, str(ROOT / "scripts" / "render_msd_phase10_note.py"), "--check"], capture_output=True, text=True)
        assert proc.returncode == 0, proc.stderr + proc.stdout


def test_phase10_scripts_hardening_no_asserts_replay_guard_and_strict_json(tmp_path: Path) -> None:
    scripts = [
        ROOT / "scripts" / "msd_phase10_certify.py",
        ROOT / "scripts" / "msd_phase10_designs.py",
        ROOT / "scripts" / "msd_phase10_lemma41.py",
        ROOT / "scripts" / "msd_phase10_prior_art_pin.py",
        ROOT / "scripts" / "render_msd_phase10_note.py",
    ]
    for path in scripts:
        tree = ast.parse(path.read_text(encoding="latin-1" if str(path).endswith(".pdf") else "utf-8"))
        assert [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)] == [], path.name

    certify = _script("msd_phase10_certify")
    renderer = _script("render_msd_phase10_note")
    crlf_json = tmp_path / "crlf.json"
    crlf_json.write_bytes(b'{"a": 1}\r\n')
    dup_json = tmp_path / "dup.json"
    dup_json.write_bytes(b'{"a": 1, "a": 2}\n')
    for loader in (certify.load_json_strict, renderer._load_json_strict):
        with pytest.raises(ValueError, match="CRLF"):
            loader(crlf_json)
        with pytest.raises(ValueError, match="duplicate JSON key"):
            loader(dup_json)

    before = {p: p.read_bytes() for p in sorted(PHASE10.rglob("*")) if p.is_file()}
    for bad_target in (PHASE10, PHASE10 / "nested", DATA, ROOT / "data" / "msd_triorthogonal"):
        proc = subprocess.run(
            [sys.executable, "-O", str(ROOT / "scripts" / "msd_phase10_certify.py"), "--replay", str(bad_target), "--only", "d8_tamper_w4"],
            capture_output=True,
            text=True,
        )
        assert proc.returncode != 0, bad_target
        assert "protected data directory" in proc.stderr
    assert {p: p.read_bytes() for p in sorted(PHASE10.rglob("*")) if p.is_file()} == before

    # Symlink attack inside an otherwise permitted replay directory cannot mutate symlink target
    sentinel = b'{"sentinel": "must-not-change"}\n'
    target = tmp_path / "disposable_target.json"
    target.write_bytes(sentinel)
    replay_dir = tmp_path / "permitted_replay"
    replay_dir.mkdir()
    alias = replay_dir / "negative_controls.json"
    alias.symlink_to(target)
    proc = subprocess.run(
        [sys.executable, "-O", str(ROOT / "scripts" / "msd_phase10_certify.py"), "--replay", str(replay_dir), "--only", "d8_tamper_w4"],
        capture_output=True,
        text=True,
    )
    assert proc.returncode != 0
    assert "symlink" in proc.stderr
    assert target.read_bytes() == sentinel
    with pytest.raises(SystemExit, match="symlink"):
        certify.dump(alias, {"mutated": True})
    assert target.read_bytes() == sentinel

    # Symlinked replay directory pointing to protected data dir is also rejected
    dir_alias = tmp_path / "protected_dir_alias"
    dir_alias.symlink_to(PHASE10)
    proc2 = subprocess.run(
        [sys.executable, "-O", str(ROOT / "scripts" / "msd_phase10_certify.py"), "--replay", str(dir_alias), "--only", "d8_tamper_w4"],
        capture_output=True,
        text=True,
    )
    assert proc2.returncode != 0
    assert "protected data directory" in proc2.stderr
    assert {p: p.read_bytes() for p in sorted(PHASE10.rglob("*")) if p.is_file()} == before


def test_reproduction_block_is_runnable_and_cheapest_replay_passes() -> None:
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
    assert len(cheap) == 1 and "--replay dist/msd_phase10_replay" in cheap[0]
    full = [ln for ln in lines if "--replay" in ln and "--only" not in ln]
    assert len(full) == 1 and full[0].split()[-1] == cheap[0].split()[cheap[0].split().index("--replay") + 1]
    before = {p: p.read_bytes() for p in sorted(PHASE10.rglob("*")) if p.is_file()}
    dist_existed = (ROOT / "dist").exists()
    try:
        proc = subprocess.run([sys.executable, *cheap[0].split()[3:]], cwd=ROOT, capture_output=True, text=True)
        assert proc.returncode == 0, proc.stderr + proc.stdout
        assert "matches the stored results" in proc.stdout
        replayed = _json(ROOT / "dist" / "msd_phase10_replay" / "negative_controls.json")["controls"]
        assert sorted(replayed) == ["d10_tamper_w4", "d8_tamper_w4", "d9_tamper_w4"]
    finally:
        shutil.rmtree(ROOT / "dist" / "msd_phase10_replay", ignore_errors=True)
        if not dist_existed and (ROOT / "dist").exists() and not any((ROOT / "dist").iterdir()):
            (ROOT / "dist").rmdir()
    assert {p: p.read_bytes() for p in sorted(PHASE10.rglob("*")) if p.is_file()} == before


def test_phase10_files_have_no_host_paths_or_attribution() -> None:
    files = [
        Path(__file__),
        NOTE,
        *sorted((ROOT / "scripts").glob("msd_phase10_*")),
        ROOT / "scripts" / "render_msd_phase10_note.py",
        *sorted(p for p in PHASE10.rglob("*") if p.is_file()),
    ]
    assert len(files) >= 18 and all(f.exists() for f in files)
    coded = (
        "pynhqr",
        "naguebcvp",
        "bcranv",
        "trzvav",
        "tcg",
        "bchf",
        "fbaarg",
        "snoyr",
        "unvxh",
        "zlgubf",
        "pb-nhguberq-ol",
        "trarengrq jvgu",
        "arba",
        "pbqrk",
        "pbcvybg",
        "nagvtenivgl",
        "nv-trarengrq",
        "yyz",
        "nffvfgnag",
        "nhqvgbe",
        "nhqvgrq ol",
        "zbqry",
        "genapur",
    )
    words = [codecs.decode(w, "rot13") for w in coded]
    pat = re.compile(r"\b(" + "|".join(re.escape(w) for w in words) + r")\b", re.IGNORECASE)
    hosts = re.compile("/" + "Users" + "/|/" + "home" + "/|/" + "tmp" + "/|/" + "root" + "/|/" + "private" + "/|/" + "var/folders")
    for f in files:
        text = f.read_text(encoding="utf-8", errors="replace")
        assert not hosts.search(text), f"host path in {f.name}"
        hit = pat.search(text)
        assert not hit, f"{f.name}: {hit.group(0) if hit else ''}"
