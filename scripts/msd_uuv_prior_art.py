"""Prior-art data for the distance-4 (u | u+v) factories (qc-lab, Python 3.12 via uv); integers only.

``gates``: for every pure-T row of the frontier snapshot, its ``gate_family`` and ``gate`` as stored in the
pinned catalogue checkout (both catalogue files are checked against their SHA-256 pins first), so that the
population filter ``gate_family == 'T' and gate == '0+1+...+(k-1)'`` can be applied to the snapshot rows.

``family``: the distance-4 members of Lemma 4.1 of arXiv:2608.24000v1 (weighted Reed-Muller code with
weights (1, ..., 1, h), punctured at the subsets of [m-1] of size at most w), compared with the two
certified factories by integer cross-multiplication: the one-parameter family m = 2r + 3, h = w = r - 1
for r = 3 up to the first r below both factories, and every admissible (h, w, r) with d = 4 for each m up
to the first m whose best member is below both.

    uv run python scripts/msd_uuv_prior_art.py gates --catalog PATH_TO_CATALOGUE_CHECKOUT
    uv run python scripts/msd_uuv_prior_art.py family
"""

from __future__ import annotations

import argparse
import hashlib
import json
from math import comb
from pathlib import Path

from qc_lab.msd_uuv import (
    binom_above,
    lemma41_member,
    lemma41_members_with_distance,
    same_distance_gamma_order,
)

ROOT = Path(__file__).resolve().parent.parent
DATA = ROOT / "data" / "msd_triorthogonal"
SNAPSHOT = DATA / "frontier_snapshot.json"
SOURCES = DATA / "uuv_d4_sources.json"
GATES = DATA / "uuv_d4_catalogue_gates.json"
FAMILY = DATA / "uuv_d4_lemma41_family.json"
OURS = [("qc-msd-6626-1566-4.json", 6626, 1566), ("qc-msd-6630-1562-4.json", 6630, 1562)]
FILES = ("master_catalog/master_catalog.json", "master_catalog/master_catalog_large.json")


def pure_t_gate(k: int) -> str:
    """The catalogue's gate string for T on each of k outputs: ``0+1+...+(k-1)``."""
    return "+".join(str(i) for i in range(k))


def write_gates(catalog: Path) -> dict:
    pins = json.loads(SOURCES.read_text())["catalogue"]["files_sha256"]
    rows = []
    for rel in FILES:
        raw = (catalog / rel).read_bytes()
        if hashlib.sha256(raw).hexdigest() != pins[rel]:
            raise RuntimeError(f"{rel} does not match its pinned SHA-256")
        data = json.loads(raw)
        rows += data["factories"]
    by_label = {}
    for row in rows:
        label = row.get("catalog_label")
        if label is not None:
            if label in by_label:
                raise RuntimeError(f"label {label} occurs twice")
            by_label[label] = row
    snap = json.loads(SNAPSHOT.read_text())["live_catalog"]["pure_T"]
    gates = {}
    for e in snap:
        row = by_label[e["label"]]
        if (row["n"], row["k"], row["d"]) != (e["n"], e["k"], e["d"]):
            raise RuntimeError(f"snapshot row {e['label']} differs from the catalogue")
        gates[e["label"]] = [row["gate_family"], row["gate"]]
    pure = [r for r in rows if r.get("gate_family") == "T" and r.get("gate") == pure_t_gate(r["k"])]
    if not all(r["catalog_label"] in gates for r in pure):
        raise RuntimeError("a catalogue row passing the filter is missing from the snapshot")
    out = {
        "catalogue_commit": json.loads(SOURCES.read_text())["catalogue"]["commit"],
        "catalogue_files_sha256": {rel: pins[rel] for rel in FILES},
        "snapshot_sha256": hashlib.sha256(SNAPSHOT.read_bytes()).hexdigest(),
        "convention": "label -> [gate_family, gate] of the catalogue row with that catalog_label, for every row of "
                      "live_catalog.pure_T in the snapshot",
        "catalogue_rows_passing_the_filter": len(pure),
        "gates": gates,
    }
    GATES.write_text(json.dumps(out, indent=1, sort_keys=True) + "\n")
    return out


def _below(n: int, k: int, member: dict) -> bool:
    """Ours has the smaller gamma at d = 4 exactly when n * k_member < n_member * k."""
    return same_distance_gamma_order(n, k, member["n"], member["k"]) < 0


def _best(members: list[dict]) -> dict:
    best = members[0]
    for e in members[1:]:
        if same_distance_gamma_order(e["n"], e["k"], best["n"], best["k"]) < 0:
            best = e
    return best


def write_family() -> dict:
    rows, crossing = [], {}
    r = 3
    while len(crossing) < len(OURS):
        e = lemma41_member(2 * r + 3, r - 1, r - 1, r)
        if e["d"] != 4:
            raise RuntimeError("the one-parameter family left distance 4")
        e["ours_below"] = {name: _below(n, k, e) for name, n, k in OURS}
        rows.append(e)
        for name, n, k in OURS:
            if name not in crossing and not e["ours_below"][name]:
                crossing[name] = {key: e[key] for key in ("r", "m", "h", "w", "n", "k", "d")}
        r += 1
    best_by_m, first_m, kinds, count = [], {}, set(), 0
    m = 3
    while len(first_m) < len(OURS):
        members = lemma41_members_with_distance(m, 4)
        count += len(members)
        for e in members:
            kinds.add("h = r - 1, 2 <= w <= r - 1" if (e["h"] == e["r"] - 1 and 2 <= e["w"] <= e["r"] - 1)
                      else "r = 2, h = w = 1" if (e["r"], e["h"], e["w"]) == (2, 1, 1) else "other")
        if members:
            b = _best(members)
            b["members_at_this_m"] = len(members)
            b["ours_below"] = {name: _below(n, k, b) for name, n, k in OURS}
            best_by_m.append(b)
            for name, n, k in OURS:
                if name not in first_m and not b["ours_below"][name]:
                    first_m[name] = {key: b[key] for key in ("m", "h", "w", "r", "n", "k", "d")}
        m += 1
    m_last = m - 1
    lowest = {}
    for bound in (6630, 2 ** 13):
        within = [e for e in best_by_m if e["n"] <= bound]
        within += [x for mm in range(3, 14) for x in lemma41_members_with_distance(mm, 4) if x["n"] <= bound]
        lowest[str(bound)] = {key: _best(within)[key] for key in ("m", "h", "w", "r", "n", "k", "d")}
    # Example 3.8 (Hastings-Haah): Delta = {|A| <= r}, Gamma = {A subset of [m] : |A| <= w}, 0 <= w < r < m/2,
    # k = sum_{i<=w} C(m, i), n = 2^m - k, d = C(r+1, >w) (|A| = m - r - 1 in its minimum); transversal T if 3r < m
    hh = []
    for mm in range(3, m_last + 1):
        for rr in range(1, mm):
            for ww in range(rr):
                if 2 * rr < mm and 3 * rr < mm and binom_above(rr + 1, ww) == 4:
                    kk = sum(comb(mm, i) for i in range(ww + 1))
                    e = {"m": mm, "r": rr, "w": ww, "n": 2 ** mm - kk, "k": kk, "d": 4}
                    e["ours_below"] = {name: _below(n, k, e) for name, n, k in OURS}
                    hh.append(e)
    out = {
        "source": {"arxiv": "2608.24000", "version": "v1", "statement": "Lemma 4.1 (lem:weighted_params), Section 4.1"},
        "convention": "members are [[n, k, d]] of Lemma 4.1 with its hypotheses and its three transversal-T "
                      "conditions; 'ours_below' is the integer test n_ours * k_member < n_member * k_ours, which at "
                      "d = 4 is gamma_ours < gamma_member",
        "factories": [{"certificate": name, "n": n, "k": k} for name, n, k in OURS],
        "one_parameter_family": {"definition": "m = 2r + 3, h = w = r - 1", "rows": rows, "first_r_below": crossing},
        "all_members_d4": {"m_range": [3, m_last], "members": count, "parameter_types": sorted(kinds),
                           "best_member_by_m": best_by_m, "first_m_below": first_m},
        "lowest_gamma_member_with_n_at_most": lowest,
        "example_3_8_members_d4": {"definition": "Example 3.8: k = sum_{i<=w} C(m, i), n = 2^m - k, d = C(r+1, >w), "
                                                 "0 <= w < r < m/2, transversal T if 3r < m",
                                   "m_range": [3, m_last], "members": hh,
                                   "parameter_types": sorted({f"r = {e['r']}, w = {e['w']}" for e in hh}),
                                   "ours_below_every_member": all(all(e["ours_below"].values()) for e in hh)},
    }
    FAMILY.write_text(json.dumps(out, indent=1) + "\n")
    return out


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    g = sub.add_parser("gates")
    g.add_argument("--catalog", type=Path, required=True)
    sub.add_parser("family")
    args = ap.parse_args()
    if args.cmd == "gates":
        out = write_gates(args.catalog)
        print(json.dumps({"rows": len(out["gates"]), "passing": out["catalogue_rows_passing_the_filter"]}))
    else:
        out = write_family()
        print(json.dumps({"first_r_below": out["one_parameter_family"]["first_r_below"],
                          "first_m_below": out["all_members_d4"]["first_m_below"],
                          "lowest": out["lowest_gamma_member_with_n_at_most"]}, default=str)[:900])


if __name__ == "__main__":
    main()
