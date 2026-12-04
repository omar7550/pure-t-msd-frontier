"""Records what public sources showed when the Phase 9 comparisons were made.

The script observes, and writes to ``data/msd_triorthogonal/phase9/prior_art_pin.json``:

  * the refs of the public catalogue repository (``git ls-remote``), and whether ``refs/heads/main`` is
    still the commit of the pinned snapshot ``data/msd_triorthogonal/frontier_snapshot.json``;
  * the open pull requests of that repository (number, title, creation time, head commit) from the public
    REST API, the factory parameters ``[[n,k,d]]`` named in their titles, and which of these have distance at
    least 8 with a ratio n/k at or below the Phase 9 factory's; the files of the pull requests are not read;
  * the version tags listed on the arXiv abstract pages of arXiv:2608.24000 and arXiv:2610.06535;
  * the ten most recently submitted arXiv identifiers for three search queries, and which of them
    were absent from the lists stored in the Phase 8 pin.

It records observations only.  A request that fails is stored as an error, never as an empty list.

Usage:
  uv run python scripts/msd_phase9_prior_art_pin.py --write
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import time
import urllib.parse
import urllib.request
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
DATA = ROOT / "data" / "msd_triorthogonal"
OUT = DATA / "phase9" / "prior_art_pin.json"
PHASE8_PIN = DATA / "phase8" / "prior_art_pin.json"
SNAPSHOT = DATA / "frontier_snapshot.json"
CATALOGUE_URL = "https://github.com/shubhamj810/magic-state-factory-repo.git"
CATALOGUE_PULLS_API = "https://api.github.com/repos/shubhamj810/magic-state-factory-repo/pulls?state=open&per_page=100"
MAIN_DESIGN = DATA / "phase9" / "designs" / "uuv_rm2_l13_r5_hyper12_c156_s0_14055_2329.json"
ARXIV_IDS = ["2608.24000", "2610.06535"]
QUERIES = ["all:triorthogonal", 'abs:"magic state distillation"', 'abs:"weighted Reed-Muller"']
CLIENT = "prior-art-check/1.0"


def fetch(url: str) -> str:
    req = urllib.request.Request(url, headers={"User-Agent": CLIENT})
    with urllib.request.urlopen(req, timeout=60) as resp:
        return resp.read().decode("utf-8", errors="replace")


def observe() -> dict[str, Any]:
    out: dict[str, Any] = {"schema": "msd_phase9_prior_art_pin_v1", "observed_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")}
    snap = json.loads(SNAPSHOT.read_text(encoding="utf-8"))
    snap_commit = snap["live_catalog"]["commit"]
    try:
        proc = subprocess.run(["git", "ls-remote", CATALOGUE_URL], capture_output=True, text=True, timeout=120, check=True)
        refs = {line.split("\t")[1]: line.split("\t")[0] for line in proc.stdout.strip().splitlines()}
        out["catalogue"] = {
            "url": CATALOGUE_URL,
            "refs": refs,
            "main_commit": refs.get("refs/heads/main"),
            "snapshot_commit": snap_commit,
            "main_equals_snapshot_commit": refs.get("refs/heads/main") == snap_commit,
        }
    except Exception as exc:  # noqa: BLE001 - the failure itself is the observation
        out["catalogue"] = {"url": CATALOGUE_URL, "error": f"{type(exc).__name__}: {exc}"}
    design = json.loads(MAIN_DESIGN.read_text(encoding="utf-8"))
    n, k, d = design["n"], design["k"], design["target_d"]
    try:
        pulls = json.loads(fetch(CATALOGUE_PULLS_API))
        if not isinstance(pulls, list):
            raise RuntimeError("unexpected reply")
        entries = [{"number": p["number"], "title": p["title"], "created_at": p["created_at"], "head_sha": p["head"]["sha"]} for p in pulls]
        named = sorted({(int(a), int(b), int(c)) for e in entries for a, b, c in re.findall(r"\[\[\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)\s*\]\]", e["title"])})
        out["catalogue_open_pull_requests"] = {
            "api": CATALOGUE_PULLS_API,
            "entries": sorted(entries, key=lambda e: e["number"]),
            "factory_parameters_named_in_titles": [list(t) for t in named],
            "compared_with_factory": [n, k, d],
            "named_with_d_ge_factory_d_and_ratio_at_or_below": [list(t) for t in named if t[2] >= d and t[0] * k <= n * t[1]],
            "scope": "titles only; the files of the pull requests were not read",
        }
    except Exception as exc:  # noqa: BLE001
        out["catalogue_open_pull_requests"] = {"api": CATALOGUE_PULLS_API, "error": f"{type(exc).__name__}: {exc}"}
    versions: dict[str, Any] = {}
    for aid in ARXIV_IDS:
        time.sleep(3)
        try:
            page = fetch(f"https://export.arxiv.org/abs/{aid}")
            versions[aid] = sorted(set(re.findall(r"\[v\d+\]", page)))
        except Exception as exc:  # noqa: BLE001
            versions[aid] = {"error": f"{type(exc).__name__}: {exc}"}
    out["arxiv_versions"] = versions
    phase8 = json.loads(PHASE8_PIN.read_text(encoding="utf-8"))
    old = phase8.get("arxiv_recent_queries", {})
    recent: dict[str, Any] = {}
    for q in QUERIES:
        time.sleep(10)
        try:
            url = "https://export.arxiv.org/api/query?" + urllib.parse.urlencode(
                {"search_query": q, "sortBy": "submittedDate", "sortOrder": "descending", "max_results": 10}
            )
            feed = fetch(url)
            entries = re.findall(r"<id>http://arxiv.org/abs/([^<]+)</id>", feed)
            if not entries:
                raise RuntimeError("no entries parsed from the feed")
            entry: dict[str, Any] = {"entries": entries}
            if "entries" in old.get(q, {}):  # a query that failed in the Phase 8 pin gives nothing to compare with
                known = set(old[q]["entries"])
                entry["absent_from_phase8_pin"] = [e for e in entries if e not in known]
            else:
                entry["phase8_pin_has_no_list_for_this_query"] = True
            recent[q] = entry
        except Exception as exc:  # noqa: BLE001
            recent[q] = {"error": f"{type(exc).__name__}: {exc}"}
    out["arxiv_recent_queries"] = recent
    out["phase8_pin_observed_utc"] = phase8.get("observed_utc")
    return out


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--write", action="store_true", required=True)
    ap.parse_args()
    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(json.dumps(observe(), indent=2) + "\n", encoding="utf-8")
    print(f"OK: wrote {OUT.relative_to(ROOT)}")


if __name__ == "__main__":
    main()
