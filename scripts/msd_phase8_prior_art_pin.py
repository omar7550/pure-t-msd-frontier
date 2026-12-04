"""Records what public sources showed when the Phase 8 comparisons were made.

The script observes, and writes to ``data/msd_triorthogonal/phase8/prior_art_pin.json``:

  * the refs of the public catalogue repository (``git ls-remote``), and whether ``refs/heads/main`` is
    still the commit of the pinned snapshot ``data/msd_triorthogonal/frontier_snapshot.json``;
  * the version tags listed on the arXiv abstract pages of arXiv:2608.24000 and arXiv:2610.06535;
  * the ten most recently submitted arXiv identifiers for three search queries, and which of them
    were absent from the lists stored in the Phase 7 pin.

It records observations only.  A request that fails is stored as an error, never as an empty list.

Usage:
  uv run python scripts/msd_phase8_prior_art_pin.py --write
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
OUT = DATA / "phase8" / "prior_art_pin.json"
PHASE7_PIN = DATA / "phase7" / "prior_art_pin.json"
SNAPSHOT = DATA / "frontier_snapshot.json"
CATALOGUE_URL = "https://github.com/shubhamj810/magic-state-factory-repo.git"
ARXIV_IDS = ["2608.24000", "2610.06535"]
QUERIES = ["all:triorthogonal", 'abs:"magic state distillation"', 'abs:"weighted Reed-Muller"']
CLIENT = "prior-art-check/1.0"


def fetch(url: str) -> str:
    req = urllib.request.Request(url, headers={"User-Agent": CLIENT})
    with urllib.request.urlopen(req, timeout=60) as resp:
        return resp.read().decode("utf-8", errors="replace")


def observe() -> dict[str, Any]:
    out: dict[str, Any] = {"schema": "msd_phase8_prior_art_pin_v1", "observed_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")}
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
    versions: dict[str, Any] = {}
    for aid in ARXIV_IDS:
        time.sleep(3)
        try:
            page = fetch(f"https://export.arxiv.org/abs/{aid}")
            versions[aid] = sorted(set(re.findall(r"\[v\d+\]", page)))
        except Exception as exc:  # noqa: BLE001
            versions[aid] = {"error": f"{type(exc).__name__}: {exc}"}
    out["arxiv_versions"] = versions
    old = json.loads(PHASE7_PIN.read_text(encoding="utf-8")).get("arxiv_recent_queries", {})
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
            known = set(old.get(q, []))
            recent[q] = {"entries": entries, "absent_from_phase7_pin": [e for e in entries if e not in known]}
        except Exception as exc:  # noqa: BLE001
            recent[q] = {"error": f"{type(exc).__name__}: {exc}"}
    out["arxiv_recent_queries"] = recent
    out["phase7_pin_observed_utc"] = json.loads(PHASE7_PIN.read_text(encoding="utf-8")).get("observed_utc")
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
