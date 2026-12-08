"""Records what public sources showed when the Phase 15 comparisons were made.

Writes ``data/msd_triorthogonal/phase15/prior_art_pin.json`` with:
  * the refs of ``shubhamj810/magic-state-factory-repo`` and whether ``refs/heads/main`` matches the pinned
    snapshot ``data/msd_triorthogonal/frontier_snapshot.json``;
  * open pull requests of that repository and whether any factory named in a PR title has d >= 16 with ratio
    n/k at or below the Phase 15 factory [[472457, 51831, 16]];
  * the version tags listed on the arXiv abstract pages of arXiv:2608.24000 and arXiv:2610.06535;
  * the ten most recent arXiv identifiers for three search queries compared against the Phase 14 pin.

Usage:
  uv run --python 3.12 python scripts/msd_phase15_prior_art_pin.py --write
"""

from __future__ import annotations

import argparse
import json
import math
import os
import re
import subprocess
import tempfile
import time
import urllib.parse
import urllib.request
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
DATA = ROOT / "data" / "msd_triorthogonal"
OUT = DATA / "phase15" / "prior_art_pin.json"
PHASE14_PIN = DATA / "phase14" / "prior_art_pin.json"
SNAPSHOT = DATA / "frontier_snapshot.json"
CATALOGUE_URL = "https://github.com/shubhamj810/magic-state-factory-repo.git"
CATALOGUE_PULLS_API = "https://api.github.com/repos/shubhamj810/magic-state-factory-repo/pulls?state=open&per_page=100"
MAIN_DESIGN = DATA / "phase15" / "designs" / "uuv_rm3_l18_r7_gf18_c73x18_s0_472457_51831.json"
ARXIV_IDS = ["2608.24000", "2610.06535"]
QUERIES = ["all:triorthogonal", 'abs:"magic state distillation"', 'abs:"weighted Reed-Muller"']
CLIENT = "prior-art-check/1.0"


def _strict_pairs(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise ValueError(f"duplicate JSON key: {k!r}")
        out[k] = v
    return out


def _reject_nonfinite(tok: str) -> Any:
    raise ValueError(f"non-finite JSON constant: {tok!r}")


def _reject_float(tok: str) -> Any:
    raise ValueError(f"floating-point JSON token forbidden in Phase 15 artifacts: {tok!r}")


def _parse_finite_float(tok: str) -> float:
    val = float(tok)
    if not math.isfinite(val):
        raise ValueError(f"non-finite JSON float: {tok!r}")
    return val


def load_strict_json(path: Path, *, allow_floats: bool = False) -> Any:
    raw = path.read_bytes()
    if b"\r\n" in raw or b"\r" in raw:
        raise ValueError(f"CRLF or CR line ending in {path}")
    if b"\x00" in raw:
        raise ValueError(f"NUL byte in {path}")
    return json.loads(
        raw.decode("utf-8"),
        object_pairs_hook=_strict_pairs,
        parse_constant=_reject_nonfinite,
        parse_float=_parse_finite_float if allow_floats else _reject_float,
    )


def fetch(url: str) -> str:
    req = urllib.request.Request(url, headers={"User-Agent": CLIENT})
    with urllib.request.urlopen(req, timeout=60) as resp:
        return resp.read().decode("utf-8", errors="replace")


def observe() -> dict[str, Any]:
    out: dict[str, Any] = {
        "schema": "msd_phase15_prior_art_pin_v1",
        "observed_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
    }
    snap = load_strict_json(SNAPSHOT, allow_floats=True)
    snap_commit = snap["live_catalog"]["commit"]
    try:
        proc = subprocess.run(["git", "ls-remote", CATALOGUE_URL], capture_output=True, text=True, timeout=120, check=True)
        refs = {line.split("\t")[1]: line.split("\t")[0] for line in proc.stdout.strip().splitlines() if "\t" in line}
        out["catalogue"] = {
            "url": CATALOGUE_URL,
            "refs": refs,
            "main_commit": refs.get("refs/heads/main"),
            "snapshot_commit": snap_commit,
            "main_equals_snapshot_commit": refs.get("refs/heads/main") == snap_commit,
        }
    except Exception as exc:  # noqa: BLE001
        out["catalogue"] = {"url": CATALOGUE_URL, "error": f"{type(exc).__name__}: {exc}"}

    design = load_strict_json(MAIN_DESIGN)
    n, k, d = int(design["n"]), int(design["k"]), int(design["target_d"])
    try:
        pulls = json.loads(
            fetch(CATALOGUE_PULLS_API),
            parse_constant=_reject_nonfinite,
            parse_float=_parse_finite_float,
        )
        if not isinstance(pulls, list):
            raise RuntimeError("unexpected reply")
        entries = [
            {"number": p["number"], "title": p["title"], "created_at": p["created_at"], "head_sha": p["head"]["sha"]}
            for p in pulls
        ]
        named = sorted(
            {
                (int(a), int(b), int(c))
                for e in entries
                for a, b, c in re.findall(r"\[\[\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)\s*\]\]", e["title"])
            }
        )
        out["catalogue_open_pull_requests"] = {
            "api": CATALOGUE_PULLS_API,
            "entries": sorted(entries, key=lambda e: e["number"]),
            "factory_parameters_named_in_titles": [list(t) for t in named],
            "compared_with_factory": [n, k, d],
            "named_with_d_ge_factory_d_and_ratio_at_or_below": [
                list(t) for t in named if t[2] >= d and t[0] * k <= n * t[1]
            ],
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

    phase14 = load_strict_json(PHASE14_PIN)
    old = phase14.get("arxiv_recent_queries", {})
    recent: dict[str, Any] = {}
    for q in QUERIES:
        time.sleep(5)
        try:
            url = "https://export.arxiv.org/api/query?" + urllib.parse.urlencode(
                {"search_query": q, "sortBy": "submittedDate", "sortOrder": "descending", "max_results": 10}
            )
            feed = fetch(url)
            entries = re.findall(r"<id>http://arxiv.org/abs/([^<]+)</id>", feed)
            if not entries:
                raise RuntimeError("no entries parsed from the feed")
            entry: dict[str, Any] = {"entries": entries}
            if "entries" in old.get(q, {}):
                known = set(old[q]["entries"])
                entry["absent_from_phase14_pin"] = [e for e in entries if e not in known]
            else:
                entry["phase14_pin_has_no_list_for_this_query"] = True
            recent[q] = entry
        except Exception as exc:  # noqa: BLE001
            recent[q] = {"error": f"{type(exc).__name__}: {exc}"}
    out["arxiv_recent_queries"] = recent
    out["phase14_pin_observed_utc"] = phase14.get("observed_utc")
    return out


def _atomic_write_text(path: Path, text: str) -> None:
    parts = path.parts
    if not parts:
        raise ValueError("empty path")
    cur = Path(parts[0])
    if cur.is_symlink():
        raise ValueError(f"refusing to write through symlink: {cur}")
    for part in parts[1:]:
        cur = cur / part
        if cur.is_symlink():
            raise ValueError(f"refusing to write through symlink: {cur}")
    path.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp_name = tempfile.mkstemp(prefix=".tmp_", dir=str(path.parent))
    try:
        with os.fdopen(fd, "wb") as fp:
            fp.write(text.encode("utf-8"))
            fp.flush()
            os.fsync(fp.fileno())
        if path.is_symlink():
            raise ValueError(f"refusing to overwrite symlink: {path}")
        os.replace(tmp_name, path)
    except Exception:
        try:
            os.unlink(tmp_name)
        except OSError:
            pass
        raise


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--write", action="store_true", required=True)
    ap.parse_args()
    payload = json.dumps(observe(), indent=2) + "\n"
    _atomic_write_text(OUT, payload)
    print(f"OK: wrote {OUT.relative_to(ROOT)}")


if __name__ == "__main__":
    main()
