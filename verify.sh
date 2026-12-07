#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

echo "[1/7] Checking SHA-256 manifest (CHECKSUMS)..."
sha256sum -c CHECKSUMS --quiet
echo "      CHECKSUMS OK ($(wc -l < CHECKSUMS) files verified)"

echo "[2/7] Running standalone exact C11 + Python verification suite (Phases 1-13)..."
nice -n 15 python3 -O verify.py "$@"

echo "[3/7] Running Phase 9 pytest verification suite (tests/test_msd_phase9.py)..."
if python3 -c "import pytest, numpy" >/dev/null 2>&1; then
  nice -n 15 env PYTHONPATH=src python3 -m pytest -v -W error tests/test_msd_phase9.py
  echo "[4/7] Running Phase 10 pytest verification suite (tests/test_msd_phase10.py)..."
  nice -n 15 env PYTHONPATH=src python3 -m pytest -v -W error tests/test_msd_phase10.py
  echo "[5/7] Running Phase 11 pytest verification suite (tests/test_msd_phase11.py)..."
  nice -n 15 env PYTHONPATH=src python3 -m pytest -v -W error tests/test_msd_phase11.py
  echo "[6/7] Running Phase 12 pytest verification suite (tests/test_msd_phase12.py)..."
  nice -n 15 env PYTHONPATH=src python3 -m pytest -v -W error tests/test_msd_phase12.py
  echo "[7/7] Running Phase 13 pytest verification suite (tests/test_msd_phase13.py)..."
  nice -n 15 env PYTHONPATH=src python3 -m pytest -v -W error tests/test_msd_phase13.py
elif command -v uv >/dev/null 2>&1; then
  nice -n 15 env PYTHONPATH=src uv run --python 3.12 --no-project --with pytest --with numpy pytest -v -W error tests/test_msd_phase9.py
  echo "[4/7] Running Phase 10 pytest verification suite (tests/test_msd_phase10.py)..."
  nice -n 15 env PYTHONPATH=src uv run --python 3.12 --no-project --with pytest --with numpy pytest -v -W error tests/test_msd_phase10.py
  echo "[5/7] Running Phase 11 pytest verification suite (tests/test_msd_phase11.py)..."
  nice -n 15 env PYTHONPATH=src uv run --python 3.12 --no-project --with pytest --with numpy pytest -v -W error tests/test_msd_phase11.py
  echo "[6/7] Running Phase 12 pytest verification suite (tests/test_msd_phase12.py)..."
  nice -n 15 env PYTHONPATH=src uv run --python 3.12 --no-project --with pytest --with numpy pytest -v -W error tests/test_msd_phase12.py
  echo "[7/7] Running Phase 13 pytest verification suite (tests/test_msd_phase13.py)..."
  nice -n 15 env PYTHONPATH=src uv run --python 3.12 --no-project --with pytest --with numpy pytest -v -W error tests/test_msd_phase13.py
else
  echo "ERROR: Phase 9, 10, 11, 12 & 13 pytest suites require pytest and numpy (or uv)." >&2
  exit 1
fi
