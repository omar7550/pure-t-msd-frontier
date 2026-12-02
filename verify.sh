#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

echo "[1/2] Checking SHA-256 manifest (CHECKSUMS)..."
sha256sum -c CHECKSUMS --quiet
echo "      CHECKSUMS OK ($(wc -l < CHECKSUMS) files verified)"

echo "[2/2] Running standalone exact C11 + Python verification suite..."
nice -n 10 python3 -O verify.py "$@"
