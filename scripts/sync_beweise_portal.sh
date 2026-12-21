#!/usr/bin/env bash
set -euo pipefail
SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PORTAL_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
BEWEISE_REPO="${BEWEISE_REPO:-/home/error/beweise-repo}"

cd "$PORTAL_DIR"
BEWEISE_REPO="$BEWEISE_REPO" python3 scripts/build_proof_atlas.py
python3 scripts/build_atlas_queue.py
BEWEISE_REPO="$BEWEISE_REPO" python3 scripts/ingest_kernel_and_run_worker.py
echo "SYNC_COMPLETE commit=$(git -C "$BEWEISE_REPO" rev-parse --short HEAD)"
