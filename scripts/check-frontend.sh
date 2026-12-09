#!/usr/bin/env bash
# The gate for changes to the C frontend (frontend/, RefinedC/include):
# the frontend builds, the examples regenerate to the committed modules, and the controls in tests/cli pass. The
# controls are the guard on the source-level claim: a false contract must fail to build where its true twin builds,
# and a source the translation cannot be faithful to must be refused.
# `lake check` cannot see any of this, because the frontend is outside every proof.
#   scripts/check-frontend.sh
set -uo pipefail
[[ $# -eq 0 ]] || { echo "usage: scripts/check-frontend.sh (no arguments: the whole gate runs)" >&2; exit 2; }
REPO="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$REPO" || exit 2
source scripts/env.sh || exit 2
mkdir -p .tmp
(cd frontend && cap lake build) || { echo "FRONTEND: RED — the frontend does not build"; exit 1; }
failed=0
bash scripts/reports/corpus-drift.sh > .tmp/check-frontend-drift.log 2>&1 || { tail -n 20 .tmp/check-frontend-drift.log; echo "FAILED: corpus drift (.tmp/check-frontend-drift.log)"; failed=1; }
cap python3 tests/cli/test_controls.py || { echo "FAILED: tests/cli/test_controls.py"; failed=1; }
if [[ $failed -eq 0 ]]; then echo "FRONTEND: GREEN (${SECONDS}s)"; else echo "FRONTEND: RED (${SECONDS}s)"; exit 1; fi
