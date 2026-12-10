#!/usr/bin/env bash
# The driver differential: a measurement tool for the model work, run by hand. Not a gate and not a release check.
# It runs the pinned Cerberus driver and the Caesium stepper on the same programs and classes each pair of outcomes
# (scripts/upstream/differential.py; its docstring has the phases and the verdict classes):
#   1. the witnesses in frontend/tests/differential, one per verdict class, against their EXPECTED verdicts;
#   2. cerberus-lean's test suite and upstream's 57 sources, with the counts per class in <records>/report.md.
# Known differences are recorded in scripts/upstream/differential-filed.tsv; the tool says which classes are not there.
# Cost: step 2 takes about an hour and about 56 GiB of free memory at the default six jobs (8G each). It needs the
# pinned driver and its tests (.lake/packages/CerberusLean), upstream's sources (deps/refinedc) and the built frontend. Records are
# kept under $W3_RECORDS, else .tmp/w3-records, and reused while the binaries are the same; --fresh recomputes them.
# Exit 1 when a witness is not as expected, a run cannot be classified (FAIL), records are incomplete, or a
# disagreement class has no row in the filed table. A filed driver crash is printed as a finding and does not fail.
# Usage: scripts/upstream/check-differential.sh [--fresh] [--jobs N] [--skip-suite]
set -uo pipefail
REPO="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
cd "$REPO" || exit 2
source scripts/env.sh
FRESH=(); JOBS=6; SKIP_SUITE=0
while [[ $# -gt 0 ]]; do
  case "$1" in
    --fresh) FRESH=(--fresh); shift;;
    --jobs) JOBS="$2"; shift 2;;
    --skip-suite) SKIP_SUITE=1; shift;;
    *) echo "check-differential: unknown argument $1" >&2; exit 2;;
  esac
done
for f in "$REPO/frontend/.lake/build/bin/refinedc-frontend" "$REPO/frontend/.lake/build/bin/caesium-harness" \
         "$CERB_WS/lean_frontend/.lake/build/bin/cerberus-lean" "$CERB_PRODUCER" \
         "$CERB_TESTS" "$REPO/scripts/upstream/differential.py" "$REPO/frontend/tests/differential/EXPECTED"; do
  [[ -e "$f" ]] || { echo "check-differential: missing $f (build the packages and the semantics workspace first)" >&2; exit 2; }
done
# the run's memory: JOBS processes under CAPPED_MEM_MAX=8G each (differential.py); the box must have room for them
avail=$(free -g 2>/dev/null | awk '/^Mem:/{print $7}')
if [[ -n "$avail" && $avail -lt $((JOBS * 8 + 8)) ]]; then
  echo "check-differential: only ${avail}G available for $JOBS jobs of 8G; pass --jobs with fewer" >&2; exit 2
fi
mkdir -p .tmp
status=0
echo "== 1. the witnesses against EXPECTED (fresh) =="
if python3 -I scripts/upstream/differential.py --corpus witness --out "$REPO/.tmp/w3-witness" --jobs "$JOBS" --fresh > .tmp/w3-witness.log 2>&1; then
  echo "ok: witnesses as expected"
else
  echo "FAIL: witnesses (.tmp/w3-witness.log; the table in .tmp/w3-witness/report.md)"; status=1
fi
grep -E '^(PROBLEM|DRIVER FINDING|differential):' .tmp/w3-witness.log
if [[ $SKIP_SUITE = 0 ]]; then
  echo "== 2. the suite and the 57 (resumable; about an hour) =="
  if python3 -I scripts/upstream/differential.py --jobs "$JOBS" "${FRESH[@]}" > .tmp/w3-run.log 2>&1; then
    echo "ok: nothing unfiled, no FAIL row"
  else
    echo "FAIL: the suite run (.tmp/w3-run.log; the report is <records>/report.md)"; status=1
  fi
  grep -E '^(PROBLEM|DRIVER FINDING|differential):' .tmp/w3-run.log
  grep '^== differential:' .tmp/w3-run.log | tail -n 1
fi
exit "$status"
