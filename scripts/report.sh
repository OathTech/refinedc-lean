#!/usr/bin/env bash
# Claim-point reports, separate from the trust check and from the frontend gate. The list below is all of them.
#   scripts/report.sh [--upstream] [--differentials] [--only NAME]...
# --upstream and --differentials add the comparisons with upstream RefinedC; what they need
# is in docs/UPSTREAM-REPORTS.md. --only NAME runs that report alone (repeatable). Exit 1 when a report is red.
set -uo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.." || exit 2
upstream=0; differentials=0; only=()
while [[ $# -gt 0 ]]; do
  case "$1" in
    --upstream) upstream=1 ;;
    --differentials) differentials=1 ;;
    --only) [[ $# -ge 2 ]] || { echo "--only needs a report name" >&2; exit 2; }; only+=("$2"); shift ;;
    *) sed -n "2,5p" "$0" >&2; exit 2 ;;
  esac
  shift
done
source scripts/env.sh || exit 2
red=0; ran=0
report() {  # NAME COMMAND...
  local name="$1" start=$SECONDS; shift
  [[ ${#only[@]} -eq 0 || " ${only[*]} " == *" $name "* ]] || return 0
  ran=$((ran+1))
  echo "== $name: $*"
  if "$@"; then echo "REPORT GREEN: $name ($((SECONDS - start))s)"
  else echo "REPORT RED: $name (exit $?; $((SECONDS - start))s)" >&2; red=1
  fi
}
report registrations python3 -I scripts/reports/registration-shapes.py
# The generated order table the search reads, against its generator. It needs upstream's sources, nothing built.
if [[ -d deps/refinedc/theories || $upstream -eq 1 ]]; then
  report order-table python3 -I scripts/reports/registration-shapes.py --upstream-order-drift
else
  echo "NOT RUN: order-table (needs upstream's sources at deps/refinedc; docs/UPSTREAM-REPORTS.md)"
fi
report proof-table python3 -I scripts/reports/proof-table.py
report example-project bash examples/project/check.sh
if [[ $upstream -eq 1 ]]; then
  report inventory python3 -I scripts/upstream/census-caesium.py
  report statements python3 -I scripts/upstream/check-caesium-statements.py
fi
if [[ $differentials -eq 1 ]]; then
  report frontend-bytes bash scripts/upstream/check-frontend.sh
  report frontend-acceptance bash scripts/upstream/check-frontend-acceptance.sh
  report printer-corpus bash scripts/upstream/check-frontend-lean.sh
  report syntax-map bash scripts/upstream/check-caesium-map.sh
fi
[[ $ran -gt 0 ]] || { echo "no report named: ${only[*]} (the names are in scripts/report.sh; an opt-in report needs its flag)" >&2; exit 2; }
if [[ $red -eq 0 ]]; then echo "REPORTS: GREEN ($ran run; ${SECONDS}s)"; else echo "REPORTS: RED ($ran run; ${SECONDS}s)" >&2; fi
exit "$red"
