#!/usr/bin/env bash
# The trust check of this repository is three Lake commands, run here under the memory cap:
#   lake build   the library, its tests and the example proofs (the default targets); a warning fails it, so a
#                `sorry` anywhere, in an `example` or a private lemma too, is an error and not a note in a log
#   lake test    the test library
#   lake check   Lake builds the default targets, exports them and replays everything through the kernel, and
#                rejects any axiom other than propext, Classical.choice and Quot.sound
# Nothing else is checked here and nothing is assembled by hand: the result is Lake's.
#   scripts/check.sh [--no-sandbox]
# `lake check` builds and exports the project inside a sandbox of its own, which Lake has on Linux only (`lake help
# check` says what it needs). Where that sandbox cannot start (on another system, in a container, inside another
# sandbox) pass --no-sandbox: Lake then runs without it and says the run is not trustworthy. Use that to find
# problems early; a result that is claimed comes from a run without the flag. With the flag the script still exits 0
# when everything passes, and its last line says TRUST: NOT CLAIMED: read the line, not the exit code.
# (--inside-sandbox is the flag's earlier name.)
set -Eeuo pipefail
REPO="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$REPO"
source scripts/env.sh
sandbox=1
case "${1:-}" in
  "") ;;
  --no-sandbox|--inside-sandbox) sandbox=0 ;;
  *) echo "usage: scripts/check.sh [--no-sandbox]" >&2; exit 2 ;;
esac
[[ $# -le 1 ]] || { echo "usage: scripts/check.sh [--no-sandbox]" >&2; exit 2; }
TREE="$(git rev-parse 'HEAD^{tree}')"
[[ -z "$(git status --porcelain --untracked-files=normal)" ]] || TREE="$TREE+dirty"
result=0
trap 'result=$?; echo "TRUST: RED (tree $TREE; ${SECONDS}s; exit $result)" >&2; exit "$result"' ERR
cap lake build --wfail
cap lake test
if [[ $sandbox = 1 ]]; then
  cap lake check
  echo "TRUST: GREEN (tree $TREE; ${SECONDS}s)"
else
  cap lake check --inadvisably-no-sandbox
  echo "TRUST: NOT CLAIMED — lake check ran without its sandbox (tree $TREE; ${SECONDS}s)"
fi
