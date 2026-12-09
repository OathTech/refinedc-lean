#!/usr/bin/env bash
# The libxml2 case study, checked for the developers of the repository. The translator prints the modules of the
# client, the two negative controls and the library side (the real tree.c of the pinned libxml2); then Lake says
# whether the theorems stand: `lake build` and `lake check` in this package, whose default target is Theorems.lean.
# Nothing is replayed or listed here. README.md has the same steps as a user types them.
#   examples/libxml2/check.sh [--no-sandbox]
# --no-sandbox is as in scripts/check.sh: `lake check` runs without its own sandbox, and the last line says
# NOT CLAIMED. Read the line, not the exit code.
set -Eeuo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO="$(cd "$HERE/../.." && pwd)"
source "$REPO/scripts/env.sh"
sandbox=1
case "$*" in
  "") ;;
  --no-sandbox) sandbox=0 ;;
  *) echo "usage: examples/libxml2/check.sh [--no-sandbox]" >&2; exit 2 ;;
esac
# The theorems are about the tree.c of one libxml2 commit: require that commit, with nothing modified, untracked or
# ignored (an in-tree config.h, which the tree's .gitignore hides, would be found before config/config.h).
# rc-project.toml names the tree by this path.
LIBXML2="$REPO/deps/libxml2"
PIN=96498992efa48d52b0e8b83058bd88dbdaf153c1
[[ "$(git -C "$LIBXML2" rev-parse HEAD)" == "$PIN" && -z "$(git -C "$LIBXML2" status --porcelain --ignored)" ]] || {
  echo "libxml2 check: $LIBXML2 is not a clean checkout of libxml2 at $PIN" >&2; exit 2; }
trap 'echo "libxml2 check: RED (exit $?; ${SECONDS}s)" >&2' ERR
cd "$HERE"
# This checkout already has the dependencies: reuse them instead of fetching a second copy for the example.
[[ -e .lake/packages ]] || { mkdir -p .lake && ln -s ../../../.lake/packages .lake/packages; }
rm -rf .gen
python3 gen-xmlversion.py "$LIBXML2" .gen/libxml/xmlversion.h   # from the pinned template, on every run
cap lake -q exe refinedc-frontend client/count_items.c client/control_use_after_free.c client/control_wrong_result.c \
  tree/tree_accessors.c
# A negative control passes when its proof module does not build.
control() { # source function
  if cap lake build "proofs.client.$1.generated_proof_$2" > /dev/null 2>&1; then
    echo "libxml2 check: control $1 was NOT rejected" >&2; return 1
  fi
  echo "libxml2 check: control $1 is rejected"
}
control control_use_after_free use_after_free    # an accessor call after xmlFreeDoc
control control_wrong_result count_items_wrong   # an off-by-one result
# Lake's statement about the default target: it builds without a warning, replays through the kernel, standard axioms.
cap lake build --wfail
if [[ $sandbox = 1 ]]; then
  cap lake check
  echo "libxml2 check: GREEN (${SECONDS}s)"
else
  cap lake check --inadvisably-no-sandbox
  echo "libxml2 check: NOT CLAIMED — lake check ran without its sandbox (${SECONDS}s)"
fi
