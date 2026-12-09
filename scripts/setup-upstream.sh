#!/usr/bin/env bash
# Build upstream RefinedC (Coq) beside this port, for the comparisons of scripts/report.sh --upstream,
# and --differentials (docs/UPSTREAM-REPORTS.md). Not needed to use or check the port.
#   scripts/setup-upstream.sh [DIRECTORY]     default DIRECTORY: deps/refinedc in this checkout
# It needs network access: it clones RefinedC at the pinned revision if DIRECTORY is missing, and opam downloads
# OCaml, Rocq, Iris, std++ and RefinedC's pinned Cerberus. It creates an opam root and a switch of its own inside
# DIRECTORY and touches nothing machine-wide. opam builds inside its own sandbox, which this script never turns off:
# run it where that sandbox can start (not inside another sandbox). Expect about an hour and several GiB.
# The steps are upstream's own (its README and Makefile): the repositories it names, its Cerberus pin, `make
# builddep`, then `dune build frontend/main.exe theories`.
set -euo pipefail
REPO="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P)"
source "$REPO/scripts/env.sh"
fail() { echo "setup-upstream: $*" >&2; exit 1; }
PIN="2e89846baeaa7f65cbe17e3ae7297a8ed5b4feca"   # the RefinedC revision this port follows
URL="https://gitlab.mpi-sws.org/iris/refinedc.git"
CERBERUS="git+https://github.com/rems-project/cerberus.git#f11e6b335a687c1b77539f7e5695607d09dfc3ea"   # upstream's Makefile, builddep-pins
[[ $# -le 1 ]] || fail "usage: scripts/setup-upstream.sh [DIRECTORY]"
DIR="${1:-$REPO/deps/refinedc}"
command -v opam > /dev/null || fail "opam is not on the path (docs/SETUP.md)"
if ! { command -v bwrap > /dev/null && bwrap --ro-bind / / true > /dev/null 2>&1; }; then
  fail "opam's sandbox cannot start here (inside another sandbox, or bubblewrap missing). Run this where it can; it is never disabled for upstream's build."
fi

if [[ ! -e "$DIR" ]]; then
  mkdir -p "$(dirname "$DIR")"
  git clone --no-checkout -- "$URL" "$DIR"
  git -C "$DIR" checkout --detach "$PIN"
fi
DIR="$(cd "$DIR" && pwd -P)"
[[ "$(git -C "$DIR" rev-parse HEAD)" == "$PIN" ]] || fail "$DIR is not at the pinned revision $PIN"
[[ -z "$(git -C "$DIR" status --porcelain --untracked-files=no)" ]] || fail "$DIR has local changes to tracked files"

export OPAMROOT="$DIR/_opam-root"     # opam state of its own, inside the upstream checkout
export OPAMSWITCH="$DIR"              # the local switch is $DIR/_opam, where the reports look for coqc
if [[ ! -d "$OPAMROOT" ]]; then
  opam init --bare --no-setup
  opam repository add coq-released "https://coq.inria.fr/opam/released" --dont-select
  opam repository add iris-dev "https://gitlab.mpi-sws.org/iris/opam.git" --dont-select
fi
if [[ ! -d "$DIR/_opam" ]]; then
  # --no-install: this checkout holds opam files of its own (refinedc, coq-lithium), which opam would otherwise try
  # to install with the switch, before the Cerberus pin exists. `make builddep` below installs what they need.
  cap opam switch create "$DIR" ocaml-variants.4.14.2+options ocaml-option-flambda \
    --repositories=default,coq-released,iris-dev --no-switch --no-install --yes
fi
opam pin add -n -y cerberus-lib "$CERBERUS"
(cd "$DIR" && cap opam exec -- make builddep OPAMFLAGS=-y)
(cd "$DIR" && cap opam exec -- dune build frontend/main.exe theories)

for artifact in _opam/bin/coqc _opam/bin/coqdep _build/default/frontend/main.exe \
    _build/default/theories/typing/typing.vo _opam/lib/cerberus-lib/runtime; do
  [[ -e "$DIR/$artifact" ]] || fail "built, but $artifact is missing"
done
echo "setup-upstream: upstream RefinedC is built at $DIR ($(cd "$DIR" && opam exec -- coqc --version | head -n 1))"
