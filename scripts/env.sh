#!/usr/bin/env bash
# A developer convenience, sourced by the scripts of this repository: the pinned Lean first on PATH, where the fetched
# Cerberus package is (for the comparisons under scripts/upstream), and the resource wrapper `cap`. Nothing a user
# runs needs it, and it sets nothing that changes what Lake builds.

if [[ -n ${BASH_VERSION:-} ]]; then
  CC_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P)" || return 1
elif [[ -n ${ZSH_VERSION:-} ]]; then
  # shellcheck disable=SC2296  # zsh's name for the sourced file, on a line only zsh runs
  CC_ROOT="$(cd "$(dirname "${(%):-%x}")/.." && pwd -P)" || return 1
else
  echo "env.sh: source this file from bash or zsh" >&2
  return 2
fi
export CC_ROOT
# Cerberus as Lake fetched it for the frontend (frontend/lakefile.lean), with what the frontend's build made there
export CERB_WS="$CC_ROOT/.lake/packages/CerberusLean"
export CERB_PRODUCER="$CERB_WS/_build/default/backend/driver/main.exe"
export CERB_PRODUCER_PREFIX="$CERB_WS/_build/install/default"
export CERB_LEAN_RUNTIME="$CERB_WS/runtime"
export CERB_TESTS="$CERB_WS/tests"
CC_TOOLCHAIN="$(< "$CC_ROOT/lean-toolchain")" || return 1
export CC_TOOLCHAIN ELAN_TOOLCHAIN="$CC_TOOLCHAIN"
CC_LEAN_TOOLCHAIN="${CC_TOOLCHAIN//\//--}"
export CC_LEAN_TOOLCHAIN="${CC_LEAN_TOOLCHAIN//:/---}"
if [[ -d "${ELAN_HOME:-$HOME/.elan}/toolchains/$CC_LEAN_TOOLCHAIN/bin" ]]; then
  export PATH="${ELAN_HOME:-$HOME/.elan}/toolchains/$CC_LEAN_TOOLCHAIN/bin:$PATH"
fi

# `cap COMMAND...` runs COMMAND, under a memory cap where the machine has a `capped` command to give one
# (CAPPED_MEM_MAX is its limit) and as it stands everywhere else.
export CAPPED_MEM_MAX="${CAPPED_MEM_MAX:-40G}"
cap() { if command -v capped >/dev/null 2>&1; then capped "$@"; else "$@"; fi; }
if [[ -n ${BASH_VERSION:-} ]]; then export -f cap; fi
