#!/usr/bin/env bash
# A check of this example for the developers of the repository: translate every source, compare with the committed
# modules, build, and see the one deliberate false contract fail. What a user types is in README.md; nothing here is
# needed to use the example.
#   examples/project/check.sh
set -uo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")" || exit 2
source ../../scripts/env.sh || exit 2
# This checkout already has the dependencies: reuse them instead of fetching a second copy for the example.
[[ -e .lake/packages ]] || { mkdir -p .lake && ln -s ../../../.lake/packages .lake/packages; }
red=0
cap lake -q exe refinedc-frontend src/alignment_sar.c src/example.c src/spinlock.c src/paper_example_2_1.c \
  src/ordered_free.c src/pointers.c src/provider_context.c src/provider_code_import.c src/array_pointer_compare.c \
  src/buffer_pointer_compare.c src/t03_list.c src/array_compare_without_owner.c || { echo "RED: a source is refused (above)"; red=1; }
if [[ -n "$(git status --porcelain -- ExampleProject)" ]]; then
  git status --short -- ExampleProject; echo "RED: the committed modules are not what the translator prints (above)"; red=1
fi
cap lake build || { echo "RED: a proof that should build does not (above)"; red=1; }
# The deliberate false contract: the function compares pointers into an array it was given no ownership of.
if cap lake build ExampleProject.src.array_compare_without_owner.generated_proof_without_owner > /dev/null 2>&1; then
  echo "RED: without_owner was not rejected"; red=1
fi
if [[ $red = 0 ]]; then echo "examples/project: as expected (${SECONDS}s)"; else echo "examples/project: RED (${SECONDS}s)"; exit 1; fi
