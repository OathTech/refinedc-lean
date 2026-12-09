# Shared by scripts/upstream/check-caesium-map.sh (the map check), scripts/upstream/check-frontend-lean.sh and, for
# the expected refusals alone, scripts/upstream/check-frontend.sh: sourced after env.sh with REPO set. The differential's inputs and sources, and THE LINK TABLE
# (a source whose declared-only functions a sibling defines is run with that sibling linked — the
# `talloc` family from tutorial/t04_alloc.c, the `sl_` trio from examples/spinlock.c, the `latch_` pair from
# examples/latch.c; a linked t04_alloc.c brings spinlock.c with it).
LEAN_RUNTIME="$CERB_LEAN_RUNTIME"
ORACLE="$REPO/tests/upstream-reference"
W2="$REPO/.tmp/w2"; SRC="$W2/src"; IN="$W2/out"

# A source the frontend is expected to refuse: RefinedCExamples/EXPECTED-REFUSALS (source, a text the refusal must
# contain, the reason; the paths are upstream's too), read as scripts/reports/corpus-drift.sh reads it. A listed source
# refused with that text is reported REFUSED and is not a failure; any other failure of it is; a listed source that
# translates is STALE, which is red.
REFUSALS="$REPO/RefinedCExamples/EXPECTED-REFUSALS"
[[ -f "$REFUSALS" ]] || { echo "missing $REFUSALS" >&2; exit 2; }
refusal_field() { awk -F'\t' -v s="$1" -v n="$2" '$1 == s { print $n; exit }' "$REFUSALS"; }
refused_as_expected() {  # SOURCE STDERR-FILE
  local text; text="$(refusal_field "$1" 2)"
  [[ -n "$text" ]] && grep -qF -- "$text" "$2"
}
stale_refusal() {  # SOURCE: said and counted in `stale` when a source that translated is listed
  [[ -z "$(refusal_field "$1" 2)" ]] && return 0
  stale=$((stale+1)); echo "STALE           $1: listed in RefinedCExamples/EXPECTED-REFUSALS but not refused; remove the entry"
}

# The functions of a source that the syntax map does not print (scripts/upstream/caesium-map-known-gaps.tsv), sorted
GAPS="$REPO/scripts/upstream/caesium-map-known-gaps.tsv"
[[ -f "$GAPS" ]] || { echo "missing $GAPS" >&2; exit 2; }
known_gaps() { awk -F'\t' -v s="$1" '$1 == s { print $2 }' "$GAPS" | sort; }

# source → the siblings linked into its program (space-separated relative paths)
link_of() {
  case "$1" in
    examples/lock.c|examples/mpool.c|examples/paper_example_2_1.c|examples/paper_example_2_2.c|examples/talk_demo_alloc.c|examples/talk_demo_alloc_full.c|linux/casestudies/page_alloc.c)
      echo "examples/spinlock.c";;
    tutorial/t04_alloc.c) echo "examples/spinlock.c";;
    tutorial/VerifyThis/t02_ownership.c|tutorial/VerifyThis/t03_ownership_and_refinements.c|tutorial/t03_list.c|tutorial/t08_tree.c|tutorial/t11_tree_set.c)
      echo "tutorial/t04_alloc.c examples/spinlock.c";;
    tutorial/t05_main.c) echo "tutorial/t04_alloc.c examples/spinlock.c examples/latch.c";;
    *) echo "";;
  esac
}
# the `--link` arguments of a source, in LINKS
link_args() {
  local l ld lb
  LINKS=()
  for l in $(link_of "$1"); do
    ld="$(dirname "$l")"; lb="$(basename "$l" .c)"
    LINKS+=(--link "$l,$IN/$ld/$lb.i,$IN/$ld/$lb.json")
  done
}
# The sources: the Makefile's C_SRC, evaluated by make in the differential's scratch copy
sources_of_scratch() {
  (cd "$SRC" && make -s -f Makefile --eval="w2-c-src: ; @echo \$(C_SRC)" w2-c-src)
}
inputs_present() {
  [[ -f "$SRC/Makefile" ]] || return 1
  local rel dir base
  for rel in $(sources_of_scratch); do
    dir="$(dirname "$rel")"; base="$(basename "$rel" .c)"
    [[ -s "$IN/$dir/$base.i" && -s "$IN/$dir/$base.json" ]] || return 1
  done
  return 0
}
# The inputs: exactly the differential's; when any is missing the differential runs first (red then means red:
# differential_red is set and the caller's result is red). Exits 2 when the inputs are still missing.
differential_red=0
ensure_inputs() {
  if ! inputs_present; then
    echo "== inputs missing under $IN: running the differential (scripts/upstream/check-frontend.sh) to produce them =="
    scripts/upstream/check-frontend.sh > "$REPO/.tmp/check-frontend.log" 2>&1 \
      || { differential_red=1; echo "== the differential is RED (its log: .tmp/check-frontend.log): the inputs it produced are run, the result is red =="; }
    inputs_present || { echo "FAIL: the inputs are still missing after the differential" >&2; exit 2; }
  fi
}
