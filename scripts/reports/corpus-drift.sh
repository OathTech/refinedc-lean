#!/usr/bin/env bash
# The corpus's generated modules: regenerate them from C and compare with the committed copies.
#
# For a source RefinedCExamples/<dir>/<base>.c the frontend prints generated_code.lean, generated_spec.lean and one
# generated_proof_<f>.lean per function. The side files the source imports from its own module path are hand-written
# and live beside them. The generated modules are committed in RefinedCExamples/<dir>/<base>/ and are never edited by hand.
# scripts/check-frontend.sh runs this.
#   scripts/reports/corpus-drift.sh [--refresh] [SOURCE…]
#     SOURCE    a source relative to RefinedCExamples/ (default: every source with committed modules)
#     --refresh write the printer's output over the committed copies (the generating command; commit the result)
# The translator is the one a user runs (`refinedc-frontend --out DIR FILE.c`), with the corpus's settings in
# RefinedCExamples/rc-project.toml. A directory's recipe.env is read for its
# `heartbeats=<source>.c:<function> <N> <reason>` and `recdepth=…` lines, `inc=<directory>` (an include directory,
# relative to the recipe or `$LIBXML2/…` for the external libxml2 tree, whose files are then named `libxml2/…` in the
# output; without the tree such a source is reported NOT RUN) and `def=<macro>`; any other key fails closed.
# Input: the built frontend (`lake build` in frontend/).
# A source the frontend is expected to refuse is listed in RefinedCExamples/EXPECTED-REFUSALS (tab-separated: the source, a
# text its refusal must contain, the reason it is accepted). Its refusal with that text is reported and is not a
# failure; a different failure is.
# Exit 0 when every committed copy equals the printer's output (or was refreshed) and every refusal is an expected
# one, 1 on drift, 2 when an input is missing or a process fails. Scratch under
# .tmp/consumer-input/, ephemeral.
set -o pipefail
# (Bash before 4.4 takes the expansion of an empty array for an unset variable)
if (( BASH_VERSINFO[0] > 4 || (BASH_VERSINFO[0] == 4 && BASH_VERSINFO[1] >= 4) )); then set -u; fi
REPO="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
cd "$REPO" || exit 2
source scripts/env.sh
REFRESH=0; SOURCES=()
LIBXML2="${LIBXML2:-$REPO/deps/libxml2}"   # the external libxml2 tree a recipe's `inc=$LIBXML2/…` line names
for a in "$@"; do case "$a" in --refresh) REFRESH=1;; *) SOURCES+=("$a");; esac; done
RCL="$REPO/frontend/.lake/build/bin/refinedc-frontend"
CORPUS="$REPO/RefinedCExamples"          # the corpus: a RefinedC project (its rc-project.toml) and the Lake package of its generated modules
OUT="$REPO/.tmp/consumer-input"; mkdir -p "$OUT"
[[ -x "$RCL" ]] || { echo "corpus-drift: missing $RCL (cd frontend && lake build)" >&2; exit 2; }
[[ -f "$CORPUS/rc-project.toml" ]] || { echo "corpus-drift: missing $CORPUS/rc-project.toml (the corpus's project file)" >&2; exit 2; }
if [[ ${#SOURCES[@]} -eq 0 ]]; then
  # every source with committed modules: a directory <dir>/<base>/ holding generated_code.lean, beside <dir>/<base>.c
  while IFS= read -r d; do
    SOURCES+=("${d#"$CORPUS/"}.c")
  done < <(find "$CORPUS" -name .lake -prune -o -name generated_code.lean -print | sed 's|/generated_code\.lean$||' | sort)
fi
[[ ${#SOURCES[@]} -gt 0 ]] || { echo "corpus-drift: no committed modules under $CORPUS and no source given" >&2; exit 2; }
# refusal SOURCE N: field N (2 the text, 3 the reason) of SOURCE's line in EXPECTED-REFUSALS, empty when it has none
refusal() { [[ ! -f "$CORPUS/EXPECTED-REFUSALS" ]] || awk -F'\t' -v s="$1" -v n="$2" '$1 == s { print $n; exit }' "$CORPUS/EXPECTED-REFUSALS"; }
if [[ -f "$CORPUS/EXPECTED-REFUSALS" ]]; then
  listed=$'\n'
  while IFS=$'\t' read -r source text reason; do
    [[ -z "$source" || "$source" == \#* ]] && continue
    [[ -n "$text" && -n "$reason" && -f "$CORPUS/$source" && "$listed" != *$'\n'"$source"$'\n'* ]] || {
      echo "corpus-drift: bad line in RefinedCExamples/EXPECTED-REFUSALS for '$source' (source<TAB>text<TAB>reason, an existing source, once)" >&2; exit 2; }
    listed+="$source"$'\n'
  done < "$CORPUS/EXPECTED-REFUSALS"
fi
red=0; regenerated=0; refused=0; notrun=0
for spec in "${SOURCES[@]}"; do
  rel="${spec#corpus:}"; root=corpus
  ORIGIN="$CORPUS"
  DEST="$CORPUS"
  dir="$(dirname "$rel")"; base="$(basename "$rel" .c)"
  [[ -f "$ORIGIN/$rel" ]] || { echo "FAIL: no source $ORIGIN/$rel" >&2; red=2; continue; }
  HEARTBEAT_ARGS=(); recipe_bad=0; needs_tree=0; labelled=0
  if [[ -f "$ORIGIN/$dir/recipe.env" ]]; then
    while IFS='=' read -r key val; do
      [[ -z "$key" || "$key" == \#* ]] && continue
      case "$key" in
        heartbeats|recdepth)
          [[ "$val" =~ ^[A-Za-z_0-9]+\.c:[A-Za-z_][A-Za-z_0-9]*\ [1-9][0-9]*\ .+$ ]] || { echo "FAIL: $dir/recipe.env: $key expects '<source>.c:<function> <N> <reason>', got '$val'" >&2; recipe_bad=1; }
          [[ "${val%%:*}" == "$base.c" ]] && HEARTBEAT_ARGS+=("--$key" "${val#*:}");;
        inc)
          # an include directory: relative to the recipe's directory, or under the external libxml2 tree as $LIBXML2/…
          case "$val" in
            \$LIBXML2|\$LIBXML2/*) [[ -d "$LIBXML2" ]] || needs_tree=1
              [[ $labelled = 1 ]] || { HEARTBEAT_ARGS+=(--external "$LIBXML2=libxml2"); labelled=1; }
              HEARTBEAT_ARGS+=(-I "$LIBXML2${val#\$LIBXML2}");;
            *) HEARTBEAT_ARGS+=(-I "$ORIGIN/$dir/$val");;
          esac;;
        def) HEARTBEAT_ARGS+=(-D "$val");;
        *) echo "FAIL: $dir/recipe.env: the key '$key' is not read here (heartbeats, recdepth, inc or def)" >&2; recipe_bad=1;;
      esac
    done < "$ORIGIN/$dir/recipe.env"
  fi
  [[ $recipe_bad = 0 ]] || { red=2; continue; }
  # a source translated against an external tree that this machine does not have is said, not failed
  [[ $needs_tree = 0 ]] || { echo "NOT RUN         $rel: needs the libxml2 tree at $LIBXML2 (set LIBXML2)"; notrun=$((notrun+1)); continue; }
  gen="$OUT/$root/$dir/$base"; rm -rf "$gen"; mkdir -p "$gen"
  SRCROOT="$ORIGIN"
  # the entry point prints the modules into the scratch (`--out`), the registration import and the side-file copies
  # included; its refusal (a preprocessor, frontend, translation or side-file error) is the source's FAIL
  if ! cap "$RCL" --out "$gen/modules" --budget-origin "the source's recipe.env" "${HEARTBEAT_ARGS[@]}" "$SRCROOT/$rel" > "$gen/check.out" 2> "$gen/check.err"; then
    text="$(refusal "$rel" 2)"
    if [[ -n "$text" ]] && grep -qF -- "$text" "$gen/check.err"; then
      echo "REFUSED         $rel: as expected ($(refusal "$rel" 3))"; refused=$((refused+1)); continue
    fi
    echo "FAIL (check)    $rel: $(grep -v '^Ignored attribute' "$gen/check.err" | tail -n 3 | head -c 400)"; red=2; continue
  fi
  regenerated=$((regenerated+1))
  [[ -s "$gen/modules/generated_code.lean" && -s "$gen/modules/generated_spec.lean" ]] || { echo "FAIL (port)     $rel: the printer wrote no generated_code.lean or generated_spec.lean"; red=2; continue; }
  gen="$gen/modules"
  # every module the printer wrote (code, spec, one proof module per function) and the side files, against the copy
  for f in "$gen"/*.lean; do
    m="$(basename "$f" .lean)"
    dst="$DEST/$dir/$base/$m.lean"
    if [[ $REFRESH = 1 ]]; then
      mkdir -p "$(dirname "$dst")"; cp "$f" "$dst"; echo "REFRESHED       $rel $m -> ${dst#"$REPO/"}"
    elif [[ ! -f "$dst" ]]; then
      echo "DRIFT           $rel $m: no committed copy at ${dst#"$REPO/"} (run with --refresh)"; [[ $red -eq 0 ]] && red=1
    elif cmp -s "$f" "$dst"; then
      echo "OK              $rel $m: the committed copy is the printer's output"
    else
      echo "DRIFT           $rel $m: the committed copy differs from the printer's output (diff below; run with --refresh and commit)"
      diff -u "$dst" "$f" | head -n 40; [[ $red -eq 0 ]] && red=1
    fi
  done
  # a committed module the printer no longer writes is drift too
  if [[ -d "$DEST/$dir/$base" ]]; then
    for f in "$DEST/$dir/$base"/*.lean; do
      [[ -e "$f" ]] || continue
      m="$(basename "$f" .lean)"
      [[ -f "$gen/$m.lean" ]] || { echo "DRIFT           $rel $m: committed at ${f#"$REPO/"}, not written by the printer"; [[ $red -eq 0 ]] && red=1; }
    done
  fi
done
echo "corpus-drift: ${#SOURCES[@]} source(s): $regenerated translated, $refused refused as expected$( [[ $notrun -eq 0 ]] || echo ", $notrun NOT RUN (external tree absent)" )"
exit $red
