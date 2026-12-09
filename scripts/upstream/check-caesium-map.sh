#!/usr/bin/env bash
# THE MAP CHECK (a speedbump, not a gate; SYNTAX-MAP.md's open point 4):
# for every function of RefinedC's 57 C_SRC sources, the port term the map (frontend/CaesiumHarness/SyntaxMap.lean)
# produces — as the harness assembles it, with the harness's locations for the `global_*` parameters — compared with
# Coq's `vm_compute` normal form of the oracle's `impl_<f>` (tests/upstream-reference/<src>/generated_code.v, compiled
# UNCHANGED against RefinedC's built theories) applied to the same locations. Both sides are printed through one
# S-expression grammar (frontend/CaesiumHarness/SExp.lean over the port's types, scripts/upstream/caesium-map-sexp.v over
# caesium.lang's) and compared by scripts/upstream/caesium-map-compare.py with the two gmap orderings canonicalised. Because
# vm_compute unfolds the notations' definitions, the agreement covers more than the map's arms: offset_of over the
# printed struct layouts, StructInit's padding, AnnotExpr's SkipEs, i2v, val_of_loc of the globals, layout_of in
# f_args/f_local_vars, the pointer-arithmetic notations' operand swap, Switch's maps, the macros' expansions.
# WHAT IT DOES NOT COVER: the linked units' copies as mapped under another program's environment (the same map on the
# same AST), and the `global_x` bindings beyond consistency (both sides are given the harness's locations).
#
# INPUTS: the differential's (.tmp/w2/out; produced by scripts/upstream/check-frontend.sh when missing, as the execution
# leg does), the harness's printer frontend/.lake/build/bin/caesium-map-sexp (build CaesiumHarness first), and
# RefinedC's compiled theories deps/refinedc/_build/default/theories/{caesium,lithium} (.vo) with the switch's coqc
# deps/refinedc/_opam/bin/coqc — the user builds them in the switch (`cd deps/refinedc && dune build theories/caesium
# theories/lithium`); without them this check is RED with that message, never skipped.
# SCRATCH (ephemeral, under .tmp/mapcheck/): the typing prerequisites the oracle files require
# (refinedc.typing.{base,annotations} from deps/refinedc/theories/typing) and the one macro the 57 use
# (refinedc.examples.wrapping_add.wrapping_def from deps/refinedc/examples/proofs/wrapping_add) compiled once into the
# scratch and reused (rebuilt when their sources, the printer, coqc or the theories they require change: the stamp);
# the oracle copies with their Check.v files; the printed terms, logs and verdicts per source. NOTHING is written
# into deps/. RefinedC's own files and the oracle are compiled with RefinedC's dune flags for them (`-w` for the two
# notation warnings); ours (the printer, the Check.v files) without.
# Every Lean and Coq process runs under the memory cap (`cap`, CAPPED_MEM_MAX=16G) with a timeout. TWO SELF-TESTS, both
# required before a green means anything: the comparator's on synthetic terms first (an altered atom, a reordered Switch
# branch list, a missing or extra function and an unbalanced term are caught; reordered blocks and map entries are not),
# and on the first source compared, end to end on the real outputs: its printed terms with one label altered must come
# out exactly one DIFFERENT against Coq's results.
# EXPECTATIONS: a source listed in RefinedCExamples/EXPECTED-REFUSALS must be refused by the map's printer with the listed
# text; its functions are then counted as not run (a listed source that is printed is STALE, red). A function the map
# does not print must be listed in scripts/upstream/caesium-map-known-gaps.tsv, and every listed one must be such a
# function: it is counted as a known gap.
# GREEN iff: the self-test passes, every process succeeds, and over the sources EQUAL plus the known gaps plus the
# functions not run is the oracle's impl_ count (392 over the 57) with 0 DIFFERENT, 0 EXTRA, no other MISSING and no
# stale entry. The counts and the cost are printed either way.
# Usage: scripts/upstream/check-caesium-map.sh [NAME...]   (NAME restricts to sources whose relative path contains NAME; no match fails)
set -uo pipefail
REPO="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
cd "$REPO" || exit 2
source scripts/env.sh
source scripts/upstream/caesium-exec-common.sh
export CAPPED_MEM_MAX=16G
TIMEOUT=600
FILTER=("$@")
t_start=$(date +%s)

EXE="$REPO/frontend/.lake/build/bin/caesium-map-sexp"
RC="$REPO/deps/refinedc"
COQC="$RC/_opam/bin/coqc"
TH="$RC/_build/default/theories"
COQ="$REPO/.tmp/mapcheck/coq"; OUT="$REPO/.tmp/mapcheck/out"
# RefinedC's dune flags for its theories and the generated files; ours compile without them
FL_OURS=(-Q "$TH/caesium" caesium -Q "$TH/lithium" lithium -Q "$COQ/refinedc" refinedc -Q "$COQ/mapcheck" mapcheck)
FL_RC=("${FL_OURS[@]}" -w -notation-incompatible-prefix -w -redundant-canonical-projection)

[[ -x "$EXE" ]] || { echo "check-caesium-map: missing $EXE (build CaesiumHarness first)" >&2; exit 2; }
[[ -e "$LEAN_RUNTIME/libcore/std.core" ]] || { echo "check-caesium-map: missing the cerberus-lean runtime at $LEAN_RUNTIME" >&2; exit 2; }
[[ -x "$COQC" ]] || { echo "check-caesium-map: RED — no coqc at $COQC (RefinedC's opam switch)" >&2; exit 2; }
for vo in caesium/lang.vo caesium/notation.vo caesium/tactics.vo caesium/proofmode.vo lithium/definitions.vo lithium/syntax.vo; do
  [[ -f "$TH/$vo" ]] || { echo "check-caesium-map: RED — RefinedC's theories are not built: no $TH/$vo (the user: cd deps/refinedc && dune build theories/caesium theories/lithium, in its switch)" >&2; exit 2; }
done

echo "== the comparator's self-test =="
python3 -I scripts/upstream/caesium-map-compare.py --selftest || { echo "FAIL: the comparator's self-test is red (above): nothing compared" >&2; exit 2; }

ensure_inputs
read -r -a SOURCES <<< "$(sources_of_scratch)"
[[ ${#SOURCES[@]} -gt 0 ]] || { echo "FAIL: C_SRC evaluated to nothing" >&2; exit 2; }

# The prerequisites, compiled once into the scratch and reused while the stamp holds
PRE_SRC=("$RC/theories/typing/base.v" "$RC/theories/typing/annotations.v" "$RC/examples/proofs/wrapping_add/wrapping_def.v")
PRE_DST=(refinedc/typing/base.v refinedc/typing/annotations.v refinedc/examples/wrapping_add/wrapping_def.v)
for f in "${PRE_SRC[@]}"; do [[ -f "$f" ]] || { echo "check-caesium-map: RED — missing $f" >&2; exit 2; }; done
stamp="$( { "$COQC" --version; cat "${PRE_SRC[@]}" scripts/upstream/caesium-map-sexp.v "$TH"/caesium/{lang,notation,tactics,proofmode}.vo "$TH"/lithium/{definitions,syntax}.vo; } | sha256sum | cut -d' ' -f1)"
pre_ok=1
[[ -f "$COQ/.stamp" && "$(cat "$COQ/.stamp")" == "$stamp" ]] || pre_ok=0
for f in "${PRE_DST[@]}" mapcheck/SExp.v; do [[ -f "$COQ/${f%.v}.vo" ]] || pre_ok=0; done
if [[ $pre_ok = 1 ]]; then
  echo "== prerequisites: reused from $COQ (stamp ${stamp:0:12})"
else
  echo "== prerequisites: compiling refinedc.typing.{base,annotations}, refinedc.examples.wrapping_add.wrapping_def and the printer into $COQ =="
  rm -rf "$COQ"; mkdir -p "$COQ/refinedc/typing" "$COQ/refinedc/examples/wrapping_add" "$COQ/mapcheck"
  for i in 0 1 2; do cp "${PRE_SRC[$i]}" "$COQ/${PRE_DST[$i]}"; done
  cp scripts/upstream/caesium-map-sexp.v "$COQ/mapcheck/SExp.v"
  for f in "${PRE_DST[@]}"; do
    (cd "$COQ" && cap timeout "$TIMEOUT" "$COQC" "${FL_RC[@]}" "$f") > "$COQ/${f%.v}.log" 2>&1 \
      || { echo "FAIL: coqc $f (rc $?; log $COQ/${f%.v}.log)" >&2; exit 2; }
  done
  (cd "$COQ" && cap timeout "$TIMEOUT" "$COQC" "${FL_OURS[@]}" mapcheck/SExp.v) > "$COQ/mapcheck/SExp.log" 2>&1 \
    || { echo "FAIL: coqc mapcheck/SExp.v (rc $?; log $COQ/mapcheck/SExp.log)" >&2; exit 2; }
  echo "$stamp" > "$COQ/.stamp"
fi
if grep -q -i 'warning' "$COQ/mapcheck/SExp.log"; then echo "FAIL: the printer compiled with warnings (fixed, never suppressed): $COQ/mapcheck/SExp.log" >&2; exit 2; fi

rm -rf "$OUT" "$COQ/mapcheck/oracle"; mkdir -p "$OUT"
total=0; fail=0; expected_total=0; equal=0; different=0; missing=0; extra=0; e2e_done=0
known=0; refused=0; refused_fns=0; stale=0
for rel in "${SOURCES[@]}"; do
  if [[ ${#FILTER[@]} -gt 0 ]]; then
    keep=0; for n in "${FILTER[@]}"; do [[ "$rel" == *"$n"* ]] && keep=1; done; [[ $keep = 1 ]] || continue
  fi
  total=$((total+1))
  dir="$(dirname "$rel")"; base="$(basename "$rel" .c)"; tag="$(echo "$rel" | tr '/' '_')"
  orc="$ORACLE/$dir/$base/generated_code.v"
  if [[ ! -f "$orc" ]]; then fail=$((fail+1)); echo "FAIL (oracle)   $rel: no $orc"; continue; fi
  expected=$(grep -c '^  Definition impl_' "$orc" || true); expected_total=$((expected_total + expected))
  od="$COQ/mapcheck/oracle/$dir/$base"; mkdir -p "$od"; cp "$orc" "$od/generated_code.v"
  module="mapcheck.oracle.${dir//\//.}.$base"
  lean="$OUT/$tag.lean.sexp"; cout="$OUT/$tag.coq.out"
  # the map's side: the program as the harness assembles it
  link_args "$rel"
  cap timeout "$TIMEOUT" env LEAN_ABORT_ON_PANIC=1 "$EXE" --runtime "$LEAN_RUNTIME" --source "$rel" --cpp "$IN/$dir/$base.i" \
    "${LINKS[@]}" "$IN/$dir/$base.json" > "$lean" 2> "$OUT/$tag.lean.err"
  rc=$?
  if [[ $rc -eq 124 || $rc -eq 137 ]]; then fail=$((fail+1)); echo "FAIL (printer)  $rel: timed out after ${TIMEOUT}s or killed by the memory cap (rc $rc)"; continue; fi
  if [[ $rc -ge 2 ]] && refused_as_expected "$rel" "$OUT/$tag.lean.err"; then
    refused=$((refused+1)); refused_fns=$((refused_fns + expected)); expected_total=$((expected_total - expected))
    echo "REFUSED         $rel: as expected ($(refusal_field "$rel" 3)); $expected function(s) not run"; continue
  fi
  if [[ $rc -ge 2 ]]; then fail=$((fail+1)); echo "FAIL (printer)  $rel: $(head -c 300 "$OUT/$tag.lean.err")"; continue; fi
  stale_refusal "$rel"
  # Coq's side: the oracle compiled unchanged, then every impl_ at the harness's locations
  python3 -I scripts/upstream/caesium-map-compare.py gen "$orc" "$lean" "$module" "$od/Check.v" > "$OUT/$tag.gen.log" 2>&1 \
    || { fail=$((fail+1)); echo "FAIL (gen)      $rel: $(tail -n 1 "$OUT/$tag.gen.log")"; continue; }
  (cd "$COQ" && cap timeout "$TIMEOUT" "$COQC" "${FL_RC[@]}" "mapcheck/oracle/$dir/$base/generated_code.v") > "$OUT/$tag.coqc.log" 2>&1 \
    || { fail=$((fail+1)); echo "FAIL (coqc)     $rel: the oracle file does not compile (rc $?; $OUT/$tag.coqc.log)"; continue; }
  (cd "$COQ" && cap timeout "$TIMEOUT" "$COQC" "${FL_OURS[@]}" "mapcheck/oracle/$dir/$base/Check.v") > "$cout" 2> "$OUT/$tag.check.log" \
    || { fail=$((fail+1)); echo "FAIL (coqc)     $rel: Check.v (rc $?; $OUT/$tag.check.log)"; continue; }
  # the comparison
  python3 -I scripts/upstream/caesium-map-compare.py compare "$orc" "$lean" "$cout" > "$OUT/$tag.compare" 2>&1
  summary=$(grep '^== compare:' "$OUT/$tag.compare" | tail -n 1)
  if [[ -z "$summary" ]]; then fail=$((fail+1)); echo "FAIL (compare)  $rel: $(tail -n 1 "$OUT/$tag.compare")"; continue; fi
  read -r e d m x < <(echo "$summary" | sed -E 's/.*impl_, ([0-9]+) equal, ([0-9]+) different, ([0-9]+) missing, ([0-9]+) extra/\1 \2 \3 \4/')
  # the functions the map does not print must be exactly this source's known gaps
  gaps="$(known_gaps "$rel")"
  unprinted="$(sed -nE 's/^MISSING +([^:]+): not printed by the map.*/\1/p' "$OUT/$tag.compare" | sort)"
  g=0
  if [[ -n "$gaps$unprinted" ]]; then
    if [[ "$gaps" == "$unprinted" ]]; then g=$(wc -l <<< "$gaps"); m=$((m-g))
    else echo "GAPS            $rel: the map does not print [${unprinted//$'\n'/ }]; ${GAPS#"$REPO/"} lists [${gaps//$'\n'/ }] (a new gap, or a stale line)"; stale=$((stale+1)); fi
  fi
  equal=$((equal+e)); different=$((different+d)); missing=$((missing+m)); extra=$((extra+x)); known=$((known+g))
  if [[ $((d + m + x)) -eq 0 && $((e + g)) -eq $expected ]]; then echo "OK              $rel: $e function(s) equal$([[ $g -eq 0 ]] || echo ", $g known gap(s): ${gaps//$'\n'/ }")"
  else echo "RED             $rel: $e equal, $d different, $m missing, $x extra (the oracle has $expected; $OUT/$tag.compare)"; grep -v '^EQUAL' "$OUT/$tag.compare" | grep -v '^== compare' | head -n 5; continue; fi
  # the end-to-end self-test, once: the first function's init label altered on the map's side must be the one DIFFERENT
  if [[ $e2e_done = 0 && $g -eq 0 ]]; then
    e2e_done=1
    sed '0,/(init /s//(init altered-/' "$lean" > "$OUT/$tag.altered.sexp"
    python3 -I scripts/upstream/caesium-map-compare.py compare "$orc" "$OUT/$tag.altered.sexp" "$cout" > "$OUT/$tag.altered.compare" 2>&1
    asum=$(grep '^== compare:' "$OUT/$tag.altered.compare" | tail -n 1)
    read -r ae ad am ax < <(echo "$asum" | sed -E 's/.*impl_, ([0-9]+) equal, ([0-9]+) different, ([0-9]+) missing, ([0-9]+) extra/\1 \2 \3 \4/')
    if [[ -n "$asum" && "$ae" -eq $((expected - 1)) && "$ad" -eq 1 && "$am" -eq 0 && "$ax" -eq 0 ]]; then
      echo "ok: the end-to-end self-test on $rel: one altered term, one DIFFERENT ($OUT/$tag.altered.compare)"
    else fail=$((fail+1)); echo "FAIL (selftest) $rel: an altered term was NOT caught end to end: ${asum:-no summary} ($OUT/$tag.altered.compare)"; fi
  fi
done
[[ $total -gt 0 ]] || { echo "FAIL: no source matched the filter" >&2; exit 2; }
[[ $e2e_done = 1 ]] || { fail=$((fail+1)); echo "FAIL: no source compared equal, so the end-to-end self-test did not run"; }
t_end=$(date +%s)
echo "== check-caesium-map: $equal equal, $known known gap(s), $different different, $missing missing, $extra extra, and $refused_fns not run in $refused source(s) refused as expected (the oracle: $((expected_total + refused_fns)) impl_ definitions) over $total source(s), $fail failing, $stale stale or unlisted entries; differential red: $differential_red; $((t_end - t_start)) s (verdicts: $OUT/*.compare) =="
[[ $fail -eq 0 && $stale -eq 0 && $different -eq 0 && $missing -eq 0 && $extra -eq 0 && $((equal + known)) -eq $expected_total && $differential_red -eq 0 ]]
