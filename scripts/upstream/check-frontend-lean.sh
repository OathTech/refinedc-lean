#!/usr/bin/env bash
# THE LEAN PRINTER'S CHECK (a speedbump, not a gate): for every one of RefinedC's 57 C_SRC sources, `refinedc-frontend --lean` prints `generated_code.lean` into the
# test package frontend/tests/lean (under the Coq path: refinedc/<dir>/<base>/), the module is elaborated against the
# port (`lake build` of the one module, through `cap`; the test package is an extension consumer — it requires
# the tactic package `RefinedC.Tactics` for the typing automation the printed specs' `solve_type_proper`
# obligations run, registering nothing of its own, while the code modules import the port alone, so the verdicts below
# are the port's), and THE KERNEL decides, per function, whether its `impl_<f>`
# at the harness's locations is equal to the term the map (frontend/CaesiumHarness/SyntaxMap.lean) produces —
# quoted as Lean source by `caesium-map-lean` (frontend/CaesiumHarness/LeanQuote.lean) into `check_code.lean` beside the
# module, decided by LeanCheck.lean's `map_check` (`Eq.refl` first, the decidable equality reduced by the kernel when
# the terms are not definitionally equal), one verdict line per function. The map's term is the same term the Coq
# map check (scripts/upstream/check-caesium-map.sh) sets against Coq's normal form of the oracle's impl_, so the two checks
# together tie the Lean text to the Coq text through one term.
# INPUTS: the differential's (.tmp/w2/out; produced by scripts/upstream/check-frontend.sh when missing, as the other legs
# do), frontend/.lake/build/bin/refinedc-frontend and frontend/.lake/build/bin/caesium-map-lean (build both first).
# TWO SELF-TESTS, both required before a green means anything: `map_check` on a hand-written pair that differs must say
# DIFFERENT and on an equal pair EQUAL (LeanCheck's own fixture, compiled here), and on the first source compared end to
# end: its check module with one quoted term altered must come out exactly one DIFFERENT.
# In both legs a source listed in RefinedCExamples/EXPECTED-REFUSALS must be refused with the listed text (reported
# REFUSED, its functions counted as not run; a listed source that translates is STALE, red), and a function the map does
# not print (UNMAPPED here) must be one of scripts/upstream/caesium-map-known-gaps.tsv, as in the Coq map check.
# GREEN for the 57's leg iff: the self-tests pass, every module elaborates, every process succeeds, every module prints
# as many `impl_` as the oracle has, and over the sources EQUAL plus the known gaps plus the functions not run is the
# oracle's impl_ count (392 over the 57) with 0 DIFFERENT, 0 STUCK, 0 ERROR, 0 missing and no other UNMAPPED. The counts
# and the cost are printed either way; the verdicts stay under .tmp/w2-lean/check/.
# THE EXAMPLES' LEG: the same kernel comparison for the library's own examples. For every source under
# RefinedCExamples/ with a committed `generated_code.lean`, each `impl_<f>` of the library's module
# RefinedCExamples.<dir>.<base>.generated_code (built by `lake build` at the root; nothing is printed a second time) is
# compared with the map's term for the same source. The map reads the preprocessed text and the Cabs JSON that the
# drift report (scripts/reports/corpus-drift.sh, run here first; it must be green) leaves in the translator's scratch,
# .lake/refinedc-frontend/ of the repository. No sibling source is linked. A source the drift report did not run (the
# external libxml2 tree absent) is NOT RUN here too, and said. GREEN iff every committed function is EQUAL or a known gap.
# What this leg adds to the drift report (the committed modules are the printer's output) and the 57's leg (the
# printer agrees with the map on upstream's sources): the same agreement on the Lean-annotated copies and on the sources
# that are not upstream's (extra/, libxml2/).
# THE EXIT: both legs green. With -c the examples' leg alone decides.
# Usage: scripts/upstream/check-frontend-lean.sh [-k] [-c] [NAME...]
#   -k      keep the generated and check modules present (skip the printers; the kernel checks still run)
#   -c      the library's examples only (skip upstream's 57 sources; needs no upstream checkout)
#   NAME    restrict to sources whose relative path contains NAME (no match is a failure)
set -uo pipefail
REPO="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
cd "$REPO" || exit 2
source scripts/env.sh
source scripts/upstream/caesium-exec-common.sh
TIMEOUT=1800
KEEP=0; CORPUS_ONLY=0; FILTER=()
for a in "$@"; do case "$a" in -k) KEEP=1;; -c) CORPUS_ONLY=1;; *) FILTER+=("$a");; esac; done
t_start=$(date +%s)

EXE="$REPO/frontend/.lake/build/bin/refinedc-frontend"
QUOTE="$REPO/frontend/.lake/build/bin/caesium-map-lean"
PKG="$REPO/frontend/tests/lean"
OUT="$REPO/.tmp/w2-lean/check"
[[ -x "$EXE" ]] || { echo "check-frontend-lean: missing $EXE (build RefinedCFrontend first)" >&2; exit 2; }
[[ -x "$QUOTE" ]] || { echo "check-frontend-lean: missing $QUOTE (build CaesiumHarness first)" >&2; exit 2; }
[[ -f "$PKG/lakefile.toml" && -f "$PKG/LeanCheck.lean" ]] || { echo "check-frontend-lean: missing the test package $PKG" >&2; exit 2; }
[[ -e "$LEAN_RUNTIME/libcore/std.core" ]] || { echo "check-frontend-lean: missing the cerberus-lean runtime at $LEAN_RUNTIME" >&2; exit 2; }
mkdir -p "$OUT"

# the verdict lines of a check module's run: `MAPCHECK f VERDICT …` and `MAPCHECK-TOTAL n`
verdicts() { grep -oE 'MAPCHECK(-TOTAL)? [^ ]+( [A-Z]+)?.*' "$1" | sed -E 's/^(MAPCHECK[^ ]* [^ ]+ [A-Z]+).*/\1/'; }
count_verdict() { grep -cE "^MAPCHECK [^ ]+ $2\$" "$1" || true; }
# a printed module's own warnings: the lines on its path (`warning: <path>:l:c: msg` from `lake build`, `<path>:l:c:
# warning: msg` from `lean`); the dependencies' standing warnings, which Lake replays into every log, are on other paths.
# EVERY own warning is recorded — the distinct messages in order of first occurrence, each with its count when it
# repeats — never the first alone, so a new linter warning is not masked by a standing one; each message is cut to 80
# characters after the dedup, so two distinct messages sharing a prefix stay two
own_warnings() {  # LOG PATH (the module's, under the test package) → `msg1 (×n); warning: msg2 …`, empty when none
  grep -E "warning" "$1" | grep -F "$2:" | sed -E 's/^warning: [^ ]+: //; s/^[^ ]+: warning: //' \
    | awk '{ c[$0]++; if (c[$0] == 1) o[++n] = $0 }
           END { for (i = 1; i <= n; i++) printf "%s%s%s", (i > 1 ? "; warning: " : ""), substr(o[i], 1, 80), (c[o[i]] > 1 ? " (×" c[o[i]] ")" : "") }'
}
with_warning() {  # STATUS LOG PATH → the status, the module's own warnings joined when it elaborates
  local w; [[ "$1" == elaborates* ]] || { echo "$1"; return; }
  w="$(own_warnings "$2" "$3")"; if [[ -n "$w" ]]; then echo "$1, warning: $w"; else echo "$1"; fi
}

echo "== the check support: building LeanCheck (and the port it imports) =="
(cd "$PKG" && cap timeout "$TIMEOUT" lake build LeanCheck) > "$OUT/leancheck.log" 2>&1 \
  || { echo "FAIL: LeanCheck does not build (rc $?; $OUT/leancheck.log)" >&2; tail -n 20 "$OUT/leancheck.log" >&2; exit 2; }

echo "== the comparator's self-test: map_check on a differing pair and on an equal pair =="
cat > "$OUT/selftest.lean" <<'EOF'
import LeanCheck
open RefinedC.Caesium
def selftest_a : function := { f_args := [("x", it_layout i32)], f_local_vars := [], f_init := "#0", f_code := <[ "#0" := Return (use{IntOp i32} ("x")) ]> ∅ }
def selftest_b : function := { f_args := [("x", it_layout i32)], f_local_vars := [], f_init := "#0", f_code := <[ "#0" := Return (use{IntOp i32} ("y")) ]> ∅ }
def selftest_c : function := { f_args := [("x", it_layout i32)], f_local_vars := [], f_init := "#0", f_code := <[ "#1" := Goto "#0" ]> (<[ "#0" := Return (use{IntOp i32} ("x")) ]> ∅) }
def selftest_d : function := { f_args := [("x", it_layout i32)], f_local_vars := [], f_init := "#0", f_code := <[ "#0" := Return (use{IntOp i32} ("x")) ]> (<[ "#1" := Goto "#0" ]> ∅) }
map_check equal : selftest_a = { f_args := [("x", (Layout 4 2))], f_local_vars := [], f_code := list_to_map [("#0", (Return (Deref Na1Ord (IntOp (IntType 2 true)) true (Var "x"))))], f_init := "#0" }
map_check differing : selftest_b = { f_args := [("x", (Layout 4 2))], f_local_vars := [], f_code := list_to_map [("#0", (Return (Deref Na1Ord (IntOp (IntType 2 true)) true (Var "x"))))], f_init := "#0" }
map_check reordered : selftest_c = selftest_d
map_check missing : selftest_nonexistent = selftest_a
map_check_unmapped refused "the self-test's refusal"
map_check_summary 5
EOF
(cd "$PKG" && cap timeout "$TIMEOUT" lake env lean -DautoImplicit=false "$OUT/selftest.lean") > "$OUT/selftest.out" 2>&1
verdicts "$OUT/selftest.out" > "$OUT/selftest.verdicts"
selftest_ok=1
grep -qE '^MAPCHECK equal EQUAL$' "$OUT/selftest.verdicts" || selftest_ok=0
grep -qE '^MAPCHECK differing DIFFERENT$' "$OUT/selftest.verdicts" || selftest_ok=0
grep -qE '^MAPCHECK reordered EQUAL$' "$OUT/selftest.verdicts" || selftest_ok=0
grep -q 'MAPCHECK reordered EQUAL decide' "$OUT/selftest.out" || selftest_ok=0
grep -qE '^MAPCHECK missing ERROR$' "$OUT/selftest.verdicts" || selftest_ok=0
grep -qE '^MAPCHECK refused UNMAPPED$' "$OUT/selftest.verdicts" || selftest_ok=0
grep -qE '^MAPCHECK-TOTAL 5$' "$OUT/selftest.verdicts" || selftest_ok=0
if [[ $selftest_ok = 1 ]]; then echo "ok: the self-test's five verdicts are as expected (EQUAL rfl, DIFFERENT, EQUAL decide on a reordered map, ERROR, UNMAPPED)"
else echo "FAIL: the comparator's self-test is red: $(cat "$OUT/selftest.verdicts" | tr '\n' ' ') ($OUT/selftest.out)" >&2; exit 2; fi

# unmapped_are_gaps SOURCE VERDICTS: sets g to the number of UNMAPPED functions when they are exactly the source's known gaps
unmapped_are_gaps() {
  local gaps unmapped
  gaps="$(known_gaps "$1")"; unmapped="$(sed -nE 's/^MAPCHECK ([^ ]+) UNMAPPED$/\1/p' "$2" | sort)"; g=0
  [[ -n "$gaps$unmapped" ]] || return 0
  if [[ "$gaps" == "$unmapped" ]]; then g=$(wc -l <<< "$gaps"); return 0; fi
  echo "GAPS            $1: the map does not print [${unmapped//$'\n'/ }]; ${GAPS#"$REPO/"} lists [${gaps//$'\n'/ }] (a new gap, or a stale line)"; return 1
}
# e2e_selftest CHECK.lean FUNCTIONS: once per run, on a module with every function equal: one altered term, one DIFFERENT
e2e_selftest() {
  [[ $e2e_done = 0 ]] || return 0
  e2e_done=1
  local alt="${1%.lean}_altered.lean" ae ad
  sed '0,/f_init := "#0" }/s//f_init := "#altered" }/' "$1" > "$alt"
  (cd "$PKG" && cap timeout "$TIMEOUT" lake env lean -DautoImplicit=false "$alt") > "$OUT/altered.out" 2>&1
  verdicts "$OUT/altered.out" > "$OUT/altered.verdicts"
  ae=$(count_verdict "$OUT/altered.verdicts" EQUAL); ad=$(count_verdict "$OUT/altered.verdicts" DIFFERENT)
  rm -f "$alt"
  if [[ "$ae" -eq $(($2 - 1)) && "$ad" -eq 1 ]]; then echo "ok: the end-to-end self-test on ${1#"$REPO/"}: one altered term, one DIFFERENT"
  else fail=$((fail+1)); echo "FAIL (selftest) ${1#"$REPO/"}: an altered term was NOT caught end to end: $ae equal, $ad different ($OUT/altered.out)"; fi
}

if [[ $CORPUS_ONLY = 1 ]]; then
  SOURCES=()
else
  ensure_inputs
  read -r -a SOURCES <<< "$(sources_of_scratch)"
  [[ ${#SOURCES[@]} -gt 0 ]] || { echo "FAIL: C_SRC evaluated to nothing" >&2; exit 2; }
fi

total=0; fail=0; expected_total=0; equal=0; equal_rfl=0; equal_decide=0; different=0; stuck=0; error=0; unmapped=0; missing=0; e2e_done=0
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
  gen="$PKG/refinedc/$dir/$base"; mkdir -p "$gen"
  module="refinedc.${dir//\//.}.$base.generated_code"
  if [[ $KEEP = 0 || ! -s "$gen/generated_code.lean" ]]; then
    rm -f "$gen/generated_code.lean"
    if ! LEAN_ABORT_ON_PANIC=1 cap timeout "$TIMEOUT" "$EXE" --lean --runtime "$LEAN_RUNTIME" --root "$SRC" --source "$rel" --cpp "$IN/$dir/$base.i" --coq-root refinedc --out "$gen" "$IN/$dir/$base.json" 2> "$OUT/$tag.port.err"; then
      if refused_as_expected "$rel" "$OUT/$tag.port.err"; then
        refused=$((refused+1)); refused_fns=$((refused_fns + expected)); expected_total=$((expected_total - expected))
        echo "REFUSED         $rel: as expected ($(refusal_field "$rel" 3)); $expected function(s) not run"; continue
      fi
      fail=$((fail+1)); echo "FAIL (port)     $rel: $(grep -v '^Ignored attribute' "$OUT/$tag.port.err" | head -c 300)"; continue
    fi
    stale_refusal "$rel"
  fi
  if [[ $KEEP = 0 || ! -s "$gen/check_code.lean" ]]; then
    link_args "$rel"
    cap timeout "$TIMEOUT" env LEAN_ABORT_ON_PANIC=1 "$QUOTE" --runtime "$LEAN_RUNTIME" --source "$rel" --cpp "$IN/$dir/$base.i" \
      "${LINKS[@]}" --module "$module" --out "$gen/check_code.lean" "$IN/$dir/$base.json" > "$OUT/$tag.quote.out" 2> "$OUT/$tag.quote.err"
    rc=$?
    if [[ $rc -ge 2 ]]; then fail=$((fail+1)); echo "FAIL (quoter)   $rel: $(head -c 300 "$OUT/$tag.quote.err")"; continue; fi
  fi
  # the printed side's function count: every `impl_` of the oracle and no other (an extra definition the quoter does
  # not list would otherwise go unchecked)
  printed=$(grep -c '^  def impl_' "$gen/generated_code.lean" || true)
  if [[ $printed -ne $expected ]]; then
    fail=$((fail+1)); echo "FAIL (count)    $rel: $printed impl_ definition(s) printed, the oracle has $expected"; continue
  fi
  # the generated module elaborated against the port
  (cd "$PKG" && cap timeout "$TIMEOUT" lake build "$module") > "$OUT/$tag.build.log" 2>&1
  rc=$?
  if [[ $rc -ne 0 ]]; then
    fail=$((fail+1)); echo "FAIL (elab)     $rel: generated_code.lean does not elaborate (rc $rc; $OUT/$tag.build.log)"
    grep -E "error" "$OUT/$tag.build.log" | head -n 3; continue
  fi
  # a warning of the module's own (a linter's: L-namecheck when the printer lets a `__` name through) is red
  w="$(own_warnings "$OUT/$tag.build.log" "refinedc/$dir/$base/generated_code.lean")"
  if [[ -n "$w" ]]; then fail=$((fail+1)); echo "FAIL (warn)     $rel: generated_code.lean elaborates with a warning of its own: $w ($OUT/$tag.build.log)"; continue; fi
  # the kernel's verdicts
  (cd "$PKG" && cap timeout "$TIMEOUT" lake env lean -DautoImplicit=false "$gen/check_code.lean") > "$OUT/$tag.check.out" 2>&1
  rc=$?
  verdicts "$OUT/$tag.check.out" > "$OUT/$tag.verdicts"
  e=$(count_verdict "$OUT/$tag.verdicts" EQUAL); d=$(count_verdict "$OUT/$tag.verdicts" DIFFERENT)
  s=$(count_verdict "$OUT/$tag.verdicts" STUCK); x=$(count_verdict "$OUT/$tag.verdicts" ERROR); u=$(count_verdict "$OUT/$tag.verdicts" UNMAPPED)
  er=$(grep -c 'EQUAL rfl' "$OUT/$tag.check.out" || true); ed=$(grep -c 'EQUAL decide' "$OUT/$tag.check.out" || true)
  listed=$(grep -oE '^MAPCHECK-TOTAL [0-9]+' "$OUT/$tag.verdicts" | awk '{print $2}'); listed=${listed:-0}
  m=$((expected - e - d - s - x - u)); [[ $m -lt 0 ]] && m=0
  if unmapped_are_gaps "$rel" "$OUT/$tag.verdicts"; then u=$((u-g)); else stale=$((stale+1)); fi
  equal=$((equal+e)); equal_rfl=$((equal_rfl+er)); equal_decide=$((equal_decide+ed)); different=$((different+d)); stuck=$((stuck+s)); error=$((error+x)); unmapped=$((unmapped+u)); missing=$((missing+m)); known=$((known+g))
  if [[ $rc -ne 0 && $rc -ne 1 ]]; then fail=$((fail+1)); echo "FAIL (check)    $rel: the check module's run failed (rc $rc; $OUT/$tag.check.out)"; continue; fi
  if [[ $((e + g)) -eq $expected && $d -eq 0 && $s -eq 0 && $x -eq 0 && $u -eq 0 && $listed -eq $expected ]]; then
    echo "OK              $rel: $e function(s) equal ($er rfl, $ed decide)$([[ $g -eq 0 ]] || echo ", $g known gap(s): $(known_gaps "$rel" | tr '\n' ' ')")"
  else
    echo "RED             $rel: $e equal, $d different, $s stuck, $x error, $u unmapped, $m missing (the oracle has $expected, the quoter listed $listed; $OUT/$tag.verdicts)"
    grep -vE 'EQUAL|MAPCHECK-TOTAL' "$OUT/$tag.verdicts" | head -n 5; continue
  fi
  [[ $g -gt 0 ]] || e2e_selftest "$gen/check_code.lean" "$expected"
done
if [[ $CORPUS_ONLY = 0 ]]; then
  [[ $total -gt 0 ]] || { echo "FAIL: no source matched the filter" >&2; exit 2; }
  [[ $e2e_done = 1 ]] || { fail=$((fail+1)); echo "FAIL: no source compared equal, so the end-to-end self-test did not run"; }
fi
upstream_green=1
[[ $fail -eq 0 && $stale -eq 0 && $different -eq 0 && $stuck -eq 0 && $error -eq 0 && $unmapped -eq 0 && $missing -eq 0 && $((equal + known)) -eq $expected_total && $differential_red -eq 0 ]] || upstream_green=0

echo "== the library's examples: RefinedCExamples.<dir>.<base>.generated_code against the map's terms =="
EXAMPLES="$REPO/RefinedCExamples"
SCRATCH="$REPO/.lake/refinedc-frontend/RefinedCExamples"   # the translator's scratch: <dir>/<base>/<base>.{i,json}
XOUT="$REPO/.tmp/w2-lean/examples"; rm -rf "$XOUT"; mkdir -p "$XOUT"
# the drift report regenerates every example, which leaves this run's preprocessed text and Cabs JSON in the scratch
bash scripts/reports/corpus-drift.sh > "$XOUT/corpus-drift.log" 2>&1 \
  || { echo "FAIL: the drift report is not green (rc $?; ${XOUT#"$REPO/"}/corpus-drift.log): the examples' inputs are not this tree's" >&2; exit 2; }
xtotal=0; xfail=0; xok=0; xrefused=0; xnotrun=0; xequal=0; xknown=0; xfns=0
while IFS= read -r d; do
  rel="${d#"$EXAMPLES/"}.c"
  if [[ ${#FILTER[@]} -gt 0 ]]; then
    keep=0; for n in "${FILTER[@]}"; do [[ "$rel" == *"$n"* ]] && keep=1; done; [[ $keep = 1 ]] || continue
  fi
  xtotal=$((xtotal+1))
  dir="$(dirname "$rel")"; base="$(basename "$rel" .c)"; X="$XOUT/$(echo "$rel" | tr '/' '_')"
  printed=$(grep -c '^  def impl_' "$d/generated_code.lean" || true)
  if grep -qE "^NOT RUN +$rel:" "$XOUT/corpus-drift.log"; then
    xnotrun=$((xnotrun+1)); echo "NOT RUN         $rel: the drift report did not regenerate it ($printed function(s) not compared)"; continue
  fi
  [[ -s "$SCRATCH/$dir/$base/$base.i" && -s "$SCRATCH/$dir/$base/$base.json" ]] \
    || { xfail=$((xfail+1)); echo "FAIL (inputs)   $rel: no $base.i and $base.json in ${SCRATCH#"$REPO/"}/$dir/$base"; continue; }
  cap timeout "$TIMEOUT" env LEAN_ABORT_ON_PANIC=1 "$QUOTE" --runtime "$LEAN_RUNTIME" --source "$rel" --cpp "$SCRATCH/$dir/$base/$base.i" \
    --module "RefinedCExamples.${dir//\//.}.$base.generated_code" --out "$X.check_code.lean" "$SCRATCH/$dir/$base/$base.json" > "$X.quote.out" 2> "$X.quote.err"
  if [[ $? -ge 2 ]]; then
    if refused_as_expected "$rel" "$X.quote.err"; then
      xrefused=$((xrefused+1)); echo "REFUSED         $rel: as expected ($(refusal_field "$rel" 3)); $printed committed function(s) not run"; continue
    fi
    xfail=$((xfail+1)); echo "FAIL (quoter)   $rel: $(head -c 300 "$X.quote.err")"; continue
  fi
  (cd "$PKG" && cap timeout "$TIMEOUT" lake env lean -DautoImplicit=false "$X.check_code.lean") > "$X.check.out" 2>&1
  rc=$?
  verdicts "$X.check.out" > "$X.verdicts"
  e=$(count_verdict "$X.verdicts" EQUAL)
  listed=$(grep -oE '^MAPCHECK-TOTAL [0-9]+' "$X.verdicts" | awk '{print $2}')
  # a run with no total line gave no verdict (a module that is not built, a kill, a timeout): a failure
  if [[ -z "$listed" || ( $rc -ne 0 && $rc -ne 1 ) ]]; then
    xfail=$((xfail+1)); echo "FAIL (check)    $rel: the check module gave no verdict (lean exit $rc; build the library first; ${X#"$REPO/"}.check.out): $(grep -m1 error "$X.check.out" | cut -c1-200)"; continue
  fi
  xfns=$((xfns+printed))
  if unmapped_are_gaps "$rel" "$X.verdicts" && [[ $((e + g)) -eq $printed && $listed -eq $printed ]]; then
    xok=$((xok+1)); xequal=$((xequal+e)); xknown=$((xknown+g))
    echo "OK              $rel: $e function(s) equal$([[ $g -eq 0 ]] || echo ", $g known gap(s): $(known_gaps "$rel" | tr '\n' ' ')")"
    [[ $g -gt 0 || $printed -eq 0 ]] || e2e_selftest "$X.check_code.lean" "$printed"
  else
    xfail=$((xfail+1)); xequal=$((xequal+e))
    echo "RED             $rel: $e equal of $printed committed function(s), the quoter listed $listed (${X#"$REPO/"}.verdicts)"
    grep -vE ' EQUAL$|MAPCHECK-TOTAL' "$X.verdicts" | head -n 5
  fi
done < <(find "$EXAMPLES" -name .lake -prune -o -name generated_code.lean -print | sed 's|/generated_code\.lean$||' | sort)
[[ $xtotal -gt 0 ]] || { echo "FAIL: no committed generated_code.lean under RefinedCExamples/ matched" >&2; exit 2; }
[[ $xequal -gt 0 ]] || { echo "FAIL: no function of the examples was compared equal" >&2; exit 2; }
[[ $e2e_done = 1 ]] || { fail=$((fail+1)); echo "FAIL: no source compared equal, so the end-to-end self-test did not run"; }
echo "== the library's examples: $xtotal source(s) with committed code: $xok equal throughout, $xrefused refused as expected, $xnotrun NOT RUN, $xfail failing; $xequal equal and $xknown known gap(s) of $xfns function(s) compared (verdicts: ${XOUT#"$REPO/"}/*.verdicts) =="
examples_green=1
[[ $xfail -eq 0 && $fail -eq 0 && $((xok + xrefused + xnotrun)) -eq $xtotal ]] || examples_green=0

if [[ $CORPUS_ONLY = 0 ]]; then
  echo "== upstream's sources: $equal equal ($equal_rfl rfl, $equal_decide decide), $known known gap(s), $different different, $stuck stuck, $error error, $unmapped unmapped, $missing missing, and $refused_fns not run in $refused source(s) refused as expected (the oracle: $((expected_total + refused_fns)) impl_ definitions) over $total source(s), $fail failing, $stale stale or unlisted entries; differential red: $differential_red =="
fi
echo "== check-frontend-lean: upstream's sources $(if [[ $CORPUS_ONLY = 1 ]]; then echo "not selected"; elif [[ $upstream_green = 1 ]]; then echo green; else echo RED; fi); the library's examples $([[ $examples_green = 1 ]] && echo green || echo RED); $(( $(date +%s) - t_start )) s =="
[[ $upstream_green = 1 && $examples_green = 1 ]]
