#!/usr/bin/env bash
# The frontend's ACCEPTANCE differential (a speedbump, not a gate): the port's verdict on each witness
# program of frontend/tests/acceptance/ — accept, a Panic.panic rejection (exit 1), an uncaught OCaml exception
# (exit 125), a refusal on a finding — and, where it writes, its output, beside RefinedC's own built frontend
# (deps/refinedc/_build/default/frontend/main.exe, run when present) under the same recipe, in a scratch RefinedC
# project. EXPECTED records each witness's verdict (among them the char-signedness divergence, recorded, and
# the ambiguity refusal):
#   accept            both write; the files identical under NORMALISATION.md's N1+N2
#   accept-differs    both write; generated_code.v differs (the recorded char-signedness class), the spec identical
#                     (no row uses it since 2026-11-26: a12 and a13 are identical after the plain-char fix)
#   panic             both reject with exit 1 (Panic.panic), nothing written
#   uncaught          both die with exit 125 (an uncaught exception), nothing written
#   refuse-annotation RefinedC writes despite an invalid annotation; the port diagnoses it and refuses
#   refuse-ambiguous  RefinedC writes; the port refuses with a finding (exit 1)
#   accept-policy     the port writes; RefinedC's frontend dies on the construct (uncaught or panic): a ratified departure recorded
#                     as a D entry of NORMALISATION.md (the port's output is not compared, there is nothing to compare it with)
#   accept-policy-differs  both write; generated_code.v differs EXACTLY by a ratified departure's lines, pinned line by line in
#                     tests/acceptance/<name>.policy.diff (`diff` of the normalised port output against the normalised RefinedC
#                     output: `<` the port's, `>` RefinedC's); the spec and proof files identical. Any other difference, a
#                     missing pin, or no difference at all FAILS (D2: upstream writes wrong code rather than dying)
# LEAN_ABORT_ON_PANIC is not set by this script: the exe sets it for itself (Main.lean), so every witness here also
# exercises that re-exec path.
# The rejection texts are printed side by side; a differing text is reported (TEXT), not a failure (F3's parse-time
# rejection of RefinedC's older Cerberus is one). A verdict other than the expected one, on either side, FAILS.
# Usage: scripts/upstream/check-frontend-acceptance.sh [NAME...]   (NAME: a substring of the witness name; none matching fails)
set -uo pipefail
REPO="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
cd "$REPO" || exit 2
source scripts/env.sh
FILTER=("$@")
RC="$REPO/deps/refinedc"
RC_RUNTIME="$RC/_opam/lib/cerberus-lib/runtime"
RC_EXE="$RC/_build/default/frontend/main.exe"
PRODUCER="$CERB_PRODUCER"               # the pinned workspace's OCaml producer (env.sh)
PRODUCER_PREFIX="$CERB_PRODUCER_PREFIX"
LEAN_RUNTIME="$CERB_LEAN_RUNTIME"
EXE="$REPO/frontend/.lake/build/bin/refinedc-frontend"
NORMALISE="$REPO/scripts/upstream/frontend-normalise.py"
TESTS="$REPO/frontend/tests/acceptance"
SCRATCH="$REPO/.tmp/w2/acc"; PROJ="$SCRATCH/proj"; OUT="$SCRATCH/out"
for f in "$RC/include/refinedc.h" "$RC_RUNTIME/libc/include/stddef.h" "$PRODUCER" "$LEAN_RUNTIME/libcore/std.core" "$EXE" "$NORMALISE" "$TESTS/EXPECTED"; do
  [[ -e "$f" ]] || { echo "check-frontend-acceptance: missing $f (build RefinedCFrontend first)" >&2; exit 2; }
done
HAVE_RC=1; [[ -x "$RC_EXE" ]] || { HAVE_RC=0; echo "== RefinedC's built frontend not present: the port is checked against EXPECTED only =="; }
rm -rf "$SCRATCH"; mkdir -p "$PROJ" "$OUT"
cp -r "$RC/include" "$PROJ/include"
printf 'coq_root = "refinedc"\nno_build = true\n\n[cpp]\ninclude = [ "include" ]\nuse_rc_include = false\n\n[coq]\nextra_theories = []\n' > "$PROJ/rc-project.toml"
: > "$PROJ/_CoqProject"
cat > "$SCRATCH/cpp.sh" <<'EOS'
#!/bin/sh
# RefinedC's cpp command (cerb_wrapper.ml cpp_cmd) with the producer's `-include X` pairs dropped (see check-frontend.sh).
n=$#; skip=0
while [ $n -gt 0 ]; do
  a=$1; shift; n=$((n-1))
  if [ "$skip" = 1 ]; then skip=0; continue; fi
  case "$a" in -include) skip=1; continue;; esac
  set -- "$@" "$a"
done
exec cc -E -C -Werror -nostdinc -undef "$@"
EOS
chmod +x "$SCRATCH/cpp.sh"
INC="-I$RC_RUNTIME/libc/include -I$PROJ/include"
DEFS="-D__refinedc__ -D__cerb__ -DDEBUG -DMAX_CPUS=4 -DMAX_VMS=2 -DHEAP_PAGES=10"
strip_ansi() { sed -e 's/\x1b\[[0-9;]*m//g'; }
# the rejection text: the first line (`[loc] message`), or, for an uncaught exception, the exception line after
# Cmdliner's `<program>: internal error, uncaught exception:` header (the program's name is not compared)
first_line() { strip_ansi | grep -vE '^Ignored attribute|^ *Called from|^ *Raised |^ *Re-raised' | sed -e 's/^[a-z-]*: internal error, uncaught exception:$/internal error, uncaught exception:/' | head -n 2 | tr '\n' ' ' | sed -e 's/ *$//'; }
norm_to() { python3 -I "$NORMALISE" "$2" < "$1" > "$3" || return 1; [[ -s "$1" && ! -s "$3" ]] && return 1; return 0; }

ok=0; bad=0; total=0; TEXTS=()
cd "$PROJ" || exit 2
while read -r name expected _; do
  [[ -z "$name" || "$name" == \#* ]] && continue
  if [[ ${#FILTER[@]} -gt 0 ]]; then
    keep=0; for n in "${FILTER[@]}"; do [[ "$name" == *"$n"* ]] && keep=1; done; [[ $keep = 1 ]] || continue
  fi
  total=$((total+1))
  src="$TESTS/$name.c"; [[ -e "$src" ]] || { echo "FAIL  $name: no witness file"; bad=$((bad+1)); continue; }
  cp "$src" "$PROJ/$name.c"
  gen="$OUT/$name"; rm -rf "$gen"; mkdir -p "$gen"
  # the port, under the recipe (cwd the project root, the source relative)
  # shellcheck disable=SC2086
  cc -E -C -Werror -nostdinc -undef $INC $DEFS "$name.c" > "$gen/$name.i" 2> "$gen/cpp.err" || { echo "FAIL  $name: cpp failed: $(head -c 200 "$gen/cpp.err")"; bad=$((bad+1)); continue; }
  cap "$PRODUCER" --runtime="$PRODUCER_PREFIX" --nostdinc --nolibc --cabs-json --cpp="$SCRATCH/cpp.sh $INC $DEFS" "$name.c" > "$gen/$name.json" 2> "$gen/producer.err"
  prc=$?
  if [[ $prc -ne 0 ]]; then
    # a parse-time rejection of the OCaml producer (the Cerberus parser) is a Frontend error on both sides
    pverdict=panic; ptext="(producer) $(first_line < "$gen/producer.err")"
  else
    cap "$EXE" --runtime "$LEAN_RUNTIME" --root "$PROJ" --source "$name.c" --cpp "$gen/$name.i" --coq-root refinedc --out "$gen/port" --labeled-locs "$gen/labeled.locs" "$gen/$name.json" 2> "$gen/port.err"
    pe=$?
    ptext="$(first_line < "$gen/port.err")"
    case $pe in
      0) pverdict=accept;;
      1) if grep -q 'finding(s) above' "$gen/port.err"; then pverdict=refuse; else pverdict=panic; fi;;
      125) pverdict=uncaught;;
      *) pverdict="exit$pe";;
    esac
    [[ -e "$gen/port/generated_code.v" && "$pverdict" != accept ]] && pverdict="$pverdict+wrote"
  fi
  # RefinedC's own frontend
  rverdict=-; rtext=
  if [[ $HAVE_RC = 1 ]]; then
    rm -rf "$PROJ/proofs/$name"
    # The reference frontend's Cerb_runtime detects an installation prefix;
    # CERB_RUNTIME alone is ignored by that version. Keep this child on its
    # own runtime even when env.sh activates the semantics producer's switch.
    CERB_INSTALL_PREFIX="$RC/_opam" CERB_RUNTIME="$RC_RUNTIME" cap "$RC_EXE" check "$name.c" > "$gen/rc.err" 2>&1
    re=$?
    rtext="$(first_line < "$gen/rc.err")"
    case $re in 0) rverdict=accept;; 1) rverdict=panic;; 125) rverdict=uncaught;; *) rverdict="exit$re";; esac
    [[ -e "$PROJ/proofs/$name/generated_code.v" && "$rverdict" != accept ]] && rverdict="$rverdict+wrote"
  fi
  # the comparison
  status=FAIL; note=""
  case "$expected" in
    accept|accept-differs|accept-policy-differs)
      if [[ "$pverdict" == accept && ( $HAVE_RC = 0 || "$rverdict" == accept ) ]]; then
        if [[ $HAVE_RC = 1 ]]; then
          orc="$PROJ/proofs/$name"; codediff=0; otherdiff=0
          for f in generated_code.v generated_spec.v "$orc"/generated_proof_*.v; do
            f="$(basename "$f")"; [[ -e "$orc/$f" ]] || continue
            if [[ ! -e "$gen/port/$f" ]]; then otherdiff=$((otherdiff+1)); note="$note $f:missing"; continue; fi
            if ! { norm_to "$gen/port/$f" "$gen/labeled.locs" "$gen/$f.n" && norm_to "$orc/$f" "$gen/labeled.locs" "$gen/$f.orc.n"; }; then otherdiff=$((otherdiff+1)); note="$note $f:normaliser"; continue; fi
            if ! diff -q "$gen/$f.n" "$gen/$f.orc.n" > /dev/null; then
              n=$(diff "$gen/$f.n" "$gen/$f.orc.n" | grep -c '^[<>]')
              if [[ "$f" == generated_code.v ]]; then codediff=$n; diff "$gen/$f.n" "$gen/$f.orc.n" > "$gen/generated_code.v.policy.diff"; else otherdiff=$((otherdiff+1)); note="$note $f:$n-lines"; fi
            fi
          done
          for p in "$gen"/port/generated_proof_*.v; do [[ -e "$p" && ! -e "$orc/$(basename "$p")" ]] && { otherdiff=$((otherdiff+1)); note="$note $(basename "$p"):extra"; }; done
          if [[ "$expected" == accept && $codediff -eq 0 && $otherdiff -eq 0 ]]; then status=OK; note="identical under N1+N2"
          elif [[ "$expected" == accept-differs && $codediff -gt 0 && $otherdiff -eq 0 ]]; then status=OK; note="generated_code.v differs by $codediff lines (the recorded class), the rest identical"
          elif [[ "$expected" == accept-differs && $codediff -eq 0 ]]; then note="the recorded divergence is GONE (re-examine):$note"
          elif [[ "$expected" == accept-policy-differs ]]; then
            pin="$TESTS/$name.policy.diff"
            if [[ $codediff -gt 0 && $otherdiff -eq 0 && -e "$pin" ]] && cmp -s "$gen/generated_code.v.policy.diff" "$pin"; then status=OK; note="generated_code.v differs by the pinned policy lines alone ($codediff lines, NORMALISATION.md D), the rest identical"
            elif [[ $codediff -eq 0 ]]; then note="the policy's divergence is GONE (re-examine: does RefinedC convert now?):$note"
            elif [[ ! -e "$pin" ]]; then note="no pinned diff $pin (the port's against RefinedC's: $gen/generated_code.v.policy.diff); code $codediff lines;$note"
            else note="the difference is NOT the pinned one (diff $gen/generated_code.v.policy.diff $pin); code $codediff lines;$note"; fi
          else note="code $codediff lines;$note"; fi
        else status=OK; note="port accepts (no RefinedC frontend to compare)"; fi
      fi;;
    panic|uncaught)
      if [[ "$pverdict" == "$expected" && ( $HAVE_RC = 0 || "$rverdict" == "$expected" ) ]]; then
        status=OK
        if [[ $HAVE_RC = 1 && "$ptext" != "$rtext" ]]; then TEXTS+=("$name"$'\n'"    port:     $ptext"$'\n'"    refinedc: $rtext"); note="(TEXT differs)"; fi
      fi;;
    refuse-annotation)
      if [[ "$pverdict" == panic && ( $HAVE_RC = 0 || "$rverdict" == accept ) ]] &&
         grep -q 'Cannot translate annotation:' "$gen/port.err"; then
        status=OK; note="port refuses a discarded annotation"
      fi;;
    accept-policy)
      if [[ "$pverdict" == accept && ( $HAVE_RC = 0 || "$rverdict" == uncaught || "$rverdict" == panic ) ]]; then status=OK; note="port accepts under a ratified policy (NORMALISATION.md D); refinedc: ${rtext:-not run}"; fi;;
    refuse-ambiguous)
      if [[ "$pverdict" == refuse && ( $HAVE_RC = 0 || "$rverdict" == accept ) ]]; then status=OK; note="$(grep -m1 '^finding:' "$gen/port.err" | cut -c1-110)"; fi;;
    *) note="unknown expectation $expected";;
  esac
  if [[ $status == OK ]]; then ok=$((ok+1)); else bad=$((bad+1)); fi
  printf '%-5s %-26s expected %-17s port %-16s refinedc %-16s %s\n' "$status" "$name" "$expected" "$pverdict" "$rverdict" "$note"
done < "$TESTS/EXPECTED"
[[ $total -gt 0 ]] || { echo "FAIL: no witness matched the filter" >&2; exit 2; }
if [[ ${#TEXTS[@]} -gt 0 ]]; then echo "== rejection texts that differ (verdicts agree) =="; for t in "${TEXTS[@]}"; do echo "  $t"; done; fi
echo "== check-frontend-acceptance: $ok as expected, $bad not, of $total (RefinedC's frontend $([[ $HAVE_RC = 1 ]] && echo run beside the port || echo absent); outputs under $OUT) =="
[[ $bad -eq 0 ]]
