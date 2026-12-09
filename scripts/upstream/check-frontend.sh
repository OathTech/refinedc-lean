#!/usr/bin/env bash
# The frontend differential (a speedbump, not a gate): the port's generated_code.v / generated_spec.v
# against RefinedC's own output in tests/upstream-reference/ for the 57 C_SRC sources, under frontend/NORMALISATION.md
# (and, beyond the criterion, every generated_proof_*.v the oracle has).
#
# The inputs are rebuilt under .tmp/w2/ (ephemeral) from a scratch copy of deps/refinedc's sources:
#   (a) the preprocessed text by RefinedC's cpp command (cerb_wrapper.ml cpp_cmd + rc-project.toml's includes):
#       cc -E -C -Werror -nostdinc -undef -I<runtime>/libc/include -I<root>/include -I<root>/examples/include
#          -I<root>/linux/pkvm/include -I<root>/examples/scheduler/include
#          -D__refinedc__ -D__cerb__ -DDEBUG -DMAX_CPUS=4 -DMAX_VMS=2 -DHEAP_PAGES=10 <rel.c>
#       (the include dirs absolute, as main.ml builds them; cwd the project root, the source relative, as refinedc check)
#   (b) the Cabs JSON by the pinned cerberus-lean OCaml producer, `main.exe --nostdinc --nolibc --cabs-json
#       --cpp=<(a)'s command>` through .tmp/w2/cpp.sh, which drops the producer's unconditional
#       `-include <runtime>/libc/include/builtins.h` (not part of RefinedC's recipe: its hidden declarations would print
#       as skipped functions and clash with include/refinedc_builtins_specs.h); `--nostdinc` keeps the producer from
#       appending its own libc include dirs after RefinedC's.
# Then `refinedc-frontend` runs the pinned semantics' desugar + typing on (b) and the port on the result; the files are
# diffed against the oracle after the normalisation (scripts/upstream/frontend-normalise.py, applied to both sides).
# THE COMPARISON IS SELF-TESTED before use (a check that cannot fail is no check): two different oracle files and an
# altered copy must compare different, and an empty normalised output for a non-empty input is a failure.
# The sources are the Makefile's C_SRC (evaluated by make in the scratch copy, which is refreshed from deps/refinedc on
# every run without -k). N2's scope is checked on BOTH sides: the port's hidden start must be a label token of the
# preprocessed text and the oracle's hidden start the end of the previous token (only blanks and comments between
# them), which is what upstream 853a61ab3 changed.
# A source listed in RefinedCExamples/EXPECTED-REFUSALS must be refused by the port with the listed text: it is reported
# REFUSED and is not a failure; any other failure of it is, and a listed source that translates is STALE, red.
# Usage: scripts/upstream/check-frontend.sh [-k] [NAME...]
#   -k      keep existing inputs under .tmp/w2/out and the scratch copy (skip (a)/(b) when present)
#   NAME    restrict to sources whose relative path contains NAME (no match is a failure)
set -uo pipefail
REPO="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
cd "$REPO" || exit 2
source scripts/env.sh
source scripts/upstream/caesium-exec-common.sh   # refused_as_expected, stale_refusal
KEEP=0; FILTER=()
for a in "$@"; do case "$a" in -k) KEEP=1;; *) FILTER+=("$a");; esac; done

RC="$REPO/deps/refinedc"
RC_RUNTIME="$RC/_opam/lib/cerberus-lib/runtime"
PRODUCER="$CERB_PRODUCER"               # the pinned workspace's OCaml producer (env.sh)
PRODUCER_PREFIX="$CERB_PRODUCER_PREFIX"
LEAN_RUNTIME="$CERB_LEAN_RUNTIME"
EXE="$REPO/frontend/.lake/build/bin/refinedc-frontend"
NORMALISE="$REPO/scripts/upstream/frontend-normalise.py"
ORACLE="$REPO/tests/upstream-reference"
SCRATCH="$REPO/.tmp/w2"; SRC="$SCRATCH/src"; OUT="$SCRATCH/out"
for f in "$RC/Makefile" "$RC_RUNTIME/libc/include/stddef.h" "$PRODUCER" "$LEAN_RUNTIME/libcore/std.core" "$EXE" "$NORMALISE"; do
  [[ -e "$f" ]] || { echo "check-frontend: missing $f (build RefinedCFrontend first; deps/refinedc and the cerberus-lean checkout must be present)" >&2; exit 2; }
done
# the scratch copy of the sources (the tree refinedc check ran in; its proofs/ output dirs are not needed), refreshed
# from deps/refinedc unless -k
[[ $KEEP = 1 ]] || rm -rf "$SRC"
mkdir -p "$SRC" "$OUT"
for d in examples tutorial linux include rc-project.toml Makefile; do
  [[ -e "$SRC/$d" ]] || cp -r "$RC/$d" "$SRC/$d"
done
cat > "$SCRATCH/cpp.sh" <<'EOF'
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
EOF
chmod +x "$SCRATCH/cpp.sh"
INC="-I$RC_RUNTIME/libc/include -I$SRC/include -I$SRC/examples/include -I$SRC/linux/pkvm/include -I$SRC/examples/scheduler/include"
DEFS="-D__refinedc__ -D__cerb__ -DDEBUG -DMAX_CPUS=4 -DMAX_VMS=2 -DHEAP_PAGES=10"

# norm_to IN LABELED_LOCS OUT: the normalisation of one file; fails on a normaliser error or an empty output for a
# non-empty input (fail closed)
norm_to() {
  python3 -I "$NORMALISE" "$2" < "$1" > "$3" || { echo "FAIL: normaliser error on $1" >&2; return 1; }
  if [[ -s "$1" && ! -s "$3" ]]; then echo "FAIL: normaliser produced no output for $1" >&2; return 1; fi
}
# The self-test of the comparison
CTL="$SCRATCH/ctl"; rm -rf "$CTL"; mkdir -p "$CTL"
norm_to "$ORACLE/examples/binary_search/generated_code.v" /dev/null "$CTL/code" || exit 2
norm_to "$ORACLE/examples/binary_search/generated_spec.v" /dev/null "$CTL/spec" || exit 2
diff -q "$CTL/code" "$CTL/spec" > /dev/null && { echo "FAIL: normaliser self-test — two different oracle files compare equal" >&2; exit 2; }
sed 's/Section code\./Section c0de./' "$ORACLE/examples/binary_search/generated_code.v" > "$CTL/altered"
norm_to "$CTL/altered" /dev/null "$CTL/altered.n" || exit 2
diff -q "$CTL/code" "$CTL/altered.n" > /dev/null && { echo "FAIL: normaliser self-test — an altered copy compares equal" >&2; exit 2; }
# N2: a listed key's start becomes `_ _`, an unlisted key is untouched, and the file changes
printf '2\n' > "$CTL/keys"
norm_to "$ORACLE/examples/binary_search/generated_code.v" "$CTL/keys" "$CTL/code.n2" || exit 2
grep -qE '^  Definition loc_2 : location_info := LocationInfo file_[0-9]+ _ _ [0-9]+ [0-9]+\.$' "$CTL/code.n2" || { echo "FAIL: normaliser self-test — a listed key's start was not erased" >&2; exit 2; }
grep -qE '^  Definition loc_3 : location_info := LocationInfo file_[0-9]+ [0-9]+ [0-9]+ [0-9]+ [0-9]+\.$' "$CTL/code.n2" || { echo "FAIL: normaliser self-test — an unlisted key was altered" >&2; exit 2; }
diff -q "$CTL/code" "$CTL/code.n2" > /dev/null && { echo "FAIL: normaliser self-test — N2 changed nothing" >&2; exit 2; }
echo "== normaliser self-test ok =="

# The Makefile's C_SRC, evaluated by make in the scratch copy (the globs are relative to the root)
cd "$SRC" || exit 2
read -r -a SOURCES <<< "$(make -s -f Makefile --eval="w2-c-src: ; @echo \$(C_SRC)" w2-c-src)"
[[ ${#SOURCES[@]} -gt 0 ]] || { echo "FAIL: C_SRC evaluated to nothing" >&2; exit 2; }
echo "== C_SRC: ${#SOURCES[@]} sources (deps/refinedc/Makefile) =="

ok=0; bad=0; fail=0; total=0; refused=0; stale=0; BAD=()
: > "$SCRATCH/n1-offsets"; : > "$SCRATCH/n2-keys"
for rel in "${SOURCES[@]}"; do
  if [[ ${#FILTER[@]} -gt 0 ]]; then
    keep=0; for n in "${FILTER[@]}"; do [[ "$rel" == *"$n"* ]] && keep=1; done; [[ $keep = 1 ]] || continue
  fi
  total=$((total+1))
  dir="$(dirname "$rel")"; base="$(basename "$rel" .c)"
  mkdir -p "$OUT/$dir/$base"
  cpp_out="$OUT/$dir/$base.i"; json="$OUT/$dir/$base.json"; gen="$OUT/$dir/$base"; orc="$ORACLE/$dir/$base"
  rm -f "$gen"/generated_*.v "$gen"/*.n "$gen/labeled.locs"
  if [[ $KEEP = 0 || ! -s "$cpp_out" ]]; then
    # shellcheck disable=SC2086
    cc -E -C -Werror -nostdinc -undef $INC $DEFS "$rel" > "$cpp_out" 2> "$gen/cpp.err" || { echo "FAIL (cpp)      $rel: $(head -c 300 "$gen/cpp.err")"; fail=$((fail+1)); BAD+=("$rel"); continue; }
  fi
  if [[ $KEEP = 0 || ! -s "$json" ]]; then
    "$PRODUCER" --runtime="$PRODUCER_PREFIX" --nostdinc --nolibc --cabs-json --cpp="$SCRATCH/cpp.sh $INC $DEFS" "$rel" > "$json" 2> "$gen/producer.err" \
      || { echo "FAIL (producer) $rel: $(head -c 300 "$gen/producer.err")"; fail=$((fail+1)); BAD+=("$rel"); continue; }
  fi
  if ! LEAN_ABORT_ON_PANIC=1 "$EXE" --runtime "$LEAN_RUNTIME" --root "$SRC" --source "$rel" --cpp "$cpp_out" --coq-root refinedc --out "$gen" --labeled-locs "$gen/labeled.locs" "$json" 2> "$gen/port.err"; then
    if refused_as_expected "$rel" "$gen/port.err"; then
      echo "REFUSED         $rel: as expected ($(refusal_field "$rel" 3))"; refused=$((refused+1)); continue
    fi
    echo "FAIL (port)     $rel: $(grep -v '^Ignored attribute' "$gen/port.err" | head -c 400)"; fail=$((fail+1)); BAD+=("$rel"); continue
  fi
  stale_refusal "$rel"
  status="OK  "
  # the code and spec files (the exit criterion), then every proof file the oracle has (pp_proof, W7's input)
  files=(generated_code.v generated_spec.v)
  for p in "$orc"/generated_proof_*.v; do [[ -e "$p" ]] && files+=("$(basename "$p")"); done
  for f in "${files[@]}"; do
    if [[ ! -e "$gen/$f" ]]; then
      status="DIFF"; echo "DIFF            $rel $f: not generated"; continue
    fi
    norm_to "$gen/$f" "$gen/labeled.locs" "$gen/$f.n" || { status="DIFF"; continue; }
    norm_to "$orc/$f" "$gen/labeled.locs" "$gen/$f.orc.n" || { status="DIFF"; continue; }
    if ! diff -q "$gen/$f.n" "$gen/$f.orc.n" > /dev/null; then
      status="DIFF"; echo "DIFF            $rel $f: $(diff "$gen/$f.n" "$gen/$f.orc.n" | wc -l) diff lines"
    fi
  done
  for p in "$gen"/generated_proof_*.v; do
    [[ -e "$p" && ! -e "$orc/$(basename "$p")" ]] && { status="DIFF"; echo "DIFF            $rel $(basename "$p"): generated but not in the oracle"; }
  done
  # N2's scope, on both sides: the port's hidden start must point at a label token of the preprocessed text (`case`,
  # `default`, `ident :`); the oracle's hidden start must be the end of the previous token (the byte before it is not
  # blank; only blanks and comments lie between it and the port's start) — what 853a61ab3 changed
  nkeys=$(grep -c . "$gen/labeled.locs" 2>/dev/null); nkeys=${nkeys:-0}
  echo "$nkeys" >> "$SCRATCH/n2-keys"
  if [[ $nkeys -gt 0 ]]; then
    python3 -I - "$gen/labeled.locs" "$gen/generated_code.v" "$orc/generated_code.v" "$cpp_out" <<'PY' || { status="DIFF"; echo "DIFF            $rel: an N2 key is not a labeled statement's start on both sides (above)"; }
import re, sys
keys = {l.strip() for l in open(sys.argv[1]) if l.strip()}
def defs_of(path):
    d = {}
    for line in open(path):
        m = re.match(r'^\s*Definition loc_(\d+) : location_info := LocationInfo file_\d+ (\d+) (\d+) (\d+) (\d+)\.$', line)
        if m: d[m.group(1)] = tuple(int(x) for x in m.groups()[1:])
    return d
port, orc = defs_of(sys.argv[2]), defs_of(sys.argv[3])
text = open(sys.argv[4], 'rb').read().split(b'\n')
def at(l, c): return text[l - 1][c:] if 0 < l <= len(text) else b''
def between(l0, c0, l1, c1):
    if (l0, c0) > (l1, c1): return None
    if l0 == l1: return text[l0 - 1][c0:c1]
    return text[l0 - 1][c0:] + b'\n' + b'\n'.join(text[l0:l1 - 1]) + b'\n' + text[l1 - 1][:c1]
bad = 0
for k in sorted(keys, key=int):
    if k not in port or k not in orc:
        print(f"N2 key loc_{k}: no location definition on both sides"); bad += 1; continue
    l, c, e1, e2 = port[k]; l0, c0, f1, f2 = orc[k]
    if not re.match(rb'^(case\b|default\b|[A-Za-z_][A-Za-z0-9_]*\s*:)', at(l, c)):
        print(f"N2 key loc_{k}: the port's start {l}:{c} is not a label token: {at(l, c)[:40]!r}"); bad += 1; continue
    if (e1, e2) != (f1, f2):
        print(f"N2 key loc_{k}: the ends differ ({e1}:{e2} vs {f1}:{f2})"); bad += 1; continue
    gap = between(l0, c0, l, c)
    if gap is None:
        print(f"N2 key loc_{k}: the oracle's start {l0}:{c0} is after the port's {l}:{c}"); bad += 1; continue
    stripped = re.sub(rb'/\*.*?\*/', b'', gap, flags=re.S)
    stripped = re.sub(rb'//[^\n]*', b'', stripped)
    if stripped.strip():
        print(f"N2 key loc_{k}: not only blanks and comments between the oracle's start {l0}:{c0} and the port's {l}:{c}: {gap[:60]!r}"); bad += 1; continue
    prev = text[l0 - 1][c0 - 1:c0] if c0 > 0 and 0 < l0 <= len(text) else b''
    if not prev or prev.isspace():
        print(f"N2 key loc_{k}: the oracle's start {l0}:{c0} does not follow a token (the byte before is {prev!r})"); bad += 1
sys.exit(1 if bad else 0)
PY
  fi
  # N1's evidence: the oracle's unnamed-tag number minus the port's, per occurrence
  paste <(grep -oE '__cerbty_unnamed_tag_[0-9]+' "$gen/generated_code.v" | sed 's/.*_//') \
        <(grep -oE '__cerbty_unnamed_tag_[0-9]+' "$orc/generated_code.v" | sed 's/.*_//') \
    | awk -v f="$rel" 'NF==2 { print $2 - $1 } NF!=2 { print "MISMATCH " f }' >> "$SCRATCH/n1-offsets"
  if [[ "$status" == "OK  " ]]; then ok=$((ok+1)); echo "OK              $rel"; else bad=$((bad+1)); BAD+=("$rel"); fi
done
[[ $total -gt 0 ]] || { echo "FAIL: no source matched the filter" >&2; exit 2; }
n1=$(sort -u "$SCRATCH/n1-offsets" | tr '\n' ' ')
n1n=$(sort -u "$SCRATCH/n1-offsets" | wc -l)
if [[ $n1n -le 1 ]]; then echo "== N1: the unnamed-tag number offset is the one constant [ $n1] over $(wc -l < "$SCRATCH/n1-offsets") occurrences =="
else echo "== N1 FAIL: the unnamed-tag number offset is not one constant: [ $n1] =="; bad=$((bad+1)); fi
echo "== N2: $(awk '{s+=$1} END {print s+0}' "$SCRATCH/n2-keys") labeled-statement starts hidden in $(awk '$1>0' "$SCRATCH/n2-keys" | wc -l) sources, each verified on both sides against the preprocessed text =="
echo "== check-frontend: $ok identical, $bad differing, $refused refused as expected, $fail failing, $stale stale refusal entries, of $total (inputs under $OUT) =="
[[ $bad -eq 0 && $fail -eq 0 && $stale -eq 0 ]]
