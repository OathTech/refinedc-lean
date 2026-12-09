#!/usr/bin/env python3
"""gen-operator-table.py — the primitive-operator table's boundary tests (the plan §3): for each counterpart of Coq's `Z`
operations in RefinedC/Caesium/base.lean (`RefinedC.Caesium.Z.*`, `Z_lunot`, `bool_to_Z`, `factor2'`/`factor2`/`keep_factor2`) and a set of
boundary inputs (negative dividends/divisors/shifts/exponents, zero, the sign edges of 32/64 bits), the value is COMPUTED
BY COQ (`Eval compute` under the RefinedC switch's coqc, deps/refinedc/_opam/bin/coqc, with lithium's definitions
restated verbatim) and written into RefinedCTest/Caesium/OperatorTable.lean (module RefinedCTest.Caesium.OperatorTable) as `example : <counterpart> <inputs> = <value> := by decide`,
which the kernel checks when the tests build. Usage: scripts/upstream/gen-operator-table.py   (rewrites RefinedCTest/Caesium/OperatorTable.lean)
"""
import os, re, subprocess, sys

REPO = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
COQC = os.path.join(REPO, "deps", "refinedc", "_opam", "bin", "coqc")
TMP = os.path.join(REPO, ".tmp", "optable")
os.makedirs(TMP, exist_ok=True)

Z = [-7, -6, -1, 0, 1, 6, 7, 13]
D = [-3, -2, -1, 0, 1, 2, 3]
BIG = [(2**63 - 1, 2**32), (-2**63, -1), (-2**63, 2**31), (2**64, -3), (-(2**64) - 5, 256)]
cases = []  # (coq expr, lean expr)
for a in Z:
    for b in D:
        for op in ("div", "modulo", "quot", "rem"):
            cases.append(("Z.%s (%d) (%d)" % (op, a, b), "RefinedC.Caesium.Z.%s (%d) (%d)" % (op, a, b)))
for a, b in BIG:
    for op in ("div", "modulo", "quot", "rem"):
        cases.append(("Z.%s (%d) (%d)" % (op, a, b), "RefinedC.Caesium.Z.%s (%d) (%d)" % (op, a, b)))
for a, b in [(2, -3), (2, -1), (2, 0), (2, 1), (2, 8), (2, 63), (2, 64), (-2, 3), (-2, 4), (0, 0), (0, -1), (0, 5), (3, -2), (-1, -1), (7, 20)]:
    cases.append(("Z.pow (%d) (%d)" % (a, b), "RefinedC.Caesium.Z.pow (%d) (%d)" % (a, b)))
for a in [-1000, -1, 0, 1, 5, 1000, 2**63, -(2**63)]:
    for n in [-10, -3, -1, 0, 1, 3, 10, 63, 64]:
        cases.append(("Z.shiftl (%d) (%d)" % (a, n), "RefinedC.Caesium.Z.shiftl (%d) (%d)" % (a, n)))
        cases.append(("Z.shiftr (%d) (%d)" % (a, n), "RefinedC.Caesium.Z.shiftr (%d) (%d)" % (a, n)))
B = [-6, -5, -1, 0, 1, 3, 5, 6, 255, -256, 2**40 + 1, -(2**40) - 1]
for a in B:
    for b in B:
        for op in ("land", "lor", "lxor"):
            cases.append(("Z.%s (%d) (%d)" % (op, a, b), "RefinedC.Caesium.Z.%s (%d) (%d)" % (op, a, b)))
for a in [-6, -1, 0, 1, 5, 255, 2**40]:
    cases.append(("Z.lnot (%d)" % a, "RefinedC.Caesium.Z.lnot (%d)" % a))
for a in [-6, -1, 0, 5, 2**40, -(2**40)]:
    for n in [-1, 0, 1, 2, 3, 40, 41, 100]:
        cases.append(("Z.testbit (%d) (%d)" % (a, n), "RefinedC.Caesium.Z.testbit (%d) (%d)" % (a, n)))
for n in [-1, 0, 1, 3, 8, 64]:
    cases.append(("Z.ones (%d)" % n, "RefinedC.Caesium.Z.ones (%d)" % n))
for a in [-5, 0, 1, 2, 3, 4, 7, 8, 1023, 1024, 2**63]:
    cases.append(("Z.log2 (%d)" % a, "RefinedC.Caesium.Z.log2 (%d)" % a))
for a in [-1, 0, 7]:
    cases.append(("Z.succ (%d)" % a, "RefinedC.Caesium.Z.succ (%d)" % a))
    cases.append(("Z.pred (%d)" % a, "RefinedC.Caesium.Z.pred (%d)" % a))
for bits in [-1, 0, 1, 8, 32, 64]:
    for n in [-6, -1, 0, 1, 5, 255, 2**32 + 7]:
        cases.append(("Z_lunot (%d) (%d)" % (bits, n), "RefinedC.Caesium.Z_lunot (%d) (%d)" % (bits, n)))
for b in ("true", "false"):
    cases.append(("bool_to_Z %s" % b, "RefinedC.Caesium.bool_to_Z %s" % b))
NATS = [0, 1, 2, 3, 4, 6, 8, 12, 16, 24, 96, 1024, 1536]
for n in NATS:
    cases.append(("factor2' %d" % n, "RefinedC.Caesium.factor2' %d" % n))
    for d in [0, 5]:
        cases.append(("factor2 %d %d" % (n, d), "RefinedC.Caesium.factor2 %d %d" % (n, d)))
        cases.append(("keep_factor2 %d %d" % (n, d), "RefinedC.Caesium.keep_factor2 %d %d" % (n, d)))

PRELUDE = """From Stdlib Require Import ZArith NArith List.
Open Scope Z_scope.
(* lithium/base.v's definitions, restated verbatim (the `default` of stdpp as a match): *)
Definition Z_lunot (bits n : Z) := (Z.modulo (Z.lnot n) (2 ^ bits))%Z.  (* lithium: Z.lnot n `mod` 2 ^ bits, stdpp's `mod` = Z.modulo *)
Definition bool_to_Z (b : bool) : Z := if b then 1 else 0.
Fixpoint Pos_factor2 (p : positive) : nat := match p with | xO p => S (Pos_factor2 p) | _ => 0%nat end.
Definition factor2' (n : nat) : option nat := match N.of_nat n with | N0 => None | Npos p => Some (Pos_factor2 p) end.
Definition factor2 (n : nat) (def : nat) : nat := match factor2' n with Some x => x | None => def end.
Definition keep_factor2 (n : nat) (def : nat) : nat := match option_map (Nat.pow 2) (factor2' n) with Some x => x | None => def end.
"""
with open(os.path.join(TMP, "t.v"), "w") as f:
    f.write(PRELUDE)
    for i, (coq, _) in enumerate(cases):
        f.write("Eval compute in (%s). (* %d *)\n" % (coq, i))
proc = subprocess.run([COQC, "-q", "t.v"], cwd=TMP, capture_output=True, text=True)
if proc.returncode != 0:
    print(proc.stderr, file=sys.stderr); sys.exit(1)
vals = re.findall(r"^\s*=\s*(.+?)\n\s*:", proc.stdout, re.M)
if len(vals) != len(cases):
    print("expected %d values, got %d" % (len(cases), len(vals)), file=sys.stderr); sys.exit(1)

def lean_value(v):
    v = v.strip()
    if v.startswith("(") and v.endswith(")"):
        v = v[1:-1].strip()
    v = v.replace("%nat", "").replace("%Z", "")
    if v.startswith("Some "):
        return "some (%s)" % lean_value(v[5:])
    if v == "None":
        return "none"
    return v

out = ['''/-
RefinedCTest/Caesium/OperatorTable.lean — the primitive-operator table's boundary tests (the plan §3; charter W1). GENERATED by
scripts/upstream/gen-operator-table.py: each line states that a counterpart of RefinedC/Caesium/base.lean (Coq's `Z` operations on Lean's `Int`,
lithium's `Z_lunot`/`bool_to_Z`/`factor2`) equals, on a boundary input, the value COMPUTED BY COQ (`Eval compute` under the
RefinedC switch's coqc at deps/refinedc/_opam, Rocq 9.1, with lithium's definitions restated verbatim in the generator); the
kernel checks each by `decide +kernel` when the tests build (the kernel evaluates; the elaborator's own `decide`
evaluation hits its recursion limit on `factor2'`'s unary `Pos.ofNat` descent at 1024). Regenerate with the script; do
not edit by hand.
-/
import RefinedC.Caesium.base
set_option autoImplicit false
''']
for (coq, lean), v in zip(cases, vals):
    out.append("example : %s = %s := by decide +kernel  -- Coq: %s" % (lean, lean_value(v), coq))
open(os.path.join(REPO, "RefinedCTest", "Caesium", "OperatorTable.lean"), "w").write("\n".join(out) + "\n")
print("wrote %d boundary tests" % len(cases))
