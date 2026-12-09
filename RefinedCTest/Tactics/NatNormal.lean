import RefinedC.Tactics
import RefinedCTest.Lithium.proof_state_tests

/-!
# The `Nat` normal-form pass's probe pairs: each operator's
rule against Coq's `simpl` in the typing's scope. Tests, never proofs: a failing `example` fails the build. The mirror
table is among the pairs (c19b/l01b: `1 + n` is `S n`; c01: `n + 1 + 1 = 0 + 1`'s right side is `1`; v3e/v3f: `1 + n = S n`
against `n + 1 = S n`). Each example's statement mentions its binders `n`, `m`, which the pairs reach through `mkIdent`
(so that no unused-variable warning is raised).
-/

namespace RefinedC.Tactics.Tests
open Lean Elab Meta Tactic RefinedC.Lithium RefinedC.Lithium.Tests RefinedC.Tactics

/-- Metadata stripped throughout: the elaborator's annotations are not spelling. -/
partial def stripMData (e : Expr) : Expr :=
  e.replace fun | .mdata _ b => some (stripMData b) | _ => none

/-- `input` normalised must be `expected`, syntactically (the normal form's spelling is the point), metadata aside. -/
def natCheck (label : String) (input expected : TacticM Expr) : TacticM Unit := do
  let i ← instantiateMVars (← input)
  let e ← instantiateMVars (← expected)
  let r ← instantiateMVars (← natNormal i)
  unless stripMData r == stripMData e do throwError "{label}: the pass gives{indentExpr r}\nnot{indentExpr e}"

example (n m : Nat) : n = n ∧ m = m := by
  run_tac do
    let nI := mkIdent `n; let mI := mkIdent `m
    let t (s : Term) : TacticM Expr := Tactic.elabTerm s none
    -- `+` (plain: recursion on the first argument)
    natCheck "a1 1 + n ↦ S n" (t (← `((1 : Nat) + $nI))) (t (← `(Nat.succ $nI)))
    natCheck "a2 2 + n ↦ S (S n)" (t (← `((2 : Nat) + $nI))) (t (← `(Nat.succ (Nat.succ $nI))))
    natCheck "a3 n + 1 stays" (t (← `($nI + (1 : Nat)))) (t (← `($nI + (1 : Nat))))
    natCheck "a4 0 + n ↦ n" (t (← `((0 : Nat) + $nI))) (t (← `($nI)))
    natCheck "a5 n + 0 stays" (t (← `($nI + (0 : Nat)))) (t (← `($nI + (0 : Nat))))
    natCheck "a6 S n + m ↦ S (n + m)" (t (← `((Nat.succ $nI) + $mI))) (t (← `(Nat.succ ($nI + $mI))))
    natCheck "a7 1 + 2 ↦ 3" (t (← `((1 : Nat) + 2))) (t (← `((3 : Nat))))
    natCheck "a8 n + m stays" (t (← `($nI + $mI))) (t (← `($nI + $mI)))
    natCheck "a9 n + S m stays" (t (← `($nI + (Nat.succ $mI)))) (t (← `($nI + (Nat.succ $mI))))
    natCheck "a10 1 + (n + 1) ↦ S (n + 1)" (t (← `((1 : Nat) + ($nI + 1)))) (t (← `(Nat.succ ($nI + 1))))
    natCheck "c1 1 + n + 1 ↦ S (n + 1)" (t (← `((1 : Nat) + $nI + 1))) (t (← `(Nat.succ ($nI + 1))))
    natCheck "c3 n + 1 + 1 stays" (t (← `($nI + 1 + 1))) (t (← `($nI + 1 + 1)))
  exact ⟨rfl, rfl⟩

example (n m : Nat) : n = n ∧ m = m := by
  run_tac do
    let nI := mkIdent `n; let mI := mkIdent `m
    let t (s : Term) : TacticM Expr := Tactic.elabTerm s none
    -- `*` (`simpl never` at the head; unfolded when a match forces it)
    natCheck "m1 2 * n stays" (t (← `((2 : Nat) * $nI))) (t (← `((2 : Nat) * $nI)))
    natCheck "m2 n * 2 stays" (t (← `($nI * (2 : Nat)))) (t (← `($nI * (2 : Nat))))
    natCheck "m5 S n * m stays" (t (← `((Nat.succ $nI) * $mI))) (t (← `((Nat.succ $nI) * $mI)))
    natCheck "m6 2 * 3 stays" (t (← `((2 : Nat) * 3))) (t (← `((2 : Nat) * 3)))
    natCheck "c4 2 * 3 + 1 ↦ 7" (t (← `((2 : Nat) * 3 + 1))) (t (← `((7 : Nat))))
    natCheck "c5 3 * 2 - 1 ↦ S (2 * 2)" (t (← `((3 : Nat) * 2 - 1))) (t (← `(Nat.succ ((2 : Nat) * 2))))
    natCheck "c6 2 * (2 * 1) * 8 stays" (t (← `((2 : Nat) * (2 * 1) * 8))) (t (← `((2 : Nat) * (2 * 1) * 8)))
  exact ⟨rfl, rfl⟩

example (n m : Nat) : n = n ∧ m = m := by
  run_tac do
    let nI := mkIdent `n; let mI := mkIdent `m
    let t (s : Term) : TacticM Expr := Tactic.elabTerm s none
    -- `-` (`(!n !m) /`: both arguments constructors)
    natCheck "s1 n - 0 stays" (t (← `($nI - (0 : Nat)))) (t (← `($nI - (0 : Nat))))
    natCheck "s2 0 - n stays" (t (← `((0 : Nat) - $nI))) (t (← `((0 : Nat) - $nI)))
    natCheck "s3 S n - S m ↦ n - m" (t (← `((Nat.succ $nI) - (Nat.succ $mI)))) (t (← `($nI - $mI)))
    natCheck "s4 S n - 0 ↦ S n" (t (← `((Nat.succ $nI) - (0 : Nat)))) (t (← `(Nat.succ $nI)))
    natCheck "s5 n - 1 stays" (t (← `($nI - (1 : Nat)))) (t (← `($nI - (1 : Nat))))
    natCheck "s6 5 - 2 ↦ 3" (t (← `((5 : Nat) - 2))) (t (← `((3 : Nat))))
    natCheck "s7 2 - 5 ↦ 0" (t (← `((2 : Nat) - 5))) (t (← `((0 : Nat))))
    natCheck "s8 S n - 1 ↦ n - 0" (t (← `((Nat.succ $nI) - (1 : Nat)))) (t (← `($nI - (0 : Nat))))
    natCheck "s9 0 - 1 ↦ 0" (t (← `((0 : Nat) - 1))) (t (← `((0 : Nat))))
  exact ⟨rfl, rfl⟩

example (n m : Nat) : n = n ∧ m = m := by
  run_tac do
    let nI := mkIdent `n; let mI := mkIdent `m
    let t (s : Term) : TacticM Expr := Tactic.elabTerm s none
    -- `pred` (plain)
    natCheck "p1 pred (S n) ↦ n" (t (← `(Nat.pred (Nat.succ $nI)))) (t (← `($nI)))
    natCheck "p2 pred 0 ↦ 0" (t (← `(Nat.pred (0 : Nat)))) (t (← `((0 : Nat))))
    natCheck "p3 pred n stays" (t (← `(Nat.pred $nI))) (t (← `(Nat.pred $nI)))
    natCheck "p4 pred (n + 1) stays" (t (← `(Nat.pred ($nI + 1)))) (t (← `(Nat.pred ($nI + 1))))
    natCheck "p5 pred (1 + n) ↦ n" (t (← `(Nat.pred ((1 : Nat) + $nI)))) (t (← `($nI)))
  exact ⟨rfl, rfl⟩

example (n m : Nat) : n = n ∧ m = m := by
  run_tac do
    let nI := mkIdent `n; let mI := mkIdent `m
    let t (s : Term) : TacticM Expr := Tactic.elabTerm s none
    -- `min`/`max` (`simpl nomatch`)
    natCheck "i1 min (S n) (S m) ↦ S (min n m)" (t (← `(min (Nat.succ $nI) (Nat.succ $mI)))) (t (← `(Nat.succ (min $nI $mI))))
    natCheck "i2 min 0 m ↦ 0" (t (← `(min (0 : Nat) $mI))) (t (← `((0 : Nat))))
    natCheck "i3 min (S n) 0 ↦ 0" (t (← `(min (Nat.succ $nI) (0 : Nat)))) (t (← `((0 : Nat))))
    natCheck "i4 min n m stays" (t (← `(min $nI $mI))) (t (← `(min $nI $mI)))
    natCheck "i5 min 2 3 ↦ 2" (t (← `(min (2 : Nat) 3))) (t (← `((2 : Nat))))
    natCheck "i6 min (1 + n) (1 + m) ↦ S (min n m)" (t (← `(min ((1 : Nat) + $nI) ((1 : Nat) + $mI)))) (t (← `(Nat.succ (min $nI $mI))))
    natCheck "i7 min n 0 stays" (t (← `(min $nI (0 : Nat)))) (t (← `(min $nI (0 : Nat))))
    natCheck "x1 max (S n) (S m) ↦ S (max n m)" (t (← `(max (Nat.succ $nI) (Nat.succ $mI)))) (t (← `(Nat.succ (max $nI $mI))))
    natCheck "x2 max 0 m ↦ m" (t (← `(max (0 : Nat) $mI))) (t (← `($mI)))
    natCheck "x3 max (S n) 0 ↦ S n" (t (← `(max (Nat.succ $nI) (0 : Nat)))) (t (← `(Nat.succ $nI)))
    natCheck "x4 max 2 3 ↦ 3" (t (← `(max (2 : Nat) 3))) (t (← `((3 : Nat))))
    natCheck "x5 max n 0 stays" (t (← `(max $nI (0 : Nat)))) (t (← `(max $nI (0 : Nat))))
  exact ⟨rfl, rfl⟩

example (n m : Nat) : n = n ∧ m = m := by
  run_tac do
    let nI := mkIdent `n; let mI := mkIdent `m
    let t (s : Term) : TacticM Expr := Tactic.elabTerm s none
    -- `bool_decide` (`decide` here) on the comparisons
    natCheck "b1 decide (S n ≤ S m) stays" (t (← `(decide (Nat.succ $nI ≤ Nat.succ $mI)))) (t (← `(decide (Nat.succ $nI ≤ Nat.succ $mI))))
    natCheck "b2 decide (0 ≤ m) ↦ true" (t (← `(decide ((0 : Nat) ≤ $mI)))) (t (← `(true)))  -- `le_lt_dec`'s zero case
    natCheck "b3 decide (S n ≤ 0) ↦ false" (t (← `(decide (Nat.succ $nI ≤ (0 : Nat))))) (t (← `(false)))
    natCheck "b4 decide (1 ≤ 2) ↦ true" (t (← `(decide ((1 : Nat) ≤ 2)))) (t (← `(true)))
    natCheck "b5 decide (S n < S m) stays" (t (← `(decide (Nat.succ $nI < Nat.succ $mI)))) (t (← `(decide (Nat.succ $nI < Nat.succ $mI))))
    natCheck "b6 decide (S n = S m) stays" (t (← `(decide (Nat.succ $nI = Nat.succ $mI)))) (t (← `(decide (Nat.succ $nI = Nat.succ $mI))))
    natCheck "b7 decide (0 = S m) ↦ false" (t (← `(decide ((0 : Nat) = Nat.succ $mI)))) (t (← `(false)))
    natCheck "b8 decide (n ≤ m) stays" (t (← `(decide ($nI ≤ $mI)))) (t (← `(decide ($nI ≤ $mI))))
    natCheck "b9 decide (1 = 2) ↦ false" (t (← `(decide ((1 : Nat) = 2)))) (t (← `(false)))
    natCheck "b10 decide (n + 1 ≤ m + 1) stays" (t (← `(decide ($nI + 1 ≤ $mI + 1)))) (t (← `(decide ($nI + 1 ≤ $mI + 1))))
    natCheck "b11 decide (S n = 0) ↦ false" (t (← `(decide (Nat.succ $nI = (0 : Nat))))) (t (← `(false)))
    natCheck "b12 decide (1 + n ≤ 0) ↦ false" (t (← `(decide ((1 : Nat) + $nI ≤ 0)))) (t (← `(false)))
    natCheck "b13 decide (n = 0) stays" (t (← `(decide ($nI = (0 : Nat))))) (t (← `(decide ($nI = (0 : Nat)))))
    natCheck "b14 decide (0 < S n) ↦ true" (t (← `(decide ((0 : Nat) < Nat.succ $nI)))) (t (← `(true)))
  exact ⟨rfl, rfl⟩

example (n m : Nat) : n = n ∧ m = m := by
  run_tac do
    let nI := mkIdent `n; let mI := mkIdent `m
    let t (s : Term) : TacticM Expr := Tactic.elabTerm s none
    -- the deciders' recursion (d1–d26): `le_lt_dec`, `lt_dec n m := le_dec (S n) m`, `Nat.eq_dec`
    natCheck "d1 decide (0 ≤ S m) ↦ true" (t (← `(decide ((0 : Nat) ≤ Nat.succ $mI)))) (t (← `(true)))
    natCheck "d2 decide (1 ≤ S m) ↦ true" (t (← `(decide ((1 : Nat) ≤ Nat.succ $mI)))) (t (← `(true)))
    natCheck "d3 decide (2 ≤ S (S m)) ↦ true" (t (← `(decide ((2 : Nat) ≤ Nat.succ (Nat.succ $mI))))) (t (← `(true)))
    natCheck "d4 decide (1 ≤ m) stays" (t (← `(decide ((1 : Nat) ≤ $mI)))) (t (← `(decide ((1 : Nat) ≤ $mI))))
    natCheck "d5 decide (n ≤ 0) stays" (t (← `(decide ($nI ≤ (0 : Nat))))) (t (← `(decide ($nI ≤ (0 : Nat)))))
    natCheck "d6 decide (S (S n) ≤ 1) ↦ false" (t (← `(decide (Nat.succ (Nat.succ $nI) ≤ (1 : Nat))))) (t (← `(false)))
    natCheck "d7 decide (S n ≤ S m) stays" (t (← `(decide (Nat.succ $nI ≤ Nat.succ $mI)))) (t (← `(decide (Nat.succ $nI ≤ Nat.succ $mI))))
    natCheck "d8 decide (1 < S (S m)) ↦ true" (t (← `(decide ((1 : Nat) < Nat.succ (Nat.succ $mI))))) (t (← `(true)))
    natCheck "d9 decide (S n < 1) ↦ false" (t (← `(decide (Nat.succ $nI < (1 : Nat))))) (t (← `(false)))
    natCheck "d10 decide (S (S n) = 1) ↦ false" (t (← `(decide (Nat.succ (Nat.succ $nI) = (1 : Nat))))) (t (← `(false)))
    natCheck "d11 decide (1 = S (S m)) ↦ false" (t (← `(decide ((1 : Nat) = Nat.succ (Nat.succ $mI))))) (t (← `(false)))
    natCheck "d12 decide (n = m) stays" (t (← `(decide ($nI = $mI)))) (t (← `(decide ($nI = $mI))))
    natCheck "d13 decide (S n = 1) stays" (t (← `(decide (Nat.succ $nI = (1 : Nat))))) (t (← `(decide (Nat.succ $nI = (1 : Nat)))))
    natCheck "d14 decide (n + 1 ≤ 0) stays" (t (← `(decide ($nI + 1 ≤ (0 : Nat))))) (t (← `(decide ($nI + 1 ≤ (0 : Nat)))))
    natCheck "d15 decide (1 + n ≤ 1 + m) ↦ decide (S n ≤ S m)" (t (← `(decide ((1 : Nat) + $nI ≤ (1 : Nat) + $mI)))) (t (← `(decide (Nat.succ $nI ≤ Nat.succ $mI))))
    natCheck "d16 decide (0 ≤ n + m) ↦ true" (t (← `(decide ((0 : Nat) ≤ $nI + $mI)))) (t (← `(true)))
    natCheck "d17 decide (2 * 3 ≤ 7) ↦ true" (t (← `(decide ((2 : Nat) * 3 ≤ 7)))) (t (← `(true)))
    natCheck "d18 decide (0 < n + 1) stays" (t (← `(decide ((0 : Nat) < $nI + 1)))) (t (← `(decide ((0 : Nat) < $nI + 1))))
    natCheck "d19 decide (0 < 1 + n) ↦ true" (t (← `(decide ((0 : Nat) < (1 : Nat) + $nI)))) (t (← `(true)))
    natCheck "d20 decide (0 = m) stays" (t (← `(decide ((0 : Nat) = $mI)))) (t (← `(decide ((0 : Nat) = $mI))))
    natCheck "d21 decide (n ≤ n) stays" (t (← `(decide ($nI ≤ $nI)))) (t (← `(decide ($nI ≤ $nI))))
    natCheck "d22 decide (n < 0) ↦ false" (t (← `(decide ($nI < (0 : Nat))))) (t (← `(false)))
    natCheck "d23 decide (0 < m) stays" (t (← `(decide ((0 : Nat) < $mI)))) (t (← `(decide ((0 : Nat) < $mI))))
    natCheck "d24 decide (S (S n) < S m) stays" (t (← `(decide (Nat.succ (Nat.succ $nI) < Nat.succ $mI)))) (t (← `(decide (Nat.succ (Nat.succ $nI) < Nat.succ $mI))))
    natCheck "d25 decide (S (S n) = S (S m)) stays" (t (← `(decide (Nat.succ (Nat.succ $nI) = Nat.succ (Nat.succ $mI))))) (t (← `(decide (Nat.succ (Nat.succ $nI) = Nat.succ (Nat.succ $mI)))))
    natCheck "d26 decide (S n ≤ 2 * 3) stays" (t (← `(decide (Nat.succ $nI ≤ (2 : Nat) * 3)))) (t (← `(decide (Nat.succ $nI ≤ (2 : Nat) * 3))))
  exact ⟨rfl, rfl⟩

example (n m : Nat) : n = n ∧ m = m := by
  run_tac do
    let nI := mkIdent `n; let mI := mkIdent `m
    let t (s : Term) : TacticM Expr := Tactic.elabTerm s none
    -- metadata read through (f2, f3, g3): an operand elaborated under `Nat.pred`'s `@&`
    -- binder carries the `borrowed` annotation on its type argument — the shape the pass must see through
    let f2 ← instantiateMVars (← t (← `(Nat.pred (min (Nat.succ $nI) (Nat.succ $mI)))))
    unless (f2.appArg!.getArg! 0).isMData do throwError "f2: the elaborator no longer annotates the operand's type argument under `Nat.pred`; the shape this pair witnesses is gone"
    natCheck "f2 pred (min (S n) (S m)) ↦ min n m" (pure f2) (t (← `(min $nI $mI)))
    natCheck "f3 pred (max (S n) (S m)) ↦ max n m" (t (← `(Nat.pred (max (Nat.succ $nI) (Nat.succ $mI))))) (t (← `(max $nI $mI)))
    natCheck "g3 pred (min 3 4) ↦ 2" (t (← `(Nat.pred (min (3 : Nat) 4)))) (t (← `((2 : Nat))))
    -- annotations placed by hand on an operand and on a `decide`'s proposition
    let sn ← t (← `(Nat.succ $nI))
    natCheck "h1 pred ⟨mdata⟩(S n) ↦ n" (pure (mkApp (mkConst ``Nat.pred) (.mdata {} sn))) (t (← `($nI)))
    let d ← t (← `(decide (Nat.succ $nI ≤ (0 : Nat))))
    natCheck "h2 decide ⟨mdata⟩(S n ≤ 0) ↦ false" (pure (mkApp2 d.appFn!.appFn! (.mdata {} d.appFn!.appArg!) d.appArg!)) (t (← `(false)))
    let nm ← t (← `($nI + $mI))
    let r ← natNormal (.mdata {} nm)
    unless r.isMData && r.consumeMData == nm do throwError "h3: ⟨mdata⟩(n + m) should stay as it came, its annotation kept; the pass gives{indentExpr r}"
  exact ⟨rfl, rfl⟩

example (n m : Nat) : n = n ∧ m = m := by
  run_tac do
    let nI := mkIdent `n; let mI := mkIdent `m
    let t (s : Term) : TacticM Expr := Tactic.elabTerm s none
    -- `^` (plain; w1–w13)
    natCheck "w1 2 ^ 3 ↦ 2 * (2 * (2 * 1))" (t (← `((2 : Nat) ^ 3))) (t (← `((2 : Nat) * (2 * (2 * 1)))))
    natCheck "w2 2 ^ (1 + n) ↦ 2 * 2 ^ n" (t (← `((2 : Nat) ^ ((1 : Nat) + $nI)))) (t (← `((2 : Nat) * 2 ^ $nI)))
    natCheck "w3 2 ^ (n + 1) stays" (t (← `((2 : Nat) ^ ($nI + 1)))) (t (← `((2 : Nat) ^ ($nI + 1))))
    natCheck "w4 2 ^ 0 ↦ 1" (t (← `((2 : Nat) ^ 0))) (t (← `((1 : Nat))))
    natCheck "w5 n ^ 0 ↦ 1" (t (← `($nI ^ (0 : Nat)))) (t (← `((1 : Nat))))
    natCheck "w6 n ^ 2 ↦ n * (n * 1)" (t (← `($nI ^ (2 : Nat)))) (t (← `($nI * ($nI * 1))))
    natCheck "w7 0 ^ n stays" (t (← `((0 : Nat) ^ $nI))) (t (← `((0 : Nat) ^ $nI)))
    natCheck "w8 n ^ m stays" (t (← `($nI ^ $mI))) (t (← `($nI ^ $mI)))
    natCheck "w9 2 ^ (2 * 1) ↦ 2 * (2 * 1)" (t (← `((2 : Nat) ^ (2 * 1)))) (t (← `((2 : Nat) * (2 * 1))))
    natCheck "w10 2 ^ S n ↦ 2 * 2 ^ n" (t (← `((2 : Nat) ^ Nat.succ $nI))) (t (← `((2 : Nat) * 2 ^ $nI)))
    natCheck "w11 n ^ (1 + m) ↦ n * n ^ m" (t (← `($nI ^ ((1 : Nat) + $mI)))) (t (← `($nI * $nI ^ $mI)))
    natCheck "w12 2 ^ 3 + 1 ↦ 9" (t (← `((2 : Nat) ^ 3 + 1))) (t (← `((9 : Nat))))
    -- w13, the fragment's bound shape: `2 ^ (2 * (2 * 1) * 8 - 1)` unfolds to the 31-fold product
    let two ← t (← `((2 : Nat)))
    let expected := (List.range 31).foldr (fun _ acc => NatNormal.mkMul two acc) (NatNormal.mkLit 1)
    natCheck "w13 2 ^ (2 * (2 * 1) * 8 - 1) ↦ 2 * (2 * (… * 1)), 31 factors" (t (← `((2 : Nat) ^ (2 * (2 * 1) * 8 - 1)))) (pure expected)
  exact ⟨rfl, rfl⟩

example (n m : Nat) : n = n ∧ m = m := by
  run_tac do
    let nI := mkIdent `n; let mI := mkIdent `m
    let t (s : Term) : TacticM Expr := Tactic.elabTerm s none
    -- the mirror table (c01/l01, v3e/v3f): the pass on both sides of an equation
    natCheck "c01 n + 1 + 1 = 0 + 1 ↦ n + 1 + 1 = 1" (t (← `($nI + 1 + 1 = (0 : Nat) + 1))) (t (← `($nI + 1 + 1 = (1 : Nat))))
    natCheck "v3e 1 + n = S n ↦ S n = S n" (t (← `((1 : Nat) + $nI = Nat.succ $nI))) (t (← `(Nat.succ $nI = Nat.succ $nI)))
    natCheck "v3f n + 1 = S n stays" (t (← `($nI + 1 = Nat.succ $nI))) (t (← `($nI + 1 = Nat.succ $nI)))
    natCheck "v3a 1 + n = 0 ↦ S n = 0" (t (← `((1 : Nat) + $nI = 0))) (t (← `(Nat.succ $nI = (0 : Nat))))
  exact ⟨rfl, rfl⟩

/-! ## The step bound: b1 — `2 ^ 64 - 1`, which the pass descends in unary
(64 nested products, then one `S` per round with the tower re-walked at each; Coq's `simpl` on the same `nat` term is
a stack overflow after 8 s), is raised as class 2 naming the node within the plain step bound, in bounded time — without
the bound it runs without end at every budget; no heartbeat is charged or read. b2 — a shape of the mirror table is
unmoved by the bound (every `natCheck` above runs under it). -/
example (n : Nat) : n = n := by
  run_tac do
    let t (s : Term) : TacticM Expr := Tactic.elabTerm s none
    let big ← t (← `((2 : Nat) ^ 64 - 1))
    let t0 ← IO.monoMsNow
    let r ← try let _ ← natNormal big; pure none catch e => pure (some e)
    let ms := (← IO.monoMsNow) - t0
    match r with
    | none => throwError "b1: `2 ^ 64 - 1` should meet the step bound"
    | some e =>
      unless liIsUnsupported e do throwError "b1: class 2 expected, not: {e.toMessageData}"
      let msg ← e.toMessageData.toString
      -- the node in progress is named: the pass has rewritten `2 ^ 64` to the nested product by then, so the node is
      -- `2 * (2 * …) - 1`, the subtraction the unary descent runs under
      unless (msg.splitOn "the `Nat` pass on").length > 1 && (msg.splitOn "2 *").length > 2 do
        throwError "b1: the node in progress should be named: {msg}"
      unless (msg.splitOn "step bound").length > 1 do throwError "b1: the bound's own message expected: {msg}"
      unless ms < 20000 do throwError "b1: bounded time: {ms} ms"
    let small ← t (← `((2 : Nat) ^ 3 + 1))
    let r1 ← natNormal small
    unless stripMData r1 == stripMData (← t (← `((9 : Nat)))) do throwError "b2: `2 ^ 3 + 1` should be 9 under the bound:{indentExpr r1}"
  rfl

end RefinedC.Tactics.Tests
