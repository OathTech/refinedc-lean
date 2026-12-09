import RefinedC.Typing
import RefinedC.Search
import RefinedC.Tactics
import RefinedC.LeanSupport.BoolArith

/-! The extension rules of `RefinedC.LeanSupport.BoolArith`: unary `-` and `~` on a strict boolean of integer type are
typed by the `int` rules at `bool_to_Z b`, and the search finds a rule for exactly those two operators.
`CompatExtensionsOff` is the control: without the import the search finds none. Tests, never proofs. -/

namespace RefinedCTest.Regressions.Tests.BoolArith
open Lean Elab Meta Tactic RefinedC.Lithium RefinedC.Iris RefinedC.Typing Iris RefinedC.Caesium
open RefinedC.LeanSupport.BoolArith

section
variable {GF : BundledGFunctors} [TypeG GF]

/-- `-b` at `int`: the premise of upstream's `type_neg_int` at `bool_to_Z b`. -/
example (b : Bool) (v : val) (T : val → RefinedType GF → IProp GF) :
    iprop(⌜bool_to_Z b ∈ i32⌝ -∗ ⌜i32.it_signed = true⌝ ∗ ⌜bool_to_Z b ≠ min_int i32⌝ ∗
      T (i2v (-bool_to_Z b) i32) ((-bool_to_Z b) @@ int i32)) ⊢
    typed_un_op v ((b @@ boolean i32).ty_own_val v) NegOp (IntOp i32) T :=
  (type_neg_int (bool_to_Z b) i32 v T).trans (type_unop_boolean NegOp i32 v b T)

/-- `~b` at `int`: the premise of upstream's `type_not_int` at `bool_to_Z b`. -/
example (b : Bool) (v : val) (T : val → RefinedType GF → IProp GF) :
    iprop(⌜bool_to_Z b ∈ i32⌝ -∗ T (i2v (Z.lnot (bool_to_Z b)) i32) ((Z.lnot (bool_to_Z b)) @@ int i32)) ⊢
    typed_un_op v ((b @@ boolean i32).ty_own_val v) NotIntOp (IntOp i32) T :=
  (type_not_int (bool_to_Z b) i32 v T).trans (type_unop_boolean NotIntOp i32 v b T)

/-- The values the two results take: C's `-b` is 0 or -1 and `~b` is -1 or -2. -/
example (b : Bool) : -bool_to_Z b = (if b then -1 else 0) ∧ Z.lnot (bool_to_Z b) = (if b then -2 else -1) := by
  cases b <;> decide

end

section
variable {GF : BundledGFunctors} [TypeG GF] (v : val) (b : Bool)

include v b in
/-- The search finds the two registrations, and the cast keeps upstream's rule. -/
example : True := by
  run_tac withMainContext do
    let GF := mkIdent `GF; let v := mkIdent `v; let b := mkIdent `b
    let find (op : TSyntax `term) : TacticM Name := do
      let goal ← Tactic.elabTerm (← `(TypedUnOp (GF := $GF) $v (($b @@ boolean i32).ty_own_val $v) $op (IntOp i32))) none
      let some e ← liSynthInstance goal | throwError "the search must find a rule for {goal}"
      let .const n _ := (← instantiateMVars e).getAppFn | throwError "a registration is expected for {goal}"
      pure n
    for (op, inst) in [(← `(NegOp), ``type_neg_boolean_inst), (← `(NotIntOp), ``type_not_boolean_inst),
        (← `(CastOp (IntOp i64)), ``type_cast_boolean_inst)] do
      let n ← find op
      unless n == inst do throwError "the rule for {op} must be `{inst}`; got `{n}`"
  trivial
end

end RefinedCTest.Regressions.Tests.BoolArith
