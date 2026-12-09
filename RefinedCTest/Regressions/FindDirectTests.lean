import RefinedC.Typing
import RefinedC.Search
import RefinedC.Tactics

/-! # `FindDirect` over a sigma one universe up: the `sl_unlock` rule's query `find_in_context (FindDirect (λ '(existT A (l2, β, ty)), tylocked_ex_token
…))` (locked.v:170) is over `(B : Type) × loc × OwnState × (B → RefinedType GF)`, a `Type 1`; upstream's
`find_in_context_direct` (`B : Type`, cumulative) applies, and so does the port's since `B : Type u` — at `Type` alone
the search found no instance and `thread_safe_alloc` stopped at `sl_unlock` with the token in the context. The search for the instance, with the engine registered. Tests, never proofs. -/

namespace RefinedCTest.Regressions.Tests.FindDirect
open Lean Elab Meta Tactic RefinedC.Lithium RefinedC.Iris RefinedC.Typing Iris RefinedC.Caesium

section
variable {GF : BundledGFunctors} [TypeG GF] [LockG GF] (lid : lock_id)

include lid in
example : True := by
  run_tac withMainContext do
    let goal ← Tactic.elabTerm (← `(FindInContext (GF := $(mkIdent `GF))
      (FindDirect fun (x : (B : Type) × loc × OwnState × (B → RefinedType $(mkIdent `GF))) =>
        match x with | ⟨_, l2, β, ty⟩ => tylocked_ex_token $(mkIdent `lid) "data" l2 β ty) FICSyntactic)) none
    let some e ← liSynthInstance goal | throwError "the search must find `find_in_context_direct` for {goal}"
    let e ← instantiateMVars e
    unless e.getAppFn.isConstOf ``find_in_context_direct_inst do
      throwError "the instance must be `find_in_context_direct_inst`; got {e}"
  trivial
end

end RefinedCTest.Regressions.Tests.FindDirect
