import RefinedC.Typing
import RefinedC.Search
import RefinedC.Tactics

set_option RefinedC.Search.trace true   -- the trace recorded for the test

/-! # The registered externs on upstream's success cases

A matcher change is measured on upstream's success case as well as the witness: `programs.v:1611`'s cost-50 extern
on `Subsume` — `match ty with | ty2 => is_var ty; class_apply subtype_var_inst end` — applied where upstream applies
it, on `Subsume (l ◁ₗ{β} ty x) M (λ z, l ◁ₗ{β} ty (y z))` with `ty` a variable (the lemma's own statement,
programs.v:924). The port's pattern (`ProgramSubsumption.lean`, `(_ : _ → RefinedType _) _` on both sides of the
binder) is read as Coq's first-order application pattern; were the under-binder half not to match, the
search would exhaust silently where upstream applies `subtype_var_inst`. -/

namespace RefinedCTest.Regressions.ExternTests
open Lean Meta Elab Tactic RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Search Iris Iris.BI

/-- The search on upstream's success case: solved, and through the extern. -/
example {GF : BundledGFunctors} [TypeG GF] {A B : Type} (M : LiModal GF) (ty : A → RefinedType GF) (x : A) (y : B → A)
    (l : loc) (β : OwnState) : M = M ∧ ty = ty ∧ x = x ∧ y = y ∧ l = l ∧ β = β := by   -- the fixture's context, referenced
  run_tac do
    let stx ← match Parser.runParserCategory (← getEnv) `term
        "RefinedC.Lithium.Subsume ((ty x).ty_own β l) M (fun z => (ty (y z)).ty_own β l)" with
      | .ok s => pure s
      | .error e => throwError e
    let goal ← Tactic.elabTerm stx none
    resetTrace
    let r ← searchFirst `typeclass_instances goal
    let lines ← traceLines
    let trace := String.intercalate "\n" lines.toList
    unless r.isSome do throwError "upstream's success case is not solved; trace:\n{trace}"
    unless lines.any (fun l => (l.splitOn "(*external*) RefinedC.Typing.subtype_var_hint on").length > 1) do
      throwError "upstream's success case is solved, but not through `subtype_var_hint`; trace:\n{trace}"
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end RefinedCTest.Regressions.ExternTests
