import RefinedC.Lithium.solvers
import RefinedCTest.Lithium.proof_state_tests

/-!
# Tests of the solvers' counterparts

stdpp's `fast_done` and `done` as counterparts (`solvers.lean`'s header names each arm's host procedure), lithium's
`splitting_fast_done`, `assert_is_trivial`, `assert_is_not_trivial` (base.v:118–131), the `TCFastDone` extern
(stdpp `tactics.v:78`) and `normalize_and_simpl_impl` (solvers.v:65), one probe per arm, as tests, never proofs;
also `simplify_eq`'s `apply (inj f) in H` arm (its last section). Upstream has no tests of these
arms (std++'s `tests/tactics.v` tests `simplify_eq` on other shapes; lithium's `solvers.v` carries no tests); the shapes are the arms' own.
-/

namespace RefinedC.Lithium.Tests
open scoped RefinedC.Caesium
open Lean Elab Meta Tactic RefinedC.Lithium

/-- The stub engine of `interpreter_tests`, restated (this module does not import it): `Meta.synthInstance?` with a
record of the classes asked. -/
private def withStubEngine (seen : IO.Ref (Array Name)) (k : TacticM Unit) : TacticM Unit := do
  let old ← li_search_first_ref.get
  li_search_first_ref.set fun _ ty => do
    seen.modify (·.push ty.getAppFn.constName!)
    Meta.synthInstance? ty
  try k finally li_search_first_ref.set old

/-- `normalize_and_simpl_impl handle_exist` under the stub engine (its `SimplAndImpl` search, which finds no instance). -/
def nasi_stub_core (handle : Bool) : TacticM Unit := do
  let seen ← IO.mkRef #[]
  withStubEngine seen (normalize_and_simpl_impl handle)
elab "nasi_stub " b:term : tactic => nasi_stub_core (b.raw.getId == `true)

/-! The sections `fast_done`, `done`, Coq's `trivial`, `splitting_fast_done` and the `TCFastDone` hint are tested in `RefinedCTest/Tactics/Closing.lean`: its
examples reach the `fast_done`/`symmetry`/`reflexivity`/`assumption` extension points. -/

/-! The section `normalize_and_simpl_impl` and its externs are tested in `RefinedCTest/Tactics/Solvers.lean`: its
examples reach the `fast_done`/`symmetry`/`reflexivity`/`assumption` extension points. -/

/-! The section `lvar_hint` is tested in `RefinedCTest/Tactics/Solvers.lean`: `simpl_exist_lvar_hint`'s `eassumption` reads an extension point. -/

/-! The section `proof_mode_hints` is tested in `RefinedCTest/Tactics/Solvers.lean`: its
examples reach the `fast_done`/`symmetry`/`reflexivity`/`assumption` extension points. -/

/-! The section `normalize_and_simpl_goal_step`/`normalize_and_simpl_goal` is tested in `RefinedCTest/Tactics/Solvers.lean`: its
examples reach the `fast_done`/`symmetry`/`reflexivity`/`assumption` extension points. -/

/-! The section `enrich_context` (its `unfold enrich_marker` reaches `li_unfold_ref`; the `liLia` examples with their section) is tested in `RefinedCTest/Tactics/Solvers.lean`. -/


/-! The section `compute_map_lookup` (its `unfold Q` and map-literal steps reach `li_unfold_ref`/`li_map_literal_ref`) is tested in `RefinedCTest/Tactics/Solvers.lean`. -/

/-! The section `reduce_closed_Z` (`reduce_closed` reaches `li_is_closed_term_ref`/`li_reduce_closed_ref`) is tested in `RefinedCTest/Tactics/Solvers.lean`. -/

/-! ## `trigger_foralls` (solvers.v:204): a `list_Forall` hypothesis instantiated at a lookup -/
example (l : List Nat) (P : Nat → Nat → Prop) (h1 : list_Forall P l) (h2 : l !! 0 = some 5) : P 0 5 := by
  trigger_foralls
  assumption

/-! The section of the stdpp case splits is tested in `RefinedCTest/Tactics/Solvers.lean` (`destruct_decide` and `destruct … eqn` are extension points). -/

/-! The section `refined_solver tac` is tested in `RefinedCTest/Tactics/Solvers.lean`: its
examples reach the `fast_done`/`symmetry`/`reflexivity`/`assumption` extension points. -/

/-! The section `normalize_autorewrite` (its examples reach `li_autorewrite_ref`) is tested in `RefinedCTest/Tactics/Rewriting.lean`. -/

/-! The `solve_goal` sections are tested in `RefinedCTest/Tactics/Solvers.lean`: its
examples reach the `fast_done`/`symmetry`/`reflexivity`/`assumption` extension points. -/

/-! ## Unsupported capability at the solvers' surface -/
/-! The bare `refined_solver` (not wired to the `eauto` counterpart) under `tryif` raises — the
else branch is never taken from a missing body; `set_unfold_trigger` under `try` likewise -/
example : True := by
  run_tac do
    let r ← tryCatch (do liTryIf (evalTactic (← `(tactic| refined_solver))) (throwError "the then branch") (throwError "the else branch"); pure none) (fun e => pure (some e))
    match r with
    | some e => unless liIsUnsupported e do throwError "bare refined_solver under tryif: not unsupported capability: {e.toMessageData}"
    | none => throwError "bare refined_solver under tryif should raise"
    let r ← tryCatch (do liTry (evalTactic (← `(tactic| set_unfold_trigger))); pure none) (fun e => pure (some e))
    match r with
    | some e => unless liIsUnsupported e do throwError "set_unfold_trigger under try: not unsupported capability: {e.toMessageData}"
    | none => throwError "set_unfold_trigger under try should raise"
  trivial
/-! The section `evar_safe_vm_compute` and the `li_vm_compute` hint (`reduce_closed`) are tested in `RefinedCTest/Tactics/Solvers.lean`. -/

/-! The section of the `(_ ⊑ _) => reflexivity` core hint is tested in `RefinedCTest/Tactics/Closing.lean`: its examples run `liTrivial`, which reaches the
`trivial` extension point. -/

/-! ## `simplify_eq`'s `apply (inj f) in H` arm (stdpp `tactics.v:373`): an
inapplicable `f` fails at level 0, so the `match goal` moves on; an applicable one makes the arm's progress -/
section simplify_eq_inj

/-- The two structural counterparts the cases below reach, stubbed for the call's duration as `withStubEngine` stubs the
search: `discriminate` failing ordinarily — Coq's `discriminate H` on an equation of one constructor, level 0, the arm
every case here passes over — and `clear H` the host's `MVarId.clear` (the dictionary's line, enough where no
metavariable depends on the hypothesis). The port's defaults are class 2, which `liMatch` never passes over, so the
arms' order is observable only with the two stubbed; the realisations' own behaviour is the counterparts' tests'. -/
private def withStubStructural (k : TacticM Unit) : TacticM Unit := do
  let oldD ← li_discriminate_ref.get
  let oldC ← li_clear_ref.get
  li_discriminate_ref.set (liNoMatch m!"stub discriminate: not a discriminable equality")
  li_clear_ref.set fun fv => do replaceMainGoal [← (← getMainGoal).clear fv]
  try k
  finally
    li_discriminate_ref.set oldD
    li_clear_ref.set oldC
elab "simplify_eq_stubbed" : tactic => withStubStructural (withoutRecover simplify_eq)

/-- No hypothesis named `h` is in the context (a `clear H` arm fired). -/
elab "assert_cleared " h:ident : tactic => withMainContext do
  if ((← getLCtx).findFromUserName? h.getId).isSome then
    throwError "assert_cleared: `{h.getId}` is still in the context"
/-- Exactly one hypothesis named `h` is in the context, of the type `e` up to conversion (the context before an arm
runs; after, an arm's replacement of `H` with the old one cleared). -/
elab "assert_hyp " h:ident " : " e:term : tactic => withMainContext do
  let n : Nat := (← getLCtx).foldl (init := 0) fun acc d =>
    if !d.isImplementationDetail && d.userName == h.getId then acc + 1 else acc
  unless n == 1 do throwError "assert_hyp: {n} hypotheses named `{h.getId}`, not one"
  let hv ← elabTerm h none
  let e ← elabTerm e none
  unless ← isDefEq (← inferType hv) e do throwError "assert_hyp: `{h.getId} : {← inferType hv}`, not `{e}`"

-- `H : [] = []`: the pattern `?f _ = ?f _` binds `?f := @List.nil`, whose type `{α : Type} → List α` is no arrow
-- `A → B` — Coq's `apply (inj f) in H` fails there as a typing error, level 0 — so the match goes on to the reflexive
-- `clear H` arm (tactics.v:383): the hypothesis is gone, the goal is what it was. Without the guard the arm would build
-- `Inj … @List.nil` and the host's application-type mismatch would escape as class 3 (met in the libxml2 port's
-- `xmlBufferDump`). The hypothesis is `_H`: consumed through the context, never by name (the linter's spelling,
-- as the counterparts' tests' `_H`).
example (P : Prop) (_H : ([] : List Int) = []) (hP : P) : P := by
  assert_hyp _H : ([] : List Int) = []
  simplify_eq_stubbed
  assert_cleared _H
  exact hP

-- `H : Nat.succ (f 1) = Nat.succ (f 2)`: `?f := Nat.succ`, an arrow, its instance below found — the arm replaces `H`
-- by `H : f 1 = f 2` (upstream's `apply (inj f) in H`); the repeat's next round finds no arm (`f` has no instance,
-- `H`'s sides are neither variables nor one term), and that is the context left
private theorem succ_inj : Inj (A := Nat) (B := Nat) Eq Eq Nat.succ := ⟨fun _ _ h => Nat.succ.inj h⟩
attribute [local instance] succ_inj
example (f : Nat → Nat) (H : Nat.succ (f 1) = Nat.succ (f 2)) : f 1 = f 2 := by
  simplify_eq_stubbed
  assert_hyp H : f 1 = f 2
  exact H

end simplify_eq_inj

end RefinedC.Lithium.Tests
