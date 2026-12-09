import RefinedC.Lithium.interpreter
import RefinedCTest.Lithium.proof_state_tests

/-!
# Tests of the interpreter's bodies

One probe per body on a goal of its shape (upstream's `liExist_tests`, `liSideCond_tests` and `liSep_tests` come with
their sections), as tests, never proofs: a failing `example` fails the build. The fixtures are section variables over
`IProp GF`, as upstream's are.
-/

namespace RefinedC.Lithium.Tests
open scoped RefinedC.Caesium
open Lean Elab Meta Tactic RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode

-- `proof_state_tests`' instance fixtures are local: nothing leaks to an importer
example : (default : Nat) = 0 := rfl

/-- The main goal's right-hand side must be the given proposition (up to reducible unfolding). -/
elab "assert_rhs " e:term : tactic => withMainContext do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData
  unless t.isAppOfArity ``Entails' 4 do throwError "assert_rhs: not a proof-mode goal"
  let rhs := t.getArg! 3
  let expected ← Tactic.elabTerm e (← inferType rhs)
  unless ← withReducible (isDefEq rhs expected) do
    throwError "assert_rhs: the right-hand side is{indentExpr rhs}\nnot{indentExpr expected}"

/-- The stub engine around `k`: the first-solution hook replaced by `Meta.synthInstance?` with a record of the classes
asked, restored after `k`. -/
def withStubEngine (seen : IO.Ref (Array Name)) (k : TacticM Unit) : TacticM Unit := do
  let old ← li_search_first_ref.get
  li_search_first_ref.set fun _ ty => do
    seen.modify (·.push ty.getAppFn.constName!)
    Meta.synthInstance? ty
  try k finally li_search_first_ref.set old

/-- No let-binding may remain in the context. -/
elab "assert_no_let" : tactic => withMainContext do
  if (← getLCtx).foldl (fun acc d => acc || (d.isLet && !d.isImplementationDetail)) false then
    throwError "assert_no_let: a let-binding remains"

section
variable {GF : BundledGFunctors} (M : LiModal GF) (P : IProp GF) (Ψ : Int → IProp GF)

/-! ## interpreter.v:59 `liEnforceMod`: a goal without a modality gets `‖-‖`; one with a modality, or headed by a
variable, is left alone -/
example : P ⊢ iprop(True) := by
  istart; iintro HP
  liEnforceMod
  assert_rhs (‖-‖ iprop(True))
  liEnforceMod
  assert_rhs (‖-‖ iprop(True))
  exact pure_intro trivial
example : P ⊢ P := by
  istart; iintro HP
  liEnforceMod
  assert_rhs P
  exact .rfl

/-! The section `liUnfoldSyntax` (`liFromSyntaxGoal`'s `unfold liToSyntax_UNFOLD_MARKER` reaches `li_unfold_ref`) is tested in `RefinedCTest/Tactics/Interpreter.lean`. -/
/-! The section `liInst` (`liFromSyntaxGoal`'s marker unfolding reaches `li_unfold_ref`) is tested in `RefinedCTest/Tactics/Interpreter.lean`. -/
/-! ## interpreter.v:168 `liEnsureSepHead`: the head moved out of the existential; a separation left alone -/
example : P ⊢ ‖M‖ iprop(∃ _x : li_prod Int Unit, P ∗ True) := by
  istart; iintro HP
  liEnsureSepHead
  assert_rhs (‖M‖ iprop(P ∗ ∃ _x : li_prod Int Unit, True))
  liEnsureSepHead
  assert_rhs (‖M‖ iprop(P ∗ ∃ _x : li_prod Int Unit, True))
  iapply M.li_modal_intro
  isplitl [HP]
  · iexact HP
  · iexists (li_pair (0 : Int) ()); ipureintro; trivial

-- the arm's `?P` sits under the existential's binder: a head mentioning the binder is no match (Ltac binds a pattern
-- variable under a binder only to a closed term), even where unfolding would erase the occurrence (were the refine
-- attempted, its unifier would choose the closed reduct): the
-- same goal refused with the dependence hidden by a definition, accepted once the definition is unfolded, the head
-- moved out as written
private def headOver (P : IProp GF) (_n : Int) : IProp GF := P
example : P ⊢ ‖M‖ iprop(∃ x : li_prod Int Unit, headOver P x.1ₗ ∗ True) := by
  istart; iintro HP
  assert_fails_with "depends on the existential's binder" liEnsureSepHead
  assert_rhs (‖M‖ iprop(∃ x : li_prod Int Unit, headOver P x.1ₗ ∗ True))
  unfold headOver
  liEnsureSepHead
  assert_rhs (‖M‖ iprop(P ∗ ∃ _x : li_prod Int Unit, True))
  iapply M.li_modal_intro
  isplitl [HP]
  · iexact HP
  · iexists (li_pair (0 : Int) ()); ipureintro; trivial

variable (Ψ' : Nat → IProp GF) (Q' : IProp GF) (REL : Int → Int → Prop) (P2 : Int → Int → IProp GF)
  (Ψ'' : li_prod Nat Unit → li_prod Nat Unit → IProp GF)
  (P7 : Int × Int → Nat → Unit → (1 + 1 = 2) → Type → Nat → Nat → IProp GF)

/-! The section `liExtensible_to_i2p` (its examples reach `li_unfold_ref` through `liFromSyntaxGoal`) is tested in `RefinedCTest/Tactics/Interpreter.lean`. -/
/-! ## interpreter.v:202 `liExtensible`: the `subsume` judgement bound and converted, the `Subsume` instance the search
hook's (failing closed with no engine); another goal refused by the default hook -/
example : P ⊢ ‖M‖ subsume P M (fun _ : Unit => iprop(True)) (fun _ => iprop(True)) := by
  istart; iintro HP
  assert_fails_with "No search engine registered" liExtensible
  unfold subsume
  iapply M.li_modal_intro
  iintro HP'
  iapply M.li_modal_intro
  iexists ()
  isplitl []
  · ipureintro; trivial
  · ipureintro; trivial
example : P ⊢ ‖M‖ iprop(True) := by
  istart; iintro HP
  assert_fails_with "No liExtensible_to_i2p_hook provided" liExtensible
  liTrue

/-! ## interpreter.v:222 `liTrue`, 228 `liFalse` (the shelved `False` brought back by `unshelve`) -/
example : P ⊢ ‖M‖ iprop(True) := by
  istart; iintro HP
  liTrue
example (h : False) : P ⊢ ‖M‖ iprop(False) := by
  istart; iintro HP
  run_tac liUnshelve liFalse
  unshelve_sidecond
  exact h
example (h : False) : False := by
  run_tac liUnshelve liFalse
  unshelve_sidecond
  exact h

/-! The section `liExist` (its `∃ₗ` merges run `red_li_prod`, which reaches `li_cbv_ref`) is tested in `RefinedCTest/Tactics/Interpreter.lean`. -/

/-! ## interpreter.v:537 `liFindHyp`: with `FICSyntactic` the hypothesis found by unification and removed (the most
recent first, the spatial ones before the intuitionistic); with another key the `FindHypEqual` search is the hook's -/
example (R : IProp GF) : iprop(P ∗ R) ⊢ ‖M‖ iprop(R ∗ P) := by
  istart; iintro ⟨HP, HR⟩
  liFindHyp FICSyntactic
  run_tac do
    let some ig := parseIrisGoal? (← instantiateMVars (← getMainTarget)) | throwError "not a proof-mode goal"
    unless (ig.hyps.find? `HP).isSome && (ig.hyps.find? `HR).isNone do throwError "HR should be the removed hypothesis"
  assert_rhs (‖M‖ P)
  iapply M.li_modal_intro
  iexact HP
example (R : IProp GF) : iprop(□ P ∗ R) ⊢ ‖M‖ iprop(P ∗ R) := by
  istart; iintro ⟨#HP, HR⟩
  -- another key: every hypothesis is tried through the `FindHypEqual` search, the last failure the hook's
  assert_fails_with "No search engine registered" (liFindHyp Nat)
  -- the spatial `HR` is tried first and does not unify; the intuitionistic `HP` is found and kept (`envs_delete false`)
  liFindHyp FICSyntactic
  run_tac do
    let some ig := parseIrisGoal? (← instantiateMVars (← getMainTarget)) | throwError "not a proof-mode goal"
    unless (ig.hyps.find? `HP).isSome && (ig.hyps.find? `HR).isSome do throwError "HP should be kept"
  assert_rhs (‖M‖ R)
  iapply M.li_modal_intro
  iexact HR
-- the order: most recent first among the spatial hypotheses; the spatial ones before the intuitionistic
example : iprop(P ∗ P) ⊢ ‖M‖ iprop(P ∗ True) := by
  istart; iintro ⟨HP1, HP2⟩
  liFindHyp FICSyntactic
  run_tac do
    let some ig := parseIrisGoal? (← instantiateMVars (← getMainTarget)) | throwError "not a proof-mode goal"
    unless (ig.hyps.find? `HP1).isSome && (ig.hyps.find? `HP2).isNone do throwError "HP2, the most recent, should go"
  liTrue
example : iprop(□ P ∗ P) ⊢ ‖M‖ iprop(P ∗ True) := by
  istart; iintro ⟨#HP1, HP2⟩
  liFindHyp FICSyntactic
  run_tac do
    let some ig := parseIrisGoal? (← instantiateMVars (← getMainTarget)) | throwError "not a proof-mode goal"
    unless (ig.hyps.find? `HP1).isSome && (ig.hyps.find? `HP2).isNone do throwError "the spatial HP2 should go first"
  liTrue
-- the key handed in as an assigned metavariable, as a search instantiates it: seen as `FICSyntactic` (the pattern
-- rule)
example (R : IProp GF) : iprop(P ∗ R) ⊢ ‖M‖ iprop(R ∗ P) := by
  istart; iintro ⟨HP, HR⟩
  run_tac do
    let k ← mkFreshExprMVar (mkSort .one)
    k.mvarId!.assign (mkConst ``FICSyntactic)
    liFindHyp k
  assert_rhs (‖M‖ P)
  iapply M.li_modal_intro
  iexact HP
-- no hypothesis unifies: Coq's `No applicable tactic.` (the `first` chains of `go` and `run_go`)
example (R : IProp GF) (h : R ⊢ ‖M‖ iprop(P ∗ True)) : R ⊢ ‖M‖ iprop(P ∗ True) := by
  istart; iintro HR
  assert_fails_with "No applicable tactic." (liFindHyp FICSyntactic)
  exact h
example : P ⊢ ‖M‖ iprop(True ∗ P) := by
  istart; iintro HP
  liFindHypOrTrue FICSyntactic  -- the `tac_sep_true` arm
  assert_rhs (‖M‖ P)
  iapply M.li_modal_intro
  iexact HP
example : P ⊢ ‖M‖ iprop(P ∗ True) := by
  istart; iintro HP
  liFindHypOrTrue FICSyntactic  -- the `liFindHyp` arm
  assert_rhs (‖M‖ iprop(True))
  liTrue

/-! ## interpreter.v:621 `liDoneEvar`: the shared evar's goal under `∃ₗ` and bare, each closed -/
example (y : li_done_evar_type (li_prod Nat Unit)) :
    P ⊢ ‖M‖ iprop(∃ x' : li_prod Nat Unit, li_done_evar (x'.1ₗ + 1) y (fun x' => x'.1ₗ + 1)) := by
  istart; iintro HP
  liDoneEvar
example (y : li_done_evar_type Unit) : P ⊢ ‖M‖ li_done_evar (3 : Nat) y (fun _ => 3) := by
  istart; iintro HP
  liDoneEvar

/-! The section « interpreter.v:716 `liSep`: the arms that need no search, on both goal shapes; the search arms fail closed, the » — an example's `li_unfold_lets_in_context` reaches `li_unfold_ref` through `liZetaDeltaTarget`
(the let-bound form's side flags) — is tested in
`RefinedCTest/Tactics/Interpreter.lean`. -/

/-! ## interpreter.v:1027 `liAnd`: the conjunction split, the big conjunction over an inserted map and over the empty
map -/
example (h1 : P ⊢ ‖-‖ Q') (h2 : P ⊢ ‖-‖ P) : P ⊢ ‖M‖ iprop(Q' ∧ P) := by
  istart; iintro HP
  liAnd
  run_tac do
    let [_, _] ← getUnsolvedGoals | throwError "two goals expected"
  · exact h1
  · exact h2
example (Φ : Nat → Nat → IProp GF)
    (h : P ⊢ ‖M‖ iprop(⌜Iris.Std.get? (M := (Std.ExtTreeMap Nat · compare)) (∅ : Std.ExtTreeMap Nat Nat compare) 1 = none⌝ ∗
      (Φ 1 2 ∧ bigAndM (M := (Std.ExtTreeMap Nat · compare)) Φ (∅ : Std.ExtTreeMap Nat Nat compare)))) :
    P ⊢ ‖M‖ bigAndM (M := (Std.ExtTreeMap Nat · compare)) Φ
      (Iris.Std.insert (M := (Std.ExtTreeMap Nat · compare)) (∅ : Std.ExtTreeMap Nat Nat compare) 1 2) := by
  istart; iintro HP
  liAnd
  exact h
example (Φ : Nat → Nat → IProp GF) :
    P ⊢ ‖M‖ bigAndM (M := (Std.ExtTreeMap Nat · compare)) Φ (∅ : Std.ExtTreeMap Nat Nat compare) := by
  istart; iintro HP
  liAnd
example (Φ : Nat → Nat → IProp GF)  -- the port's spelling `<[k := v]> m` (the printer's)
    (h : P ⊢ ‖M‖ iprop(⌜Iris.Std.get? (M := (Std.ExtTreeMap Nat · compare)) (∅ : Std.ExtTreeMap Nat Nat compare) 1 = none⌝ ∗
      (Φ 1 2 ∧ bigAndM (M := (Std.ExtTreeMap Nat · compare)) Φ (∅ : Std.ExtTreeMap Nat Nat compare)))) :
    P ⊢ ‖M‖ bigAndM (M := (Std.ExtTreeMap Nat · compare)) Φ (<[1 := 2]> (∅ : Std.ExtTreeMap Nat Nat compare)) := by
  istart; iintro HP
  liAnd
  exact h
example (h : P ⊢ ‖M‖ Q') : P ⊢ ‖M‖ Q' := by
  istart; iintro HP
  assert_fails_with "No matching clauses for match." liAnd
  exact h

/-! The section « interpreter.v:1051 `liPersistent`: the spatial hypotheses cleared, the intuitionistic ones kept with their nam » — an example's `li_unfold_lets_in_context` reaches `li_unfold_ref` through `liZetaDeltaTarget`
(the let-bound form's side flags) — is tested in
`RefinedCTest/Tactics/Interpreter.lean`. -/

/-! ## interpreter.v:577 `liFindInContext`: upstream's loop over the search engine's enumerator, failing closed with no
engine registered (the search's shape is the engine package's to test) -/
example : P ⊢ ‖M‖ find_in_context (⟨Nat, fun _ => P⟩ : FindInContextInfo GF) (fun _ => iprop(True)) := by
  istart; iintro HP
  assert_fails_with "No search engine registered" liFindInContext
  unfold find_in_context
  iapply M.li_modal_intro
  iexists 0
  isplitl [HP]
  · iexact HP
  · ipureintro; trivial

-- the `∃ₗ` arm (line 579): its `?fic` sits under the binder, so a key independent of it is moved under the
-- `find_in_context` (the goal is then the search's: the enumerator hook, absent here), a key mentioning the binder is
-- upstream's "any other" goal, left alone — the second `lazymatch` then has no `find_in_context` to match (the
-- closedness check and the key passed to the refine)
example : P ⊢ ‖M‖ iprop(∃ _x : li_prod Nat Unit, find_in_context (⟨Nat, fun _ => P⟩ : FindInContextInfo GF) (fun _ => iprop(True))) := by
  istart; iintro HP
  assert_fails_with "No search engine registered" liFindInContext
  iapply M.li_modal_intro
  iexists (li_pair (0 : Nat) ())
  unfold find_in_context
  iexists 0
  isplitl [HP]
  · iexact HP
  · ipureintro; trivial
example : P ⊢ ‖M‖ iprop(∃ x : li_prod Nat Unit, find_in_context (⟨Nat, fun n => iprop(⌜n = x.1ₗ⌝)⟩ : FindInContextInfo GF) (fun _ => P)) := by
  istart; iintro HP
  assert_fails_with "the goal is not `‖_‖ find_in_context _ _`" liFindInContext
  iapply M.li_modal_intro
  iexists (li_pair (0 : Nat) ())
  unfold find_in_context
  iexists 0
  isplitr [HP]
  · ipureintro; rfl
  · iexact HP

/-! The section `liSideCond` is tested in `RefinedCTest/Tactics/Interpreter.lean` (its `liSideCond`
reaches `done`, hence the `fast_done` extension point). -/

/-! The section « `liWand`'s intro arms with a stub engine in this process: Lean's own instance search over the port's instance » — an example's `li_unfold_lets_in_context` reaches `li_unfold_ref` through `liZetaDeltaTarget`
(the let-bound form's side flags) — is tested in
`RefinedCTest/Tactics/Interpreter.lean`. -/

/-! ## interpreter.v:1131 `liModal`, 1170 `liTrace`: the two one-arm bodies and their refusals; the trace hook called
in this process (set, then restored) -/
example (h : P ⊢ ‖M‖ Q') : P ⊢ ‖-‖ ‖M‖ Q' := by
  istart; iintro HP
  liModal
  assert_rhs (‖M‖ Q')
  exact h
example (h : P ⊢ ‖M‖ Q') : P ⊢ ‖M‖ Q' := by
  istart; iintro HP
  assert_fails_with "No matching clauses for match." liModal
  exact h
example (h : P ⊢ ‖M‖ Q') : P ⊢ ‖M‖ li_trace "a trace" Q' := by
  istart; iintro HP
  run_tac do
    let seen ← IO.mkRef (none : Option Expr)
    let old ← liTrace_hook_ref.get
    liTrace_hook_ref.set fun info => seen.set (some info)
    try liTrace finally liTrace_hook_ref.set old
    let some info ← seen.get | throwError "liTrace_hook should be called with the info"
    unless info.isAppOf ``String.mk || (← instantiateMVars info).isLit || (← instantiateMVars info).isApp do
      throwError "the info should be the string literal: {info}"
  assert_rhs (‖M‖ Q')
  run_tac do
    let some ig := parseIrisGoal? (← instantiateMVars (← getMainTarget)) | throwError "the goal should still parse"
    unless (ig.hyps.find? `HP).isSome do throwError "HP should still be named"
  exact h
example (h : P ⊢ ‖M‖ Q') : P ⊢ ‖M‖ Q' := by
  istart; iintro HP
  assert_fails_with "No matching clauses for match." liTrace
  exact h

/-! ## interpreter.v:1140 `liTactic` with definitions.v:246 `unshelve_li_entails`: with no engine the `li_entails`
search fails closed; with the stub engine, no instance is upstream's `solve` failure (level 0, so `liStep` moves
on), a local instance closes the goal through the class projection; `unshelve_li_entails` changes a
`LiEntailsShelved` goal back and shelves any other -/
example (h : P ⊢ ‖M‖ Q') : P ⊢ ‖M‖ Q' := by
  istart; iintro HP
  assert_fails_with "No search engine registered" liTactic
  run_tac do
    let seen ← IO.mkRef #[]
    withStubEngine seen do
      match ← tryCatch (do liTactic; pure none) (fun e => return some (← e.toMessageData.toString)) with
      | none => throwError "liTactic should fail without an `li_entails` instance"
      | some s => unless (s.splitOn "No applicable tactic.").length > 1 do throwError "unexpected failure: {s}"
    unless (← seen.get) == #[``LiEntails] do throwError "the `li_entails` search should be asked once: {← seen.get}"
  exact h
example (Δ' : IProp GF) [LiEntails Δ' M Q'] : Iris.ProofMode.Entails' Δ' (‖M‖ Q') := by
  run_tac do
    let seen ← IO.mkRef #[]
    withStubEngine seen liTactic  -- the local instance found under the goal's context, the goal closed
    unless (← getUnsolvedGoals).isEmpty do throwError "liTactic should close the goal"
example (h : P ⊢ ‖M‖ Q') : LiEntailsShelved P M Q' := by
  unshelve_li_entails
  assert_rhs (‖M‖ Q')
  exact h
example (h : P ⊢ ‖M‖ Q') : P ⊢ ‖M‖ Q' := by
  istart; iintro HP
  run_tac do
    let g ← getMainGoal
    unshelve_li_entails  -- any other goal shelved
    unless (← getUnsolvedGoals).isEmpty do throwError "the goal should be shelved"
    setGoals [g]
  exact h

/-! The section « interpreter.v:1163 `liAccu`: the spatial hypotheses accumulated as upstream's `env_to_prop` — oldest first » — an example's `li_unfold_lets_in_context` reaches `li_unfold_ref` through `liZetaDeltaTarget`
(the let-bound form's side flags) — is tested in
`RefinedCTest/Tactics/Interpreter.lean`. -/

end

/-! ## definitions.v:255's `li_entails` hint: the `LiEntailsShelve` goal shelved as a `LiEntailsShelved`
one, which `unshelve_li_entails` turns back into the entailment -/
section li_entails_hint
variable {GF : BundledGFunctors} (M : LiModal GF) (P Q' : IProp GF)
example (h : Entails' P (‖M‖ Q')) : LiEntailsShelve P M Q' := by
  run_tac do
    liUnshelve li_entails_shelve_hint
    let [g] ← getUnsolvedGoals | throwError "one shelved goal expected"
    unless (← instantiateMVars (← g.getType)).consumeMData.isAppOfArity ``LiEntailsShelved 4 do
      throwError "a LiEntailsShelved goal expected: {← g.getType}"
    unshelve_li_entails
  exact h
end li_entails_hint


/-! The section `liToSyntax`/`liToSyntaxGoal` (`unfold liToSyntax_UNFOLD_MARKER` and `liFromSyntax` reach the refs) is tested in `RefinedCTest/Tactics/Interpreter.lean`. -/

end RefinedC.Lithium.Tests
