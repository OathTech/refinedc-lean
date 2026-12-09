import RefinedC.Search.Register
import RefinedC.Tactics
import RefinedCTest.Lithium.interpreter_tests
import RefinedC.Lithium.bitfield

/-!
# Upstream's replays through the engine: the search channel, and `interpreter.v`'s
`liExist_tests` (403–422), `liSideCond_tests` (480–499) and `liSep_tests` (769–899) run step by step on a goal of the
upstream's shape, the final shape asserted as upstream's `lazymatch goal with … => idtac end` does. The upstream `Abort`s
each test; here the script runs on a fresh metavariable the example never proves, so no proof is claimed (tests, never
proofs). An upstream step that reaches a solvers' stub whose answer decides escalates under the standing rule and would end
the replay there, the escalation asserted (`assert_stub_decides`) with the shape before it; with `done` ported,
no replay below stops so.
-/

namespace RefinedC.Search.Tests
open Lean Meta Elab Tactic RefinedC.Lithium RefinedC.Lithium.Tests _root_.Iris Iris.BI Iris.ProofMode

/-- The parked `channel-tests.lean.txt`'s checks, revived on the hook (the engine registered). -/
elab "assert_synth " ty:term : tactic => withMainContext do
  let ty ← Tactic.elabTerm ty none
  unless (← liSynthInstance ty).isSome do throwError "assert_synth: no instance of {ty}"
elab "assert_no_synth " ty:term : tactic => withMainContext do
  let ty ← Tactic.elabTerm ty none
  if (← liSynthInstance ty).isSome then throwError "assert_no_synth: an instance of {ty}"

/-- An upstream step the port escalates on (the standing rule): `tac` must fail with the port's
class 2, `liUnsupported`, whose message carries `frag`; the state is restored (`tryCatch`), and the replay ends there, the shape
before it asserted by the caller. `tac` passing is a stale stop; any other failure is the replay's. -/
elab "assert_stub_decides " frag:str tac:tactic : tactic => do
  match ← tryCatch (do evalTactic tac; pure (none : Option Exception)) (fun e => pure (some e)) with
  | none => throwError "assert_stub_decides: the step passed where the port's stub escalates; the stop is stale"
  | some e =>
    unless liIsUnsupported e do throwError "assert_stub_decides: not the stub's escalation: {e.toMessageData}"
    let s ← e.toMessageData.toString
    unless (s.splitOn frag.getString).length > 1 do
      throwError "assert_stub_decides: the escalation does not name `{frag.getString}`: {s}"

/-- Upstream's `Goal … Abort`: the script on a fresh goal of the statement's type, the example's own goal untouched. -/
elab "upstream_replay " stmt:term " with " tac:tactic : tactic => do
  let g0 ← getMainGoal
  let ty ← Tactic.elabTerm stmt none
  Term.synthesizeSyntheticMVarsNoPostponing
  let g ← mkFreshExprMVar (← instantiateMVars ty) (kind := .syntheticOpaque)
  setGoals [g.mvarId!]
  evalTactic tac
  setGoals [g0]

section
variable {GF : BundledGFunctors} (M : LiModal GF) (P : IProp GF)

/-! ## The channel under (A): after `let_bind_envs` (through `liEnsureInvariant`) `CheckOwnInContext` fires for a
hypothesis of the proof-mode context and not for an outsider; the binding is the goal's own, nothing scoped -/
example (R : IProp GF) : P ⊢ iprop(True) := by
  istart
  iintro HP
  have _hR : IProp GF := R
  liEnsureInvariant
  assert_synth (CheckOwnInContext P)
  assert_no_synth (CheckOwnInContext R)
  liTrue

/-! ## interpreter.v:403 `liExist_tests` (`Z` ↦ `Int`, `nat`/`N`/`positive` ↦ `Nat`): nine `liExist` steps to the
upstream's final shape, `SimplExist` resolved through the engine (the three externs and `simpl_exist_unit`) -/
variable (P7 : Int × Int → Nat → Unit → (1 + 1 = 2) → Type → Nat → Nat → IProp GF)
example : True := by
  upstream_replay (iprop(True) ⊢ ‖M‖ iprop(∃ (x : Int × Int) (y : Nat) (z : Unit) (eq : 1 + 1 = 2) (A : Type),
      ∃ (a : li_prod Nat (li_prod Nat (li_prod Nat Unit))), P7 x y z eq A a.1ₗ a.2ₗ)) with
    (istart; iintro HT; liEnsureInvariant
     liExist; liExist; liExist; liExist; liExist; liExist; liExist; liExist; liExist
     assert_rhs (‖M‖ iprop(∃ x : li_prod Nat (li_prod Nat (li_prod Nat (li_prod Nat (li_prod Int (li_prod Int Unit))))),
       P7 (x.6ₗ, x.5ₗ) x.4ₗ () rfl _ x.3ₗ x.2ₗ)))
  trivial

/-! ## interpreter.v:480 `liSideCond_tests`: the `SimplAndUnsafe` hypothesis a local instance; upstream's script to
its end — the first `liSideCond` closing `⌜1 = 1⌝` by `done`, `SimplAndImpl` resolved
through the engine. Upstream's statement types `x : nat` (Coq elaborates `x = 1` before `REL x y` and inserts the
coercion `Z.of_nat`; observed under `coqc`: `∃ x : Z *ₗ nat *ₗ ()`, `REL 1%nat y.1ₗ`), so its
final `P 1 (Z.of_nat 1)` is `y` instantiated with the coerced `x`: the port's statement says the cast — declaring
both `Int` and ending on `P2 1 1` would be a defect of the transcription
(the `simpl` counterpart leaves the cast as upstream's `simpl never` leaves `Z.of_nat 1`) -/
variable (REL : Int → Int → Prop) (P2 : Nat → Int → IProp GF)
example [∀ x y, SimplAndUnsafe (REL x y) (x = y)] : True := by
  upstream_replay (iprop(True) ⊢ ‖M‖ iprop(∃ (x : Nat) (y : Int), ⌜1 = 1⌝ ∗ ⌜1 = locked 1⌝ ∗ ⌜x = 1 ∧ REL (↑x) y⌝ ∗ P2 x y)) with
    (istart; iintro HT; liEnsureInvariant
     run_tac liRepeat (liExist true)
     -- upstream's shape before its first `liSideCond`: the two existentials folded into one `li_prod`
     assert_rhs (‖M‖ iprop(∃ x : li_prod Int (li_prod Nat Unit),
       ⌜1 = 1⌝ ∗ ⌜1 = locked 1⌝ ∗ ⌜x.2ₗ = 1 ∧ REL (↑x.2ₗ) x.1ₗ⌝ ∗ P2 x.2ₗ x.1ₗ))
     liSideCond; liSideCond; liSideCond; liSideCond; liSideCond
     liSimpl
     liSideCond
     liExist
     assert_rhs (‖M‖ P2 1 ((1 : Nat) : Int)))
  trivial

/-! ## interpreter.v:769 `liSep_tests`: the fixtures as upstream's — `HA2_inst := [instance HA2 with 0]`,
`find_in_context_A3_inst := [instance find_in_context_A3 with FICSyntactic]` at cost 1, `A3_related`,
`subsume_A3_inst := [instance subsume_A3]`, `FindA3` opaque — and upstream's script to `P 1 1`; `A2` is a definition
proved to satisfy upstream's hypothesis, since a section hypothesis would be a premise of the Lean instance where the
upstream's is a context variable -/
variable (A1 A3 : Int → IProp GF)
def A2 (n : Int) : IProp GF := iprop(⌜n = 1⌝)
theorem HA2 (n : Int) (M : LiModal GF) (G : IProp GF) : iprop(⌜n = 1⌝ ∗ G) ⊢ simplify_goal M (A2 n) G := by
  unfold simplify_goal A2
  iintro ⟨%h, HG⟩
  iapply M.li_modal_intro
  isplitr [HG]
  · ipureintro; exact h
  · iexact HG
@[reducible] def HA2_inst := [instance HA2 with 0]
attribute [local instance 1001 - 0, local li_instance] HA2_inst
def FindA3 : FindInContextInfo GF := ⟨Int, A3⟩
hint_opaque FindA3 : typeclass_instances
theorem find_in_context_A3 (T : Int → IProp GF) : find_in_context (FindA3 A3) T :- pattern: x, A3 x; return T x := by
  liFromSyntax
  unfold find_in_context FindA3
  exact .rfl
@[reducible] def find_in_context_A3_inst := [instance find_in_context_A3 with FICSyntactic]
attribute [local instance 1001 - 1, local li_instance] find_in_context_A3_inst
@[reducible] def A3_related (A : Type) (n : A → Int) : RelatedTo (fun x : A => A3 (n x)) := ⟨FindA3 A3⟩
attribute [local instance 1001 - 0, local li_instance] A3_related
theorem subsume_A3 (M : LiModal GF) (A : Type) (n : Int) (m : A → Int) (G : A → IProp GF) :
    subsume (A3 n) M (fun x : A => A3 (m x)) G :- ∃ x, exhale ⌜n = m x⌝; return G x := by
  liFromSyntax
  unfold subsume
  iintro ⟨%x, %h, HG⟩ HA
  subst h
  iapply M.li_modal_intro
  iexists x
  iframe
@[reducible] def subsume_A3_inst := [instance subsume_A3]
attribute [local instance 1001 - 0, local li_instance] subsume_A3_inst
/-- The goal must mention the instance constant `c` (an application of the class's projection to it). -/
elab "assert_mentions " c:ident : tactic => withMainContext do
  let n ← realizeGlobalConstNoOverloadWithInfo c
  let t ← instantiateMVars (← getMainTarget)
  unless (t.find? fun e => e.isConstOf n).isSome do throwError "assert_mentions: {n} does not occur in{indentExpr t}"
variable (P' : Int → Int → IProp GF)
/-- Upstream's script (interpreter.v:800–816) to its end, `P 1 1`. At the seventh `liSep`, `liFindInContext`'s
continuation reaches `liFindHyp FICSyntactic` and `HA3 : A3 1` unifies with the goal's `A3 ?x`; this needs the port's
`liSideCond` counterpart to keep the `mdata` that names the Iris hypotheses when it rebuilds the goal's hypotheses
term, so that `parseIrisGoal?` reads the goal's own environment, as upstream's `lazymatch goal` takes the goal's own
`Envs` (the let-bound environment `liEnsureInvariant` posed at the start is stale once the second `liSep` has
consumed `HA1`). The engine's searches choose as upstream's do: `SimplifyGoal` `HA2_inst`, the seventh step's
`RelatedTo` `A3_related` and its `FindInContext` enumeration `find_in_context_A3_inst` with the key `FICSyntactic`
(instantiated at `liFindHyp`'s head). -/
example : True := by
  upstream_replay (iprop(True) ⊢ iprop(A1 1 -∗ A3 1 -∗ ∃ x y, (A1 1 ∗ ∃ z, A2 x ∗ A3 z ∗ ⌜z = y⌝) ∗ P' x y)) with
    (istart; iintro HT HA1 HA3; liEnsureInvariant
     run_tac liRepeat (liExist true)
     liSep
     liSep
     liSep
     liExist
     liSep
     liSep; liSimpl
     liSideCond
     liSep
     -- the sixth step's shape; the seventh `liSep` finds `HA3` through the goal's own environment
     -- (the hypotheses' annotations are kept)
     assert_rhs (‖-‖ iprop(∃ x : li_prod Int (li_prod Int Unit), A3 x.1 ∗ ⌜x.1 = x.2.1⌝ ∗ P' 1 x.2.1))
     liSep
     liExtensible; liSimpl; li_unfold_lets_in_context
     liSideCond
     liSideCond
     liExist
     assert_rhs (‖-‖ P' 1 1))
  trivial

/-! ## `liExtensible` and `liFindInContext` through the engine on their own goals (the parts of `liSep_tests` the
gap above keeps from the replay): the `Subsume` search choosing `subsume_id_inst`, the `FindInContext` enumeration
choosing `find_in_context_direct_inst` and the continuation finding the hypothesis -/
example : True := by
  upstream_replay (P ⊢ ‖M‖ subsume P M (fun _ : Unit => P) (fun _ => iprop(True))) with
    (istart; iintro HP
     try let_bind_envs; liEnforceMod
     liExtensible
     assert_mentions subsume_id_inst)
  trivial
/-- `liFindInContext`'s enumeration (`li_search_enum`, `interpreter.v:588–591`) on its goal, the continuation the
test's own: the first solution is `find_in_context_direct_inst` with the key `FICSyntactic` assigned, and the
continuation's acceptance ends the enumeration; a refusing continuation exhausts it (one candidate) into the level-0
failure. The port's own continuation (`simpl; repeat liExist false; liFindHypOrTrue key`) waits for the `simpl`
counterpart above. -/
example : True := by
  run_tac withMainContext do  -- the hooks' contract
    let key ← mkFreshExprMVar (mkSort .one)
    let goal ← mkAppM ``FindInContext #[← mkAppM ``FindDirect #[← Tactic.elabTerm (← `(fun _ : Unit => P)) none], key]
    let seen ← IO.mkRef (none : Option Expr)
    li_search_enum `typeclass_instances goal fun F => seen.set (some F)
    let some F ← seen.get | throwError "no solution offered"
    unless F.getAppFn.isConstOf ``find_in_context_direct_inst do throwError "the solution is not the direct instance: {F}"
    unless (← instantiateMVars key).isConstOf ``FICSyntactic do throwError "the key was not assigned FICSyntactic"
    let key2 ← mkFreshExprMVar (mkSort .one)
    let goal2 ← mkAppM ``FindInContext #[← mkAppM ``FindDirect #[← Tactic.elabTerm (← `(fun _ : Unit => P)) none], key2]
    let ok ← try li_search_enum `typeclass_instances goal2 (fun _ => liNoMatch "refused"); pure true catch _ => pure false
    if ok then throwError "a refusing continuation should exhaust the enumeration"
  trivial

end
end RefinedC.Search.Tests

/-! Bitfield normalisation through the engine: `NormalizeBitfield 0 0` under
`typeclasses eauto`, which upstream closes through `Hint Extern 10 (NormalizeBitfield _ _) => normalize_bitfield`. The extern registered in `RefinedC/Lithium/bitfield.lean` runs here with the engine and the
counterparts (the `autorewrite` counterpart behind `normalize_bitfield`); the out-argument is found the same way. -/
section bitfield_normalisation
open RefinedC.Caesium
example : NormalizeBitfield 0 0 := by run_tac RefinedC.Lithium.liTypeclassesEauto
example : ∃ n, NormalizeBitfield (Z.lor bf_nil 5) n := ⟨_, by run_tac RefinedC.Lithium.liTypeclassesEauto⟩

-- The outer instance search creates the normalization output as a protected
-- metavariable. The conditional rewrite needs both bounds, as in the page-table proof.
open Lean Elab Meta Tactic RefinedC.Lithium Iris Iris.BI in
example (x : Int) (hx0 : 0 ≤ x) (hx1 : x < Z.pow 2 1) (e : li_prod Int Unit) :
    ∃ Q, SimplAndImpl false true true
      (normalize_bitfield_eq (bf_slice 1 1 (bf_cons 0 1 x bf_nil)) e.1ₗ) Q ∧
      (Q ↔ 0 = e.1ₗ) := by
  refine ⟨_, (by run_tac liTypeclassesEauto), ?_⟩
  exact Iff.rfl

open Lean Elab Meta Tactic RefinedC.Lithium in
example (x : Int) : x = x := by
  run_tac withMainContext do
    let goal ← Tactic.elabTerm
      (← `(NormalizeBitfield (bf_slice 1 1 (bf_cons 0 1 $(mkIdent `x) bf_nil)) 0)) none
    if (← liSynthInstance goal).isSome then
      throwError "normalization discarded the field's missing bounds"
  rfl

open Lean Elab Meta Tactic RefinedC.Lithium in
example : True := by
  run_tac withMainContext do
    let input ← Tactic.elabTerm (← `(Z.lor bf_nil (5 : Int))) none
    let wrong ← Tactic.elabTerm (← `(NormalizeBitfield (Z.lor bf_nil 5) 6)) none
    if (← liSynthInstance wrong).isSome then
      throwError "normalization accepted an incompatible fixed output"
    let norm ← mkFreshExprMVar (mkConst ``Int) (kind := .syntheticOpaque)
    let unrelated ← mkFreshExprMVar (mkConst ``Int) (kind := .syntheticOpaque)
    let goal ← mkAppM ``NormalizeBitfield #[input, norm]
    let seen ← IO.mkRef false
    let refused ← try
      li_search_enum `typeclass_instances goal fun _ => do
        unless ← isDefEq (← instantiateMVars norm) (← Tactic.elabTerm (← `((5 : Int))) none) do
          throwError "normalization returned the wrong value"
        if ← unrelated.mvarId!.isAssigned then
          throwError "normalization assigned an unrelated hole"
        seen.set true
        liNoMatch "test continuation refuses the result"
      pure false
    catch ex =>
      unless liIsNoMatch ex do throw ex
      pure true
    unless refused && (← seen.get) do
      throwError "the normalization continuation was not tried and refused"
    if (← norm.mvarId!.isAssigned) || (← unrelated.mvarId!.isAssigned) then
      throwError "failed normalization continuation leaked an assignment"
  trivial

open Lean Elab Meta Tactic RefinedC.Lithium Iris Iris.BI in
example {GF : BundledGFunctors} (Δ : IProp GF) (M : LiModal GF) (T : Int → IProp GF) :
    LiEntailsShelved Δ M (T 5) → LiEntailsShelved Δ M (T 5) := by
  run_tac withMainContext do
    let goal ← Tactic.elabTerm
      (← `(LiEntails $(mkIdent `Δ) $(mkIdent `M)
        (li_tactic (normalize_bitfield (Z.lor bf_nil 5)) $(mkIdent `T)))) none
    let expected ← Tactic.elabTerm
      (← `(LiEntailsShelved $(mkIdent `Δ) $(mkIdent `M) ($(mkIdent `T) 5))) none
    let seen ← IO.mkRef (none : Option MVarId)
    let refused ← try
      li_search_enum `li_entails goal fun proof => do
        let #[shelf] ← getMVarsNoDelayed proof
          | throwError "bitfield adapter must leave exactly its continuation shelved"
        unless (← shelf.getKind) matches .natural do
          throwError "bitfield continuation is not on the natural shelf"
        unless ← isDefEq (← shelf.getType) expected do
          throwError "bitfield continuation received the wrong normalized value"
        seen.set (some shelf)
        liNoMatch "test continuation refuses the shelved proof"
      pure false
    catch ex =>
      unless liIsNoMatch ex do throw ex
      pure true
    let some shelf ← seen.get | throwError "the bitfield continuation was not visited"
    unless refused do throwError "the refusing continuation was accepted"
    if (← getMCtx).decls.contains shelf then
      throwError "the failed continuation left its shelf behind"
  exact id
end bitfield_normalisation
