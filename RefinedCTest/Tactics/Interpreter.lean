import RefinedC.Tactics
import RefinedCTest.Lithium.interpreter_tests
import RefinedCTest.Lithium.solvers_tests

/-!
# The interpreter's tests over the counterparts: the examples of
`RefinedCTest/Lithium/interpreter_tests.lean` whose run reaches an extension point (`liSideCond`'s `done` → `fast_done`;
`liCase`'s tail through `liImpl`'s `assert_is_trivial`), here with the counterparts
registered. The texts are the port module's, verbatim, under the same section variables. Tests, never proofs: a
failing `example` fails the build.
-/

namespace RefinedC.Tactics.Tests
open Lean Elab Meta Tactic RefinedC.Lithium RefinedC.Lithium.Tests _root_.Iris Iris.BI Iris.ProofMode

section
variable {GF : BundledGFunctors} (M : LiModal GF) (P : IProp GF) (Ψ : Int → IProp GF)
variable (Ψ' : Nat → IProp GF) (Q' : IProp GF) (REL : Int → Int → Prop) (P2 : Int → Int → IProp GF)
variable (Ψ'' : li_prod Nat Unit → li_prod Nat Unit → IProp GF)  -- the port section's

/-! ## interpreter.v:716 `liSep`: the side-condition arm — the condition closed by `liSideCond`'s `done` -/
example (h : P ⊢ ‖M‖ P) : P ⊢ ‖M‖ iprop(⌜(1 : Nat) = 1⌝ ∗ P) := by
  istart; iintro HP
  assert_fails_with "handled by liSideCond" liSep
  liSideCond  -- the side condition closed by `done`
  assert_rhs (‖M‖ P)
  exact h

/-! ## interpreter.v:1101 `liCase`: the `case_if` and `bool_decide` arms refine their lemmas, then the tail's
`repeat (liForall || liImpl)` on each branch — `liImpl` (`normalize_and_simpl_impl false`) drops the
trivial `1 = 1` premise through `assert_is_trivial`, and on the `¬ 1 = 1` premise reaches the `SimplAndImpl` search
(no engine: the no-engine failure, never caught; the stub engine: none, then `do_intro`'s `intros H; subst`); the
`case_destruct ?x` arm with `non_trivial_destruct` deciding (a variable: both branches survive, `tac_case_destruct
true` then `case_eq`; a constructor: one branch, `tac_case_destruct false`); the refusal; the bound goal -/
example (T1 T2 : IProp GF) (h1 : P ⊢ ‖-‖ T1) (h2 : P ⊢ ‖-‖ T2) : P ⊢ ‖M‖ case_if (1 = 1) T1 T2 := by
  istart; iintro HP
  assert_fails_with "No search engine registered" liCase
  assert_fails_with "No search engine registered" (run_tac liTry liCase)  -- never caught
  run_tac do
    let seen ← IO.mkRef #[]
    withStubEngine seen liCase
    unless (← seen.get) == #[``SimplAndImpl] do throwError "liCase should ask SimplAndImpl once: {← seen.get}"
  · assert_rhs (‖-‖ T1); exact h1
  · assert_rhs (‖-‖ T2)
    run_tac withMainContext do
      unless (← getLocalDeclFromUserName `H).type.consumeMData.isAppOfArity ``Not 1 do throwError "H : ¬ 1 = 1 expected"
    exact h2
example (T : Bool → Bool → IProp GF) (h1 : P ⊢ ‖M‖ T true true) (h2 : P ⊢ ‖M‖ T false true) :
    P ⊢ ‖M‖ case_destruct (decide (1 = 1)) T := by
  istart; iintro HP
  run_tac do
    let seen ← IO.mkRef #[]
    withStubEngine seen liCase
  · assert_rhs (‖M‖ T true true); exact h1
  · assert_rhs (‖M‖ T false true); exact h2
-- a `Nat` variable, not a `Bool` one: on `b = true` the stub engine (Lean's own resolution) finds
-- `simpl_Is_true_true` — the port spells upstream's `Is_true b` as `b = true`, so the instance's trigger is its own
-- result and `liImpl` would loop; upstream's resolution
-- on `n = 0` and `n = m + 1` finds nothing, nor does the stub's
example (n : Nat) (T : Nat → Bool → IProp GF) (h : ∀ n, P ⊢ ‖M‖ T n true) : P ⊢ ‖M‖ case_destruct n T := by
  istart; iintro HP
  run_tac do
    let seen ← IO.mkRef #[]
    withStubEngine seen liCase
    unless (← getUnsolvedGoals).length == 2 do throwError "two branches expected"
  · assert_rhs (‖M‖ T 0 true); exact h 0
  · assert_rhs (‖M‖ T (_ + 1) true); exact h _  -- the successor's variable introduced by `liForall`
example (T : Bool → Bool → IProp GF) (h : P ⊢ ‖M‖ T true false) : P ⊢ ‖M‖ case_destruct true T := by
  istart; iintro HP
  liCase  -- a trivial destruct: `tac_case_destruct false`, no `case_eq`
  assert_rhs (‖M‖ T true false)
  exact h
example (h : P ⊢ ‖M‖ Q') : P ⊢ ‖M‖ Q' := by
  istart; iintro HP
  assert_fails_with "No matching clauses for match." liCase
  exact h
example (T1 T2 : IProp GF) (h1 : P ⊢ ‖-‖ T1) (h2 : P ⊢ ‖-‖ T2) : P ⊢ ‖M‖ case_if (1 = 1) T1 T2 := by
  istart; iintro HP
  let_bind_envs
  run_tac do
    let seen ← IO.mkRef #[]
    withStubEngine seen liCase
  all_goals li_unfold_lets_in_context
  · exact h1
  · exact h2


/-! ## interpreter.v:458 `liSideCond`: the pure head's `first [done | shelve_sidecond]` — `done`
closes `⌜1 = 1⌝` as upstream's own `liSideCond_tests` does, and a condition it cannot close is shelved (`liUnshelve`
brings it back as a goal); a sequence over the arms that need no search (the conjunction split, `liExInst` twice, the
`unit` quantifier). Upstream's `liSideCond_tests` (interpreter.v:480–499) resolve `SimplAndImpl` through the engine
and are the engine package's. -/
example (h : P ⊢ ‖M‖ P) : P ⊢ ‖M‖ iprop(⌜(1 : Nat) = 1⌝ ∗ P) := by
  istart; iintro HP
  liSideCond
  assert_rhs (‖M‖ P)
  exact h
example (h : P ⊢ ‖M‖ P) : P ⊢ ‖M‖ iprop(⌜(1 : Nat) = 1⌝ ∗ P) := by
  istart; iintro HP
  run_tac withSecondGoal liSideCond  -- the focus rule: a second goal present changes nothing
  assert_rhs (‖M‖ P)
  exact h
example (x : Nat) (h : P ⊢ ‖M‖ P) (hx : x = 2) : P ⊢ ‖M‖ iprop(⌜x = 2⌝ ∗ P) := by
  istart; iintro HP
  run_tac liUnshelve liSideCond  -- `x = 2` closed by `done`'s `eassumption` (`hx`)
  assert_rhs (‖M‖ P)
  exact h
example (x : Nat) (h : P ⊢ ‖M‖ P) : P ⊢ ‖M‖ iprop(⌜0 + x = x⌝ ∗ P) := by
  istart; iintro HP
  run_tac liUnshelve liSideCond  -- `0 + x = x` is not `done`'s (no `rfl`, no `decide`): shelved, unshelved first
  · exact Nat.zero_add x
  · assert_rhs (‖M‖ P); exact h
example (h : iprop(True) ⊢ P2 1 2) :
    iprop(True) ⊢ ‖M‖ iprop(∃ x : li_prod Int (li_prod Int Unit), ⌜x.2ₗ = 1 ∧ x.1ₗ = 2⌝ ∗ P2 x.2ₗ x.1ₗ) := by
  istart; iintro HT
  liSideCond  -- the conjunction split (`tac_sep_pure_and`)
  liSideCond  -- `x = 1`: `liExInst`
  liSideCond  -- `y = 2`: `liExInst`, leaving `∃ _ : Unit, P2 1 2` (its `liExist` meets the witness search)
  assert_rhs (‖M‖ iprop(∃ _ : Unit, P2 1 2))
  exact h.trans ((exists_intro (Ψ := fun _ : Unit => P2 1 2) ()).trans (M.li_modal_intro _))


/-! ## The bound goal: `liSideCond` under `let_bind_envs` -/
example (h : P ⊢ ‖M‖ P) : P ⊢ ‖M‖ iprop(⌜(1 : Nat) = 1⌝ ∗ P) := by
  istart; iintro HP
  let_bind_envs
  liSideCond  -- closed under the binding
  li_unfold_lets_in_context
  exact h

/-! ## The intro family's refs: `liExInst`'s section, `liForall`'s section, the `liSep`
example whose arm introduces, and the two `let_bind_envs` examples of the filled bodies (`liExInst`, `liForall`). -/

/-! ## interpreter.v:120 `liExInst`: the evar determined by the side condition, the quantifier left over `unit` -/
example (hΨ : P ⊢ Ψ 5) : P ⊢ ‖M‖ iprop(∃ x : li_prod Int Unit, ⌜x.1ₗ = 5⌝ ∗ Ψ x.1ₗ) := by
  istart; iintro HP
  liExInst
  assert_rhs (‖M‖ iprop(∃ _y : Unit, Ψ 5))
  run_tac do  -- `red_li_prod` keeps the hypotheses' annotations: the goal's own environment still parses
    let some ig := parseIrisGoal? (← instantiateMVars (← getMainTarget)) | throwError "the goal should still parse"
    unless (ig.hyps.find? `HP).isSome do throwError "HP should still be named"
  exact hΨ.trans ((exists_intro (Ψ := fun _ : Unit => Ψ 5) ()).trans (M.li_modal_intro _))

/-! ## interpreter.v:254 `liForall`: the four goal shapes over `unit` binders (`case`, no search), the product, the
dropped non-dependent binder, the refused implication; a binder of any other type meets the `SimplForall` search
first, which fails closed with no engine -/
example (Φu : Unit → IProp GF) (h : ∀ u, P ⊢ ‖-‖ Φu u) : P ⊢ ‖M‖ iprop(∀ u : Unit, Φu u) := by
  istart; iintro HP
  liForall
  assert_iris_goal
  exact h ()
example (Φu : Unit → IProp GF) (h : ∀ u, P ⊢ ‖-‖ iprop(Φu u -∗ Q')) : P ⊢ ‖M‖ iprop((∃ u : Unit, Φu u) -∗ Q') := by
  istart; iintro HP
  liForall
  assert_iris_goal
  exact h ()
example (Φuu : Unit → Unit → IProp GF) (h : ∀ a b, P ⊢ ‖-‖ Φuu a b) :
    P ⊢ ‖M‖ iprop(∀ p : Unit × Unit, Φuu p.1 p.2) := by
  istart; iintro HP
  liForall
  assert_iris_goal
  exact h () ()
example : (∃ u : Unit, u = ()) → True := by
  liForall
  intro _
  trivial
example : Nat → True := by
  liForall
  trivial
example : (1 : Nat) = 1 → True := by
  assert_fails liForall
  intro _
  trivial
example (h : P ⊢ ‖M‖ iprop(∀ x : Nat, Ψ' x)) : P ⊢ ‖M‖ iprop(∀ x : Nat, Ψ' x) := by
  istart; iintro HP
  assert_fails_with "No search engine registered" liForall
  exact h
example : ∀ n : Nat, n = n := by
  assert_fails_with "No search engine registered" liForall
  intro n
  rfl

/-! interpreter.v:716 `liSep`: the arm that introduces, refused by the search afterwards (the port section's example) -/
example (Χ : li_prod Nat Unit → IProp GF) (h : P ⊢ ‖M‖ iprop(∃ₗ x, Ψ' x.1ₗ ∗ Χ x)) :
    P ⊢ ‖M‖ iprop(∃ₗ x, Ψ' x.1ₗ ∗ Χ x) := by
  istart; iintro HP
  assert_fails_with "No search engine registered" liSep
  exact h

/-! Every filled body on the bound goal: the `liExInst` and `liForall` examples (the port section's) -/
example (hΨ : P ⊢ Ψ 5) : P ⊢ ‖M‖ iprop(∃ x : li_prod Int Unit, ⌜x.1ₗ = 5⌝ ∗ Ψ x.1ₗ) := by
  istart; iintro HP
  let_bind_envs
  liExInst
  assert_rhs (‖M‖ iprop(∃ _y : Unit, Ψ 5))
  li_unfold_lets_in_context
  exact hΨ.trans ((exists_intro (Ψ := fun _ : Unit => Ψ 5) ()).trans (M.li_modal_intro _))

example (Φu : Unit → IProp GF) (h : ∀ u, P ⊢ ‖-‖ Φu u) : P ⊢ ‖M‖ iprop(∀ u : Unit, Φu u) := by
  istart; iintro HP
  let_bind_envs
  liForall
  assert_iris_goal
  li_unfold_lets_in_context
  exact h ()

/-! Every filled body on the bound goal: the two examples of the port's section whose run reaches
`li_simpl_ref` (`liShow`'s `simpl`, `liSimpl`). -/
example : P ⊢ ‖M‖ iprop(P ∗ emp) := by
  istart; iintro HP
  let_bind_envs
  liShow  -- `li_unfold_lets_in_context; simpl; try liToSyntaxGoal`: the binding gone, the goal in the syntax form
  assert_no_let
  liFromSyntaxGoal
  assert_rhs (‖M‖ iprop(P ∗ emp))
  exact sep_emp.2.trans (M.li_modal_intro _)
example : P ⊢ ‖M‖ ((fun x : IProp GF => x) P) := by
  istart; iintro HP
  let_bind_envs
  liSimpl
  assert_rhs (‖M‖ P)
  li_unfold_lets_in_context
  exact M.li_modal_intro P

/-! ## The sections whose runs reach the `unfold` ref (`unfold LET_ID`, `unfold liToSyntax_UNFOLD_MARKER`): `liUnfoldSyntax`, `liInst`,
`liWand`, `liUnfoldLetGoal`, every filled body on the bound goal, `liToSyntax`/`liToSyntaxGoal`. -/

/-! ## interpreter.v:40 `liUnfoldSyntax`: a `li.*` form unfolded; another goal refused -/
example : P ⊢ li.all (fun _ : Nat => P) := by
  istart; iintro HP
  liUnfoldSyntax
  assert_rhs iprop(∀ _ : Nat, P)
  iintro %_
  iexact HP
example : P ⊢ ‖M‖ P := by
  istart; iintro HP
  assert_fails liUnfoldSyntax
  exact M.li_modal_intro P

/-! ## interpreter.v:99 `liInst`: the proposition inserted before the continuation -/
example : P ⊢ ‖M‖ iprop(∃ _x : li_prod Int Unit, P) := by
  istart; iintro HP
  liInst (fun x : li_prod Int Unit => x.1ₗ = 5)
  liFromSyntaxGoal  -- `liInst` ends in `try liToSyntax` (the syntax form); the assertion in Iris's
  assert_rhs (‖M‖ iprop(∃ x : li_prod Int Unit, ⌜x.1ₗ = 5⌝ ∗ P))
  iapply M.li_modal_intro
  iexists (li_pair (5 : Int) ())
  isplitr [HP]
  · ipureintro; rfl
  · iexact HP

/-! The `open_constr` elaborated in the goal's context, as Coq's — a term
naming a variable the proof introduced (`intro n` here; a manual proof's lock id `γ`), which would be an
`Unknown identifier` outside it. -/
example : ∀ n : Int, Ψ n ⊢ ‖M‖ iprop(∃ _x : li_prod Int Unit, Ψ n) := by
  intro n
  istart; iintro HP
  liInst (fun x : li_prod Int Unit => x.1ₗ = n)
  liFromSyntaxGoal
  assert_rhs (‖M‖ iprop(∃ x : li_prod Int Unit, ⌜x.1ₗ = n⌝ ∗ Ψ n))
  iapply M.li_modal_intro
  iexists (li_pair n ())
  isplitr [HP]
  · ipureintro; rfl
  · iexact HP

/-! `liToSyntax` on a proof-mode goal whose hypothesis tree is inline (no
`let_bind_envs`) runs upstream's `change` chain on the goal's side and on the hypotheses' types, the tree — its `∗`
spine and the names in `mdata` — kept, so the context is readable after it (upstream's `change` never matches
`Envs`'s `Esnoc` spine; run over the whole goal, the chain would turn the spine into `li.bind0 (li.exhale …)` and
lose the names, and an exhale after `liInst` would find no hypothesis). A hypothesis whose own type is a
`∗` is converted, as upstream's inline `Envs` lets `change` convert it. -/
example : P ⊢ ‖M‖ iprop(P ∗ True) := by
  istart; iintro HP
  liToSyntax
  assert_rhs (li.modal M (li.bind0 (li.exhale P) li.done))
  run_tac do
    let some ig := parseIrisGoal? (← instantiateMVars (← getMainTarget))
      | throwError "liToSyntax: the hypothesis tree is no longer parsed"
    unless (ig.hyps.find? `HP).isSome do throwError "liToSyntax: the hypothesis `HP` lost its name"
  liFromSyntaxGoal
  assert_rhs (‖M‖ iprop(P ∗ True))
  iapply M.li_modal_intro
  isplitl [HP]
  · iexact HP
  · ipureintro; trivial
example : iprop(P ∗ Q') ⊢ ‖M‖ P := by
  istart; iintro HPQ
  liToSyntax
  run_tac do
    let some ig := parseIrisGoal? (← instantiateMVars (← getMainTarget))
      | throwError "liToSyntax: the hypothesis tree is no longer parsed"
    let some (_, ty) := ig.hyps.find? `HPQ | throwError "liToSyntax: the hypothesis `HPQ` lost its name"
    unless (ty : Expr).isAppOf ``li.bind0 do
      throwError "liToSyntax: the hypothesis's own `∗` converted as upstream's inline `Envs` lets `change` convert it, got {ty}"
  liFromSyntax
  assert_rhs (‖M‖ P)
  icases HPQ with ⟨HP, HQ⟩
  iclear HQ
  iapply M.li_modal_intro
  iexact HP

/-! ## interpreter.v:969 `liWand`: the seven shape arms that need no search; `wand_intro` begins with the `SimplifyHyp`
search, so a plain hypothesis meets the no-engine failure first (its intro arms are the engine package's to test) -/
example (R : IProp GF) (h : P ⊢ ‖M‖ iprop(P -∗ Q' -∗ R ∗ R)) : P ⊢ ‖M‖ iprop((P ∗ Q') -∗ R ∗ R) := by
  istart; iintro HP
  liWand  -- the continuation `R ∗ R` let-bound (`li_let_bind`), then `tac_wand_sep_assoc`
  assert_rhs (‖M‖ iprop(P -∗ Q' -∗ LET_GOAL))
  li_unfold_lets_in_context
  assert_rhs (‖M‖ iprop(P -∗ Q' -∗ R ∗ R))
  exact h
example (R : IProp GF) (h : P ⊢ ‖M‖ iprop(P -∗ Q' -∗ R)) : P ⊢ ‖M‖ iprop((P ∗ Q') -∗ R) := by
  istart; iintro HP
  liWand  -- a variable continuation is not let-bound (upstream's `is_var` guard)
  assert_rhs (‖M‖ iprop(P -∗ Q' -∗ R))
  exact h
example (h : P ⊢ ‖M‖ iprop((∃ x : Nat, Ψ' x) -∗ Q')) : P ⊢ ‖M‖ iprop((∃ x : Nat, Ψ' x) -∗ Q') := by
  istart; iintro HP
  assert_fails_with "handled by liForall" liWand
  exact h
example (h : P ⊢ ‖M‖ Q') : P ⊢ ‖M‖ iprop(emp -∗ Q') := by
  istart; iintro HP
  liWand
  assert_rhs (‖M‖ Q')
  exact h
example (h : (1 : Nat) = 1 → P ⊢ ‖-‖ Q') : P ⊢ ‖M‖ iprop(⌜(1 : Nat) = 1⌝ -∗ Q') := by
  istart; iintro HP
  liWand
  run_tac do unless (← instantiateMVars (← getMainTarget)).isForall do throwError "the pure premise should be a Lean binder"
  exact h
example (Q1 Q2 : IProp GF) (h : P ⊢ ‖M‖ iprop((□ Q1 ∗ □ Q2) -∗ Q')) : P ⊢ ‖M‖ iprop(□ (Q1 ∗ Q2) -∗ Q') := by
  istart; iintro HP
  liWand
  assert_rhs (‖M‖ iprop((□ Q1 ∗ □ Q2) -∗ Q'))
  exact h
example (h : P ⊢ ‖M‖ iprop((∃ x : Nat, □ Ψ' x) -∗ Q')) : P ⊢ ‖M‖ iprop(□ (∃ x : Nat, Ψ' x) -∗ Q') := by
  istart; iintro HP
  liWand
  assert_rhs (‖M‖ iprop((∃ x : Nat, □ Ψ' x) -∗ Q'))
  exact h
example (h : P ⊢ ‖M‖ iprop(⌜(1 : Nat) = 1⌝ -∗ Q')) : P ⊢ ‖M‖ iprop(□ ⌜(1 : Nat) = 1⌝ -∗ Q') := by
  istart; iintro HP
  liWand
  assert_rhs (‖M‖ iprop(⌜(1 : Nat) = 1⌝ -∗ Q'))
  exact h
example (b : Bool) : P ⊢ ‖M‖ iprop((match b with | true => P | false => P) -∗ True) := by
  istart; iintro HP
  assert_fails_with "should not have match in wand" liWand
  iapply M.li_modal_intro
  iintro HP'
  ipureintro; trivial
example (h : P ⊢ ‖M‖ iprop(Q' -∗ P)) : P ⊢ ‖M‖ iprop(Q' -∗ P) := by
  istart; iintro HP
  assert_fails_with "No search engine registered" liWand  -- `constr:(_ : SimplifyHyp Q' (-) (Some 0))` is the search's
  exact h

/-! ## interpreter.v:195 `liExtensible_to_i2p`: the `subsume` arm binds the continuation and converts the judgement;
any other judgement goes to the hook, which fails by default -/
example : P ⊢ ‖M‖ subsume P M (fun _ : Unit => iprop(True)) (fun _ => iprop(True)) := by
  istart; iintro HP
  run_tac do
    let t := (← instantiateMVars (← getMainTarget)).consumeMData
    let Δ := t.getArg! 2
    let body := (t.getArg! 3).consumeMData.getArg! 2
    let M ← Tactic.elabTerm (← `(M)) none
    let called ← IO.mkRef false
    liExtensible_to_i2p body
      (fun T tac => li_let_bind T fun H => do mkAppM ``Entails' #[Δ, ← mkAppM ``LiModal.li_modal #[M, ← tac H]])
      (fun _ => called.set true)
    unless ← called.get do throwError "cont was not called"
  assert_rhs (‖M‖ subsume P M (fun _ : Unit => iprop(True)) LET_GOAL)
  li_unfold_lets_in_context
  unfold subsume
  iapply M.li_modal_intro
  iintro HP'
  iapply M.li_modal_intro
  iexists ()
  isplitl []
  · ipureintro; trivial
  · ipureintro; trivial
example : True := by
  run_tac do
    let ok ← tryCatch
      (do liExtensible_to_i2p (mkConst ``True) (fun _ _ => pure ()) (fun _ => pure ()); pure true) (fun _ => pure false)
    if ok then throwError "the default hook should fail"
  trivial

/-! ## interpreter.v:18 `liUnfoldLetGoal`: the let-bound head of the goal unfolded and cleared (the eighth and the
fourth arm); a constant head refused -/
example : P ⊢ ‖M‖ iprop(P ∗ emp) := by
  istart; iintro HP
  run_tac do
    let T ← Tactic.elabTerm (← `(iprop(P ∗ emp))) (some (← inferType (← Tactic.elabTerm (← `(P)) none)))
    let M ← Tactic.elabTerm (← `(M)) none
    let Δ := (← instantiateMVars (← getMainTarget)).consumeMData.getArg! 2
    li_let_bind T fun H => do mkAppM ``Entails' #[Δ, ← mkAppM ``LiModal.li_modal #[M, H]]
  liUnfoldLetGoal
  assert_no_let
  assert_rhs (‖M‖ iprop(P ∗ emp))
  exact sep_emp.2.trans (M.li_modal_intro _)
example : P ⊢ ‖M‖ iprop((P ∗ emp) ∗ emp) := by
  istart; iintro HP
  run_tac do
    let T ← Tactic.elabTerm (← `(iprop(P ∗ emp))) (some (← inferType (← Tactic.elabTerm (← `(P)) none)))
    let M ← Tactic.elabTerm (← `(M)) none
    let emp ← Tactic.elabTerm (← `(iprop(emp))) (some (← inferType (← Tactic.elabTerm (← `(P)) none)))
    let Δ := (← instantiateMVars (← getMainTarget)).consumeMData.getArg! 2
    li_let_bind T fun H => do
      mkAppM ``Entails' #[Δ, ← mkAppM ``LiModal.li_modal #[M, ← mkAppM ``BIBase.sep #[H, emp]]]
  liUnfoldLetGoal
  assert_no_let
  assert_rhs (‖M‖ iprop((P ∗ emp) ∗ emp))
  exact sep_emp.2.trans (sep_emp.2.trans (M.li_modal_intro _))
example : P ⊢ ‖M‖ iprop(True) := by
  istart; iintro HP
  assert_fails liUnfoldLetGoal
  exact (pure_intro trivial).trans (M.li_modal_intro _)

/-! ## Every filled body on the bound goal: `let_bind_envs` first, so the
goal's environment is the context's let-bound `IPM_JANNO`, which the ambient `TacticM` context does not hold — each
body runs in the main goal's context; the binding is unfolded before the goal is closed -/
example : P ⊢ ‖M‖ iprop(P ∗ emp) := by
  istart; iintro HP
  let_bind_envs
  run_tac withMainContext do
    let T ← Tactic.elabTerm (← `(iprop(P ∗ emp))) (some (← inferType (← Tactic.elabTerm (← `(P)) none)))
    let M ← Tactic.elabTerm (← `(M)) none
    let Δ := (← instantiateMVars (← getMainTarget)).consumeMData.getArg! 2
    li_let_bind T fun H => do mkAppM ``Entails' #[Δ, ← mkAppM ``LiModal.li_modal #[M, H]]
  liUnfoldLetGoal
  assert_rhs (‖M‖ iprop(P ∗ emp))
  li_unfold_lets_in_context
  assert_no_let
  exact sep_emp.2.trans (M.li_modal_intro _)
example : P ⊢ li.all (fun _ : Nat => P) := by
  istart; iintro HP
  let_bind_envs
  liUnfoldSyntax
  assert_rhs iprop(∀ _ : Nat, P)
  li_unfold_lets_in_context
  iintro %_
  iexact HP
example : P ⊢ iprop(True) := by
  istart; iintro HP
  let_bind_envs
  liEnforceMod  -- the goal's type read under the binding
  assert_rhs (‖-‖ iprop(True))
  li_unfold_lets_in_context
  exact pure_intro trivial
example : P ⊢ ‖M‖ iprop(∃ _x : li_prod Int Unit, P) := by
  istart; iintro HP
  let_bind_envs
  liInst (fun x : li_prod Int Unit => x.1ₗ = 5)
  liFromSyntaxGoal
  assert_rhs (‖M‖ iprop(∃ x : li_prod Int Unit, ⌜x.1ₗ = 5⌝ ∗ P))
  li_unfold_lets_in_context
  iapply M.li_modal_intro
  iexists (li_pair (5 : Int) ())
  isplitr [HP]
  · ipureintro; rfl
  · iexact HP
example : P ⊢ ‖M‖ iprop(∃ _x : li_prod Int Unit, P ∗ True) := by
  istart; iintro HP
  let_bind_envs
  liEnsureSepHead
  assert_rhs (‖M‖ iprop(P ∗ ∃ _x : li_prod Int Unit, True))
  li_unfold_lets_in_context
  iapply M.li_modal_intro
  isplitl [HP]
  · iexact HP
  · iexists (li_pair (0 : Int) ()); ipureintro; trivial
example : P ⊢ ‖M‖ subsume P M (fun _ : Unit => iprop(True)) (fun _ => iprop(True)) := by
  istart; iintro HP
  let_bind_envs
  run_tac withMainContext do
    let t := (← instantiateMVars (← getMainTarget)).consumeMData
    let Δ := t.getArg! 2
    let body := (t.getArg! 3).consumeMData.getArg! 2
    let M ← Tactic.elabTerm (← `(M)) none
    let called ← IO.mkRef false
    liExtensible_to_i2p body
      (fun T tac => li_let_bind T fun H => do mkAppM ``Entails' #[Δ, ← mkAppM ``LiModal.li_modal #[M, ← tac H]])
      (fun _ => called.set true)
    unless ← called.get do throwError "cont was not called"
  assert_rhs (‖M‖ subsume P M (fun _ : Unit => iprop(True)) LET_GOAL)
  li_unfold_lets_in_context
  unfold subsume
  iapply M.li_modal_intro
  iintro HP'
  iapply M.li_modal_intro
  iexists ()
  isplitl []
  · ipureintro; trivial
  · ipureintro; trivial
example : P ⊢ ‖M‖ subsume P M (fun _ : Unit => iprop(True)) (fun _ => iprop(True)) := by
  istart; iintro HP
  let_bind_envs
  assert_fails_with "No search engine registered" liExtensible  -- the hook reached under the binding
  li_unfold_lets_in_context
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
  let_bind_envs
  liTrue
example (h : False) : P ⊢ ‖M‖ iprop(False) := by
  istart; iintro HP
  let_bind_envs
  run_tac liUnshelve liFalse
  unshelve_sidecond
  exact h
example (h : ∀ a b, P ⊢ Ψ'' a b) : P ⊢ ‖M‖ iprop(∃ x : li_prod Nat Unit, ∃ y : li_prod Nat Unit, Ψ'' x y) := by
  istart; iintro HP
  let_bind_envs
  liExist
  assert_rhs (‖M‖ iprop(∃ x : li_prod Nat (li_prod Nat Unit), ∃ y : Unit, Ψ'' (x).nextₗ (x.1ₗ, y)ₗ))
  run_tac do  -- the quantifier's projections are `li_fst`/`li_snd` applied, no `.proj` node
    let t ← instantiateMVars (← getMainTarget)
    if let some p := t.find? (·.isProj) then throwError "liExInst left the raw projection {p} in{indentExpr t}"
    unless (t.find? (·.isConstOf ``li_fst)).isSome && (t.find? (·.isConstOf ``li_snd)).isSome do
      throwError "liExInst: `li_fst`/`li_snd` expected in{indentExpr t}"
  li_unfold_lets_in_context
  exact (h (li_pair 0 ()) (li_pair 0 ())).trans
    ((exists_intro (Ψ := fun y : Unit => iprop(Ψ'' ((li_pair 0 (li_pair 0 ())).nextₗ) ((li_pair 0 (li_pair 0 ())).1ₗ, y)ₗ)) ()).trans
      ((exists_intro (Ψ := fun x : li_prod Nat (li_prod Nat Unit) => iprop(∃ y : Unit, Ψ'' (x).nextₗ (x.1ₗ, y)ₗ))
        (li_pair 0 (li_pair 0 ()))).trans (M.li_modal_intro _)))
example (R : IProp GF) : iprop(P ∗ R) ⊢ ‖M‖ iprop(R ∗ P) := by
  istart; iintro ⟨HP, HR⟩
  let_bind_envs
  liFindHyp FICSyntactic  -- the environment read from the binding
  run_tac do
    let some ig := parseIrisGoal? (← instantiateMVars (← getMainTarget)) | throwError "not a proof-mode goal"
    unless (ig.hyps.find? `HP).isSome && (ig.hyps.find? `HR).isNone do throwError "HR should be the removed hypothesis"
  assert_rhs (‖M‖ P)
  li_unfold_lets_in_context
  iapply M.li_modal_intro
  iexact HP
example : P ⊢ ‖M‖ iprop(True ∗ P) := by
  istart; iintro HP
  let_bind_envs
  liFindHypOrTrue FICSyntactic
  assert_rhs (‖M‖ P)
  li_unfold_lets_in_context
  iapply M.li_modal_intro
  iexact HP
example : P ⊢ ‖M‖ find_in_context (⟨Nat, fun _ => P⟩ : FindInContextInfo GF) (fun _ => iprop(True)) := by
  istart; iintro HP
  let_bind_envs
  assert_fails_with "No search engine registered" liFindInContext
  li_unfold_lets_in_context
  unfold find_in_context
  iapply M.li_modal_intro
  iexists 0
  isplitl [HP]
  · iexact HP
  · ipureintro; trivial
example (y : li_done_evar_type Unit) : P ⊢ ‖M‖ li_done_evar (3 : Nat) y (fun _ => 3) := by
  istart; iintro HP
  let_bind_envs
  liDoneEvar
example (R : IProp GF) (h : P ⊢ ‖M‖ iprop(P ∗ Q' ∗ R)) : P ⊢ ‖M‖ iprop((P ∗ Q') ∗ R) := by
  istart; iintro HP
  let_bind_envs
  liSep
  assert_rhs (‖M‖ iprop(P ∗ Q' ∗ R))
  li_unfold_lets_in_context
  exact h
example : P ⊢ ‖M‖ iprop(P ∗ True) := by
  istart; iintro HP
  let_bind_envs
  liSep  -- `progress liFindHyp FICSyntactic` on the binding's environment
  assert_rhs (‖M‖ iprop(True))
  liTrue
example (R : IProp GF) (h : P ⊢ ‖M‖ iprop(P -∗ Q' -∗ R ∗ R)) : P ⊢ ‖M‖ iprop((P ∗ Q') -∗ R ∗ R) := by
  istart; iintro HP
  let_bind_envs
  liWand
  assert_rhs (‖M‖ iprop(P -∗ Q' -∗ LET_GOAL))
  li_unfold_lets_in_context
  assert_rhs (‖M‖ iprop(P -∗ Q' -∗ R ∗ R))
  exact h
example (h1 : P ⊢ ‖-‖ Q') (h2 : P ⊢ ‖-‖ P) : P ⊢ ‖M‖ iprop(Q' ∧ P) := by
  istart; iintro HP
  let_bind_envs
  liAnd
  · li_unfold_lets_in_context; exact h1
  · li_unfold_lets_in_context; exact h2
example : P ⊢ ‖M‖ iprop(True) := by
  istart; iintro HP
  let_bind_envs
  assert_fails_with "No search engine registered" liStep  -- `liTactic` first: its `li_entails` search, no engine
  run_tac do
    let seen ← IO.mkRef #[]
    withStubEngine seen liStep  -- `first` down to `liTrue`: `liTactic`'s search fails (level 0), the stubs' no-match
  run_tac do unless (← getUnsolvedGoals).isEmpty do throwError "liStep should close the goal"
example : P ⊢ iprop(True) := by
  istart; iintro HP
  let_bind_envs
  li_pm_reduce  -- the binding unfolded in the goal (`cbv [H]`)
  run_tac do
    let t ← instantiateMVars (← getMainTarget)
    if (t.getArg! 2).consumeMData.isFVar then throwError "the environment should be the hypotheses term again: {t}"
  have : (1 : Nat) = 1 := by li_pm_reflexivity
  li_unfold_lets_in_context
  ipureintro
  trivial
example : P ⊢ ‖M‖ iprop(True) := by
  istart; iintro HP
  let_bind_envs
  run_tac withMainContext do check_own_in_context (← Tactic.elabTerm (← `(P)) none)  -- `HP : P` in the binding's environment
  assert_fails (run_tac withMainContext do check_own_in_context (← Tactic.elabTerm (← `(iprop(True))) none))
  liTrue

/-! ## `liToSyntax` (syntax.v:233) and `liToSyntaxGoal` (:264) — the goal's connectives rewritten into
the `li.*` syntax by upstream's `change` chain (each a conversion), `liFromSyntax` bringing it back -/
example {GF : BundledGFunctors} (M : LiModal GF) (P Q : IProp GF) (_h : P ⊢ ‖M‖ iprop(P ∗ (Q -∗ ∀ x : Nat, ⌜x = x⌝ ∗ True))) :
    True := by
  run_tac do
    let main ← getMainGoal
    -- the round trip on a fresh goal of the hypothesis's statement, in the proof mode
    let g ← mkFreshExprSyntheticOpaqueMVar (← instantiateMVars (← inferType (← getFVarFromUserName `_h)))
    setGoals [g.mvarId!]
    evalTactic (← `(tactic| istart))
    liFromSyntaxGoal  -- the chain begins with it; the comparison after it on both sides
    let before ← instantiateMVars (← getMainTarget)
    liToSyntaxGoal
    let t ← instantiateMVars (← getMainTarget)
    for c in [``li.bind0, ``li.exhale, ``li.inhale, ``li.all, ``li.done, ``li.modal] do
      unless (t.find? (·.isConstOf c)).isSome do throwError "liToSyntaxGoal: `{c}` expected in{indentExpr t}"
    if (t.find? (·.isConstOf ``liToSyntax_UNFOLD_MARKER)).isSome then throwError "the marker should be unfolded:{indentExpr t}"
    liFromSyntaxGoal
    -- the same statement up to the connectives' instance spellings (the replacement's, as Coq's `change … with` writes them)
    unless ← isDefEq (← instantiateMVars (← getMainTarget)) before do throwError "the round trip should restore the goal"
    setGoals [main]
  trivial

/-! ## `let_bind_envs` (`li_unfold_lets_in_context` reaches `li_unfold_ref` through
`liZetaDeltaTarget`, the let-bound form's side flags): the environment let-bound as `IPM_JANNO` on the goal, reused by a second call,
re-established by `liEnsureInvariant`; `li_unfold_lets_in_context` unfolds and clears it; a search's class goal, made
under the binding, holds it (the hook probed in this process, then restored) -/

example {GF : BundledGFunctors} (P : IProp GF) : P ⊢ iprop(True) := by
  istart
  iintro HP
  let_bind_envs
  run_tac do
    let t ← instantiateMVars (← getMainTarget)
    unless (t.getArg! 2).consumeMData.isFVar do throwError "the environment should be the binding: {t}"
    unless (← withMainContext liEnvsBindings).length == 1 do throwError "one binding expected"
  let_bind_envs  -- reused
  run_tac do unless (← withMainContext liEnvsBindings).length == 1 do throwError "the binding should be reused"
  li_unfold_lets_in_context
  run_tac do
    unless (parseIrisGoal? (← instantiateMVars (← getMainTarget))).isSome do throwError "the goal should parse again"
    unless (← withMainContext liEnvsBindings).isEmpty do throwError "no binding expected"
  liEnsureInvariant
  run_tac do unless (← withMainContext liEnvsBindings).length == 1 do throwError "liEnsureInvariant should bind"
  li_unfold_lets_in_context
  ipureintro
  trivial

-- a class goal derived from the goal under the binding sees it: the hook replaced for this
-- probe in this process and restored; the hole of `tac_simpl_and_unsafe_envs` is the `SimplAndImpl` search
example {GF : BundledGFunctors} (P : IProp GF) (M : LiModal GF) :
    P ⊢ ‖M‖ iprop(∃ x : li_prod Nat Unit, ⌜x.1ₗ = 1⌝ ∗ P) := by
  istart
  iintro HP
  liEnsureInvariant
  run_tac do
    let seen ← IO.mkRef (none : Option Bool)
    let old ← li_search_first_ref.get
    li_search_first_ref.set fun _ _ => do
      seen.set (some !(← withMainContext liEnvsBindings).isEmpty)
      liNoEngine
    let r ← tryCatch (do discard <| liRefine (← mkConstWithFreshMVarLevels ``tac_simpl_and_unsafe_envs); pure true)
      (fun _ => pure false)
    li_search_first_ref.set old
    if r then throwError "the refine should have failed on the hook"
    unless (← seen.get) == some true do throwError "the class goal's context should hold the binding: {← seen.get}"
  li_unfold_lets_in_context
  iapply M.li_modal_intro
  iexists (li_pair 1 ())
  isplitr [HP]
  · ipureintro
    rfl
  · iexact HP

/-! ## The sections where an example's `li_unfold_lets_in_context` reaches `li_unfold_ref` through `liZetaDeltaTarget` (the
let-bound form's side flags): `liSep`, `liPersistent`, `liWand`'s intro arms with their helper, `liAccu` -/
/-! ## interpreter.v:716 `liSep`: the arms that need no search, on both goal shapes; the search arms fail closed, the
upstream's `liSep_tests` (interpreter.v:769–830, over `[instance]`s the engine resolves) are the engine package's -/
example (R : IProp GF) (h : P ⊢ ‖M‖ iprop(P ∗ Q' ∗ R)) : P ⊢ ‖M‖ iprop((P ∗ Q') ∗ R) := by
  istart; iintro HP
  liSep
  assert_rhs (‖M‖ iprop(P ∗ Q' ∗ R))
  exact h
example (h : P ⊢ ‖M‖ iprop(∃ a : Nat, Ψ' a ∗ Q')) : P ⊢ ‖M‖ iprop((∃ a : Nat, Ψ' a) ∗ Q') := by
  istart; iintro HP
  liSep
  assert_rhs (‖M‖ iprop(∃ a : Nat, Ψ' a ∗ Q'))
  exact h
example : P ⊢ ‖M‖ iprop(emp ∗ P) := by
  istart; iintro HP
  liSep
  assert_rhs (‖M‖ P)
  iapply M.li_modal_intro
  iexact HP
example (h : P ⊢ ‖M‖ iprop(□ P ∗ Q')) : P ⊢ ‖M‖ iprop(□ P ∗ Q') := by
  istart; iintro HP
  assert_fails_with "No search engine registered" liSep  -- `constr:(_ : Persistent P)` is the search's
  exact h
example : P ⊢ ‖M‖ iprop(P ∗ True) := by
  istart; iintro HP
  liSep  -- `progress liFindHyp FICSyntactic`
  assert_rhs (‖M‖ iprop(True))
  liTrue
example (h : P ⊢ ‖M‖ iprop(Q' ∗ P)) : P ⊢ ‖M‖ iprop(Q' ∗ P) := by
  istart; iintro HP
  assert_fails_with "No search engine registered" liSep  -- `SimplifyGoal` and `RelatedTo` are the search's
  exact h
example (b : Bool) : P ⊢ ‖M‖ iprop((match b with | true => P | false => P) ∗ True) := by
  istart; iintro HP
  assert_fails_with "should not have match in sep" liSep
  iapply M.li_modal_intro
  isplitl [HP]
  · cases b <;> iexact HP
  · ipureintro; trivial
example (Φ Χ Ρ : li_prod Nat Unit → IProp GF) (h : P ⊢ ‖M‖ iprop(∃ₗ x, Φ x ∗ Χ x ∗ Ρ x)) :
    P ⊢ ‖M‖ iprop(∃ₗ x, (Φ x ∗ Χ x) ∗ Ρ x) := by
  istart; iintro HP
  liSep
  assert_rhs (‖M‖ iprop(∃ₗ x, Φ x ∗ Χ x ∗ Ρ x))
  exact h
example (Φ : li_prod Nat Unit → Nat → IProp GF) (Χ : li_prod Nat Unit → IProp GF)
    (h : P ⊢ ‖M‖ iprop(∃ₗ x, ∃ a : Nat, Φ x a ∗ Χ x)) : P ⊢ ‖M‖ iprop(∃ₗ x, (∃ a : Nat, Φ x a) ∗ Χ x) := by
  istart; iintro HP
  liSep
  assert_rhs (‖M‖ iprop(∃ₗ x, ∃ a : Nat, Φ x a ∗ Χ x))
  exact h
example (Χ : li_prod Nat Unit → IProp GF) (h : P ⊢ ‖M‖ iprop(∃ₗ x, ⌜x.1ₗ = 1⌝ ∗ Χ x)) :
    P ⊢ ‖M‖ iprop(∃ₗ x, ⌜x.1ₗ = 1⌝ ∗ Χ x) := by
  istart; iintro HP
  assert_fails_with "handled by liSideCond" liSep
  exact h
example (Φ Χ : li_prod Nat Unit → IProp GF) (h : P ⊢ ‖M‖ iprop(∃ₗ x, □ Φ x ∗ Χ x)) :
    P ⊢ ‖M‖ iprop(∃ₗ x, □ Φ x ∗ Χ x) := by
  istart; iintro HP
  assert_fails_with "No search engine registered" liSep  -- `constr:(_ : ∀ x, Persistent (P x))` is the search's
  exact h
/-! ## interpreter.v:1051 `liPersistent`: the spatial hypotheses cleared, the intuitionistic ones kept with their names
(`Hyps.split` with every spatial hypothesis to the right), on the goal's environment and on the let-bound one; the
refusal -/
example (R : IProp GF) (h : iprop(□ P) ⊢ ‖-‖ Q') : iprop(□ P ∗ R) ⊢ ‖M‖ iprop(□ Q') := by
  istart; iintro ⟨#HP, HR⟩
  liPersistent
  run_tac do
    let some ig := parseIrisGoal? (← instantiateMVars (← getMainTarget)) | throwError "not a proof-mode goal"
    unless (ig.hyps.find? `HP).isSome && (ig.hyps.find? `HR).isNone do throwError "HP should be kept, HR cleared"
  assert_rhs (‖-‖ Q')
  exact h
example (h : iprop(emp) ⊢ ‖-‖ Q') : P ⊢ ‖M‖ iprop(□ Q') := by
  istart; iintro HP
  liPersistent
  run_tac do
    let some ig := parseIrisGoal? (← instantiateMVars (← getMainTarget)) | throwError "not a proof-mode goal"
    unless (ig.hyps.find? `HP).isNone do throwError "HP should be cleared"
  exact h
example (h : P ⊢ ‖M‖ Q') : P ⊢ ‖M‖ Q' := by
  istart; iintro HP
  assert_fails_with "No matching clauses for match." liPersistent
  exact h
example (R : IProp GF) (h : iprop(□ P) ⊢ ‖-‖ Q') : iprop(□ P ∗ R) ⊢ ‖M‖ iprop(□ Q') := by
  istart; iintro ⟨#HP, HR⟩
  let_bind_envs
  liPersistent  -- the binding the goal names
  run_tac do
    let some ig := parseIrisGoal? (← instantiateMVars (← getMainTarget)) | throwError "not a proof-mode goal"
    unless (ig.hyps.find? `HP).isSome && (ig.hyps.find? `HR).isNone do throwError "HP should be kept, HR cleared"
  li_unfold_lets_in_context
  exact h

/-! ## `liWand`'s intro arms with a stub engine in this process: Lean's own instance search over the port's instance
table, the local instances of the goal's context included (the hook is called under that context), recording the class
of each search; the hypothesis introduced under the anonymous name, with its kind -/

/-- The anonymous hypothesis of the main goal's environment: `true` when intuitionistic. -/
def anonymousHypKind : TacticM Bool := withMainContext do
  let some ig := parseIrisGoal? (← instantiateMVars (← getMainTarget)) | throwError "not a proof-mode goal"
  let some (_, _, p, _) ← ig.hyps.findM? (fun name _ _ _ => pure (name.hasMacroScopes && name.eraseMacroScopes.isAnonymous))
    | throwError "no anonymous hypothesis"
  return ProofMode.isTrue p

example (h : iprop(P ∗ Q') ⊢ ‖-‖ Q') : P ⊢ ‖M‖ iprop(Q' -∗ Q') := by
  istart; iintro HP
  let_bind_envs
  run_tac do
    let seen ← IO.mkRef #[]
    withStubEngine seen liWand  -- no `SimplifyHyp Q' (-) (Some 0)`, no `IntroPersistent Q' _`: `tac_do_intro`
    unless (← seen.get) == #[``SimplifyHyp, ``IntroPersistent] do throwError "searches asked: {← seen.get}"
    if ← anonymousHypKind then throwError "the hypothesis should be spatial"
  li_unfold_lets_in_context
  exact h
example (h : iprop(P ∗ □ Q') ⊢ ‖-‖ Q') : P ⊢ ‖M‖ iprop(□ Q' -∗ Q') := by
  istart; iintro HP
  let_bind_envs
  run_tac do
    let seen ← IO.mkRef #[]
    withStubEngine seen liWand  -- `intro_persistent_intuit`: `tac_do_intro_intuit`
    unless (← seen.get) == #[``SimplifyHyp, ``IntroPersistent] do throwError "searches asked: {← seen.get}"
    unless ← anonymousHypKind do throwError "the hypothesis should be intuitionistic"
  li_unfold_lets_in_context
  exact h
example (SH : SimplifyHyp Q' lm_id (some 0)) (h : P ⊢ ‖M‖ (SH.simplify_hyp_proof Q').i2p_P) :
    P ⊢ ‖M‖ iprop(Q' -∗ Q') := by
  istart; iintro HP
  let_bind_envs
  run_tac do
    let seen ← IO.mkRef #[]
    withStubEngine seen liWand  -- the local instance found under the goal's context: `tac_do_simplify_hyp`
    unless (← seen.get) == #[``SimplifyHyp] do throwError "searches asked: {← seen.get}"
  assert_rhs (‖M‖ (SH.simplify_hyp_proof Q').i2p_P)
  li_unfold_lets_in_context
  exact h
-- without a let-bound environment the intro arms fail and `first` reports Coq's message
example (h : P ⊢ ‖M‖ iprop(Q' -∗ Q')) : P ⊢ ‖M‖ iprop(Q' -∗ Q') := by
  istart; iintro HP
  run_tac do
    let seen ← IO.mkRef #[]
    withStubEngine seen do
      match ← tryCatch (do liWand; pure none) (fun e => return some (← e.toMessageData.toString)) with
      | none => throwError "liWand should fail without an environment"
      | some s => unless (s.splitOn "No applicable tactic.").length > 1 do throwError "unexpected failure: {s}"
  exact h

/-! ## interpreter.v:1163 `liAccu`: the spatial hypotheses accumulated as upstream's `env_to_prop` — oldest first,
right-nested, `emp` when none, a single one bare — the intuitionistic ones kept by name; on the let-bound
environment; the refusal -/
example (R S T : IProp GF) (f : IProp GF → IProp GF) (h : iprop(□ P) ⊢ ‖-‖ f iprop(R ∗ S ∗ T)) :
    iprop(□ P ∗ R ∗ S ∗ T) ⊢ ‖M‖ accu f := by
  istart; iintro ⟨#HP, HR, HS, HT⟩
  liAccu
  assert_rhs (‖-‖ f iprop(R ∗ S ∗ T))
  run_tac do
    let some ig := parseIrisGoal? (← instantiateMVars (← getMainTarget)) | throwError "not a proof-mode goal"
    unless (ig.hyps.find? `HP).isSome && (ig.hyps.find? `HR).isNone do throwError "HP kept, HR accumulated"
  exact h
example (f : IProp GF → IProp GF) (h : iprop(□ P) ⊢ ‖-‖ f iprop(emp)) : iprop(□ P) ⊢ ‖M‖ accu f := by
  istart; iintro ⟨#HP⟩
  liAccu
  assert_rhs (‖-‖ f iprop(emp))
  exact h
example (R : IProp GF) (f : IProp GF → IProp GF) (h : iprop(emp) ⊢ ‖-‖ f R) : R ⊢ ‖M‖ accu f := by
  istart; iintro HR
  liAccu
  assert_rhs (‖-‖ f R)
  exact h
example (R S : IProp GF) (f : IProp GF → IProp GF) (h : iprop(□ P) ⊢ ‖-‖ f iprop(R ∗ S)) :
    iprop(R ∗ □ P ∗ S) ⊢ ‖M‖ accu f := by
  istart; iintro ⟨HR, #HP, HS⟩
  let_bind_envs
  liAccu  -- the binding the goal names
  assert_rhs (‖-‖ f iprop(R ∗ S))
  li_unfold_lets_in_context
  exact h
example (h : P ⊢ ‖M‖ Q') : P ⊢ ‖M‖ Q' := by
  istart; iintro HP
  assert_fails_with "No matching clauses for match." liAccu
  exact h

/-! ## interpreter.v:367 `liExist` (its `∃ₗ` merges run `red_li_prod`, which reaches `li_cbv_ref`): the merge of two `∃ₗ`, the unused binders, the unprotected form. Upstream's
`liExist_tests` (interpreter.v:103–122) resolve `SimplExist` through the engine and are the engine package's. A
witness (`first [exact inhabitant | assumption | shelve]`) is shelved here: `inhabitant`'s instance is the engine's. -/
example (h : ∀ a b, P ⊢ Ψ'' a b) : P ⊢ ‖M‖ iprop(∃ x : li_prod Nat Unit, ∃ y : li_prod Nat Unit, Ψ'' x y) := by
  istart; iintro HP
  liExist
  assert_rhs (‖M‖ iprop(∃ x : li_prod Nat (li_prod Nat Unit), ∃ y : Unit, Ψ'' (x).nextₗ (x.1ₗ, y)ₗ))
  exact (h (li_pair 0 ()) (li_pair 0 ())).trans
    ((exists_intro (Ψ := fun y : Unit => iprop(Ψ'' ((li_pair 0 (li_pair 0 ())).nextₗ) ((li_pair 0 (li_pair 0 ())).1ₗ, y)ₗ)) ()).trans
      ((exists_intro (Ψ := fun x : li_prod Nat (li_prod Nat Unit) => iprop(∃ y : Unit, Ψ'' (x).nextₗ (x.1ₗ, y)ₗ))
        (li_pair 0 (li_pair 0 ()))).trans (M.li_modal_intro _)))
-- an unused binder: its witness `first [exact inhabitant | assumption | shelve]` meets the `Inhabited` search first
example (h : P ⊢ ‖M‖ iprop(∃ _x : li_prod Nat Unit, ∃ _y : Nat, P)) :
    P ⊢ ‖M‖ iprop(∃ _x : li_prod Nat Unit, ∃ _y : Nat, P) := by
  istart; iintro HP
  assert_fails_with "No search engine registered" liExist
  exact h
-- Upstream's
-- criterion (probed in Coq) — a body depending on the binder takes the `SimplExist` route (`simpl_exist_unit`, the stub engine's
-- `synthInstance?` finds it): Coq's `∃ '(), P` resolves `SimplExist ()` and leaves `‖-‖ nosimpl P` (the `match` on
-- `()`); the spec notation's unit pattern reaches the port as `PUnit.casesOn` on the binder (the typing's `fn`
-- notation) and leaves `PUnit.casesOn () P`. A body independent of the binder takes the `Inhabited ()` witness route
-- whatever the binder's type or name: Coq's `∃ _ : unit, P` takes `tac_ex_unused` with `inhabitant` — the typing
-- rules' `∃ _ : (), …` and the printer's former `_liUnitPat` binder alike; an unused binder of another type likewise
example (h : P ⊢ ‖M‖ P) : P ⊢ ‖M‖ iprop(∃ u : Unit, PUnit.casesOn u P) := by
  istart; iintro HP
  run_tac do
    let seen ← IO.mkRef (#[] : Array Name)
    withStubEngine seen (liExist true)
    unless (← seen.get).contains ``SimplExist do throwError "a body depending on the unit binder should take the `SimplExist` route: {(← seen.get)}"
    if (← seen.get).contains ``Inhabited then throwError "a body depending on the unit binder is not the unused shape: {(← seen.get)}"
  assert_rhs (‖M‖ PUnit.casesOn () P)
  exact h
example (h : P ⊢ ‖M‖ P) : P ⊢ ‖M‖ iprop(∃ _liUnitPat : Unit, P) := by
  istart; iintro HP
  run_tac do
    let seen ← IO.mkRef (#[] : Array Name)
    withStubEngine seen (liExist true)
    unless (← seen.get).contains ``Inhabited do throwError "a body independent of the unit binder should take the `Inhabited` witness route: {(← seen.get)}"
    if (← seen.get).contains ``SimplExist then throwError "a body independent of the unit binder is not the pattern, whatever the binder's name: {(← seen.get)}"
  assert_rhs (‖M‖ P)
  exact h
example (h : P ⊢ ‖M‖ P) : P ⊢ ‖M‖ iprop(∃ _u : Unit, P) := by
  istart; iintro HP
  run_tac do
    let seen ← IO.mkRef (#[] : Array Name)
    withStubEngine seen (liExist true)
    unless (← seen.get).contains ``Inhabited do throwError "a plain unused `Unit` binder should take the `Inhabited` witness route: {(← seen.get)}"
    if (← seen.get).contains ``SimplExist then throwError "a plain unused `Unit` binder is not the unit pattern: {(← seen.get)}"
  assert_rhs (‖M‖ P)
  exact h
example (h : P ⊢ ‖M‖ P) : P ⊢ ‖M‖ iprop(∃ _x : Nat, P) := by
  istart; iintro HP
  run_tac do
    let seen ← IO.mkRef (#[] : Array Name)
    withStubEngine seen (liExist true)
    unless (← seen.get).contains ``Inhabited do throwError "an unused `Nat` binder keeps the witness route: {(← seen.get)}"
  assert_rhs (‖M‖ P)
  exact h
-- a used binder of another type: the `SimplExist` search first, protected or not
example (h : P ⊢ ‖M‖ iprop(∃ x : Nat, Ψ' x)) : P ⊢ ‖M‖ iprop(∃ x : Nat, Ψ' x) := by
  istart; iintro HP
  assert_fails_with "No search engine registered" liExist
  assert_fails_with "No search engine registered" (liExist false)
  exact h

end  -- the section of the variables
end RefinedC.Tactics.Tests
