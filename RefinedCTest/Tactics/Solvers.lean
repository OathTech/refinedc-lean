import RefinedC.Tactics
import RefinedCTest.Lithium.solvers_tests
import RefinedCTest.Lithium.interpreter_tests

/-!
# The solvers' tests over the counterparts: the sections of
`RefinedCTest/Lithium/solvers_tests.lean` whose examples reach an extension point through the Ltac bodies
(`normalize_and_simpl_impl`'s `assert_is_trivial`, the externs, the proof-mode hints, `normalize_and_simpl_goal`,
`refined_solver`, `solve_goal`), placed here with the counterparts registered.
The texts are the port module's, verbatim (`withStubEngine` is `interpreter_tests`' public one; `nasi_stub` the port
module's). Tests, never proofs: a failing `example` fails the build.
-/

namespace RefinedC.Tactics.Tests
open scoped RefinedC.Caesium
open Lean Elab Meta Tactic RefinedC.Lithium RefinedC.Lithium.Tests

/-! ## solvers.v:65 `normalize_and_simpl_impl handle_exist`: the main arms (`assert_is_trivial P; intros _`, `progress
normalize_goal_impl` (the hook's default fails), the `simpl_impl_unsafe_impl` search, `do_intro`) and `do_intro`'s
(`∃`, `∧`, `=` with `injection`, `False`, `?P` with `subst`, `move => _`); the non-`Prop` premise `move => _` -/
example (x : Nat) : True → x = x := by  -- trivial premise dropped
  nasi_stub false
  rfl
example (x y : Nat) : (x, 1) = (y, 2) → x = y := by  -- `injection Hi; clear Hi`: the equalities as premises
  nasi_stub false
  run_tac withMainContext do
    -- Coq's shape (probed): `0 = 1 → x = y → x = y` — the second component's equality first,
    -- already injected through `S`
    let t ← instantiateMVars (← getMainTarget)
    unless t.isArrow && t.bindingBody!.isArrow do throwError "two premises expected, got {t}"
    unless ← isDefEq t.bindingDomain! (← mkEq (mkNatLit 0) (mkNatLit 1)) do throwError "0 = 1 first, got {t}"
    let d2 := t.bindingBody!.bindingDomain!
    unless d2.isAppOfArity ``Eq 3 && (d2.getArg! 1).isFVar && (d2.getArg! 2).isFVar do throwError "x = y second, got {t}"
    unless (← getLCtx).decls.toList.all (fun d => d.isNone || !(d.get!.userName.toString.startsWith "Hi")) do
      throwError "Hi should be cleared"
  nasi_stub false  -- `0 = 1`: `injection` refuses the discriminable equation, the `?P` arm introduces `H`
  nasi_stub false  -- `x = y`: `intros H; subst`
  rfl
example (x y : Nat) : x = y → x = y := by
  nasi_stub false
  rfl
example (x : Nat) : (∃ y, x = y + 1) → x = x := by  -- `case` on the existential (handle_exist = true)
  nasi_stub true
  intros; rfl
example (x : Nat) : (∃ y, x = y + 1) → x = x := by
  -- `fail 1 "exist not handled"` escapes the `match` at level 0 and the outer `first` has no further arm
  assert_fails_with "No applicable tactic." (nasi_stub false)
  intros; rfl
example (x : Nat) : (x = 1 ∧ x = 2) → x = x := by  -- `case` on the conjunction
  nasi_stub false
  intros; rfl
example (x : Nat) : False → x = 3 := by nasi_stub false  -- `case` on `False`
example (x : Nat) : (true : Bool) = false → x = 3 := by  -- `injection` refuses a discriminable equality: `?P` arm
  nasi_stub false
  run_tac withMainContext do
    let _ ← getLocalDeclFromUserName `H
  contradiction
example (x : Nat) : ¬ x = 1 → x = x := by  -- not trivial, the hook fails, no instance: `do_intro`'s `?P` arm
  nasi_stub false
  run_tac withMainContext do
    let d ← getLocalDeclFromUserName `H
    unless d.type.consumeMData.isAppOfArity ``Not 1 do throwError "H : ¬ x = 1 expected"
  rfl
example (b : Bool) : b = true → b = b := by  -- with a second goal present: the same arm
  run_tac withSecondGoal do
    let seen ← IO.mkRef #[]
    withStubEngine seen (normalize_and_simpl_impl false)
    unless (← seen.get) == #[``SimplAndImpl] do throwError "SimplAndImpl asked once: {← seen.get}"
  rfl
example (x : Nat) : True → x = x := by
  run_tac withSecondGoal (nasi_stub_core false)
  rfl
example (x : Nat) : Nat → x = x := by  -- a non-`Prop` premise: `move => _`
  run_tac do
    let seen ← IO.mkRef #[]
    withStubEngine seen (normalize_and_simpl_impl false)
    unless (← seen.get).isEmpty do throwError "no search on a non-Prop premise"
  rfl
example (x : Nat) : x = x := by
  assert_fails_with "No matching clauses for match." (nasi_stub false)
  rfl
example (x : Nat) : ¬ x = 1 → x = x := by  -- no engine: the `SimplAndImpl` search raises, never caught
  assert_fails_with "No search engine registered" (normalize_and_simpl_impl false)
  intro; rfl

/-! ## The class externs and the single-success tag: `TCDone` (base.v:245), `CanSolve`
(pure_definitions.v:65, the hook's default refusing), `ContainsEx`/`IsEx` (pure_definitions.v:56–58), the lvar hint
(lvar.v:24), each run as the engine runs it (the tactic on the class goal) -/
example : TCDone ((1 : Nat) = 1) := by run_tac tc_done_hint
example : True := by
  run_tac do
    let g ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``TCDone #[← mkEq (mkNatLit 1) (mkNatLit 2)])
    let s ← saveState
    setGoals [g.mvarId!]
    match ← tryCatch (do tc_done_hint; pure none) (fun e => return some (← e.toMessageData.toString)) with
    | none => throwError "tc_done_hint should fail on `1 = 2`"
    | some _ => pure ()
    s.restore
    let g ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``CanSolve #[← mkEq (mkNatLit 1) (mkNatLit 1)])
    let s ← saveState
    setGoals [g.mvarId!]
    match ← tryCatch (do can_solve_hint; pure none) (fun e => return some (← e.toMessageData.toString)) with
    | none => throwError "can_solve_hint should fail with the hook's default"
    | some m => unless (m.splitOn "No can_solve_hook provided!").length > 1 do throwError "unexpected: {m}"
    s.restore
    -- the single-success tag, read by the engine: on the `solve`/`notypeclasses refine`/`class_apply` externs, not on
    -- the lvar hint (an `eassumption`)
    let env ← getEnv
    for n in [``tc_fast_done_hint, ``tc_done_hint, ``can_solve_hint, ``contains_ex_hint, ``is_ex_li_fst_hint,
        ``simpl_exist_prod_hint, ``normalize_app_nil_r_hint, ``li_entails_shelve_hint] do
      unless liExternSingleSuccessAttr.hasTag env n do throwError "{n} should carry the single-success tag"
    if liExternSingleSuccessAttr.hasTag env ``simpl_exist_lvar_hint then throwError "the lvar hint is not single-success"
    if liExternSingleSuccessAttr.hasTag env ``check_own_in_context_hint then throwError "the own-in-context hint is conditional"
  trivial
example (x : li_prod Nat Unit) : ContainsEx (li_fst x) := by run_tac contains_ex_hint
example (x : li_prod Nat Unit) : IsEx (li_fst x) := by run_tac is_ex_li_fst_hint
example (_y : Nat) : True := by
  run_tac do
    let g ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``ContainsEx #[mkFVar (← getLocalDeclFromUserName `_y).fvarId])
    let s ← saveState
    setGoals [g.mvarId!]
    match ← tryCatch (do contains_ex_hint; pure none) (fun e => return some (← e.toMessageData.toString)) with
    | none => throwError "contains_ex_hint should fail without `li_fst`"
    | some _ => pure ()
    s.restore
  trivial

section proof_mode_hints
open _root_.Iris Iris.BI Iris.ProofMode
variable {GF : BundledGFunctors}
/-! The `core` hints on proof-mode goals (Iris `ltac_tactics.v:2251–2276`) under `trivial` -/
example (P : IProp GF) : P ⊢ emp := by  -- `iEmpIntro`
  istart; iintro H; run_tac liSolve liTrivial
example (P : IProp GF) : P ⊢ P := by  -- `iAssumption`
  istart; iintro H; run_tac liSolve liTrivial
example (P : IProp GF) : P ⊢ ⌜(1 : Nat) = 1⌝ := by  -- `iPureIntro; try done`
  istart; iintro H; run_tac liSolve liTrivial
example (P : IProp GF) (Φ : Nat → Nat → IProp GF) : P ⊢ bigSepL Φ ([] : List Nat) := by  -- `big_sepL_nil'`
  istart; iintro H; run_tac liSolve liTrivial
example (P : IProp GF) (Φ : String → Nat → IProp GF) :
    P ⊢ bigSepM (M := (Std.ExtTreeMap String · compare)) Φ (∅ : Std.ExtTreeMap String Nat compare) := by  -- `big_sepM_empty'`
  istart; iintro H; run_tac liSolve liTrivial
example (P : IProp GF) (a : Nat) : P ⊢ a ≡ a := by  -- `internal_eq_refl`
  istart; iintro H; run_tac liSolve liTrivial
example (P Q : IProp GF) : P ⊢ Q -∗ P := by  -- `iIntros` alone closes nothing: not complete, so not `trivial`'s
  istart; iintro H
  assert_fails_with "No applicable tactic." (run_tac liSolve liTrivial)
  iintro HQ; iassumption
example (P : IProp GF) : P ⊢ P := by  -- upstream's `first [is_evar Q; fail 1 | iAssumption]`: on a goal whose
  -- right side is an evar the hint fails at level 0 — the inner `first` absorbs the `fail 1` — so an enclosing `first` moves on
  istart; iintro H
  run_tac do
    let t ← getMainTarget
    let q ← mkFreshExprMVar (← inferType (t.getArg! 3))
    let g' ← mkFreshExprSyntheticOpaqueMVar (mkApp t.appFn! q)
    let saved ← getGoals
    setGoals [g'.mvarId!]
    let r ← tryCatch (do liFirst #[liRunHint ``envs_entails_iAssumption_hint]; pure "") (fun e => do pure (← e.toMessageData.toString))
    unless (r.splitOn "No applicable tactic.").length > 1 do throwError "the hint should fail at level 0 under `first`: {r}"
    setGoals saved
  iassumption
example (P Q : IProp GF) : P ⊢ P ∨ Q := by  -- `iAssumption` with no matching hypothesis fails; nothing else applies
  istart; iintro H
  assert_fails_with "No applicable tactic." (run_tac liSolve liTrivial)
  ileft; iassumption
end proof_mode_hints

/-! ## `normalize_and_simpl_goal_step` / `normalize_and_simpl_goal` (solvers.v:113–137): the arms, under
the stub engine where the `simpl_and_unsafe` arm's search runs (it finds no instance, as upstream's `typeclasses
eauto` finds none on these shapes), on goals `fast_done` does not close first -/
/-- `normalize_and_simpl_goal_step` under the stub engine. -/
def nasgs_stub : TacticM Unit := do
  let seen ← IO.mkRef #[]
  withStubEngine seen normalize_and_simpl_goal_step
example : True ∧ (1 : Nat) = 1 := by run_tac normalize_and_simpl_goal  -- `splitting_fast_done`
example (x : Nat) : (∃ y, 0 + x = y) := by  -- the `∃` arm: `fail 1` passed on by the `lazymatch`, the `first` lets it out as level 0
  assert_fails_with "normalize_and_simpl_goal stop in exist" (run_tac nasgs_stub)
  run_tac do let seen ← IO.mkRef #[]; withStubEngine seen normalize_and_simpl_goal  -- `repeat` absorbs it: the goal stays
  exact ⟨x, Nat.zero_add x⟩
example (x : Nat) : 0 + x = x ∧ 0 + x = x := by  -- `_ ∧ _ => split`
  run_tac nasgs_stub
  · omega
  · omega
example (x : Nat) : x = 2 → x + 1 = 3 := by  -- a non-dependent product: `normalize_and_simpl_impl true` (under the stub
  -- engine its `simpl_impl_unsafe_impl` finds the substitution instance on `x = 2`: the premise consumed, `x` replaced)
  run_tac nasgs_stub
  run_tac withMainContext do
    let t ← instantiateMVars (← getMainTarget)
    if t.isForall then throwError "the premise should be handled by normalize_and_simpl_impl: {t}"
    if (← getLCtx).any (fun d => !d.isImplementationDetail && d.userName == `x) then throwError "`x` should be substituted"
  decide
example : ∀ p : Nat × Nat, 0 + p.1 = p.1 := by  -- a dependent product on a pair: `case`
  run_tac nasgs_stub
  run_tac do
    let t ← instantiateMVars (← getMainTarget)
    unless t.isForall && (t.bindingDomain!.isConstOf ``Nat) do throwError "the pair should be split into its components: {t}"
  intros; omega
example : ∀ n : Nat, 0 + n = n := by  -- a dependent product on a variable: `intro`
  run_tac nasgs_stub
  run_tac withMainContext do
    unless (← getLCtx).any (fun d => !d.isImplementationDetail && d.userName == `H) do throwError "intro expected"
  omega


/-! ## `refined_solver tac` (solvers.v:8): the arms of `go` and the backtracking clauses
Witnesses that may close before calling their fallback pass it as a `TacticM` value
through the existing API; an unevaluated callback is intentional in these tests. -/
example (a b : Int) (h : a < b ∨ a = b) : a ≤ b := by refined_solver liLia  -- `∨` destructed, each by `lia`
example (P Q : Prop) (h : P → Q) (hp : P) : Q ∧ P := by run_tac withoutRecover (refined_solver liLia)  -- `split`, `specialize`, `fast_done`
example (a : Int) : ∃ b : Int, b = a := by refined_solver liLia  -- `eexists` under `no_new_unsolved_evars`, `reflexivity`
example (P Q : Prop) (hq : Q) : P ∨ Q := by refined_solver liLia  -- `left; go` fails, `right; go`
example (P Q : Nat → Prop) (h : ∀ x, P x ∧ Q x) (hp : (∀ x, P x) → P 0) : P 0 := by  -- `forall_and_distr` in `h`,
  run_tac withoutRecover (refined_solver liLia)  -- reverted, `intro`, `∧` destructed, `specialize (hp …)` on the conjunct, `fast_done`
example (a : Int) (h : a = 2) : a + 1 = 3 := by run_tac withoutRecover (refined_solver liLia)  -- `subst`, `lia`
example (P Q : Prop) (h : P → Q) (h2 : True → P) : Q := by refined_solver liLia  -- the `assert P as H'` clause on `h`


/-! ## `naive_solver tac` (stdpp `tactics.v:879`; `NaiveSolver.lean`): the `H : ?P → ?Q, H2 : ?P |- _ => specialize (H H2)`
arm — the libxml2 shape (the arm
fires after `fast_done` fails, `H : cap = len` in place, `simplify_eq/=` substitutes, `lia` closes `0 = len - len`), the
match up to conversion -/
example (cap len : Int) (b : Bool) (h : b = false → cap = len) (h2 : b = false) : 0 = cap - len := by
  naive_solver liLia  -- `specialize (h h2)`, `simplify_eq/=`'s `subst`, `lia`
example (P Q : Prop) (h : id P → Q) (h2 : P) : Q := by run_tac withoutRecover (naive_solver liLia)  -- `h2 : P` against `?P := id P`, then `fast_done`
/-- The port's spelling of upstream's `Global Opaque` (as `[irreducible] bufStorage`): Ltac's coherence check is
`is_conv` at `TransparentState.full`, through `Opaque`, so the arm's `isDefEq`
runs at `.all`. -/
@[irreducible] def opaqueProp (X : Prop) : Prop := X
example (P Q : Prop) (h : opaqueProp P → Q) (h2 : P) : Q := by run_tac withoutRecover (naive_solver liLia)  -- `h2 : P` against `?P := opaqueProp P` through the irreducible constant
-- the `H : False |- _ => destruct H` arm: the
-- libxml2 shape — the branch's `¬ x ≠ 0` with `x ≠ 0`, specialised to `False`, the goal closed by the bare `destruct`
example (x cap len : Int) (h14 : x ≠ 0) (h16 : ¬ x ≠ 0) : 0 = cap - len := by run_tac withoutRecover (naive_solver liLia)
example (P : Prop) (h : False) : P := by run_tac withoutRecover (naive_solver liLia)  -- the arm alone


/-! ## `solve_goal` (solvers.v:235) on the goals the Lithium package can close without the search
engine (`normalize_and_simpl_goal`'s `simpl_and_unsafe` arm asks the engine; here its goals go to the end) -/
example (n : Int) (h1 : n + 1 ≤ 10) (h2 : 0 ≤ n) : n + 1 ≤ 10 ∧ 0 ≤ n + 1 := by  -- `splitting_fast_done`, then `lia`
  run_tac do
    let old ← li_search_first_ref.get
    li_search_first_ref.set fun _ ty => Meta.synthInstance? ty
    try solve_goal finally li_search_first_ref.set old
example (x : Nat) (h : x = 2 * 3) : x = 6 := by  -- `reduce_closed_Z` on the hypothesis, then `lia`
  run_tac do
    let old ← li_search_first_ref.get
    li_search_first_ref.set fun _ ty => Meta.synthInstance? ty
    try solve_goal finally li_search_first_ref.set old
example (x : Nat) : (bif decide (x = 0) then 1 else 2) ≠ 0 := by  -- `repeat case_bool_decide => //`
  run_tac do
    let old ← li_search_first_ref.get
    li_search_first_ref.set fun _ ty => Meta.synthInstance? ty
    try solve_goal finally li_search_first_ref.set old


/-! ## `refined_solver` with a failing `tac` — the backtracking clauses on every
goal the `repeat` left, the implication clause working -/
example (R S : Prop) (hs : S) : (∃ x : Nat, x = 1) ∧ (R ∨ S) := by refined_solver (run_tac (liFail 0 "fail" : TacticM Unit))
example (P Q : Prop) (h : P → Q) (h2 : 1 = 1 → P) : Q := by refined_solver (run_tac (liFail 0 "fail" : TacticM Unit))
example (P Q : Prop) (h : P ∧ Q) : Q ∧ P := by run_tac withoutRecover (refined_solver (liFail 0 "fail"))
example (P : Nat → Prop) (h : ∃ x, P x) : ∃ y, P y := by run_tac withoutRecover (refined_solver (liFail 0 "fail"))
example (P : Prop) (h : P) : P ∨ False := by refined_solver (run_tac (liFail 0 "fail" : TacticM Unit))
example (P : Prop) (h : False) : P := by run_tac withoutRecover (refined_solver (liFail 0 "fail"))
/-! `learn_hyp` fails at level 0: both instances learnt -/
example (l : List Nat) (P : Nat → Nat → Prop) (h1 : list_Forall P l) (h2 : l !! 0 = some 5) (h3 : l !! 1 = some 6) :
    P 0 5 ∧ P 1 6 := by
  trigger_foralls
  exact ⟨by assumption, by assumption⟩
/-! The `lia` counterpart's fragment, both ways: upstream's `lia` with its euclidean-division equations proves
these (probed in Coq, each with its hypothesis), and `liLia` does through `liZEuclid` … -/
example (a : Int) (h : 0 ≤ a) : RefinedC.Caesium.Z.quot a 4 ≤ a := by liLia
example (a : Int) : RefinedC.Caesium.Z.rem a 4 < 4 := by liLia
example (a : Int) (h : 0 ≤ a) : 0 ≤ RefinedC.Caesium.Z.rem a 4 := by liLia
example (a b : Int) (h : 0 < b) : RefinedC.Caesium.Z.rem a b < b := by liLia
example (a : Int) (h : 0 ≤ a) : RefinedC.Caesium.Z.quot a 4 * 4 ≤ a := by liLia
example (a : Int) : RefinedC.Caesium.Z.modulo a 4 < 4 := by liLia
example (a : Int) (h : 0 ≤ a) : RefinedC.Caesium.Z.quot a 4 ≤ RefinedC.Caesium.Z.quot a 2 := by liLia
/-! … and the converse: `liLia` (core's `lia`, `grind only [lia]`) proves what upstream's `lia` fails on
(probed in Coq), a known divergence -/
example (P Q : Prop) (h : P → Q) (h2 : True → P) : Q := by liLia
example : ∃ x : Nat, x = 1 := by liLia
example (b : Bool) : (bif b then 1 else 2) ≠ 0 := by liLia
/-! `case_match` on the host's `cond` (Coq's `match` includes `if b then … else …` on a `bool`) -/
example (b : Bool) : (bif b then 1 else 2) ≠ 0 := by
  case_match
  all_goals run_tac liSimplTac
  all_goals decide
example (x : Nat) : (if x = 0 then 1 else 2) ≠ 0 := by  -- and the host's `ite`: `case_decide`'s split
  case_match
  · omega
  · omega
/-! `split` and the `done` counterpart on `Int` bounds: `split` refuses the host's `Int.le` (`Int.NonNeg`, the
upstream's `Z.le` a negation), so `splitting_fast_done` leaves `1 ∈ i32` as upstream's does; `done` closes the bound
by its `discriminate` arm, as upstream's does (probed) -/
example : (0 : Int) ≤ 1 := by
  assert_fails_with "Int.NonNeg" (run_tac liSplit)
  decide
example : (1 : Int) ∈ RefinedC.Caesium.i32 := by
  assert_fails_with "No applicable tactic" splitting_fast_done
  done
example : RefinedC.Caesium.min_int RefinedC.Caesium.i32 ≤ 1 := by done

/-! ## `refined_solver`, `fast_done`, `done`, `split` and `lia` on shapes probed in Coq -/
/-! `refined_solver`'s tail is one `match goal` — the `∃` arm's `no_new_unsolved_evars (eexists; go)` failing at level 0 (the
witness left unsolved) falls through to the implication clause, which asserts `0 = 0`, then `H : ∃ x, True` closes the
goal by `eassumption` (probed: Coq's `refined_solver (run_tac (liFail 0 "fail" : TacticM Unit))` closes it) -/
example (H : 0 = 0 → ∃ _ : Nat, True) : ∃ _ : Nat, True := by refined_solver (run_tac (liFail 0 "fail" : TacticM Unit))
-- on that route `eexists` leaves the witness goal `Nat` and `go`'s
-- `destruct H` arm meets `H : ∃ x, True` there — the host's recursor-sort failure is Coq's ordinary "Case analysis on
-- sort Set is not allowed", so the arm fails at level 0 and the clause falls through, as upstream's
example (_H : ∃ _ : Nat, True) : Nat := by
  run_tac raises "ds1: destruct on ∃ into Nat" liIsNoMatch (discard <| liDestruct (← getLocalDeclFromUserName `_H).fvarId .pair)
  exact 0
/-! Coq's `reflexivity` closes `True` and `unit` (probed: `Goal True. reflexivity.`, `Goal unit.
reflexivity.`, `Goal True. fast_done.`) — the shim in `fast_done` -/
example : True := by fast_done
example : Unit := by fast_done
example : True := by run_tac withoutRecover (refined_solver (liFail 0 "fail"))
/-! Coq's `refined_solver (run_tac (liFail 0 "fail" : TacticM Unit))` closes it (probed), through the
implication clauses and `reflexivity` on `True` — the port the same, `fast_done` reaching `True` -/
example (P Q : Prop) (h : P → Q) (h2 : True → P) : Q := by refined_solver (run_tac (liFail 0 "fail" : TacticM Unit))
/-! Coq's `done` fails on `¬ (x = x + 1)` over `Z` and over `nat` (probed: `Fail done`
passes on both); here it fails over `Int` as upstream's, and closes over `Nat` — the `discriminate` counterpart's `cases`
finds `x = x.succ` absurd where Coq's `discriminate` needs constructor heads on both sides (the `Nat.add`
difference, a known divergence) -/
example (x : Int) : ¬ (x = x + 1) := by
  assert_fails_with "No applicable tactic." done
  omega
example (x : Nat) : ¬ (x = x + 1) := by done
/-! Coq's `Z.lt a b` is `(a ?= b) = Lt`, an equality with one constructor — `split` closes `(1 < 2)%Z` and
`(min_int i32 < 1)%Z`, `splitting_fast_done` closes `0 < 1 ∧ 1 < 2`; `(3 < 2)%Z`, an open `a < b` and `(1 ≤ 2)%Z` are
refused (probed in Coq: `split` on the first two, `Fail split` on the last three; the `≤` refusal is the
test above on `(0 : Int) ≤ 1`) -/
example : (1 : Int) < 2 := by run_tac liSplit
example : RefinedC.Caesium.min_int RefinedC.Caesium.i32 < 1 := by run_tac liSplit
example : (0 : Int) < 1 ∧ (1 : Int) < 2 := by splitting_fast_done
example (h : (3 : Int) < 2) : (3 : Int) < 2 := by
  assert_fails_with "eq_refl" (run_tac liSplit)
  exact h
example (a b : Int) (h : a < b) : a < b := by
  assert_fails_with "eq_refl" (run_tac liSplit)
  exact h
/-! Four shapes Coq's `lia` proves through `Z.to_euclidean_division_equations`' full set, which half of
the equations would not prove (probed in Coq: `lia` closes each) -/
example (a : Int) (h : a ≤ 0) : -4 < RefinedC.Caesium.Z.rem a 4 := by liLia
example (a b : Int) (h : b < 0) : RefinedC.Caesium.Z.modulo a b ≤ 0 := by liLia
example (a b : Int) (h : b < 0) : b < RefinedC.Caesium.Z.modulo a b := by liLia
example (a : Int) : RefinedC.Caesium.Z.quot a 0 = 0 := by liLia


/-! ## stdpp `lvar.v:24`'s hint: `simpl_exist_lvar_hint`'s `eassumption` through the `assumption` extension point -/
section lvar_hint
variable {GF : Iris.BundledGFunctors}
example (_h : LVAR_HINT "n" (3 : Nat)) : True := by  -- the lvar hint: the lemma applied, `x` found by `assumption`
  run_tac withMainContext do
    let goal ← Tactic.elabTerm (← `(SimplExist (GF := GF) (lvar "n" Nat) _)) none
    let g ← mkFreshExprSyntheticOpaqueMVar goal
    let s ← saveState
    setGoals [g.mvarId!]
    simpl_exist_lvar_hint
    unless (← getUnsolvedGoals).isEmpty do throwError "the lvar hint should close the goal: {← getUnsolvedGoals}"
    let goal ← instantiateMVars goal
    unless (goal.getAppArgs.back!).consumeMData.isLambda do throwError "the output should be `fun P => P 3`: {goal}"
    s.restore
  trivial
end lvar_hint

/-! ## The stdpp case splits of `solve_goal`: `case_bool_decide`, `case_decide`, `case_match` (here rather than in
`RefinedCTest/Lithium/solvers_tests.lean`: their `destruct_decide`/`destruct … eqn` steps are extension points) -/
example (x : Nat) : (bif decide (x = 0) then 1 else 2) ≠ 0 := by
  case_bool_decide
  · run_tac liSimplTac
    decide
  · run_tac liSimplTac
    decide
example (x : Nat) (h : (bif decide (x = 0) then 1 else 2) = 1) : x = 0 := by  -- the occurrence in a hypothesis
  case_bool_decide
  · assumption
  · run_tac liSimplAll
    omega
-- cm1: the typing's `ite (b = true)` under `case_match` is Coq's `destruct b eqn:H` — `b`
-- abstracted in every hypothesis, the branches `H : b = true` / `H : b = false`, the `if`s reduced
example (a : Nat) (b : Bool) (_H0 : (if b then 7 else 0) ≤ a) (_H1 : (if b then 1 else 0) ≤ a) : True := by
  run_tac do
    case_match
    let [g1, g2] ← getUnsolvedGoals | throwError "two branches expected"
    for (g, lit, v0, v1) in [(g1, ``Bool.true, 7, 1), (g2, ``Bool.false, 0, 0)] do
      g.withContext do
        let hb ← instantiateMVars (← (← getLocalDeclFromUserName `H).fvarId.getType)
        unless hb.isAppOfArity ``Eq 3 && (hb.getArg! 1).isFVar && (hb.getArg! 2).isConstOf lit do throwError "cm1: `H : b = {lit}` expected: {hb}"
        for (n, v) in [(`_H0, v0), (`_H1, v1)] do
          let hx ← instantiateMVars (← (← getLocalDeclFromUserName n).fvarId.getType)
          unless (hx.getArg! 2).nat? == some v do throwError "cm1: {n} : {v} ≤ a expected (b abstracted and the `if` reduced): {hx}"
  all_goals trivial
example (x : Nat) (h : (if x = 0 then 1 else 2) = 1) : x = 0 := by
  case_decide
  · assumption
  · omega
example (x : Nat) (P : Prop) (hp : P) : (if _h : x = 0 then P else P) := by  -- `dite`
  case_decide <;> exact hp
example (o : Option Nat) : (match o with | some n => n + 1 | none => 1) ≠ 0 := by  -- the occurrence in the goal
  case_match
  all_goals run_tac liSimplTac
  all_goals omega
example (o : Option Nat) (h : (match o with | some n => n | none => 0) = 3) : o ≠ none := by  -- in a hypothesis: the
  case_match  -- equation `H : o = C …` added, the goal's `o` replaced (the host's `cases H : o`); the `some` branch
  -- first and `h` β-ι-normalised in each (`n = 3`, `0 = 3`)
  · intro hc; cases hc
  · subst H
    exact absurd h (by decide)


/-! ## `enrich_context`,
`compute_map_lookup`, `reduce_closed_Z`, `evar_safe_vm_compute` and the `li_vm_compute` hint — their runs reach the
`unfold`, `reduce_closed`/`is_closed_term` and map-literal refs. The texts verbatim. -/

/-! ## `enrich_context` (solvers.v:153–186): upstream's own `enrich_test` — `∀ n m, 0 < n → 1 < m → n
`quot` m = n `rem` m. move => n m ??. enrich_context.` — leaves the three facts (`quot` below `n`, `quot` nonnegative, the
`rem` bounds) and the goal as it was, the markers gone -/
example (n m : Int) (_h1 : 0 < n) (_h2 : 1 < m) (h : RefinedC.Caesium.Z.quot n m = RefinedC.Caesium.Z.rem n m) :
    RefinedC.Caesium.Z.quot n m = RefinedC.Caesium.Z.rem n m := by
  run_tac do
    let before ← instantiateMVars (← getMainTarget)
    let nBefore := (← getLCtx).foldl (fun k d => if d.isImplementationDetail then k else k + 1) 0
    enrich_context
    withMainContext do
      let after ← instantiateMVars (← getMainTarget)
      unless after == before do throwError "the goal should be as it was, the markers unfolded:{indentExpr after}"
      let nAfter := (← getLCtx).foldl (fun k d => if d.isImplementationDetail then k else k + 1) 0
      unless nAfter == nBefore + 3 do throwError "three facts expected, got {(nAfter - nBefore : Nat)}"
      let tys ← (← getLCtx).foldlM (init := (#[] : Array Expr)) fun acc d => do
        if d.isImplementationDetail then return acc else return acc.push (← instantiateMVars d.type)
      unless tys.any (fun t => t.isAppOf ``LT.lt && (t.getArg! 2).isAppOf ``RefinedC.Caesium.Z.quot) do throwError "`quot n m < n` expected"
      unless tys.any (fun t => t.isAppOf ``And) do throwError "the `rem` bounds expected"
  exact h
example (l : List Nat) (p : Nat → Bool) (h : (l.filter p).length = (l.filter p).length) :
    (l.filter p).length = (l.filter p).length := by  -- `length (filter P l)`: `pose proof (length_filter P l)`
  run_tac do
    enrich_context
    withMainContext do
      let tys ← (← getLCtx).foldlM (init := (#[] : Array Expr)) fun acc d => do
        if d.isImplementationDetail then return acc else return acc.push (← instantiateMVars d.type)
      unless tys.any (fun t => t.isAppOf ``LE.le && (t.getArg! 2).isAppOf ``List.length) do throwError "`length (filter p l) ≤ length l` expected"
      if (← instantiateMVars (← getMainTarget)).find? (·.isConstOf ``enrich_marker) |>.isSome then throwError "the marker should be unfolded"
  exact h
example (a : Int) (h : a + 1 = a + 1) : a + 1 = a + 1 := by  -- nothing to enrich: the goal as it was
  run_tac do
    let before ← instantiateMVars (← getMainTarget)
    enrich_context
    unless (← instantiateMVars (← getMainTarget)) == before do throwError "nothing should change"
  exact h
example (a b : Int) (h1 : 0 < a) (h2 : 1 < b) : 1 < a + b := by liLia  -- the `lia` counterpart
example (P : Nat → Prop) (h : P 0) : ∃ n, P n := by  -- the counterpart fails closed outside its fragment (`first`'s failure)
  assert_fails_with "No applicable tactic" liLia
  exact ⟨0, h⟩

/-! ## `compute_map_lookup` as upstream's walk (solvers.v:140): the
insert chain walked key by key at the host spellings, the value at the matching key assigned to the evar; a key the
chain lacks is a failure (`solve`) -/
example : ∃ r : Nat, ((((∅ : RefinedC.Caesium.gmap String Nat).insert "#3" 3).insert "#1" 1).insert "#0" 0) !! "#1" = some r :=
  ⟨_, by compute_map_lookup⟩
example : ∃ r : Nat, (<["#1" := 1]> (<["#0" := 0]> (∅ : RefinedC.Caesium.gmap String Nat))) !! "#0" = some r :=
  ⟨_, by compute_map_lookup⟩
example (r : Nat) (h : r = 1) : ((((∅ : RefinedC.Caesium.gmap String Nat).insert "#1" 1).insert "#0" 0) !! "#1") = some r := by
  subst h; compute_map_lookup
example : True := by  -- a key the chain lacks: the walk ends on `∅ !! "#2"`, the `solve` fails
  run_tac do
    let ty ← Tactic.elabTerm (← `(((((∅ : RefinedC.Caesium.gmap String Nat).insert "#1" 1).insert "#0" 0) !! "#2") = some (0 : Nat))) none
    let main ← getMainGoal
    setGoals [(← mkFreshExprSyntheticOpaqueMVar ty).mvarId!]
    match ← tryCatch (do compute_map_lookup; pure none) (fun e => return some (← e.toMessageData.toString)) with
    | none => throwError "the lookup of an absent key should fail"
    | some m => unless (m.splitOn "No applicable tactic").length > 1 do throwError "unexpected failure: {m}"
    setGoals [main]
  trivial

/-! ## `reduce_closed_Z` (solvers.v:222): a closed `(a * b)%nat`, `a ≪ b`, `a ≫ b` of the goal or a
hypothesis evaluated in place (`reduce_closed`, lithium `base.v:133`, the host's `Meta.reduce` for `vm_compute`) -/
example (x : Nat) (h : x = 2 * 3) : x + 4 * 5 = 26 := by
  reduce_closed_Z
  run_tac withMainContext do
    let t ← instantiateMVars (← getMainTarget)
    if (t.find? (·.isAppOf ``HMul.hMul)).isSome then throwError "the closed product should be evaluated:{indentExpr t}"
    let h ← getLocalDeclFromUserName `h
    if ((← instantiateMVars h.type).find? (·.isAppOf ``HMul.hMul)).isSome then throwError "the hypothesis's product too"
  omega
example (x : Nat) : (1 : Int) ≪ 3 = 8 ∧ (16 : Int) ≫ 2 = 4 ∧ x * 2 = x * 2 := by  -- `x * 2` is not closed: it stays
  reduce_closed_Z
  run_tac withMainContext do
    let t ← instantiateMVars (← getMainTarget)
    if (t.find? (·.isAppOf ``RefinedC.Caesium.Z.shiftl)).isSome then throwError "the shift should be evaluated:{indentExpr t}"
    unless (t.find? (·.isAppOf ``HMul.hMul)).isSome do throwError "the open product should stay:{indentExpr t}"
  exact ⟨rfl, rfl, rfl⟩

/-! lithium `base.v:156` `evar_safe_vm_compute`: the equation `(fun n => some (n + 1)) 1 = some ?x` closed with `?x := 2`
(the evar hidden in a hypothesis while the closed side is evaluated) -/
example : True := by
  run_tac do
    let main ← getMainGoal
    let x ← mkFreshExprMVar (mkConst ``Nat)
    let lhs ← Tactic.elabTerm (← `((fun n : Nat => some (n + 1)) 1)) none
    let g ← mkFreshExprSyntheticOpaqueMVar (← mkEq lhs (← mkAppM ``Option.some #[x]))
    setGoals [g.mvarId!]
    evar_safe_vm_compute
    unless (← getUnsolvedGoals).isEmpty do throwError "evar_safe_vm_compute should close the equation"
    unless ← isDefEq (← instantiateMVars x) (toExpr (2 : Nat)) do throwError "the evar should be 2: {← instantiateMVars x}"
    setGoals [main]
  trivial
/-! definitions.v:324's hint on `LiEntails Δ M (li_tactic (li_vm_compute f a) T)`: the equation solved, `x` assigned,
the premise `LiEntailsShelved Δ M (T 2)` shelved out of the list -/
open _root_.Iris Iris.BI Iris.ProofMode in
example {GF : BundledGFunctors} (Δ : IProp GF) (M : LiModal GF) (T : Nat → IProp GF) : (Δ, M, T) = (Δ, M, T) := by
  run_tac do
    let main ← getMainGoal
    let Δ := mkIdent `Δ; let M := mkIdent `M; let T := mkIdent `T
    let ty ← Tactic.elabTerm (← `(LiEntails $Δ $M (li_tactic (li_vm_compute (fun n : Nat => some (n + 1)) 1) $T))) none
    let g ← mkFreshExprSyntheticOpaqueMVar ty
    setGoals [g.mvarId!]
    li_vm_compute_hint
    unless (← getUnsolvedGoals).isEmpty do throwError "the hint should leave no goal in the list (the premise shelved)"
    let shelved ← getMVars (← instantiateMVars g)
    let expected ← Tactic.elabTerm (← `(LiEntailsShelved $Δ $M ($T 2))) none
    unless ← shelved.anyM (fun m => do isDefEq (← m.getType) expected) do
      throwError "the shelved premise expected: {← shelved.mapM (·.getType)}"
    setGoals [main]
  rfl

/-! ## `solve_goal` through a defined predicate:
`solve_goal` on `False` from `H : below a b` and `H' : ¬ a < b` for a plain `def below a b := a < b`. In Coq
(probed): `solve_goal` closes it with `below` transparent, with `Arguments below : simpl never` and with `Opaque
below` alike — Coq's `Opaque` delays a constant's unfolding in conversion and does not seal it (`assumption`, `exact H`,
`apply H`, `refined_solver lia` all close under it) — through `refined_solver`'s implication clause, whose asserted
`a < b` is closed by `fast_done`'s `assumption` up to conversion; `lia` alone fails on the raw hypotheses (no δ in
`lia`); `simpl in H` leaves `below a b` (no fix or match to reduce, `simpl never` or not); a `Qed`-sealed definition,
which conversion cannot unfold, fails `assumption` and `solve_goal`. The counterpart's analogues: a plain `def`, with or
without `simpl_never`, for the transparent, `simpl never` and `Opaque` constant; `@[irreducible]` for the sealed one. -/
section o2
/-- `solve_goal` under the stub engine (`normalize_and_simpl_goal`'s searches go to `synthInstance?`, as the section
above), the consumer's run having the engine registered. -/
macro "o2_solve_goal" : tactic => `(tactic| run_tac do
  let seen ← IO.mkRef (#[] : Array Name)
  withStubEngine seen solve_goal)

def below_t (a b : Int) : Prop := a < b
def below_s (a b : Int) : Prop := a < b
simpl_never below_s
@[irreducible] def below_i (a b : Int) : Prop := a < b

-- o2a, o2e: closed, the definition plain or `simpl_never` (Coq: transparent, `simpl never`, `Opaque`)
example (a b : Int) (H : below_t a b) (H' : ¬ a < b) : False := by o2_solve_goal
example (a b : Int) (H : below_s a b) (H' : ¬ a < b) : False := by o2_solve_goal
-- o2b: not the `lia` counterpart's doing — alone it opens nothing (Coq: `Fail lia`)
example (a b : Int) (H : below_t a b) (H' : ¬ a < b) : False := by
  assert_fails liLia
  exact H' H
-- o2c: the closing step — `fast_done`'s `assumption` converts through the plain definition (Coq: through the transparent
-- and the `Opaque` one) and not through `@[irreducible]` (Coq: not through a `Qed`-sealed one)
example (a b : Int) (H : below_t a b) : a < b := by fast_done
example (a b : Int) (H : below_i a b) : a < b := by
  assert_fails fast_done
  unfold below_i at H; exact H
-- o2d: the `simpl` counterpart leaves `below_t a b` in `H`, as Coq's `simpl in H` does (no fix or match to reduce)
example (a b : Int) (H : below_t a b) (H' : ¬ below_t a b) : False := by
  run_tac do
    liSimplAll
    withMainContext do
      let d ← getLocalDeclFromUserName `H
      unless (← instantiateMVars d.type).isAppOf ``below_t do throwError "the simpl counterpart opened `below_t`: {d.type}"
  exact H' H
-- o2h: the sealed definition — `solve_goal` fails at level 0, as upstream's does on a `Qed`-sealed one
example (a b : Int) (H : below_i a b) (H' : ¬ a < b) : False := by
  assert_fails_with "refined_solver" o2_solve_goal
  unfold below_i at H; exact H' H
end o2

/-! ## `simplify_eq`'s `H : ?x = ?x |- _ => clear H` arm (stdpp tactics.v:383): a reflexive equation hypothesis is cleared (the sides one term), a
variable equation substituted -/
section simplify_eq_refl
example (x : Nat) (h : x = x) (hy : 2 = x) : x = 2 := by
  simplify_eq
  run_tac withMainContext do
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      if let some (_, a, b) := ty.eq? then
        if a == b then throwError "the reflexive hypothesis {d.userName} : {ty} should be cleared"
  rfl
end simplify_eq_refl

end RefinedC.Tactics.Tests
