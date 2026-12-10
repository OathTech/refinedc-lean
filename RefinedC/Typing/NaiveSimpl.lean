import RefinedC.Lithium.hooks
import RefinedC.Lithium.simpl_classes
import RefinedC.Lithium.pure_definitions
import RefinedC.Lithium.normalize
import RefinedC.Lithium.solvers
import RefinedC.Lithium.proof_state

/-!
FOLLOWED: RefinedC 2e89846b, typing/naive_simpl.v (BSD, docs/licenses/RefinedC-BSD.txt): the file's three lemmas, its marker
and its Ltac — `naive_simpl_go` (a `lazymatch goal`), `naive_simpl` (`unshelve (repeat naive_simpl_go)` then the
marker's `change` or `shelve` on every goal) and `naive_solve` (`naive_simpl; solve_goal`) — transcribed as the
Lithium package transcribes Ltac (`RefinedC/Lithium/solvers.lean`'s `normalize_and_simpl_goal_step`, the dictionary
`proof_state.lean`): the control flow here, every primitive through the existing counterparts (`liSplit`, `liCaseGoal`,
`liIntroFresh`, `liExistsTerm`, `liShelve`, `liUnshelve`, `liChange`, `liExact`, `liRefine`, `liNotypeclassesRefine`,
the solver's `fast_done`, `normalize_goal_and`, `normalize_and_simpl_impl`, `solve_goal`, the search hook
`liTypeclassesEauto`), no new counterpart. The file is not exported by `typing.v`: upstream's `mutable_map_extra.v` imports it (`From
refinedc.typing Require Import naive_simpl typing`) for its `Ltac can_solve_hook ::= naive_solve`, the override the
Lean side file registers on `can_solve_hook_ref` (`RefinedCExamples/examples/mutable_map/mutable_map_extra.lean`). The
file's `normalize2`/`normalize3`/`normalize4` and `normalize_goal2`/`3`/`4` — its own experiments over `Normalize`,
run by its aborted `Goal`s and by nothing else in the theories, the examples' side files or the oracle — and its
`Hint Rewrite … : test_db` are not transcribed (`RefinedC/Typing/CORRESPONDENCE.md`, their rows `open` with that reason).
-/

universe u v

namespace RefinedC.Typing
open Lean Elab Meta Tactic RefinedC.Lithium

/-- naive_simpl.v:10: `tac_eq_replace`. -/
theorem tac_eq_replace (P1 P2 : Prop) : P2 = P1 → P1 → P2 := fun h => h ▸ id

/-- naive_simpl.v:14: `tac_f_equal_fn`. -/
theorem tac_f_equal_fn {A : Sort u} {B : Sort v} (f1 f2 : A → B) (x1 x2 : A) (r : B) :
    x1 = x2 → f1 = f2 → f2 x2 = r → f1 x1 = r := by
  intro h1 h2 h3; subst h1; subst h2; exact h3

/-- naive_simpl.v:17: `tac_f_equal_fn2`. -/
theorem tac_f_equal_fn2 {A : Sort u} {B : Sort v} (f1 f2 : A → B) (x1 x2 : A) (r : B) :
    x1 = x2 → f1 = f2 → f2 x2 = r → r = r → f1 x1 = r := by
  intro h1 h2 h3 _; subst h1; subst h2; exact h3

/-- naive_simpl.v:290: `shelve_marker`. -/
def shelve_marker (P : Prop) : Prop := P

/-- naive_simpl.v:292: `naive_simpl_go`, a `lazymatch goal` (the one arm its pattern selects, its failure passed on),
in order: a product `_ → _` — the non-dependent `?P -> ?Q` by `normalize_and_simpl_impl true`, the dependent
`forall _ : ?P, _` by `case` on a pair or `unit` and `intro` otherwise (as `normalize_and_simpl_goal_step`'s last arm,
solvers.v:113); a conjunction `?P ∧ ?Q` by `first [progress normalize_goal_and | notypeclasses refine
(simpl_and_unsafe_and _ P _ Q _); [solve [typeclasses eauto] |]; simpl | match P with _ ∧ _ => notypeclasses refine
(tac_and_assoc _ _ _ _) | ∃ _, _ => notypeclasses refine (tac_exist_assoc _ _ _) | _ → _ => split | _ => split;
[fast_done || change (shelve_marker P); shelve | ] end]` (the inner `match` with Ltac's backtracking over its arms);
an existential `@ex ?A ?P` by `first [lazymatch A with unit => exists tt end | change (shelve_marker (@ex A P));
shelve]`; `True` by `exact: I`; anything else by `refine (intro_and_True _ _)`. -/
def naive_simpl_go : TacticM Unit := focus <| withMainContext do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData
  if let .forallE _ P body _ := t then
    -- |- _ → _: `|- ?P -> ?Q` (a unification variable holds no dependent variable, so the binder not occurring in the
    -- body) by `normalize_and_simpl_impl true`; `|- forall _ : ?P, _` by `case` on a pair or `unit`, else `intro`
    if !body.hasLooseBVars then normalize_and_simpl_impl true
    else
      let P := P.consumeMData
      if P.isAppOfArity ``Prod 2 || P.isConstOf ``Unit || P.isConstOf ``PUnit then liCaseGoal
      else discard <| liIntroFresh `H
  else if t.isAppOfArity ``And 2 then
    let P := (t.getArg! 0).consumeMData
    let Q := t.getArg! 1
    liFirst #[
      liProgress normalize_goal_and,
      do
        -- notypeclasses refine (simpl_and_unsafe_and _ P _ Q _); [solve [typeclasses eauto] |]; simpl
        let safe ← mkFreshExprMVar (mkConst ``Bool)
        let P2 ← mkFreshExprMVar (mkSort .zero)
        let [gi, gh] ← liNotypeclassesRefine (← liConstApp ``simpl_and_unsafe_and #[safe, P, P2, Q]) (holes := some 2)
          | throwError "naive_simpl_go: two goals expected after simpl_and_unsafe_and"
        setGoals [gi]; liSolve liTypeclassesEauto
        setGoals [gh]; liSimplTac,
      liMatch #[
        do -- | _ ∧ _ => notypeclasses refine (tac_and_assoc _ _ _ _)
          unless P.isAppOfArity ``And 2 do liNoMatch m!"naive_simpl_go: {P} is not a conjunction"
          discard <| liNotypeclassesRefine (← mkConstWithFreshMVarLevels ``tac_and_assoc) (holes := some 4),
        do -- | ∃ _, _ => notypeclasses refine (tac_exist_assoc _ _ _)
          unless P.isAppOfArity ``Exists 2 do liNoMatch m!"naive_simpl_go: {P} is not an existential"
          discard <| liNotypeclassesRefine (← mkConstWithFreshMVarLevels ``tac_exist_assoc) (holes := some 4),
        do -- | _ → _ => split
          unless P.isArrow do liNoMatch m!"naive_simpl_go: {P} is not an implication"
          liSplit,
        do -- | _ => split; [fast_done || change (shelve_marker P); shelve | ]
          liSplit
          let g :: rest ← getUnsolvedGoals | throwError "naive_simpl_go: a goal expected after split"
          setGoals [g]
          liFirst #[fast_done, do liChange (mkApp (mkConst ``shelve_marker) P); liShelve]
          setGoals ((← getUnsolvedGoals) ++ rest)] "naive_simpl_go"]
  else if t.isAppOfArity ``Exists 2 then
    let A := (t.getArg! 0).consumeMData
    liFirst #[
      do -- lazymatch A with | unit => exists tt end
        unless A.isConstOf ``Unit || A.isConstOf ``PUnit do liNoMatch m!"naive_simpl_go: No matching clauses for match."
        liExistsTerm (← `(())),
      do liChange (mkApp (mkConst ``shelve_marker) t); liShelve]
  else if t.isConstOf ``True then liExact (mkConst ``True.intro)
  else discard <| liRefine (← mkConstWithFreshMVarLevels ``intro_and_True) (holes := some 2)

scoped elab (name := naive_simpl_go_tactic) "naive_simpl_go" : tactic => withoutRecover naive_simpl_go

/-- naive_simpl.v:331: `naive_simpl := unshelve (repeat naive_simpl_go); match goal with | |- shelve_marker ?P =>
change P | _ => shelve end` — the `match goal` on every goal the `unshelve` leaves (Ltac's `;`). -/
def naive_simpl : TacticM Unit := do
  liUnshelve (liRepeat naive_simpl_go)
  liAllGoals <| liMatch #[
    do
      let t := (← instantiateMVars (← getMainTarget)).consumeMData
      unless t.isAppOfArity ``shelve_marker 1 do liNoMatch m!"naive_simpl: the goal is not a `shelve_marker`"
      liChange (t.getArg! 0),
    liShelve] "naive_simpl"

scoped elab (name := naive_simpl_tactic) "naive_simpl" : tactic => withoutRecover naive_simpl

/-- naive_simpl.v:338: `naive_solve := naive_simpl; solve_goal`. -/
def naive_solve : TacticM Unit := do
  naive_simpl
  liAllGoals solve_goal

scoped elab (name := naive_solve_tactic) "naive_solve" : tactic => withoutRecover naive_solve

end RefinedC.Typing
