import RefinedC.Tactics
import RefinedC.Typing
import RefinedCTest.Lithium.solvers_tests
import RefinedCTest.Lithium.tactics_tests

/-!
# The rewriting family's tests over the counterparts: the sections of
`RefinedCTest/Lithium/solvers_tests.lean` and `tactics_tests.lean` whose examples reach `li_autorewrite_ref` (`normalize_autorewrite`
and its discharger probe), here with the counterparts registered. The texts are the
port modules', verbatim (`raises` and `liMessageText` are `tactics_tests`'). Tests, never proofs: a failing `example`
fails the build.
-/

namespace RefinedC.Tactics.Tests
open scoped RefinedC.Caesium
open Lean Elab Meta Tactic RefinedC.Lithium RefinedC.Lithium.Tests

/-! ## `normalize_autorewrite` (normalize.v:30): the `lithium_rewrite` set as rewrite rules, then
`exact: eq_refl` on the goal `P = ?P'` of `normalize_goal` -/
example (l : List Nat) : ((l ++ []).length = 3) = (l.length = 3) := by normalize_autorewrite
example (l : List Nat) : ∃ P : Prop, ((l ++ []).length + 0 = 3) = P := ⟨_, by normalize_autorewrite⟩

/-- The discharger of `normalize_autorewrite` (the `lithium_rewrite` set's side conditions through `can_solve_hook`):
a class-1 failure of the hook leaves the conditional rule unapplied (the goal closed by `exact: eq_refl` with the
side as it is), an abort inside the hook is class 3 — never "not closed". `Int.toNat_of_nonneg`'s premise `0 ≤ a` is
the side condition asked. -/
example (a : Int) : ∃ P : Prop, (((a.toNat : Nat) : Int) = 3) = P := by
  run_tac do
    -- the side `(↑a.toNat = 3)` from the target `∃ P, (↑a.toNat = 3) = P`; each probe's goal is `(↑a.toNat = 3) = ?P`
    -- with `?P` a fresh natural metavariable (the shape `normalize_goal` hands `normalize_autorewrite`)
    let lhs := (← getMainTarget).appArg!.bindingBody!.appFn!.appArg!
    let probe (hook : TacticM Unit) (t : TacticM Unit) : TacticM Unit := do
      let old ← can_solve_hook_ref.get
      let saved ← getGoals
      can_solve_hook_ref.set hook
      try
        let P ← mkFreshExprMVar (mkSort .zero)
        let g ← mkFreshExprSyntheticOpaqueMVar (mkApp3 (mkConst ``Eq [.one]) (mkSort .zero) lhs P)
        setGoals [g.mvarId!]
        t
      finally
        can_solve_hook_ref.set old
        setGoals saved
    -- the default hook (class 1): the rule is not applied and the goal closes with the side as it is
    probe (liNoMatch m!"No can_solve_hook provided!") normalize_autorewrite
    -- an aborting hook: class 3 carrying the logged message, not "not closed"
    raises "the discharger's abort" (fun e => liIsImplError e &&
        (liMessageText e.toMessageData).startsWith "implementation error: the host aborted the tactic at autorewrite's `using can_solve` discharger")
      (probe (evalTactic (← `(tactic| exact (id _)))) normalize_autorewrite)
  exact ⟨_, rfl⟩

/-! ## The discharger in the proof's own `Term.State` (needed by `min_array` and
`fsm_probe`): Coq's `rewrite … ~tac` runs the side goal's tactic in the proof's proofview (`equality.ml:128–131`), so a
`shelve` inside it — `refine`'s shelving of a dependent hole, which `solve_goal`'s `normalize_goal` does on every side
goal `fast_done` leaves — lands on the proof's shelf; a discharger run in a `Term.State` of its own,
where no pending tactic block names the proof's root, would have `liShelfAdd` raise class 3 (`shelf: no running tactic
block encloses the tactic`). Both tests on the probe's shape: the side `0 ≤ a` of `Int.toNat_of_nonneg`. -/
section discharger_shelf

/-- the goal `(↑a.toNat = 3) = ?P` detached from the example's proof term (as the probe above builds it), `t` run on it
with `hook` as `can_solve_hook`, then the example's goals restored; returns the goals `t` left -/
def withSideHook (hook t : TacticM Unit) : TacticM (List MVarId) := withMainContext do
  let lhs := (← getMainTarget).appArg!.bindingBody!.appFn!.appArg!
  let old ← can_solve_hook_ref.get
  let saved ← getGoals
  can_solve_hook_ref.set hook
  try
    let P ← mkFreshExprMVar (mkSort .zero)
    let g ← mkFreshExprSyntheticOpaqueMVar (mkApp3 (mkConst ``Eq [.one]) (mkSort .zero) lhs P)
    setGoals [g.mvarId!]
    t
    getUnsolvedGoals
  finally
    can_solve_hook_ref.set old
    setGoals saved

/-- a shelving discharger: the side goal onto the proof's shelf (one entry, `0 ≤ a`), the rule applied, no goal left -/
example (a : Int) : ∃ P : Prop, (((a.toNat : Nat) : Int) = 3) = P := by
  run_tac do
    liShelfClear
    let gs ← withSideHook liShelve normalize_autorewrite
    unless gs.isEmpty do throwError "the rule applied with its side shelved: no goal left, got {gs.length}"
    let shelf ← liShelfAll
    unless shelf.size == 1 do throwError "the side goal on the proof's shelf: one entry, got {shelf.size}"
    let ty ← instantiateMVars (← shelf[0]!.getType)
    unless ty.isAppOf ``LE.le do throwError "the shelved goal is the side `0 ≤ a`:{indentExpr ty}"
    liShelfClear
  exact ⟨_, rfl⟩

/-- the printed chain's shelving step as the discharger — `normalize_goal`, whose `notypeclasses refine` leaves `?P1`
to the shelf, then the typing's `normalize_hook` on `(0 ≤ a) = ?P1` — leaves the side goal (class 1 under `liSolve`):
the rule unapplied on the restored state, the shelf as before, the goal closed by `exact: eq_refl` with the side as
it is; the step does not raise class 3 inside the discharger -/
example (a : Int) : ∃ P : Prop, (((a.toNat : Nat) : Int) = 3) = P := by
  run_tac do
    liShelfClear
    let gs ← withSideHook normalize_goal normalize_autorewrite
    unless gs.isEmpty do throwError "the goal closed by `exact: eq_refl`: no goal left, got {gs.length}"
    unless (← liShelfAll).isEmpty do throwError "the abandoned rewrite's shelving restored: the shelf empty, got {(← liShelfAll).size}"
  exact ⟨_, rfl⟩

end discharger_shelf

/-! ## `autorewrite` as upstream's control flow (rule by rule in the base's order — the most
recent first —, each rule to its fixpoint, the `using` table's dischargers), `change pat with repl` matching
syntactically, and the discharger under the default transparency; each case probed in Coq -/
section rewriting

/-- the goal after `autorewrite with lithium_rewrite` against the normal form the hypothesis `hexp` carries (Coq's) -/
def autorewriteGoalIs (tag : String) : TacticM Unit := do
  liAutorewrite `lithium_rewrite
  withMainContext do
    let t ← instantiateMVars (← getMainTarget)
    let exp := (← getLocalDeclFromUserName `hexp).type
    unless t == exp do throwError "{tag}: the normal form expected{indentExpr exp}\ngot{indentExpr t}"

/-- a1 (`app_assoc` against `cons_middle`): `(l ++ [x]) ++ k` is `l ++ x :: k` -/
example (l k : List Nat) (x : Nat) (hexp : l ++ x :: k = l ++ x :: k → True) : (l ++ [x]) ++ k = l ++ x :: k → True := by
  run_tac autorewriteGoalIs "a1"
  exact hexp
/-- a2 (`drop_drop`): `drop n (drop m l)` is `drop (m + n) l` -/
example (l : List Nat) (n m : Nat) (hexp : l.drop (m + n) = l.drop (n + m) → True) : (l.drop m).drop n = l.drop (n + m) → True := by
  run_tac autorewriteGoalIs "a2"
  exact hexp
/-- a3 (`take_replicate`): `take n (replicate m x)` is `replicate (n `min` m) x` -/
example (x n m : Nat) (hexp : List.replicate (min n m) x = List.replicate (min n m) x → True) :
    (List.replicate m x).take n = List.replicate (min n m) x → True := by
  run_tac autorewriteGoalIs "a3"
  exact hexp
/-- a4 (`Nat.add_assoc` against `Nat.add_0_r`): `n + 0 + (m + k)` is `n + m + k` -/
example (n m k : Nat) (hexp : n + m + k = n + m + k → True) : n + 0 + (m + k) = n + m + k → True := by
  run_tac autorewriteGoalIs "a4"
  exact hexp
/-- a5 (`length_app`, no `simpl`): `length (l ++ [x])` is `length l + length [x]` -/
example (l : List Nat) (x : Nat) (hexp : l.length + [x].length = l.length + 1 → True) : (l ++ [x]).length = l.length + 1 → True := by
  run_tac autorewriteGoalIs "a5"
  exact hexp
/-- a6 (`app_nil_r`, declared after `length_app`, runs before it — the base's order is the most recent rule first):
`length (rev (rev l) ++ [])` is `length l`; in declaration order it would be `length l + length []` -/
example (l : List Nat) (hexp : l.length = l.length → True) : (l.reverse.reverse ++ []).length = l.length → True := by
  run_tac autorewriteGoalIs "a6"
  exact hexp
/-- a7 (`Nat.sub_0_r`, `add_0_r`, `sub_diag`): `n - 0 + 0 - n` is `0` -/
example (n : Nat) (hexp : (0 : Nat) = 0 → True) : n - 0 + 0 - n = 0 → True := by
  run_tac autorewriteGoalIs "a7"
  exact hexp
/-- a8 (`app_assoc` reversed): `(l ++ k) ++ m` is `l ++ k ++ m` -/
example (l k m : List Nat) (hexp : l ++ (k ++ m) = l ++ (k ++ m) → True) : (l ++ k) ++ m = l ++ (k ++ m) → True := by
  run_tac autorewriteGoalIs "a8"
  exact hexp
/-- a9 (`list_fmap_insert` reversed, declared after `list_insert_fold` and so run before it): `<[i := f x]> (f <$> l)` is
`f <$> <[i:=x]> l`, both sides then folded to the port's insert spelling; in declaration order the fold would come first
and the rule, stated over `List.set`, miss it -/
example (l : List Nat) (i x : Nat) (f : Nat → Nat) (hexp : List.map f (<[i := x]> l) = List.map f (<[i := x]> l) → True) :
    (l.set i x).map f = (l.map f).set i (f x) → True := by
  run_tac autorewriteGoalIs "a9"
  exact hexp
/-- a10 (`bool_decide_eq_true_2 using fast_done`): the side condition closed from the context -/
example (n : Nat) (H : n = 1) (hexp : true = true → True) : decide (n = 1) = true → True := by
  run_tac autorewriteGoalIs "a10"
  exact hexp
def MyTrueByDelta : Prop := True
instance : Decidable MyTrueByDelta := inferInstanceAs (Decidable True)
/-- a11: a side condition closed only up to conversion — `MyTrueByDelta` is `True` by δ, which `fast_done`'s
`assumption` sees under the default transparency and not under `simp`'s reducible one -/
example (h : True) (hexp : true = true → True) : decide MyTrueByDelta = true → True := by
  run_tac autorewriteGoalIs "a11"
  exact hexp

/-- `change pat with repl` on the goal through the front, the pair elaborated with shared named holes as `liToSyntax`'s
(the holes natural, the instances left to the match; the pair one quotation, so that its holes are shared) -/
def changeGoalWith (pair : TSyntax `term) : TacticM Unit := withMainContext do
  let mk : TermElabM (Expr × Expr) := do
    let e ← Term.elabTerm pair none
    Term.synthesizeSyntheticMVars (postpone := .yes)
    let e ← instantiateMVars e
    for m in ← getMVars e do m.setKind .natural
    let args := e.getAppArgs
    pure (args[2]!, args[3]!)
  let t ← instantiateMVars (← getMainTarget)
  let t' ← liChangePatternTerm t mk
  replaceMainGoal [← liChangeTarget (← getMainGoal) t']
/-- the goal against the shape `hexp` carries -/
def goalIs (tag : String) : TacticM Unit := withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  let exp := (← getLocalDeclFromUserName `hexp).type
  unless t == exp do throwError "{tag}: expected{indentExpr exp}\ngot{indentExpr t}"
def gg (n : Nat) : Prop := n = 2
/-- ch2: `change (gg 2) with (2 = 2)` leaves `gg (1 + 1)` — an occurrence equal only up to conversion is not matched -/
example (hexp : gg (1 + 1) → True) : gg (1 + 1) → True := by
  run_tac do changeGoalWith (← `((gg 2, (2 : Nat) = 2))); goalIs "ch2"
  exact hexp
/-- ch3: the syntactic occurrence `gg 2` is replaced -/
example (hexp : (2 : Nat) = 2 → True) : gg 2 → True := by
  run_tac do changeGoalWith (← `((gg 2, (2 : Nat) = 2))); goalIs "ch3"
  exact hexp
/-- ch1: no occurrence is no change and no failure (`change (1 + n) with (S n)` on `S n = S n`; the host's `S n` is `n + 1`) -/
example (n : Nat) (hexp : n + 1 = n + 1 → True) : n + 1 = n + 1 → True := by
  run_tac do changeGoalWith (← `((1 + $(mkIdent `n), $(mkIdent `n) + 1))); goalIs "ch1"
  exact hexp
def ff (n : Nat) : Nat := n
/-- ch4: every occurrence, the hole bound per occurrence (`change (ff ?x) with (ff (?x + 0))`; Coq's probe writes `0 + x`,
the side its `plus` reduces on; a constant head, the candidates the counterpart considers — the fragment's patterns are all
constant-headed) -/
example (n : Nat) (hexp : ff (n + 0) = ff (n + 0) → True) : ff n = ff n → True := by
  run_tac do changeGoalWith (← `((ff ?x, ff (?x + 0)))); goalIs "ch4"
  exact hexp
end rewriting

/-! ## `autorewrite`'s per-rule step as Coq's `rewrite` (P3, P3b, P4), `change` testing the node first (P1),
`rewrite … in *` skipping the hypotheses the proof mentions (Q3) and a repeated hole matched syntactically (P6);
each case probed in Coq -/
section rewriteStep
/-- P3: with `P2` in the context the first instance `bool_decide P1` fails its `using fast_done` and the rule leaves the
goal as it is — the rewrite is one clenv over the first closed instance, not each instance on its own -/
example (P1 P2 : Prop) [Decidable P1] [Decidable P2] (_HP2 : P2) (hexp : decide P1 = true ∧ decide P2 = true → True) :
    decide P1 = true ∧ decide P2 = true → True := by
  run_tac autorewriteGoalIs "P3"
  exact hexp
/-- P3b: the conjuncts swapped, the first instance closes and is rewritten everywhere, the second fails -/
example (P1 P2 : Prop) [Decidable P1] [Decidable P2] (_HP2 : P2) (hexp : true = true ∧ decide P1 = true → True) :
    decide P2 = true ∧ decide P1 = true → True := by
  run_tac autorewriteGoalIs "P3b"
  exact hexp
/-- P4: an instance under a binder is not closed — nothing rewritten -/
example (hexp : (∀ m : Nat, m + 0 = m) → True) : (∀ m : Nat, m + 0 = m) → True := by
  run_tac autorewriteGoalIs "P4"
  exact hexp
def pf (n : Nat) : Nat := n
def pg (n : Nat) : Nat := n
/-- P1: `change (pf ?x) with (pg x)` on `pf (pf 1)`: the node first, the replacement not traversed — `pg (pf 1)` -/
example (hexp : pg (pf 1) = 0 → True) : pf (pf 1) = 0 → True := by
  run_tac do changeGoalWith (← `((pf ?x, pg ?x))); goalIs "P1"
  exact hexp
def pf2 (n m : Nat) : Nat := n + m
/-- P6: a repeated pattern variable matches syntactically, not up to conversion — `pf2 1 (0 + 1)` is no occurrence of
`pf2 ?x ?x` -/
example (hexp : pf2 1 (0 + 1) = 0 → True) : pf2 1 (0 + 1) = 0 → True := by
  run_tac do changeGoalWith (← `((pf2 ?x ?x, pg 0))); goalIs "P6"
  exact hexp
/-- Q3: `rewrite -> H in *` with `H : x = 3` rewrites `H0` and the goal and skips `H` itself -/
example (x : Nat) (H : x = 3) (_H0 : x + x = 6) : x = x := by
  run_tac do
    liRewrite (.leibnizInAll (mkFVar (← getLocalDeclFromUserName `H).fvarId))
    withMainContext do
      let h ← instantiateMVars (← getLocalDeclFromUserName `H).type
      unless h.isAppOfArity ``Eq 3 && (h.getArg! 1).isFVar do throwError "`H` should stay `x = 3`: {h}"
      let h0 ← instantiateMVars (← getLocalDeclFromUserName `_H0).type
      unless (h0.getArg! 1).isAppOfArity ``HAdd.hAdd 6 && ((h0.getArg! 1).getArg! 4).nat? == some 3 do
        throwError "`H0` should be `3 + 3 = 6`: {h0}"
      let t ← instantiateMVars (← getMainTarget)
      unless (t.getArg! 1).nat? == some 3 do throwError "the goal should be `3 = 3`: {t}"
  rfl
end rewriteStep

/-! ## The `at_type` length under `autorewrite` and `lia`: `permute`'s bounds side conditions over the refined element list
(`tutorial/t07_arrays.c:14–16`), as `print_sidecondition_goal` printed them — `↑i < ↑(elts at_type int i32).length` under
`H_1 : i < elts.length`, and the fourth with the `at_type` length under three inserts and in a hypothesis — closed by the
two counterpart steps of upstream's tail: `autorewrite with lithium_rewrite` (`normalize_hook`'s; the entries `length_insert`
and `length_fmap`, `List.length_set` and `List.length_map`, on the dictionary's `List.map` — `at_type`'s spelling,
`RefinedC/Typing/TypeBase.lean`) then `lia` from the hypothesis. The full tail — `normalize_and_simpl_goal`,
`solve_goal` with its dischargers through the search engine, which these tests never import — runs on the printed
`permute` through the consumer assembly. -/
section at_type_length
open RefinedC.Caesium RefinedC.Iris RefinedC.Typing _root_.Iris Iris.BI

/-- the `at_type` length normalised away by the counterpart: no `List.map` left in the target -/
def noAtTypeLengthLeft : TacticM Unit := withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  if (t.find? (·.isAppOf ``List.map)).isSome then throwError "the at_type length should be normalised away:{indentExpr t}"

example {GF : BundledGFunctors} [TypeG GF] (elts : List Int) (i : Nat) (H_1 : i < elts.length) :
    (↑i : Int) < ↑(elts at_type (int i32 : RType GF Int)).length := by
  run_tac liAutorewrite `lithium_rewrite
  run_tac noAtTypeLengthLeft
  run_tac liLia

/-- the fourth printed goal (its context's `H_1`, `H_4` and `H_5 : i < (elts at_type int i32).length` left out as
unreferenced: `lia` closes from `H_3`; upstream's `normalize_and_simpl_impl` would rewrite `H_5`'s length too) -/
example {GF : BundledGFunctors} [TypeG GF] (elts : List Int) (i j : Nat) (y y_1 : Int) (H_3 : j < elts.length) :
    (↑j : Int) < ↑(<[i := (y_1 @@ (int i32 : RType GF Int))]><[j := (y_1 @@ (int i32 : RType GF Int))]><[i := (y @@ (int i32 : RType GF Int))]>(elts at_type (int i32 : RType GF Int))).length := by
  run_tac liAutorewrite `lithium_rewrite
  run_tac noAtTypeLengthLeft
  run_tac liLia

end at_type_length

/-! ## The setoid forms with any proof term (the interface the
counterpart exports to the libxml2 Lean port's tails): a hypothesis on the
goal and in a hypothesis, the port's applied compound proof, the repeated form with a hole re-opened per repetition -/
example (x y : Int) (h : x = y) : x = y := by
  run_tac withMainContext do
    liRewrite (.setoidGoal (mkFVar (← getLocalDeclFromUserName `h).fvarId) false)
  run_tac liReflexivity
example (x y : Int) (h : x = y) (k : x = 0) : y = 0 := by
  run_tac withMainContext do
    liRewrite (.setoidInHyp (mkFVar (← getLocalDeclFromUserName `h).fvarId) (← getLocalDeclFromUserName `k).fvarId false)
  run_tac liAssumption
example (a b c : List Nat) : a ++ (b ++ c) = (a ++ b) ++ c := by
  run_tac withMainContext do
    let a := mkFVar (← getFVarId (mkIdent `a)); let b := mkFVar (← getFVarId (mkIdent `b)); let c := mkFVar (← getFVarId (mkIdent `c))
    liRewrite (.setoidGoal (← mkAppM ``Eq.symm #[← mkAppM ``List.append_assoc #[a, b, c]]) false)
  run_tac liReflexivity
example (a b : Nat) : (a + 0) + (b + 0) = a + b := by
  run_tac withMainContext do
    let proof ← Term.elabTerm (← `(term| Nat.add_zero _)) none
    liRewrite (.setoidGoal proof true)
    unless (← instantiateMVars (← getMainTarget)) == (← mkEq (← mkAppM ``HAdd.hAdd #[mkFVar (← getFVarId (mkIdent `a)), mkFVar (← getFVarId (mkIdent `b))]) (← mkAppM ``HAdd.hAdd #[mkFVar (← getFVarId (mkIdent `a)), mkFVar (← getFVarId (mkIdent `b))])) do
      throwError "the repetition must rewrite both holes: {← getMainTarget}"
  run_tac liReflexivity

end RefinedC.Tactics.Tests
