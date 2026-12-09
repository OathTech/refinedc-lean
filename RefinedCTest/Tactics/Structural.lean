import RefinedC.Tactics
import RefinedCTest.Lithium.proof_state_tests

/-!
# The structural counterparts' tests: the sections of the port's test modules whose
examples reach an extension point, with the counterparts registered (the package's root imported). Tests, never
proofs: a failing `example` fails the build.
-/

namespace RefinedC.Tactics.Tests
open Lean Elab Meta Tactic RefinedC.Lithium RefinedC.Lithium.Tests

/-! ## `constructor`/`split` through the quantified inductive: Coq's
`reduce_to_quantified_ind` reduces under the products and `constructor` introduces them; `done`'s `split` arm closes
`∀ x, x = x` so (probed in Coq on `(ty_of_rty (int i32)).ty_has_op_type …`: `split` ok, `intros` not).
The `done` example reaches `fast_done`. -/
example : ∀ x : Nat, x = x := by run_tac liSplit
example : ∀ x : Nat, x = x := by done
def quantifiedEq (n : Nat) : Prop := ∀ x : Nat, x + n = x + n
example : quantifiedEq 2 := by run_tac liConstructor  -- the head unfolded (`whnf`), then under the product

/-! ## The goal-producing counterparts keep the `Entails'` invariant (the `split` example reaches `li_split_ref`) -/
section entails_invariant
open _root_.Iris Iris.BI Iris.ProofMode

example {GF : BundledGFunctors} (P : Nat → IProp GF) (M : LiModal GF) (h : ∀ x, iprop(True) ⊢ P x) :
    iprop(True) ⊢ ‖M‖ iprop(∀ x, P x) := by
  istart
  iintro HT
  run_tac discard <| liNotypeclassesRefine (← mkConstWithFreshMVarLevels ``tac_do_forall)
  run_tac discard <| liIntro `x
  assert_iris_goal
  exact h _

example : (∃ n : Nat, n = 1) → (1 : Nat) = 1 := by
  run_tac liCaseGoal
  intro _ _  -- the fields are left quantified, as Coq's `case` leaves them
  rfl

example : (1 : Nat) = 1 ∧ True := by
  run_tac liSplit
  · rfl
  · trivial

example (h : False) : (1 : Nat) = 2 := by
  run_tac liExfalso
  exact h
end entails_invariant

/-! ## Coq's `split`:
exactly one constructor, found after reduction, applied without evars — an
existential whose witness the goal does not determine is refused (Coq's `split` fails on
`exists y, y = 1`); Coq's `constructor` likewise, the first constructor that applies -/
example (x : Nat) : ∃ y, x = y := by
  assert_fails_with "unable to find an instance for the variable" (run_tac liSplit)
  exact ⟨x, rfl⟩
example : RefinedC.Caesium.is_Some (some 1) := by  -- through the definition's unfolding, the same refusal
  assert_fails_with "unable to find an instance for the variable" (run_tac liSplit)
  exact ⟨1, rfl⟩
example : True ∧ (1 : Nat) = 1 := by
  run_tac liSplit
  · trivial
  · run_tac liSplit  -- `Eq`'s one constructor, its argument determined by the goal
example (a b : Prop) (ha : a) : a ∨ b := by
  assert_fails_with "not an inductive goal with 1 constructor" (run_tac liSplit)
  exact Or.inl ha
example (a b : Prop) (ha : a) : a ∨ b := by
  run_tac liConstructor
  exact ha
example (x : Nat) : ∃ y, x = y := by
  assert_fails_with "No applicable tactic." (run_tac liConstructor)  -- the one constructor refused, the `first` reports
  exact ⟨x, rfl⟩


/-! ## The constructor-count check, and `eexists`'s witness an evar (each case probed in Coq):
`left`/`right` fail on `True` ("Not an inductive goal with 2 constructors") and on `(1 < 2)%Z` (an equality, one constructor; `split` closes it), `left` closes `True ∨ False`,
`split` fails on `A ∨ A`; `eexists` on `∃ y, y = 1` leaves one goal, the witness shelved; `refined_solver fail` fails
on `∃ y : Z, y = y` under `x : Z` (`eexists; go` closes `?y = ?y` by `reflexivity` with the witness unassigned, so
`no_new_unsolved_evars` fails; `split` refuses the dependency; `tac` fails) and closes `∃ y, y = x` (the witness
assigned by `reflexivity`) — the witness goal must not meet `fast_done`'s `eassumption` and take `x`. -/
example : True := by
  run_tac raises "left on True" (fun e => liIsNoMatch e && (liMessageText e.toMessageData).startsWith "left: not an inductive goal with 2 constructors") (liConstructorNth "left" 1)
  run_tac raises "right on True" liIsNoMatch (liConstructorNth "right" 2)
  run_tac liConstructor
example : (1 : Int) < 2 := by
  run_tac raises "left on a strict comparison" (fun e => liIsNoMatch e && (liMessageText e.toMessageData).startsWith "left: not an inductive goal with 2 constructors") (liConstructorNth "left" 1)
  run_tac liSplit
example : True ∨ False := by
  run_tac liConstructorNth "left" 1
  trivial
example (A : Prop) (h : A) : A ∨ A := by
  run_tac raises "split on ∨" liIsNoMatch liSplit
  run_tac liConstructorNth "right" 2
  exact h
example : ∃ y : Nat, y = 1 := by
  run_tac do
    liEexists
    unless (← getUnsolvedGoals).length == 1 do throwError "eexists should leave the one goal `?y = 1`, the witness an evar off the list"
  rfl

/-! ## The new goals of the constructor family β-ι-normalised as
Coq's `apply` builds them (`Clenv.mk_refgoals`, `clenv.ml:782`: `nf_betaiota` on every hole's statement) — in
Coq, `split` on `SimplBoth (1 = 1) True` leaves `b : bool ⊢ 1 = 1 ↔ True`, the field's `if true` reduced, and
`constructor 1`, `apply`, `simple apply`, `refine`, `econstructor` the same; with `safe := b` a variable the `if b`
stays (a reduction, not display). Here on a field under a `bif` on a literal, a `match` on a constructor and a
β-redex, through `split`, `constructor`, `left` and `eexists`; a field on a variable condition stays as it is. -/
structure IfField (P Q : Prop) : Prop where
  field : bif true then P else Q
structure MatchField (P : Nat → Prop) : Prop where
  field : match some 3 with | some n => P n | none => False
structure BetaField (P : Nat → Prop) : Prop where
  field : (fun n => P n) 4
inductive IfSum (P Q : Prop) : Prop where
  | inl (h : bif true then P else Q)
  | inr (h : Q)
structure VarField (b : Bool) (P Q : Prop) : Prop where
  field : bif b then P else Q
/-- The target after the step must be `expected` (syntactically, instantiated). -/
def assertTarget (what : String) (expected : Expr) : TacticM Unit := withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  unless t == expected do throwError "{what}: Coq's new goal is{indentExpr expected}\ngot{indentExpr t}"
example : IfField (1 = 1) False := by
  run_tac liSplit
  run_tac do assertTarget "split on a `bif true` field" (← mkEq (mkNatLit 1) (mkNatLit 1))
  rfl
example : MatchField (fun n => n = 3) := by
  run_tac liConstructor
  run_tac do assertTarget "constructor on a `match some 3` field" (← mkEq (mkNatLit 3) (mkNatLit 3))
  rfl
example : BetaField (fun n => n = 4) := by
  run_tac liSplit
  run_tac do assertTarget "split on a β-redex field" (← mkEq (mkNatLit 4) (mkNatLit 4))
  rfl
example : IfSum (1 = 1) False := by
  run_tac liConstructorNth "left" 1
  run_tac do assertTarget "left on a `bif true` field" (← mkEq (mkNatLit 1) (mkNatLit 1))
  rfl
example : ∃ n : Nat, (bif true then n = 2 else False) := by
  run_tac liEexists
  run_tac withMainContext do
    let t ← instantiateMVars (← getMainTarget)
    unless t.isAppOfArity ``Eq 3 do throwError "eexists: the one goal must be the reduced `?n = 2`; got {t}"
  rfl
example (b : Bool) : VarField b True True := by
  run_tac liSplit
  run_tac withMainContext do
    let t ← instantiateMVars (← getMainTarget)
    unless t.isAppOfArity ``cond 4 do throwError "split on a variable condition: the `bif b` must stay; got {t}"
  cases b <;> trivial
/-! A recursor on an `OfNat` numeral — in Coq `split` on a
field `P ((fix f n := match n with 0 => 0 | S m => f m end) 2)` leaves `0 = 0`; a `liSplit` on the same field
over `Nat.rec` would leave `Nat.rec 0 (fun x ih => ih) 2 = 0` (`reduceRec`'s `toCtorIfLit` reads a raw literal, and its `whnf`
at the device's reducible transparency unfolds neither `OfNat.ofNat` nor `instOfNatNat`), so the literal view is taken
through to the recursor's major (`liBetaIota.recMajorLiteral`), the `casesOn` spelling with it. -/
structure RecField (P : Nat → Prop) : Prop where
  field : P (Nat.rec (motive := fun _ => Nat) 0 (fun _ ih => ih) 2)
structure CasesField (P : Nat → Prop) : Prop where
  field : P (Nat.casesOn (motive := fun _ => Nat) 2 7 (fun _ => 0))
example : RecField (fun n => n = 0) := by
  run_tac liSplit
  run_tac do assertTarget "split on a `Nat.rec … 2` field" (← mkEq (mkNatLit 0) (mkNatLit 0))
  rfl
example : CasesField (fun n => n = 0) := by
  run_tac liSplit
  run_tac do assertTarget "split on a `Nat.casesOn 2 …` field" (← mkEq (mkNatLit 0) (mkNatLit 0))
  rfl
example (x : Int) : ∃ y : Int, y = y := by
  assert_fails_with "no_new_unsolved_evars: new unsolved evars" (run_tac refined_solver (liNoMatch m!"tac: fail"))  -- the `∃` clause's failure, the last arm's
  exact ⟨x, rfl⟩
example (x : Int) : ∃ y : Int, y = x := by run_tac refined_solver (liNoMatch m!"tac: fail")

/-! ## The checked `change` and `repeat` (the `repeat`
example reaches `li_intro_ref`): a `change` of the goal is a conversion the port checks (a propositional rewrite's
result put in place definitionally passes the elaborator and fails the kernel);
`change_no_check` is upstream's — unchecked at the step, the kernel refusing the declaration
(`proof_state_tests`' `change_no_check` section) — so the checked form here is `liChange`; `repeat t` is
Coq's `tclREPEAT0 (tclPROGRESS t)` -/
example (l : List Nat) : l ++ [] = l := by
  assert_fails_with "not definitionally equal" (run_tac do
    let t ← getMainTarget
    let some (_, _, r) := t.eq? | throwError "eq expected"
    liChange (← mkEq r r))  -- `l ++ [] = l` to `l = l`: a theorem, not a conversion — refused
  exact List.append_nil l
example : True := by
  run_tac liRepeat (pure ())  -- a `t` that changes nothing: `progress` fails, `repeat` stops (no loop)
  trivial
example : ∀ n : Nat, 0 + n = n := by
  run_tac liRepeat (discard <| liIntroFresh `H)  -- progress, then none: `repeat` stops with the goal open
  run_tac do unless (← getUnsolvedGoals).length == 1 do throwError "the goal should stay"
  omega

/-! ## `case_eq x` (`liCaseEq`), the bare `clear` (`liClearAll`), and the stubs' tags: a stub's failure is level 0,
swallowed by `try` and passed over by `first`; the escalation is never caught -/
example (b : Bool) (n : Nat) (_h : n = n) : b = b := by
  run_tac liClearAll  -- `_h` and `n` cleared, `b` (in the goal) kept
  run_tac do
    let lctx ← (← getMainGoal).withContext getLCtx
    if (lctx.findFromUserName? `_h).isSome || (lctx.findFromUserName? `n).isSome then throwError "n and _h should be cleared"
    unless (lctx.findFromUserName? `b).isSome do throwError "b should stay"
  run_tac withMainContext do liCaseEq (← getLocalDeclFromUserName `b).toExpr
  run_tac do
    let gs ← getUnsolvedGoals
    unless gs.length == 2 do throwError "two branches expected"
    for g in gs do
      let t ← instantiateMVars (← g.getType)
      unless t.isArrow && t.bindingDomain!.isAppOfArity ``Eq 3 do throwError "the branch should be `b = C → …`: {t}"
  all_goals (intro _; rfl)

/-! ## The case family as Coq's (each case probed in Coq): the branch goals and their hypotheses β-ι-normalised
(`case` on `p : Nat × Nat` reduces the `match` on the pair; `case_eq b` leaves `b = true → 1 = 1`, `b = false → 2 = 2`;
`destruct o` turns `H : match o … = 0` into `H : n = 0`, `H : 0 = 0`); upstream's branch order (`true` before
`false`, `some` before `none`); `case_match` on a constructor-headed scrutinee refused (class 2); `case` on a
function-typed binder refused (class 2); `injection`'s root pre-check (`Some a = None` class 1, `n = 1` class 1),
the `Nat` leaf through the pass (`(n, 1) = (m, 2)` gives `0 = 1 → n = m`, `(n, 1 + n) = (m, S m)` gives `n = m → n = m`,
`(n, n + 1) = (m, S m)` keeps `n + 1 = S m`), the `Prop` component dropped; the `specialize` premise pre-check. -/
example : ∀ p : Nat × Nat, (match p with | (a, _) => a) = p.1 := by
  run_tac liCaseGoal
  run_tac do
    let t ← instantiateMVars (← getMainTarget)
    if (t.find? fun e => e.getAppFn.constName?.any (·.toString.endsWith "match_1")).isSome then
      throwError "the branch goal should have its match reduced: {t}"
  intro a b; rfl
example (b : Bool) : (if b then 1 else 2) = (if b then 1 else 2) := by
  run_tac do
    withMainContext do liCaseEq (← getLocalDeclFromUserName `b).toExpr
    let gs ← getUnsolvedGoals
    let tys ← gs.mapM fun g => do instantiateMVars (← g.getType)
    let [t1, t2] := tys | throwError "two branches expected"
    let bI := mkIdent `b
    unless t1 == (← Tactic.elabTerm (← `($bI = true → (1 : Nat) = 1)) none) do throwError "the first branch should be `b = true → 1 = 1`: {t1}"
    unless t2 == (← Tactic.elabTerm (← `($bI = false → (2 : Nat) = 2)) none) do throwError "the second branch should be `b = false → 2 = 2`: {t2}"
  · intro _; rfl
  · intro _; rfl
example (o : Option Nat) (H : (match o with | some n => n | none => 0) = 0) : True := by
  run_tac do
    let bs ← withMainContext do liDestruct (← getLocalDeclFromUserName `o).fvarId .disj
    let [(g1, _), (g2, _)] := bs | throwError "two branches expected"
    let h1 ← g1.withContext do instantiateMVars (← (← getLocalDeclFromUserName `H).fvarId.getType)
    let h2 ← g2.withContext do instantiateMVars (← (← getLocalDeclFromUserName `H).fvarId.getType)
    unless h1.isAppOfArity ``Eq 3 && (h1.getArg! 1).isFVar do throwError "the `some` branch first, its H `n = 0`: {h1}"
    unless h2.isAppOfArity ``Eq 3 && (h2.getArg! 1).isAppOfArity ``OfNat.ofNat 3 do throwError "the `none` branch second, its H `0 = 0`: {h2}"
  all_goals trivial
/-- The normalisation reaches the hypotheses the step re-created only (in Coq, `destruct o` normalises
the dependent `H` and leaves `H0 : (if true then 7 else 0) ≤ a` as it is). -/
example (a : Nat) (o : Option Nat) (_H0 : (if true = true then 7 else 0) ≤ a)
    (H : (match o with | some n => n | none => 0) = 0) : True := by
  run_tac do
    let bs ← withMainContext do liDestruct (← getLocalDeclFromUserName `o).fvarId .disj
    let [(g1, _), (g2, _)] := bs | throwError "two branches expected"
    for g in [g1, g2] do
      let h0 ← g.withContext do instantiateMVars (← (← getLocalDeclFromUserName `_H0).fvarId.getType)
      unless (h0.getArg! 2).isAppOfArity ``ite 5 do throwError "_H0, untouched by the destruct, keeps its `if`: {h0}"
      let h ← g.withContext do instantiateMVars (← (← getLocalDeclFromUserName `H).fvarId.getType)
      let lhs := if h.isAppOfArity ``Eq 3 then some (h.getArg! 1) else none
      unless lhs.any (fun l => l.isFVar || l.isAppOfArity ``OfNat.ofNat 3) do
        throwError "H, re-created by the destruct, normalised to `n = 0` / `0 = 0`: {h}"
  all_goals trivial
/-- `destruct x eqn:H` abstracts the scrutinee in the hypotheses as in the goal (in Coq, `H : match
o with … end = 0` becomes `H : z = 0` beside `Hd : o = Some z`; the term `f a` alike), a hypothesis without an
occurrence untouched. -/
example (a : Nat) (o : Option Nat) (_H0 : (if true = true then 7 else 0) ≤ a)
    (H : (match o with | some n => n | none => 0) = 0) : (match o with | some n => n | none => 1) = 1 ∨ True := by
  run_tac do
    let bs ← withMainContext do liDestructEqn (mkFVar (← getLocalDeclFromUserName `o).fvarId)
    let [(g1, h1), (g2, _)] := bs | throwError "two branches expected"
    g1.withContext do
      let h ← instantiateMVars (← (← getLocalDeclFromUserName `H).fvarId.getType)
      unless h.isAppOfArity ``Eq 3 && (h.getArg! 1).isFVar do throwError "the `some` branch's H `n = 0`: {h}"
      let eqn ← instantiateMVars (← h1.getType)
      unless eqn.isAppOfArity ``Eq 3 && (eqn.getArg! 1).isFVar && (eqn.getArg! 2).isAppOfArity ``Option.some 2 do
        throwError "the equation `o = some n`: {eqn}"
      let t ← instantiateMVars (← g1.getType)
      unless t.isAppOfArity ``Or 2 && (t.getArg! 0).isAppOfArity ``Eq 3 && ((t.getArg! 0).getArg! 1).isFVar do
        throwError "the target `n = 1 ∨ True`: {t}"
      let h0 ← instantiateMVars (← (← getLocalDeclFromUserName `_H0).fvarId.getType)
      unless (h0.getArg! 2).isAppOfArity ``ite 5 do throwError "_H0, without an occurrence, untouched: {h0}"
    g2.withContext do
      let h ← instantiateMVars (← (← getLocalDeclFromUserName `H).fvarId.getType)
      unless h.isAppOfArity ``Eq 3 && (h.getArg! 1).isAppOfArity ``OfNat.ofNat 3 do throwError "the `none` branch's H `0 = 0`: {h}"
  all_goals (right; trivial)
example (a : Nat) (f : Nat → Option Nat) (H : (match f a with | some n => n | none => 0) = 0) :
    (match f a with | some n => n | none => 1) = 1 ∨ True := by
  run_tac do
    let x ← withMainContext do
      pure (mkApp (mkFVar (← getLocalDeclFromUserName `f).fvarId) (mkFVar (← getLocalDeclFromUserName `a).fvarId))
    let bs ← liDestructEqn x
    let [(g1, h1), (g2, _)] := bs | throwError "two branches expected"
    g1.withContext do
      let h ← instantiateMVars (← (← getLocalDeclFromUserName `H).fvarId.getType)
      unless h.isAppOfArity ``Eq 3 && (h.getArg! 1).isFVar do throwError "H abstracted and reduced to `n = 0`: {h}"
      let eqn ← instantiateMVars (← h1.getType)
      unless eqn.isAppOfArity ``Eq 3 && (eqn.getArg! 1).isApp && (eqn.getArg! 2).isAppOfArity ``Option.some 2 do
        throwError "the equation `f a = some n`: {eqn}"
    g2.withContext do
      let h ← instantiateMVars (← (← getLocalDeclFromUserName `H).fvarId.getType)
      unless h.isAppOfArity ``Eq 3 && (h.getArg! 1).isAppOfArity ``OfNat.ofNat 3 do throwError "the `none` branch's H `0 = 0`: {h}"
  all_goals (right; trivial)
/-- An argument that is neither `decide P` nor an `ite`/`dite` on one
— the registration ledger's inert `True` — is class 1 (Coq's `destruct dec` on a term of no inductive type),
never a `getArg!` panic that goes on (`panic!` returns `default`: a fail-open path). -/
example : True := by
  run_tac raises "destruct_decide on `True`" liIsNoMatch (discard <| liDestructDecide (mkConst ``True))
  trivial
/-- `destruct_decide`: the dependents normalised in place, a hypothesis without an occurrence — before or after them —
untouched (in Coq, `case_decide` leaves `H0` and `H1 : (if true then 1 else 0) ≤ a` standing). -/
example (a b : Nat) (_H0 : (if true = true then 7 else 0) ≤ a) (_H : (if a ≤ b then 1 else 0) ≤ a)
    (_H1 : (if true = true then 1 else 0) ≤ a) : True := by
  run_tac do
    let e ← withMainContext do
      let t ← instantiateMVars (← (← getLocalDeclFromUserName `_H).fvarId.getType)
      pure (t.getArg! 2)
    let (g1, _, g2, _) ← liDestructDecide e
    for g in [g1, g2] do
      g.withContext do
        let h ← instantiateMVars (← (← getLocalDeclFromUserName `_H).fvarId.getType)
        unless (h.getArg! 2).isAppOfArity ``OfNat.ofNat 3 do throwError "_H, the dependent, normalised to `1 ≤ a` / `0 ≤ a`: {h}"
        for n in [`_H0, `_H1] do
          let h' ← instantiateMVars (← (← getLocalDeclFromUserName n).fvarId.getType)
          unless (h'.getArg! 2).isAppOfArity ``ite 5 do throwError "{n}, without an occurrence, untouched: {h'}"
  all_goals trivial
/-- No ζ, no δ: a let-bound variable of the context and a `let` of the target stay folded under the normalisation
(Coq's `betaiota` flags; the typing goals' `LET_ID` lets are unfolded by `liUnfoldLetGoal` alone). -/
example (o : Option Nat) (H : (match o with | some n => n | none => 0) = 0) :
    let F : Nat → Nat := fun x => x + 1; (match o with | some _ => F 0 | none => F 0) = 1 := by
  intro F
  run_tac do
    let bs ← withMainContext do liDestruct (← getLocalDeclFromUserName `o).fvarId .disj
    let [(g1, _), (g2, _)] := bs | throwError "two branches expected"
    for g in [g1, g2] do
      let t ← g.withContext do instantiateMVars (← g.getType)
      let fI := mkIdent `F
      unless t == (← g.withContext do Tactic.elabTerm (← `($fI 0 = 1)) none) do throwError "the let-bound `F` stays folded: {t}"
      let h ← g.withContext do instantiateMVars (← (← getLocalDeclFromUserName `H).fvarId.getType)
      unless h.isAppOfArity ``Eq 3 do throwError "H normalised: {h}"
  all_goals rfl
example : (match some 1 with | some n => n | none => 0) = 1 := by
  run_tac raises "case_match on a constructor-headed scrutinee" liIsUnsupported (liTry case_match)
  rfl
example : ∀ _f : Nat → Nat, True := by
  run_tac raises "case on a function-typed binder" liIsUnsupported (liTry liCaseGoal)
  intro _; trivial
example (n m : Nat) (H : (n, 1) = (m, 2)) : False := by
  run_tac do
    discard <| withMainContext do liInjection (← getLocalDeclFromUserName `H).fvarId
    let t ← instantiateMVars (← getMainTarget)
    let nI := mkIdent `n; let mI := mkIdent `m
    unless t == (← Tactic.elabTerm (← `((0 : Nat) = 1 → $nI = $mI → False)) none) do throwError "c12: `0 = 1 → n = m → False` expected: {t}"
  intro h; cases h
example (a : Nat) (H : some a = none) : False := by
  run_tac raises "injection on a discriminable root" (fun e => liIsNoMatch e && (liMessageText e.toMessageData).startsWith "injection: Nothing to inject") (withMainContext do discard <| liInjection (← getLocalDeclFromUserName `H).fvarId)
  cases H
example (n : Nat) (_H : n = 1) : True := by
  run_tac raises "injection with no constructor pair" (fun e => liIsNoMatch e && (liMessageText e.toMessageData).startsWith "injection: Nothing to inject") (withMainContext do discard <| liInjection (← getLocalDeclFromUserName `_H).fvarId)
  trivial
example (n m : Nat) (H : (n, 1 + n) = (m, Nat.succ m)) : n = m := by
  run_tac do
    discard <| withMainContext do liInjection (← getLocalDeclFromUserName `H).fvarId
    let t ← instantiateMVars (← getMainTarget)
    let nI := mkIdent `n; let mI := mkIdent `m
    unless t == (← Tactic.elabTerm (← `($nI = $mI → $nI = $mI → $nI = $mI)) none) do throwError "inj-open: `n = m → n = m → n = m` expected: {t}"
  intro h _; exact h
example (n m : Nat) (H : (n, n + 1) = (m, Nat.succ m)) : n = m := by
  run_tac do
    discard <| withMainContext do liInjection (← getLocalDeclFromUserName `H).fvarId
    let t ← instantiateMVars (← getMainTarget)
    let nI := mkIdent `n; let mI := mkIdent `m
    unless t == (← Tactic.elabTerm (← `($nI + 1 = Nat.succ $mI → $nI = $mI → $nI = $mI)) none) do throwError "inj-open2: `n + 1 = succ m → n = m → n = m` expected: {t}"
  intro _ h; exact h
inductive Boxed (P : Prop) where
  | mk (n : Nat) (p : P)
/-- On a `Nat` root the pass's view decides — `n + 1 = S m` and `n + 1 + 1 = S
(S m)` fail "Nothing to inject." (class 1) as Coq's, `1 + n = S m` yields `n = m` through the device, no class-3 abort;
a derived equation whose sides convert is dropped (`(n, 1) = (n, 2)` leaves `0 = 1` alone), none left is Coq's "No
information can be deduced …" (class 1), a leaf's sides go through the `simpl` counterpart (`(n, 2 + 3) = (m, k)` leaves
`5 = k`). -/
example (n m : Nat) (_H : n + 1 = Nat.succ m) : True := by
  run_tac raises "f1a: n + 1 = S m" (fun e => liIsNoMatch e && (liMessageText e.toMessageData).startsWith "injection: Nothing to inject") (withMainContext do discard <| liInjection (← getLocalDeclFromUserName `_H).fvarId)
  trivial
example (n m : Nat) (_H : n + 1 + 1 = Nat.succ (Nat.succ m)) : True := by
  run_tac raises "f1c: n + 1 + 1 = S (S m)" (fun e => liIsNoMatch e && (liMessageText e.toMessageData).startsWith "injection: Nothing to inject") (withMainContext do discard <| liInjection (← getLocalDeclFromUserName `_H).fvarId)
  trivial
example (n m : Nat) (H : 1 + n = Nat.succ m) : n = m := by
  run_tac do
    discard <| withMainContext do liInjection (← getLocalDeclFromUserName `H).fvarId
    let t ← instantiateMVars (← getMainTarget)
    let nI := mkIdent `n; let mI := mkIdent `m
    unless t == (← Tactic.elabTerm (← `($nI = $mI → $nI = $mI)) none) do throwError "f1b: `n = m → n = m` expected: {t}"
  intro h; exact h
example (n : Nat) (H : (n, 1) = (n, 2)) : False := by
  run_tac do
    discard <| withMainContext do liInjection (← getLocalDeclFromUserName `H).fvarId
    let t ← instantiateMVars (← getMainTarget)
    unless t == (← Tactic.elabTerm (← `((0 : Nat) = 1 → False)) none) do throwError "f5a: `0 = 1 → False` expected (the convertible `n = n` dropped): {t}"
  intro h; cases h
example (n : Nat) (_H : (n, 1) = (n, 1)) : True := by
  run_tac raises "f5b: (n, 1) = (n, 1)" (fun e => liIsNoMatch e && (liMessageText e.toMessageData).startsWith "injection: No information can be deduced") (withMainContext do discard <| liInjection (← getLocalDeclFromUserName `_H).fvarId)
  trivial
example (n m k : Nat) (H : (n, 2 + 3) = (m, k)) : n = m := by
  run_tac do
    discard <| withMainContext do liInjection (← getLocalDeclFromUserName `H).fvarId
    let t ← instantiateMVars (← getMainTarget)
    let nI := mkIdent `n; let mI := mkIdent `m; let kI := mkIdent `k
    unless t == (← Tactic.elabTerm (← `((5 : Nat) = $kI → $nI = $mI → $nI = $mI)) none) do throwError "f5c: `5 = k → n = m → n = m` expected (the leaf through simpl): {t}"
  intro _ h; exact h
/-- `nf_betaiota` does no δ — `destruct o` leaves `if decide (Some n = None) then 1 else 0`
stuck in the branch (the `ite` rule reduces only the `Bool`-equality spelling on literals, or an instance `whnfCore`
brings to `isTrue`/`isFalse`). -/
example (o : Option Nat) (H : (if o = none then 1 else 0) = 0) : True := by
  run_tac do
    let bs ← withMainContext do liDestruct (← getLocalDeclFromUserName `o).fvarId .disj
    let [(g1, _), (g2, _)] := bs | throwError "two branches expected"
    for g in [g1, g2] do
      g.withContext do
        let h ← instantiateMVars (← (← getLocalDeclFromUserName `H).fvarId.getType)
        unless (h.getArg! 1).isAppOfArity ``ite 5 do throwError "the `if` on `decide (some n = none)` should stay under βι: {h}"
  all_goals trivial
example (n m : Nat) (P : Prop) (p q : P) (H : Boxed.mk n p = Boxed.mk m q) : n = m := by
  run_tac do
    discard <| withMainContext do liInjection (← getLocalDeclFromUserName `H).fvarId
    let t ← instantiateMVars (← getMainTarget)
    let nI := mkIdent `n; let mI := mkIdent `m
    unless t == (← Tactic.elabTerm (← `($nI = $mI → $nI = $mI)) none) do throwError "inj-prop: `n = m → n = m` expected (the proof component dropped): {t}"
  intro h; exact h
example (P Q : Prop) (_H : P → Q) (_H0 : Q) : True := by
  run_tac raises "specialize's premise pre-check" liIsNoMatch (withMainContext do discard <| liSpecialize (← getLocalDeclFromUserName `_H).fvarId (← getLocalDeclFromUserName `_H0).toExpr)
  trivial
example (P Q : Prop) (H : P → Q) (H0 : P) : Q := by
  run_tac withMainContext do discard <| liSpecialize (← getLocalDeclFromUserName `H).fvarId (← getLocalDeclFromUserName `H0).toExpr
  assumption

/-! ## The case family's placements as Coq's (probed in Coq against upstream's stdpp):
`destruct Hx as [n Hn]` and `destruct p as [x y]` put the fields at the hypothesis's or variable's place and the
dependents, re-created, in theirs (P5–P7: Coq `a, H0, n, Hn, H1, H2`; `a, x, y, H0, H, H1`; `a, H0, H3, H4, H1, H2`);
`destruct o eqn:H` — `case_match` on a variable or a term — and `case_decide` put the new hypotheses before the first
hypothesis mentioning the term and move that one and every later one after them (P1–P3: Coq `a, o, H0, n, Hd, H, H1,
H2`; `a, f, H0, n, H3, H, H1, H2`; `a, H0, H5, H, H1, H2`); `case_bool_decide` leaves `H` last (P4: Coq `a, H0, H, H1,
H2, H5`). The host's names: the fields `val`, `w`/`h`, `fst`/`snd`, `left`/`right`, the case hypothesis `H`. -/
section place
/-- The context's hypothesis names in order, macro scopes erased (the host's `val✝` reads `val`). -/
def ctxNames : TacticM (List Name) := withMainContext do
  return (← getLCtx).foldl (init := []) fun acc d => if d.isImplementationDetail then acc else acc ++ [d.userName.eraseMacroScopes]
def namesAre (tag : String) (expected : List Name) : TacticM Unit := do
  let ns ← ctxNames
  unless ns == expected do throwError "{tag}: the context should be {expected}, is {ns}"
/-- On the branch goals of a split, each checked in turn (the goal list restored). -/
def onBranches (tag : String) (expected : List (List Name)) : TacticM Unit := do
  let gs ← getUnsolvedGoals
  unless gs.length == expected.length do throwError "{tag}: {expected.length} branches expected, {gs.length} left"
  for (g, ex) in gs.zip expected do
    setGoals [g]; namesAre tag ex
  setGoals gs
-- P1: `case_match` on the variable `o` (Coq's `destruct o eqn:Hd`)
example (a : Nat) (o : Option Nat) (_H0 : a = a) (_H : (match o with | some n => n | none => 0) = 0) (_H1 : a < 7)
    (_H2 : match o with | some _ => True | none => False) : True := by
  run_tac do
    case_match
    onBranches "P1" [[`a, `o, `_H0, `val, `H, `_H, `_H1, `_H2], [`a, `o, `_H0, `H, `_H, `_H1, `_H2]]
  all_goals trivial
-- P2: `case_match` on the term `f a`
example (a : Nat) (f : Nat → Option Nat) (_H0 : a = a) (_H : (match f a with | some n => n | none => 0) = 0) (_H1 : a < 7)
    (_H2 : match f a with | some _ => True | none => False) : True := by
  run_tac do
    case_match
    onBranches "P2" [[`a, `f, `_H0, `val, `H, `_H, `_H1, `_H2], [`a, `f, `_H0, `H, `_H, `_H1, `_H2]]
  all_goals trivial
-- cm1–cm4: a `match` on a bound variable under a hypothesis's `∀` is no
-- occurrence for `case_match` — Ltac's `context` binds `?x` to a closed term only — so the search passes it over
example (_H : ∀ n : Option Nat, match n with | some _ => True | none => True) : True := by  -- cm1/cm4: the only occurrence: level 0
  run_tac do
    raises "cm1: case_match on a match under a binder" liIsNoMatch case_match
    let some _ ← liCaseSplitFind .anyMatch | pure ()
    throwError "cm1: the search should find no occurrence"
  trivial
example (_H : ∀ n : Option Nat, match n with | some _ => True | none => True) (m : Option Nat) :
    match m with | some _ => True | none => True := by  -- cm2: the closed occurrence in the goal
  run_tac do
    case_match
    onBranches "cm2" [[`_H, `m, `val, `H], [`_H, `m, `H]]
  all_goals trivial
example (b : Bool) (_H1 : if b = true then True else True) (_H2 : ∀ n : Option Nat, match n with | some _ => True | none => True) :
    True := by  -- cm3: the newest hypothesis has the binder's match, the older the closed `if b`: `destruct b`
  run_tac do
    case_match
    onBranches "cm3" [[`b, `H, `_H1, `_H2], [`b, `H, `_H1, `_H2]]
  all_goals trivial
-- P3: `case_decide` — `H` before the first hypothesis mentioning `decide (a = 1)`
example (a : Nat) (_H0 : a = a) (_H : (if a = 1 then 1 else 0) = 0) (_H1 : a < 7) (_H2 : if a = 1 then True else False) :
    True := by
  run_tac do
    case_decide
    onBranches "P3" [[`a, `_H0, `H, `_H, `_H1, `_H2], [`a, `_H0, `H, `_H, `_H1, `_H2]]
    -- both `if decide (a = 1)` reduced in each branch, as Coq's `destruct (decide P)` abstracts every
    -- occurrence of the term — `H : 1 = 0`, `H2 : True` in the `a = 1` branch
    let some g1 := (← getUnsolvedGoals).head? | throwError "P3: no branch"
    g1.withContext do
      let h ← instantiateMVars (← (← getLocalDeclFromUserName `_H).fvarId.getType)
      unless h.isAppOfArity ``Eq 3 && (h.getArg! 1).nat? == some 1 do
        throwError "P3: `_H` should read `1 = 0` in the `a = 1` branch (Coq's `H : 1 = 0`): {h}"
      let h2 ← instantiateMVars (← (← getLocalDeclFromUserName `_H2).fvarId.getType)
      unless h2.isConstOf ``True do throwError "P3: `_H2` should read `True` in the `a = 1` branch: {h2}"
  all_goals trivial
-- P4: `case_bool_decide` — `H` last, as Coq's
example (a : Nat) (_H0 : a = a) (_H : (bif decide (a = 1) then 1 else 0) = 0) (_H1 : a < 7) (_H2 : decide (a = 1) = true) :
    True := by
  run_tac do
    case_bool_decide
    onBranches "P4" [[`a, `_H0, `_H, `_H1, `_H2, `H], [`a, `_H0, `_H, `_H1, `_H2, `H]]
  all_goals trivial
-- P5: `destruct Hx as [n Hn]` on a hypothesis — the fields at its place
example (a : Nat) (_H0 : a = a) (_Hx : ∃ n, a = n) (_H1 : a < 7) (_H2 : a = a) : True := by
  run_tac do
    discard <| withMainContext do liDestruct (← getLocalDeclFromUserName `_Hx).fvarId .pair
    onBranches "P5" [[`a, `_H0, `w, `h, `_H1, `_H2]]
  trivial
-- P6: `destruct p as [x y]` on a variable — the fields at its place, the dependent `H` re-created in its place
example (a : Nat) (p : Nat × Nat) (_H0 : a = a) (_H : p.1 = 0) (_H1 : a < 7) : True := by
  run_tac do
    discard <| withMainContext do liDestruct (← getLocalDeclFromUserName `p).fvarId .pair
    onBranches "P6" [[`a, `fst, `snd, `_H0, `_H, `_H1]]
  trivial
-- P7: `destruct Hx as [H3 H4]` with a later hypothesis depending on `Hx`
example (a : Nat) (_H0 : a = a) (_Hx : a = 1 ∧ a < 7) (_H1 : a < 7) (_H2 : _Hx.1 = _Hx.1) : True := by
  run_tac do
    discard <| withMainContext do liDestruct (← getLocalDeclFromUserName `_Hx).fvarId .pair
    onBranches "P7" [[`a, `_H0, `left, `right, `_H1, `_H2]]
  trivial
-- P8: `destruct (f n)` on a term — the fields before the first hypothesis
-- mentioning the term, that one and every later one after them, the non-mentioning `K` between them where it was:
-- Coq's `f, n, n0, l, H1, K, H2` and `f, n, H1, K, H2`
example (f : Nat → List Nat) (n : Nat) (_H1 : (f n).length = 1) (_K : n = n) (_H2 : f n ≠ []) : True := by
  run_tac do
    discard <| withMainContext do
      liDestructTerm (mkApp (mkFVar (← getLocalDeclFromUserName `f).fvarId) (mkFVar (← getLocalDeclFromUserName `n).fvarId)) .pair
    onBranches "P8" [[`f, `n, `_H1, `_K, `_H2], [`f, `n, `head, `tail, `_H1, `_K, `_H2]]
  all_goals trivial
end place

/-! ## `case_match` on an `if` scrutinee (probed in Coq against upstream's stdpp): `case_match` whose selected scrutinee
is itself an `if` on a decided condition — Coq takes the outer match and `destruct`s the scrutinee with an equation,
casing on the option: CM1 `a, n, H0 : (if decide (a = 1) then Some 1 else None) = Some n, H : n = 0` (and the `None`
branch); CM2 the `bool` `if` (`bif`, the host's `cond`); CM3 the typing's spelling `if b = true then …`. The search's
result carries the route (`LiCaseSplitFound.scrutinee`), so the front runs `liDestructEqn` on the scrutinee and never
`destruct_decide` on its condition (the route is not read off the scrutinee's shape). -/
section case_match_route
/-- After `case_match`: two branches in the option's order, each with the equation `H : <the if> = some n`/`= none` and
the dependent `_H` normalised (`n = 0`, `0 = 0`); no hypothesis on the condition. -/
def casesOnOption (tag : String) : TacticM Unit := do
  let gs ← getUnsolvedGoals
  unless gs.length == 2 do throwError "{tag}: the option's two branches expected, {gs.length} left"
  for (g, ctor) in gs.zip [``Option.some, ``Option.none] do
    g.withContext do
      let eqn ← instantiateMVars (← (← getLocalDeclFromUserName `H).fvarId.getType)
      unless eqn.isAppOfArity ``Eq 3 && (eqn.getArg! 2).consumeMData.isAppOf ctor do
        throwError "{tag}: the equation `H : … = {ctor}` expected (the scrutinee destructed, Coq's): {eqn}"
      unless (eqn.getArg! 1).consumeMData.isAppOf ``ite || (eqn.getArg! 1).consumeMData.isAppOf ``cond do
        throwError "{tag}: the equation's left side should be the `if` scrutinee: {eqn}"
      let h ← instantiateMVars (← (← getLocalDeclFromUserName `_H).fvarId.getType)
      let lhs := (h.getArg! 1).consumeMData
      unless h.isAppOfArity ``Eq 3 && (lhs.isFVar || lhs.isAppOfArity ``OfNat.ofNat 3) do
        throwError "{tag}: the dependent `_H` normalised to `n = 0`/`0 = 0`: {h}"
-- CM1: the scrutinee `if decide (a = 1) then some 1 else none`
example (a : Nat) (_H : (match (if a = 1 then some 1 else none) with | some n => n | none => 0) = 0) : True := by
  run_tac do
    case_match
    casesOnOption "CM1"
  all_goals trivial
-- CM2: the `bool` `if` (the host's `cond`)
example (b : Bool) (_H : (match (bif b then some 1 else none) with | some n => n | none => 0) = 0) : True := by
  run_tac do
    case_match
    casesOnOption "CM2"
  all_goals trivial
-- CM3: the typing's spelling of `if b then …`, `ite (b = true)`
example (b : Bool) (_H : (match (if b = true then some 1 else none) with | some n => n | none => 0) = 0) : True := by
  run_tac do
    case_match
    casesOnOption "CM3"
  all_goals trivial
end case_match_route

/-! ## `case_decide` with an occurrence of the decided condition under a binder (probed in Coq against upstream's
stdpp). Coq's `case_decide as H5` on Q5 (`H1 : ∀ b : bool, (if decide (a = 1) then b else b) =
b` among the hypotheses) abstracts every occurrence, the one under the binder included (`H1 : ∀ b, b = b`); the host's
`rewrite` cannot abstract it (the occurrence carries the bound variable), so the site raises class 2 — the congruence
rewrite would be its realisation — rather than failing class 1, which `solve_goal`'s `repeat` would silently absorb,
restoring the state. Q5b, the same without the binder hypothesis, matches Coq: `H : 1 = 0`, `H2 : 2 = 3`, the goal `True` in the
`a = 1` branch (the nested `if` of the `else` branch rewritten in turn in the other). -/
section decide_residue
example (a : Nat) (_H0 : a = a) (_H : (if a = 1 then 1 else 0) = 0) (_H1 : ∀ b : Bool, (if a = 1 then b else b) = b)
    (_H2 : (if a = 1 then 2 else 3) = 3) : True := by
  run_tac raises "the occurrence under the binder is not rewritten: class 2" liIsUnsupported case_decide
  trivial
example (a : Nat) (_H0 : a = a) (_H : (if a = 1 then 1 else 0) = 0) (_H2 : (if a = 1 then 2 else 3) = 3) :
    if a = 1 then True else (if a = 1 then False else True) := by
  run_tac do
    case_decide
    let gs ← getUnsolvedGoals
    unless gs.length == 2 do throwError "two branches expected"
    for (g, (v, w)) in gs.zip [(1, 2), (0, 3)] do
      g.withContext do
        unless (← instantiateMVars (← g.getType)).consumeMData.isConstOf ``True do
          throwError "the goal should be `True` in both branches (the nested `if` rewritten too): {← g.getType}"
        let h ← instantiateMVars (← (← getLocalDeclFromUserName `_H).fvarId.getType)
        unless h.isAppOfArity ``Eq 3 && (h.getArg! 1).consumeMData.nat? == some v do throwError "`_H : {v} = 0` expected: {h}"
        let h2 ← instantiateMVars (← (← getLocalDeclFromUserName `_H2).fvarId.getType)
        unless h2.isAppOfArity ``Eq 3 && (h2.getArg! 1).consumeMData.nat? == some w do throwError "`_H2 : {w} = 3` expected: {h2}"
  all_goals trivial
end decide_residue

/-! ## `f_equal` (used by `loc_eq.v`'s port): the argument subgoals in order, the trivial ones closed by
`eq_refl` alone (an assumption does not close one, as upstream's per-argument `try apply eq_refl` does not), a goal of
another shape left as it is, different heads refused -/
example (a b : Nat) (h : a = b) : a + 1 = b + 1 := by
  run_tac liFEqual
  exact h
example (a b c : Nat) (h : a = b) : (a, c) = (b, c) := by
  run_tac do
    liFEqual
    unless (← getUnsolvedGoals).length == 1 do throwError "the one differing argument's subgoal alone: {(← getUnsolvedGoals).length}"
  exact h
example (a b : Nat) (h : a = b) : Nat.succ a = Nat.succ b := by
  run_tac do
    liFEqual
    -- `h` in the context does not close the subgoal (upstream's `eq_refl`, not `assumption`)
    unless (← getUnsolvedGoals).length == 1 do throwError "the subgoal stays open"
  exact h
example (a b : Nat) (h : a = b) : a = b := by
  run_tac do
    liFEqual  -- no applications: left as it is
    unless (← getUnsolvedGoals).length == 1 do throwError "a non-application equality is left as it is"
  exact h
example (_a : Nat) : True := by
  run_tac do
    liFEqual  -- not an equality: left as it is
    unless (← getUnsolvedGoals).length == 1 do throwError "a non-equality is left as it is"
  trivial
example (a b : Nat) (h : Nat.succ a = Nat.pred b) : Nat.succ a = Nat.pred b := by
  run_tac do
    match ← tryCatch (do liFEqual; pure (none : Option Exception)) (fun e => pure (some e)) with
    | some e => unless liIsUnsupported e do throwError "different heads refuse as class 2, got {e.toMessageData}"
    | none => throwError "different heads must refuse"
  exact h

/-! ## `clear H` with Coq's evar restriction (the shape probed in Coq) — Coq's `clear H` restricts an undefined evar whose context carries `H` (`H cannot
be used`), fails at level 0 when the evar's type mentions `H`, and `try` absorbs that; the host's `clear` refuses the
first case outright (the may-dependency, `MetavarContext.lean:707–712`), which `use_permute`'s `LET_GOAL` meets at
`liShow` -/
/-- Closed shared syntax contributes no occurrences; distinct appearances of
one metavariable application still contribute both ordered argument instances. -/
example : True := by
  run_tac do
    let nat := mkConst ``Nat
    let f ← mkFreshExprMVar (← mkArrow nat nat)
    let x ← mkFreshExprMVar nat
    let mut closed := mkNatLit 0
    for _ in [:20] do
      closed := mkApp2 (mkConst ``Nat.add) closed closed
    let applied := mkApp f x
    let expression := mkApp2 (mkConst ``Nat.add) applied
      (mkApp2 (mkConst ``Nat.add) closed applied)
    let actual ← RefinedC.Tactics.liMVarOccurrences expression
    let expected := #[(f.mvarId!, #[x]), (x.mvarId!, #[]),
      (f.mvarId!, #[x]), (x.mvarId!, #[])]
    unless actual == expected do
      throwError "clear: closed-subtree shortcut changed occurrence order or multiplicity"
  trivial

section clear_hyp

/-- The restriction: the witness `?w` of `∃ n, P n`, created under the let `H`, carries `H` in its context; `clear H` on
the goal `P ?w` succeeds, the goal list's `?w` replaced by its restriction (no `H` in its context), the old `?w`
defined as it, `H` gone from the goal's context. -/
example (P : Nat → Prop) (HP : ∀ n, P n) : ∃ n : Nat, P n := by
  let H := 1
  refine ⟨?w, ?h⟩
  run_tac do
    let gs ← getGoals
    let some w ← gs.findM? (fun g => do return (← instantiateMVars (← g.getType)).isConstOf ``Nat) | throwError "no witness goal"
    let some hg ← gs.findM? (fun g => return g != w) | throwError "no main goal"
    setGoals [hg, w]
    let hfv ← hg.withContext do return (← getLocalDeclFromUserName `H).fvarId
    unless ← hg.withContext (exprDependsOn (← hg.getType) hfv) do throwError "the target should depend on H through the witness"
    liClear hfv
    let [hg', w'] ← getGoals | throwError "two goals expected after the clear, got {(← getGoals).length}"
    if ← hg'.withContext (return (← getLCtx).contains hfv) then throwError "H should be cleared from the goal"
    if ← w'.withContext (return (← getLCtx).contains hfv) then throwError "the witness should be restricted"
    unless (← instantiateMVars (mkMVar w)) == mkMVar w' do throwError "the old witness should be defined as the restricted one"
  exact HP _
  exact 0

/-- The level-0 failure: an evar whose type mentions `H` (Coq's `EvarTypingBreak`) — class 1, absorbed by `try`, the
context unchanged. -/
example (P : Nat → Prop) (_HP : ∀ n, P n) : True := by
  let H := 1
  run_tac withMainContext do
    let hfv := (← getLocalDeclFromUserName `H).fvarId
    let pH := mkApp (← getLocalDeclFromUserName `P).toExpr (mkFVar hfv)
    let e ← mkFreshExprMVar pH
    let t ← mkArrow (← mkEq e e) (mkConst ``True)
    let g' ← mkFreshExprSyntheticOpaqueMVar t
    (← getMainGoal).assign (mkApp g' (← mkEqRefl e))
    replaceMainGoal [g'.mvarId!]
    raises "clear H with the evar's type mentioning H" (fun ex => liIsNoMatch ex && (liMessageText ex.toMessageData).startsWith "clear: cannot remove") (liClear hfv)
    liTry (liClear hfv)
    unless ← (← getMainGoal).withContext (return (← getLCtx).contains hfv) do throwError "H should stay"
    e.mvarId!.assign (mkApp (← getLocalDeclFromUserName `_HP).toExpr (mkFVar hfv))
  intro _; trivial

/-- The syntactic dependence: a hypothesis mentioning `H` — the host's "variable … depends on" through `liHost .clear`,
class 1 (Coq's "H is used in hypothesis …"). -/
example : True := by
  let H := 1
  have e : H = H := rfl
  run_tac withMainContext do
    let hfv := (← getLocalDeclFromUserName `H).fvarId
    raises "clear H with a dependent hypothesis" (fun ex => liIsNoMatch ex && (liMessageText ex.toMessageData).startsWith "clear:") (liClear hfv)
  trivial

/-- The witness applied to the hypothesis — `elimMVarDeps`'s shape after
`revert h; intro h'`, Coq's evar with a non-identity instance (`?n@{h:=h'}`) — the binder whose argument mentions `h'`
dropped as Coq drops the entry (`?n … (h cannot be used)`), the host's `clear` then succeeding on the unapplied
restriction, not a class 1 "target depends on 'h''". -/
example (P : Nat → Prop) (_h : True) (HP : ∀ n, P n) : ∃ n : Nat, P n := by
  run_tac liEexists  -- the witness an evar off the goal list, created under `_h`
  revert _h
  intro h'
  run_tac withMainContext do
    let hfv := (← getLocalDeclFromUserName `h').fvarId
    let t ← instantiateMVars (← getMainTarget)
    unless t.appArg!.isApp && t.appArg!.getAppFn.isMVar && t.appArg!.appArg! == mkFVar hfv do
      throwError "the witness should be applied to h': {t}"
    liClear hfv
    let t ← instantiateMVars (← getMainTarget)
    unless t.appArg!.isMVar do throwError "the witness should be the restricted, unapplied metavariable: {t}"
    if ← (← getMainGoal).withContext (return (← getLCtx).contains hfv) then throwError "h' should be cleared"
  exact HP 0

/-- Coq's `specialize (Q I)` on a context hypothesis a witness carries runs the
same restriction (`clear_for_replacing`): the old `Q` replaced, one `Q : True` in the context, the witness restricted —
where a `tryClear` would keep the old `Q : True → True` silently (the context `[P, Q, _HP, Q]`; the binder is
`_Q` here, referenced by name only). -/
example (P : Nat → Prop) (_Q : True → True) (_HP : ∀ n, P n) : ∃ n : Nat, P n := by
  run_tac liEexists
  run_tac withMainContext do
    let q := (← getLocalDeclFromUserName `_Q).fvarId
    discard <| liSpecialize q (mkConst ``True.intro)
    let g ← getMainGoal
    g.withContext do
      let qs := (← getLCtx).foldl (init := #[]) fun acc d => if d.userName == `_Q then acc.push d else acc
      unless qs.size == 1 do throwError "one Q expected, got {qs.size}"
      unless (← instantiateMVars qs[0]!.type).isConstOf ``True do throwError "the new Q should be `True`"
      let t ← instantiateMVars (← g.getType)
      let f := t.appArg!.getAppFn
      unless f.isMVar do throwError "no witness in {t}"
      if (← f.mvarId!.getDecl).lctx.contains q then throwError "the witness should be restricted"
  exact _HP 0

end clear_hyp

/-! ## Let-value unfolding preserves dependent local declarations. -/

universe u

example {α : Sort u} (x : α) : let y := LET_ID x; y = x → y = x := by
  intro y h
  run_tac withMainContext do
    let old := (← getLocalDeclFromUserName `y).fvarId
    let fresh ← liUnfoldInLet old ``LET_ID
    withMainContext do
      let some value := (← fresh.getDecl).value? | throwError "unfold lost the let value"
      unless value == mkFVar (← getLocalDeclFromUserName `x).fvarId do
        throwError "unfold did not expose the bound value"
      let dep ← getLocalDeclFromUserName `h
      unless dep.type.containsFVar fresh && !dep.type.containsFVar old do
        throwError "unfold did not rebuild the dependent hypothesis"
  exact h

example (P : Prop) (h : P) : P := by
  let continuation := LET_ID (fun Q : Prop => Q)
  change continuation P
  run_tac withMainContext do
    let old := (← getLocalDeclFromUserName `continuation).fvarId
    let fresh ← liUnfoldInLet old ``LET_ID
    -- Repeating an absent unfolding leaves the binding unchanged.
    let same ← liUnfoldInLet fresh ``LET_ID
    unless same == fresh do throwError "absent unfolding replaced the binding"
  exact h

-- Dependent lets may type later values using the definition of the binding.
-- Abstracting T into an arbitrary type would make `y : T := x` ill-typed.
example {α : Type u} (x : α) : True := by
  let T := LET_ID α
  let y : T := x
  run_tac withMainContext do
    discard <| liUnfoldInLet (← getLocalDeclFromUserName `T).fvarId ``LET_ID
  trivial

-- The goal itself can use the definition, even without a dependent local let.
example : let T := LET_ID Nat; ∀ n : T, @Eq T n (0 : Nat) → True := by
  intro T
  run_tac withMainContext do
    discard <| liUnfoldInLet (← getLocalDeclFromUserName `T).fvarId ``LET_ID
  intro n h
  trivial

@[irreducible] private def letUnfoldOpaque (n : Nat) : Nat := n

-- An unused binding may contain an unresolved witness behind an explicitly
-- unfolded opaque definition. Keep the original whole-target conversion check:
-- testing only the values would refuse this valid unfolding at default transparency.
example : True := by
  run_tac withMainContext do
    let witness ← mkFreshExprMVar (mkConst ``Nat) (kind := .syntheticOpaque)
    let value ← mkAppM ``letUnfoldOpaque #[witness]
    let g ← (← getMainGoal).define `unused (mkConst ``Nat) value
    let (h, g) ← g.intro1P
    setGoals [g]
    discard <| liUnfoldInLet h ``letUnfoldOpaque
    if ← witness.mvarId!.isAssigned then
      throwError "unfold assigned the unresolved witness"
    witness.mvarId!.assign (mkNatLit 5)
  trivial

private def letUnfoldCountdown (wf : WellFounded (fun a b : Nat => a < b)) (n : Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => letUnfoldCountdown wf k
termination_by wf.wrap n
decreasing_by exact Nat.lt_succ_self _

-- Unfolding by a well-founded equation need not convert the values: the abstract
-- accessibility proof blocks reduction. The goal can still ignore that value.
example (wf : WellFounded (fun a b : Nat => a < b)) : True := by
  let unused := letUnfoldCountdown wf 0
  change (fun _ : Nat => True) unused
  run_tac withMainContext do
    discard <| liUnfoldInLet (← getLocalDeclFromUserName `unused).fvarId ``letUnfoldCountdown
  trivial

-- Unifiability after a speculative function assignment is not value conversion.
-- The caller must remain free to choose the identity function after unfolding.
example (wf : WellFounded (fun a b : Nat => a < b)) : True := by
  run_tac withMainContext do
    let nat := mkConst ``Nat
    let fn ← mkFreshExprMVarAt (← getLCtx) (← getLocalInstances)
      (← mkArrow nat nat) (numScopeArgs := 1)
    let wf := mkFVar (← getLocalDeclFromUserName `wf).fvarId
    let value := mkApp fn (← mkAppM ``letUnfoldCountdown #[wf, mkNatLit 0])
    let g ← (← getMainGoal).define `unused nat value
    let (h, g) ← g.intro1P
    setGoals [g]
    discard <| liUnfoldInLet h ``letUnfoldCountdown
    if ← fn.mvarId!.isAssigned then throwError "unfold assigned the caller's function hole"
    fn.mvarId!.assign (.lam `x nat (.bvar 0) .default)
  trivial

end RefinedC.Tactics.Tests
