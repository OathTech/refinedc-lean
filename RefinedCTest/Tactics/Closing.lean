import RefinedC.Tactics
import RefinedC.Typing.TypeTactics
import RefinedCTest.Lithium.solvers_tests
import RefinedCTest.Lithium.interpreter_tests

/-!
# The closing counterparts' tests: the sections of `RefinedCTest/Lithium/solvers_tests.lean`
whose examples reach an extension point (`fast_done`, `symmetry`, `reflexivity`, `assumption`),
placed here with the counterparts registered (the package's root imported). The texts are the port module's, verbatim.
Tests, never proofs: a failing `example` fails the build.
-/

namespace RefinedC.Tactics.Tests
open scoped RefinedC.Caesium
open Lean Elab Meta Tactic RefinedC.Lithium RefinedC.Lithium.Tests

/-! ## `fast_done` (stdpp tactics.v:68): `eassumption`, `symmetry; eassumption`, `apply not_symmetry; eassumption`,
`reflexivity`; nothing else -/
example (x y : Nat) (H : x = y) : x = y := by fast_done
example (x y : Nat) (H : x = y) : y = x := by fast_done
example (x y : Nat) (H : x ≠ y) : y ≠ x := by fast_done
example (x y : Nat) (H : ¬ x = y) : ¬ y = x := by fast_done
example (x : Nat) : x + 0 = x := by fast_done
example (x : Nat) : ∃ y, x = y := by  -- `eassumption`/`reflexivity` on a goal with a metavariable: `constructor` first
  constructor; fast_done
example : True := by fast_done  -- Coq's `reflexivity` closes `True` (probed)
example (x : Nat) (H : x = 2) : x + 1 = 3 := by
  assert_fails_with "No applicable tactic." fast_done
  subst H; rfl

/-! ## `done` (stdpp tactics.v:88): the arms in order, `repeat`ed, under `solve` -/
example : True := by done
example (x : Nat) : x = x := by done
example (x : Nat) (H : x = 2) : x = 2 := by done
example (x : Nat) (H : 2 = x) : x = 2 := by done
example (x : Nat) (H : x ≠ 2) : 2 ≠ x := by done
example : (1 : Nat) = 1 → (2 : Nat) = 2 := by done  -- `progress intros`, then `reflexivity`
example (x : Nat) (H : x = 2) : True ∧ x = 2 := by done  -- `split`, then the arms on each goal
example (x : Nat) : ∃ y, x = y := by  -- `split` refuses the undetermined witness, as Coq's does
  assert_fails_with "No applicable tactic." done
  exact ⟨x, rfl⟩
example (x : Nat) : True ∧ ∃ y, y = x := by  -- probed in Coq: `done` fails
  assert_fails_with "No applicable tactic." done
  exact ⟨trivial, x, rfl⟩
example (n : Nat) : n.succ.succ = Nat.succ 0 → False := by done  -- `discriminate` at depth: Coq closes it too
example (n : Nat) : n + 1 + 1 = 0 + 1 → False := by  -- fails here as in Coq:
  -- Coq's `Nat.add` recurses on its first argument, so `n + 1 + 1` is stuck on `n` and `discriminate` fails (the
  -- host's `cases` would see `S (S n) = S 0` and close it; the `Nat` normal-form pass's rule prevents that)
  assert_fails_with "No applicable tactic." done
  intro h; omega
example : True ∧ True := by  -- Coq's `trivial` splits no conjunction: `done`'s `split` does
  assert_fails_with "No applicable tactic." (run_tac liSolve liTrivial)
  done
example (H : RefinedC.Caesium.is_Some (some 1)) : RefinedC.Caesium.is_Some (some 1) := by done
example : RefinedC.Caesium.is_Some (some 1) := by done  -- stdpp's `core` hint `eexists; fast_done`
example (x : Nat) : RefinedC.Caesium.is_Some (some x) := by done

/-! ## Coq's `trivial`: `assumption`, `intro; trivial`, the local hints, the
`core` hints of cost 0 by the goal's head, each complete; probed in Coq: `solve [trivial]` closes
`is_Some (Some 1)` and `1 = 1 -> 2 = 2` -/
example : RefinedC.Caesium.is_Some (some 1) := by run_tac liSolve liTrivial
example : (1 : Nat) = 1 → (2 : Nat) = 2 := by run_tac liSolve liTrivial  -- `intro; trivial`, then `reflexivity`
example (P : Nat → Prop) (h : ∀ x, P x) : P 3 := by run_tac liSolve liTrivial  -- a local hint of cost 0: `simple apply h`
example (P : Nat → Prop) (h : ∀ x, P x → P (x + 1)) (h2 : P 2) : P 3 := by  -- cost 1 (a premise): not `trivial`'s
  assert_fails_with "No applicable tactic." (run_tac liSolve liTrivial)
  exact h 2 h2
example (P : Nat → Prop) (h : ∀ x, P x) : P 3 ∧ P 4 := by  -- no split: `trivial` opens no conjunction
  assert_fails_with "No applicable tactic." (run_tac liSolve liTrivial)
  exact ⟨h 3, h 4⟩
example : True := by run_tac liSolve liTrivial  -- `I`
example (n : Nat) : n ≤ n := by run_tac liSolve liTrivial  -- `le_n`
example (n : Nat) : n = n + 0 := by run_tac liSolve liTrivial  -- `plus_n_O` (here `rfl` too)
example {A : Type} : ¬ RefinedC.Caesium.is_Some (none : Option A) := by run_tac liSolve liTrivial  -- `is_Some_None`
example (n : Nat) : 0 ≠ Nat.succ n := by run_tac liSolve liTrivial  -- `O_S`, `≠` a negation
example (n : Nat) : 0 ≠ n + 1 := by run_tac liSolve liTrivial  -- closes here, not in Coq (`solve [trivial]` fails on `0 ≠ n + 1`;
  -- the `Nat.add` counterpart difference, a known divergence from Coq)
example (n : Nat) : n ≠ n + 1 := by run_tac liSolve liTrivial  -- `n_Sn`
example (P : Nat → Prop) : RefinedC.Caesium.Forall P [] := by run_tac liSolve liTrivial  -- `Forall_nil`
example (R : Nat → Nat → Prop) : RefinedC.Caesium.Forall2 R [] [] := by run_tac liSolve liTrivial  -- `Forall2_nil`
example (l : List Nat) : l.Perm l := by run_tac liSolve liTrivial  -- `Permutation_refl`
example (p q : Prop) (h : p ↔ q) : q ↔ p := by run_tac liSolve liTrivial  -- `symmetry; assumption` on `↔`
example (p : Prop) : p ↔ p := by run_tac liSolve liTrivial  -- `reflexivity` on `↔`
example : (3 : Nat) < 5 := by  -- no `decide`: Coq's `trivial` evaluates nothing
  assert_fails_with "No applicable tactic." (run_tac liSolve liTrivial)
  decide
example (x y : Nat) (h : x = y) : y = x := by  -- no `symmetry` on `eq` in `core` (`done`'s own arm does it)
  assert_fails_with "No applicable tactic." (run_tac liSolve liTrivial)
  exact h.symm
example : decide (1 = 1) = false → False := by done  -- `discriminate` through the reduction of `decide`
example (H : (true : Bool) = false) : (1 : Nat) = 2 := by done  -- `discriminate`
example (H : False) : (1 : Nat) = 2 := by done  -- `contradiction`
example (H : RefinedC.Caesium.is_Some (none : Option Nat)) : (1 : Nat) = 2 := by done  -- the `is_Some None` arm
example (H : ¬ (1 : Nat) = 1) : (2 : Nat) = 3 := by done  -- the `¬_` arm: `case H; clear H; fast_done`
example (H : (1 : Nat) ≠ 1) : (2 : Nat) = 3 := by done  -- `≠` is a negation
example (f : Nat → Nat) : (∃ n, f n = 1) → ((1 : Nat) = 1 → False) → False := by done
example (x : Nat) (H : x = 2) : x + 1 = 3 := by
  assert_fails_with "No applicable tactic." done  -- no `subst`, no rewriting
  subst H; rfl
example : (3 : Nat) < 5 := by
  assert_fails_with "No applicable tactic." done  -- `trivial` without `decide`: upstream's `trivial` evaluates nothing
  decide
example (a b : Prop) (ha : a) : a ∨ b := by
  assert_fails_with "No applicable tactic." done  -- `split` refuses `∨` (two constructors): Coq's `split`
  exact Or.inl ha

/-! ## `splitting_fast_done`, `assert_is_trivial`, `assert_is_not_trivial` (base.v:118–131) -/
example : True ∧ (1 : Nat) = 1 := by splitting_fast_done
example (x : Nat) : x = 2 → x = 2 := by splitting_fast_done
example (H : False) : (1 : Nat) = 2 := by
  assert_fails_with "No applicable tactic." splitting_fast_done  -- no `contradiction` in the splitting variant
  contradiction
example (x : Nat) : x = x := by
  run_tac do
    assert_is_trivial (← mkEq (mkNatLit 1) (mkNatLit 1))
    assert_is_trivial (mkConst ``True)
    assert_is_not_trivial (mkConst ``False)
    assert_is_not_trivial (← mkEq (mkNatLit 1) (mkNatLit 2))
    unless (← getUnsolvedGoals).length == 1 do throwError "the probes leave the goal as it was"
  rfl
example (x : Nat) (_hx : x = 2) : x = x := by
  run_tac do
    assert_is_trivial (← mkEq (mkFVar (← getLocalDeclFromUserName `x).fvarId) (mkNatLit 2))  -- the context's `hx`
  rfl

/-! ## stdpp tactics.v:78: `Hint Extern 1 (TCFastDone ?P) => (change P; fast_done)` -/
example (x : Nat) (hx : x = 2) : TCFastDone (x = 2) := by run_tac tc_fast_done_hint
example : TCFastDone ((1 : Nat) = 1) := by run_tac tc_fast_done_hint
example : True := by
  run_tac do
    let g ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``TCFastDone #[← mkEq (mkNatLit 1) (mkNatLit 2)])
    let s ← saveState
    setGoals [g.mvarId!]
    match ← tryCatch (do tc_fast_done_hint; pure none) (fun e => return some (← e.toMessageData.toString)) with
    | none => throwError "the hint should fail on `1 = 2`"
    | some _ => pure ()
    s.restore
    let exts := (liHintExternExt.getState (← getEnv)).toList
    unless exts.any (·.decl == ``tc_fast_done_hint) do throwError "the extern should be registered"
  trivial


/-! ## The `reflexivity` counterpart's rules and the `symmetry` counterpart's table, as probed in Coq:
`reflexivity` closes `(1 <= 1)%Z`, `n <= n`, `(1 < 2)%Z`, `P <-> P`, `l ≡ₚ l` and fails on `a >= a` ("The relation Z.ge
is not a declared reflexive relation"); `symmetry` turns `=`, `<>`, `<->`, `≡ₚ`, `b > a` (into `Gt = (b ?= a)`) and
fails on `/\`; `symmetry; eassumption` and `fast_done` fail on the swapped conjunction. -/
example : (1 : Int) ≤ 1 := by run_tac liReflexivity
example (n : Nat) : n ≤ n := by run_tac liReflexivity
example : (1 : Int) < 2 := by run_tac liReflexivity  -- the strict-Int step
example (P : Prop) : P ↔ P := by run_tac liReflexivity
example (l : List Nat) : l.Perm l := by run_tac liReflexivity
example : True := by run_tac liReflexivity
example : Unit := by run_tac liReflexivity
/-- A `gmap` lookup through a string-key comparison — `split_blocks`'s
`big_sepM_insert` side condition on a two-block map — closes by conversion (the kernel's route; the host's `rfl` is
stuck on the literal's structure), and a lookup that finds the key is refused — not convertible, the counterpart's ordinary
failure reported as Coq's `first` reports it (class 1). -/
example : Iris.Std.get? (M := (Std.ExtTreeMap String · compare)) (Std.ExtTreeMap.insert ∅ "#1" (1 : Nat)) "#7" = none := by
  run_tac liReflexivity
example : True := by
  assert_fails_with "No applicable tactic."
    (run_tac do
      let g ← mkFreshExprSyntheticOpaqueMVar (← Tactic.elabTerm (← `(Iris.Std.get? (M := (Std.ExtTreeMap String · compare)) (Std.ExtTreeMap.insert ∅ "#1" (1 : Nat)) "#1" = none)) none)
      setGoals [g.mvarId!]; liReflexivity)
  trivial
example (a : Int) : a ≥ a := by  -- as Coq: `Z.ge` is not a declared reflexive relation
  assert_fails_with "No applicable tactic" (run_tac liReflexivity)
  exact Int.le_refl a
example (a b : Int) (h : a = b) : b = a := by
  run_tac liSymmetry
  exact h
example (a b : Int) (h : a ≠ b) : b ≠ a := by
  run_tac liSymmetry
  exact h
example (P Q : Prop) (h : P ↔ Q) : Q ↔ P := by
  run_tac liSymmetry
  exact h
example (X Y : CoPset) (h : X ## Y) : Y ## X := by
  run_tac liSymmetry
  exact h
example (l l2 : List Nat) (h : l.Perm l2) : l2.Perm l := by
  run_tac liSymmetry  -- the table's `List.Perm.symm` row
  exact h
example (a : Int) (H : a ≤ 5 ∧ 0 ≤ a) : 0 ≤ a ∧ a ≤ 5 := by  -- a conjunction is not a declared symmetric relation
  assert_fails_with "The relation And is not a declared symmetric relation" (run_tac liSymmetry)
  assert_fails_with "No applicable tactic" fast_done  -- the chain-level pair: `symmetry; eassumption` must not close it
  exact ⟨H.2, H.1⟩
example (a b : Int) (h : a < b) : b > a := by  -- a known divergence: Coq's `symmetry` reaches the equation `Gt = (b ?= a)`; the host's `Int.lt` is no equation
  assert_fails_with "is not a declared symmetric relation" (run_tac liSymmetry)
  exact h

/-! ## `reflexivity` and `symmetry` on type equivalence: the rows for `≡` on types (`TypeEquiv`: reflexivity by
`type_equiv_refl`, symmetry by `type_equiv_symm` — Coq's `Equivalence_Reflexive`/`Equivalence_Symmetric` on
`type_equiv`), the `≠` row on the spelling `¬ (a = b)` as well as `Ne`, and the recorded refusal of `⊆` on lists. Probed
in Coq: `ty ≡ ty` closes by `reflexivity` and by `fast_done`, `ty1 ≡ ty2 → ty2 ≡ ty1` by
`symmetry; exact` and by `fast_done`, `l ⊆ l` by `reflexivity`, `a <> b → ~ (b = a)` by `symmetry` and by `fast_done`;
`symmetry` on `a < b` gives `Lt = (a ?= b)`. -/
section type_equiv
open RefinedC.Typing RefinedC.Iris _root_.Iris
variable {GF : BundledGFunctors} [TypeG GF]
example (ty : RefinedType GF) : TypeEquiv ty ty := by run_tac liReflexivity
example (ty : RefinedType GF) : TypeEquiv ty ty := by fast_done
example (ty : RefinedType GF) : TypeEquiv ty ty := by solve_type_proper
example (ty1 ty2 : RefinedType GF) (h : TypeEquiv ty1 ty2) : TypeEquiv ty2 ty1 := by
  run_tac liSymmetry
  exact h
example (ty1 ty2 : RefinedType GF) (h : TypeEquiv ty1 ty2) : TypeEquiv ty2 ty1 := by fast_done
end type_equiv
example (a b : Int) (h : a ≠ b) : ¬ b = a := by  -- the `≠` row on `¬ (a = b)`: the goal out `a ≠ b`
  run_tac liSymmetry
  exact h
example (a b : Int) (h : a ≠ b) : ¬ b = a := by fast_done  -- the chain closes it (the `symmetry; eassumption` arm)
example (l : List Nat) : l ⊆ l := by  -- the recorded refusal: class 2, uncatchable, the shape named
  run_tac raises "⊆ on lists" (fun e => liIsUnsupported e && (liMessageText e.toMessageData).startsWith "unsupported capability: reflexivity: `⊆` on lists") (liTry liReflexivity)
  exact List.Subset.refl l

/-! ## A known divergence in `trivial`'s `assumption` arm — the host's assigning
`assumption` inside `trivialTactic` (Coq's `trivial` runs its `assumption` as an OCaml primitive, `Tactics.assumption`
by `infer_conv`, instantiating no evar). In Coq: `Goal forall (P : nat -> Prop) (h : P
3), exists x, P x. intros; eexists. Fail assumption. Fail solve [trivial]. eassumption.` — the two fail, `eassumption`
closes; here `liAssumption` and `solve [trivial]` close `P ?x`, assigning `?x := 3`. Unobservable on the fragment
(`fast_done`'s `eassumption` precedes `trivial` in `done` and assigns on both sides). -/
example (P : Nat → Prop) (h : P 3) : ∃ x, P x := by
  constructor
  run_tac liSolve liTrivial
example (P : Nat → Prop) (h : P 3) : ∃ x, P x := by
  constructor
  run_tac liAssumption

/-! ## The `core` hints carry their term: the 15 `Hint Resolve`
rows are `resolve` entries whose term `trivial` applies through the conclusion pre-check, every other `core` entry an
extern. Probed in Coq: `solve [trivial]` closes `0 <> S n` (`O_S`, after `n_Sn`'s
conclusion fails to unify), `n <> S n` (`n_Sn`), `l ≡ₚ l` (`Permutation_refl`), `Forall P []` (`Forall_nil`), and fails
on `1 <> 0` (no hint's conclusion unifies; Coq's `trivial` has no `discriminate`). -/
example (n : Nat) : ¬ (0 : Nat) = Nat.succ n := by run_tac liSolve liTrivial
example (n : Nat) : ¬ n = Nat.succ n := by run_tac liSolve liTrivial
example (l : List Nat) : List.Perm l l := by run_tac liSolve liTrivial
example (P : Nat → Prop) : RefinedC.Caesium.Forall P [] := by run_tac liSolve liTrivial
example : ¬ (1 : Nat) = 0 := by
  assert_fails_with "No applicable tactic." (run_tac liSolve liTrivial)
  exact Nat.one_ne_zero
-- the local half's telescope: a hint's conclusion is the hnf'd type's syntactic products
-- stripped, so `h : ∀ x, ¬ P x` is a cost-0 hint on `Not` closing `¬ P 3` (Coq's `solve [trivial]` closes it), where a
-- reducing telescope would read `¬ P x` as a premise `P x` and the conclusion `False` (cost 1, not collected); `h : ∀ x,
-- P x → False` is cost 1 on both sides
example (P : Nat → Prop) (h : ∀ x, ¬ P x) : ¬ P 3 := by run_tac liSolve liTrivial
example (P : Nat → Prop) (h : ∀ x, P x → False) : ¬ P 3 := by
  assert_fails_with "No applicable tactic." (run_tac liSolve liTrivial)
  exact h 3
example : True := by  -- the registered kinds: the 15 `Hint Resolve` rows `resolve`, every other `core` entry `extern`
  run_tac do
    let core := (liHintExternExt.getState (← getEnv)).filter (·.db == `core)
    let resolves := (core.filter (·.kind == .resolve)).map (·.decl)
    let expected := #[``mult_n_Sm_hint, ``mult_n_O_hint, ``plus_n_Sm_hint, ``eq_refl_hint, ``plus_n_O_hint, ``I_hint,
      ``le_n_hint, ``is_Some_None_hint, ``n_Sn_hint, ``O_S_hint, ``Forall_nil_hint, ``Forall2_nil_hint, ``perm_nil_hint,
      ``Permutation_refl_hint, ``coPset_top_subseteq_hint]
    unless resolves.size == 15 && expected.all (resolves.contains ·) do throwError "the `resolve` entries of `core`: {resolves}"
    unless (core.filter (·.kind == .extern)).size == core.size - 15 do throwError "the extern entries of `core`"
  trivial

/-! ## Coq's `contradiction`'s three arms: closes `False`, `¬ True`,
`x ≠ x`, `¬ Q` with `h : Q` (either order), `Q → False` with `h : Q`, `¬ n ≤ n` with `h : n ≤ n`, and after its own
`intros`; fails — where the host's `contradiction` closes — on `3 < 2` (`nat`, `Z`: no decidable evaluation), `1 = 2`,
`true = false` (no constructor mismatch), and on `¬ 1 = 2`, `x ≠ y`, `¬ n ≤ n`, `¬ ¬ False` (the witness does not
typecheck or the domain is no unit type, and no hypothesis is convertible to it). -/
example (P : Prop) (H : False) : P := by run_tac liContradiction
example (P : Prop) (H : ¬ True) : P := by run_tac liContradiction
example (P : Prop) (x : Nat) (H : x ≠ x) : P := by run_tac liContradiction
example (P Q : Prop) (h : Q) (H : ¬ Q) : P := by run_tac liContradiction
example (P Q : Prop) (H : ¬ Q) (h : Q) : P := by run_tac liContradiction
example (P Q : Prop) (h : Q) (H : Q → False) : P := by run_tac liContradiction
example (P : Prop) : ¬ True → P := by run_tac liContradiction
example (P : Prop) (n : Nat) (h : n ≤ n) (H : ¬ n ≤ n) : P := by run_tac liContradiction
example (_H : (3 : Nat) < 2) : True := by
  run_tac raises "3 < 2 on Nat: no decidable evaluation" liIsNoMatch liContradiction
  trivial
example (_H : (3 : Int) < 2) : True := by
  run_tac raises "3 < 2 on Int" liIsNoMatch liContradiction
  trivial
example (_H : (1 : Nat) = 2) : True := by
  run_tac raises "1 = 2: no constructor mismatch" liIsNoMatch liContradiction
  trivial
example (_H : true = false) : True := by
  run_tac raises "true = false" liIsNoMatch liContradiction
  trivial
example (_H : ¬ (1 : Nat) = 2) : True := by
  run_tac raises "¬ 1 = 2: eq_refl does not typecheck" liIsNoMatch liContradiction
  trivial
example (x y : Nat) (_H : x ≠ y) : True := by
  run_tac raises "x ≠ y" liIsNoMatch liContradiction
  trivial
example (n : Nat) (_H : ¬ n ≤ n) : True := by
  run_tac raises "¬ n ≤ n: le is no unit type, no hypothesis n ≤ n" liIsNoMatch liContradiction
  trivial
example (_H : ¬ ¬ False) : True := by
  run_tac raises "¬ ¬ False" liIsNoMatch liContradiction
  trivial

/-! ## The `discriminate` rule: the sides compared position by position
over the `Nat` normal-form pass's normal form — `1 + n = 0` closes, `n + 1 = 0` fails,
`n + 1 + 1 = 0 + 1` fails; `xs = 1 :: xs` fails (no constructor position differs);
a `Nat` position under a constructor (`some (1 + n) = some 0` closes, `some (n + 1) = some 0` fails); Coq's `min`
(`min (S n) (S m) = 0` closes); a `bool` position beside a stuck `Nat` one; closed and forced arithmetic (`2 * 3 = 7`,
`S n * 2 = 0`, `2 ^ 3 = 9` close; `n * 2 = 0`, `2 ^ (1 + n) = 0` fail); the deciders (`decide (0 ≤ m) = false`,
`decide (1 + n ≤ 0) = true` close, `decide (1 ≤ m) = false` fails); `pred (1 + S n) = 0` closes; any goal; `Int`;
the negated-equation conclusion (`1 ≠ 2`, `0 ≠ 1 + n` close, `0 ≠ n + 1` fails). -/
example (n : Nat) : 1 + n = 0 → False := by run_tac liDiscriminate
example (n : Nat) (_h : n + 1 = 0) : True := by
  run_tac raises "v3b/C9: n + 1 stuck" liIsNoMatch liDiscriminate
  trivial
example (n : Nat) (_h : n + 1 + 1 = 0 + 1) : True := by
  run_tac raises "c01/C1" liIsNoMatch liDiscriminate
  trivial
example (xs : List Nat) (_h : xs = 1 :: xs) : True := by
  run_tac raises "L2: a cyclic equation has no differing constructor position" liIsNoMatch liDiscriminate
  trivial
example (n : Nat) (h : some (1 + n) = some 0) : False := by run_tac liDiscriminate
example (n : Nat) (_h : some (n + 1) = some 0) : True := by
  run_tac raises "some (n + 1) = some 0" liIsNoMatch liDiscriminate
  trivial
example (n m : Nat) (h : min (Nat.succ n) (Nat.succ m) = 0) : False := by run_tac liDiscriminate
example (n m : Nat) (_h : min n m = 0) : True := by
  run_tac raises "min n m = 0" liIsNoMatch liDiscriminate
  trivial
example (n : Nat) (h : (1 + n, true) = (0, false)) : False := by run_tac liDiscriminate
example (n : Nat) (h : (n + 1, true) = (0, false)) : False := by run_tac liDiscriminate
example (n : Nat) (_h : (n + 1, true) = (0, true)) : True := by
  run_tac raises "(n + 1, true) = (0, true)" liIsNoMatch liDiscriminate
  trivial
example (h : (2 : Nat) * 3 = 7) : False := by run_tac liDiscriminate
example (n : Nat) (h : Nat.succ n * 2 = 0) : False := by run_tac liDiscriminate
example (n : Nat) (_h : n * 2 = 0) : True := by
  run_tac raises "n * 2 = 0" liIsNoMatch liDiscriminate
  trivial
example (h : (2 : Nat) ^ 3 = 9) : False := by run_tac liDiscriminate
example (n : Nat) (_h : (2 : Nat) ^ (1 + n) = 0) : True := by
  run_tac raises "2 ^ (1 + n) = 0: the product is stuck" liIsNoMatch liDiscriminate
  trivial
example (h : decide ((0 : Nat) ≤ 3) = false) : False := by run_tac liDiscriminate
example (m : Nat) (h : decide ((0 : Nat) ≤ m) = false) : False := by run_tac liDiscriminate
example (n : Nat) (h : decide ((1 : Nat) + n ≤ 0) = true) : False := by run_tac liDiscriminate
example (m : Nat) (_h : decide ((1 : Nat) ≤ m) = false) : True := by
  run_tac raises "decide (1 ≤ m) = false" liIsNoMatch liDiscriminate
  trivial
example (n : Nat) (h : Nat.pred (1 + Nat.succ n) = 0) : False := by run_tac liDiscriminate
example (n : Nat) (h : 1 + n = 0) : (2 : Nat) = 3 := by run_tac liDiscriminate
example (h : (1 : Int) = 2) : False := by run_tac liDiscriminate
example : (1 : Nat) ≠ 2 := by run_tac liDiscriminate
example (n : Nat) : 0 ≠ 1 + n := by run_tac liDiscriminate
example (n : Nat) : 0 ≠ n + 1 := by
  run_tac raises "0 ≠ n + 1" liIsNoMatch liDiscriminate
  exact (Nat.succ_ne_zero n).symm
example (H : RefinedC.Caesium.is_Some (none : Option Nat)) : (1 : Nat) = 2 := by done  -- `done`'s `is_Some None` arm: `[=]` discriminates `none = some y`

/-! ## The `(_ ⊑ _) => reflexivity` core hint (here rather than in `RefinedCTest/Lithium/solvers_tests.lean`: `trivial`
reaches an extension point) -/
/-! The `(_ ⊑ _) => reflexivity` core hint ported through `PreOrder`'s `le_refl`: `trivial` closes `l ⊑ l` (Coq's `reflexivity` resolving `Reflexive (⊑)` through `layout_le_po`), the hint fails
ordinarily on distinct sides (Coq's `reflexivity` fails) and on a type without a `PreOrder` instance (no `Reflexive`
found: ordinary too); `(_ ≡ _) => symmetry; assumption` stays refused (no `≡` counterpart) -/
example (l : RefinedC.Caesium.layout) : l = l := by
  run_tac do
    let main ← getMainGoal
    let lI := mkIdent `l
    let g ← mkFreshExprSyntheticOpaqueMVar (← Tactic.elabTerm (← `($lI ⊑ $lI)) none)
    setGoals [g.mvarId!]
    liSolve liTrivial
    unless (← getUnsolvedGoals).isEmpty do throwError "trivial should close `l ⊑ l` through the preorder's reflexivity"
    unless (← instantiateMVars g).hasSyntheticSorry == false && !(← instantiateMVars g).hasSorry do throwError "no admitted goals"
    setGoals [main]
  rfl
example (l1 l2 : RefinedC.Caesium.layout) (h : l1 ⊑ l2) : l1 ⊑ l2 := by
  run_tac do
    -- `assumption` closes it first (`trivial`'s first arm); the hint alone fails at level 0 on distinct sides
    match ← tryCatch (do sqsubseteq_reflexivity_hint; pure none) (fun e => pure (some e)) with
    | some e => unless liIsNoMatch e do throwError "distinct sides: an ordinary failure expected, got {e.toMessageData}"
    | none => throwError "the hint should fail on distinct sides"
  exact h
/-- A `⊑` without a `PreOrder` instance: the hint fails ordinarily, as Coq's `reflexivity` with no `Reflexive`. -/
local instance noPreorderSq : RefinedC.Caesium.SqSubsetEq Bool := ⟨fun a b => a = b⟩
example : (true : Bool) ⊑ true := by
  run_tac do
    match ← tryCatch (do sqsubseteq_reflexivity_hint; pure none) (fun e => pure (some e)) with
    | some e => unless liIsNoMatch e do throwError "no PreOrder: an ordinary failure expected, got {e.toMessageData}"
    | none => throwError "the hint should fail without a PreOrder instance"
  exact rfl

/-! ## `contradiction`, `discriminate` and the `core` externs through definitions: `contradiction`'s arm (b) tests the domain and
the codomain as they stand after the hypothesis's `whd_all` (`¬ MyTrue`, `Q → MyFalse` fail, `MyFalse` closes); the
discriminate criterion's elimination sort (`Or.inl p = Or.inr q` is not discriminable: class 1, no abort) and its scan
through the hypothesis's reduction (`MyEq := 1 = 2`: `H : MyEq` and `¬ MyEq` discriminate); the `reflexivity`-bodied
`core` externs calling `liReflexivity` (`l ⊆ l`: Coq's `trivial` closes, the port class 2 — the recorded refusal —
where an inlined `rfl` would read it as class 1; `n ≤ n` on `Nat` through the `Std.Refl` row); the `eq_refl` row's
surface (Coq's `trivial` closes `0 + x = x` and fails `x + 0 = x`, the port the reverse). -/
def MyTrue : Prop := True
def MyFalse : Prop := False
def MyEq : Prop := (1 : Nat) = 2
example (_H : ¬ MyTrue) : True := by
  run_tac raises "¬ MyTrue: the domain as it stands is no unit type" liIsNoMatch liContradiction
  trivial
example (Q : Prop) (_h : Q) (_H : Q → MyFalse) : True := by
  run_tac raises "Q → MyFalse: the codomain as it stands is not empty" liIsNoMatch liContradiction
  trivial
example (P : Prop) (H : MyFalse) : P := by run_tac liContradiction
example (P Q : Prop) (p : P) (q : Q) (_h : Or.inl p = (Or.inr q : P ∨ Q)) : True := by
  run_tac raises "Or.inl = Or.inr: a Prop inductive with two constructors does not eliminate into Type" liIsNoMatch liDiscriminate
  trivial
example (H : MyEq) : False := by run_tac liDiscriminate
example : ¬ MyEq := by run_tac liDiscriminate
example (l : List Nat) : l ⊆ l := by
  run_tac raises "l ⊆ l under trivial: the counterpart's refusal, class 2" liIsUnsupported (liTry (liSolve liTrivial))
  exact List.Subset.refl l
example (n : Nat) : n ≤ n := by run_tac liSolve liTrivial  -- `N_le_reflexivity_hint` through `liReflexivity`'s `Std.Refl` row
example (x : Nat) : x + 0 = x := by run_tac liSolve liTrivial  -- the port closes (`eq_refl` under the host's `Nat.add`); Coq fails
example (x : Nat) : 0 + x = x := by  -- Coq closes; the port fails — the `Nat.add` difference on the `eq_refl` row
  run_tac raises "0 + x = x" liIsNoMatch (liSolve liTrivial)
  omega

/-! ## The closing tactics on `Int` bound side conditions: the loop increment's
bound side condition `↑i + 1 ∈ i32` (as in `min_array` and `fsm_probe`). Coq's `apply` of the reflexivity lemma
assigns `?x` from the first argument and compares the second with it by conversion, failing at level 0 at once on
`(Z.of_nat i + 1 <= max_int i32)%Z` (z1–z7); deciding the pair by
the host's whole-goal unification instead would, after the arguments differ, unfold `Int.le` and `Int.sub` on the bound
literal to the recursion bound (class 3). With `liReflApply` (the arguments' conversion
first): `liReflexivity`, `fast_done`, `done` and `liSplit` fail class 1 on the upper bound (z1–z4), `liTry done` absorbs
(z5), `done` fails class 1 on `↑i + 1 ∈ i32` (z6; z7's `solve_goal` needs the search engine, not registered here), the lower
bound likewise; on the conjunction the membership unfolds to, `reflexivity`, `fast_done`, `done` and `splitting_fast_done`
fail class 1 (z10–z12: the host's `rfl` compares the two bounds by `isDefEq` before looking `And` up in its `@[refl]` table,
the same descent; it is asked only on an equality type or a relation with a `@[refl]` row, `liHostRflApplies`);
the rule one connective down (the flips, a negation, a conjunction with the upper bound first, the membership —
R5/R42/R6/R41/R39/R1 class 1 as Coq's level 0), `eassumption` as `e_assumption`'s single pass newest first (R16 takes
the newer `P 4` and assigns `?x := 4`, `assumption`'s syntactic pass the older), the `↑(i + 1)` coincidence;
the positive controls
`(1 + 1 <= 2)%Z` and `(Z.of_nat i + 1 <= Z.of_nat i + 1)%Z` close on both sides (z8, z9: `1 + 1 ≡ 2`, `a ≡ a`). -/
/-- `t` on the fresh goal `stx` after every binder is introduced. -/
def onFreshGoals (stx : Term) (t : TacticM Unit) : TacticM Unit := do
  let saved ← getGoals
  let ty ← Tactic.elabTerm stx (some (mkSort Level.zero))
  let g ← mkFreshExprSyntheticOpaqueMVar ty
  let (_, g') ← g.mvarId!.intros
  setGoals [g']
  tryFinally t (setGoals saved)
/-- `t` on the fresh goal `stx`, a `∀ i : Nat, …`, after `intro i` (the goal built apart from the example's own context:
a quoted term cannot name the example's binders); the example's own goal kept. -/
def onFreshGoal (stx : Term) (t : TacticM Unit) : TacticM Unit := do
  let saved ← getGoals
  let ty ← Tactic.elabTerm stx (some (mkSort Level.zero))
  let g ← mkFreshExprSyntheticOpaqueMVar ty
  let (_, g') ← g.mvarId!.intro `i
  setGoals [g']
  tryFinally t (setGoals saved)
example : True := by
  run_tac do
    let up ← `(∀ i : Nat, ((i : Int) + 1 ≤ RefinedC.Caesium.max_int RefinedC.Caesium.i32))
    let lo ← `(∀ i : Nat, (RefinedC.Caesium.min_int RefinedC.Caesium.i32 ≤ (i : Int) + 1))
    let mem ← `(∀ i : Nat, ((i : Int) + 1 ∈ RefinedC.Caesium.i32))
    onFreshGoal up (raises "z1 reflexivity on the upper bound" liIsNoMatch liReflexivity)
    onFreshGoal up (raises "z2 fast_done on the upper bound" liIsNoMatch fast_done)
    onFreshGoal up (raises "z3 done on the upper bound" liIsNoMatch RefinedC.Lithium.done)
    onFreshGoal up (raises "z4 split on the upper bound" liIsNoMatch liSplit)
    onFreshGoal up (do liTry RefinedC.Lithium.done; unless (← getGoals).length == 1 do throwError "z5: `try done` should leave the goal")
    onFreshGoal mem (raises "z6 done on the membership" liIsNoMatch RefinedC.Lithium.done)
    -- z7 (`solve_goal` on the membership) is not tested here: `solve_goal` runs the search engine, which this test process does not register
    onFreshGoal lo (raises "the lower bound's reflexivity" liIsNoMatch liReflexivity)
    -- the conjunction `↑i + 1 ∈ i32` unfolds to (z10–z12; the host's `rfl` is not asked on `And`, `liHostRflApplies`)
    let conj ← `(∀ i : Nat, (RefinedC.Caesium.min_int RefinedC.Caesium.i32 ≤ (i : Int) + 1 ∧ (i : Int) + 1 ≤ RefinedC.Caesium.max_int RefinedC.Caesium.i32))
    onFreshGoal conj (raises "z10 reflexivity on the conjunction" liIsNoMatch liReflexivity)
    onFreshGoal conj (raises "z11 fast_done on the conjunction" liIsNoMatch fast_done)
    onFreshGoal conj (raises "z12 done on the conjunction" liIsNoMatch RefinedC.Lithium.done)
    onFreshGoal conj (raises "splitting_fast_done on the conjunction" liIsNoMatch splitting_fast_done)
    onFreshGoal conj (do liSplit; unless (← getGoals).length == 2 do throwError "split on the conjunction should leave the two bounds")
    -- the second face (the loop's context in `min_array`): the bound hypotheses against the goal through
    -- `eassumption` (`fast_done`), `trivial`'s `assumption` and `done` — Coq's `infer_conv` on two `Z.le`/`Z.lt`
    -- propositions fails at the `Z.compare` scrutinees, the counterpart's `liIntOrderConv?` likewise (class 1); a hypothesis
    -- that is the goal closes by the first pass; one whose arguments convert (`↑i + 1 ≤ max_int i32` as `↑i + 1 ≤ 2 ^ 31 - 1`)
    -- by the second
    let ctx ← `(∀ (i n : Nat), RefinedC.Caesium.min_int RefinedC.Caesium.i32 ≤ (i : Int) → (i : Int) ≤ RefinedC.Caesium.max_int RefinedC.Caesium.i32 →
        (n : Int) ≤ RefinedC.Caesium.max_int RefinedC.Caesium.i32 → (i : Int) < (n : Int) → (1 : Int) ≤ RefinedC.Caesium.max_int RefinedC.Caesium.i32 →
        (i : Int) + 1 ≤ RefinedC.Caesium.max_int RefinedC.Caesium.i32)
    onFreshGoals ctx (raises "the bound against the context: eassumption" liIsNoMatch liEassumption)
    onFreshGoals ctx (raises "the bound against the context: assumption" liIsNoMatch liAssumption)
    onFreshGoals ctx (raises "the bound against the context: fast_done" liIsNoMatch fast_done)
    onFreshGoals ctx (raises "the bound against the context: trivial" liIsNoMatch (liSolve liTrivial))
    onFreshGoals ctx (raises "the bound against the context: done" liIsNoMatch RefinedC.Lithium.done)
    let same ← `(∀ (i : Nat), (i : Int) + 1 ≤ RefinedC.Caesium.max_int RefinedC.Caesium.i32 → (i : Int) + 1 ≤ RefinedC.Caesium.max_int RefinedC.Caesium.i32)
    onFreshGoals same liAssumption
    let conv ← `(∀ (i : Nat), (i : Int) + 1 ≤ 2 ^ 31 - 1 → (i : Int) + 1 ≤ RefinedC.Caesium.max_int RefinedC.Caesium.i32)
    onFreshGoals conv liEassumption
    let lt ← `(∀ (i : Nat), (i : Int) + 1 < RefinedC.Caesium.max_int RefinedC.Caesium.i32 → (i : Int) + 1 ≤ RefinedC.Caesium.max_int RefinedC.Caesium.i32)
    onFreshGoals lt (raises "a `<` hypothesis against a `≤` goal (Coq: different shapes)" liIsNoMatch liEassumption)
    -- the representation coincidence the host's `assumption` has: `0 < n` is `Int.le (0 + 1) n`, convertible with `1 ≤ n`
    -- here and not in Coq (`(0 ?= n) = Lt` against `(1 ?= n) <> Gt`: c1–c4 fail in Coq, `solve_goal` closes);
    -- class 1 on every arm, `solve_goal`'s `lia` the closer as upstream's
    let coinc ← `(∀ (n : Int), (0 : Int) < n → (1 : Int) ≤ n)
    onFreshGoals coinc (raises "c1 assumption on `1 ≤ n` with `0 < n`" liIsNoMatch liAssumption)
    onFreshGoals coinc (raises "c2 eassumption" liIsNoMatch liEassumption)
    onFreshGoals coinc (raises "c3 fast_done" liIsNoMatch fast_done)
    onFreshGoals coinc (raises "c4 done" liIsNoMatch RefinedC.Lithium.done)
    let samep ← `(∀ (a b : Int), a ≤ b → a ≤ b)
    onFreshGoals samep liAssumption  -- c6: the same proposition, the first pass
    -- R5, R6, R39, R41, R42: the rule wherever the comparison first meets two `Int` order propositions
    -- with the same head — the flips read through, under `¬`, under `∧` with the upper bound first — class 1 as Coq's
    -- level 0 (without the rule: the recursion bound on each)
    let r5 ← `(∀ (i : Nat), RefinedC.Caesium.max_int RefinedC.Caesium.i32 ≥ (i : Int) → RefinedC.Caesium.max_int RefinedC.Caesium.i32 ≥ (i : Int) + 1)
    onFreshGoals r5 (raises "the ≥ flip" liIsNoMatch liAssumption)
    onFreshGoals r5 (raises "the ≥ flip, eassumption" liIsNoMatch liEassumption)
    let r42 ← `(∀ (i : Nat), RefinedC.Caesium.max_int RefinedC.Caesium.i32 > (i : Int) → RefinedC.Caesium.max_int RefinedC.Caesium.i32 > (i : Int) + 1)
    onFreshGoals r42 (raises "the > flip" liIsNoMatch liAssumption)
    onFreshGoals r42 (raises "the > flip, done" liIsNoMatch RefinedC.Lithium.done)
    let r6 ← `(∀ (i : Nat), ¬ ((i : Int) ≤ RefinedC.Caesium.max_int RefinedC.Caesium.i32) → ¬ ((i : Int) + 1 ≤ RefinedC.Caesium.max_int RefinedC.Caesium.i32))
    onFreshGoals r6 (raises "under ¬" liIsNoMatch liAssumption)
    let r41 ← `(∀ (i : Nat), ¬ ((i : Int) < RefinedC.Caesium.max_int RefinedC.Caesium.i32) → ¬ ((i : Int) + 1 < RefinedC.Caesium.max_int RefinedC.Caesium.i32))
    onFreshGoals r41 (raises "under ¬, <" liIsNoMatch liAssumption)
    let r39 ← `(∀ (i : Nat), (i : Int) ≤ RefinedC.Caesium.max_int RefinedC.Caesium.i32 ∧ RefinedC.Caesium.min_int RefinedC.Caesium.i32 ≤ (i : Int) →
        (i : Int) + 1 ≤ RefinedC.Caesium.max_int RefinedC.Caesium.i32 ∧ RefinedC.Caesium.min_int RefinedC.Caesium.i32 ≤ (i : Int) + 1)
    onFreshGoals r39 (raises "under ∧, the upper bound first" liIsNoMatch liAssumption)
    onFreshGoals r39 (raises "under ∧, done" liIsNoMatch RefinedC.Lithium.done)
    let r1 ← `(∀ (i : Nat), (i : Int) ∈ RefinedC.Caesium.i32 → (i : Int) + 1 ∈ RefinedC.Caesium.i32)
    onFreshGoals r1 (raises "the membership against the membership" liIsNoMatch liAssumption)
    -- Q2n under the three forms, Q2r, Q2p: the membership against the conjunction with the lower bound
    -- matching — read through the instance's body at the instances level, the upper bounds decided by the rule
    -- (`whnfR` would leave the membership unread and the host's `isDefEq` descend to the recursion bound)
    let q2n ← `(∀ (i : Nat), RefinedC.Caesium.min_int RefinedC.Caesium.i32 ≤ (i : Int) + 1 ∧ (i : Int) ≤ RefinedC.Caesium.max_int RefinedC.Caesium.i32 → (i : Int) + 1 ∈ RefinedC.Caesium.i32)
    onFreshGoals q2n (raises "the membership against the conjunction, assumption" liIsNoMatch liAssumption)
    onFreshGoals q2n (raises "Q2n' the same, done" liIsNoMatch RefinedC.Lithium.done)
    onFreshGoals q2n (raises "Q2n'' the same, eassumption" liIsNoMatch liEassumption)
    let q2r ← `(∀ (i : Nat), (i : Int) + 1 ∈ RefinedC.Caesium.i32 → RefinedC.Caesium.min_int RefinedC.Caesium.i32 ≤ (i : Int) + 1 ∧ (i : Int) ≤ RefinedC.Caesium.max_int RefinedC.Caesium.i32)
    onFreshGoals q2r (raises "the conjunction against the membership" liIsNoMatch liAssumption)
    let q2p ← `(∀ (i : Nat), RefinedC.Caesium.min_int RefinedC.Caesium.i32 ≤ (i : Int) ∧ (i : Int) ≤ RefinedC.Caesium.max_int RefinedC.Caesium.i32 → (i : Int) ∈ RefinedC.Caesium.i32)
    onFreshGoals q2p liAssumption  -- Q2p: the same `i`, convertible on both sides
    -- Q7n, Q7r, Q7p: `¬ p` against an arrow, Coq's `not p := p → False`
    let q7n ← `(∀ (i : Nat), ¬ ((i : Int) ≤ RefinedC.Caesium.max_int RefinedC.Caesium.i32) → ((i : Int) + 1 ≤ RefinedC.Caesium.max_int RefinedC.Caesium.i32 → False))
    onFreshGoals q7n (raises "¬ against an arrow" liIsNoMatch liAssumption)
    let q7r ← `(∀ (i : Nat), ((i : Int) ≤ RefinedC.Caesium.max_int RefinedC.Caesium.i32 → False) → ¬ ((i : Int) + 1 ≤ RefinedC.Caesium.max_int RefinedC.Caesium.i32))
    onFreshGoals q7r (raises "an arrow against ¬" liIsNoMatch liAssumption)
    let q7p ← `(∀ (i : Nat), ((i : Int) ≤ RefinedC.Caesium.max_int RefinedC.Caesium.i32 → False) → ¬ ((i : Int) ≤ RefinedC.Caesium.max_int RefinedC.Caesium.i32))
    onFreshGoals q7p liAssumption  -- Q7p: the same proposition, convertible on both sides
    -- the flip read through: `a ≥ b` converts with `b ≤ a` here (Coq's `Z.ge` is its own body: a known divergence)
    let flip ← `(∀ (a b : Int), b ≤ a → a ≥ b)
    onFreshGoals flip liAssumption
    -- R16: `eassumption` is `e_assumption`'s single pass by unification, newest first — on `P ?x` with an
    -- older `P ?x` and a newer `P 4` it closes with the newer and assigns `?x := 4`; `assumption`'s syntactic pass takes
    -- the older and leaves `?x`
    -- the context `P`, `Hall`; the hypotheses `H1 : P ?x` (older) and `H2 : P 4` (newer) as local declarations; the
    -- goal `P ?x`; `k` inspects the witness, the goal's proof and the two hypotheses
    let r16On (t : TacticM Unit) (k : Expr → MVarId → FVarId → FVarId → TacticM Unit) : TacticM Unit := do
      let saved ← getGoals
      let ty ← Tactic.elabTerm (← `(∀ (P : Nat → Prop), (∀ n, P n) → True)) (some (mkSort Level.zero))
      let g ← mkFreshExprSyntheticOpaqueMVar ty
      let (fvs, g') ← g.mvarId!.intros
      tryFinally (g'.withContext do
        let P := mkFVar fvs[0]!
        let x ← mkFreshExprMVar (mkConst ``Nat) (userName := `x)
        withLocalDeclD `H1 (mkApp P x) fun h1 => withLocalDeclD `H2 (mkApp P (mkNatLit 4)) fun h2 => do
          let gp ← mkFreshExprSyntheticOpaqueMVar (mkApp P x)
          setGoals [gp.mvarId!]
          t
          k x gp.mvarId! h1.fvarId! h2.fvarId!) (setGoals saved)
    r16On liEassumption fun x gp _ h2 => do
      unless (← instantiateMVars x) == mkNatLit 4 do throwError "`eassumption` should assign `?x := 4`, got {← instantiateMVars x}"
      unless (← instantiateMVars (mkMVar gp)) == mkFVar h2 do throwError "`eassumption` should close with the newer `H2`"
    r16On liAssumption fun x gp h1 _ => do
      unless (← instantiateMVars x).isMVar do throwError "`assumption`'s syntactic pass should leave `?x`"
      unless (← instantiateMVars (mkMVar gp)) == mkFVar h1 do throwError "`assumption` should close with the older `H1`"
    -- the host converts `↑(i + 1)` with `↑i + 1` where Coq's `Z.of_nat (S i)` and `Z.of_nat i + 1` do not
    -- (a known divergence): `reflexivity` and `assumption` close here, fail in Coq
    let f3 ← `(∀ (i : Nat), ((i + 1 : Nat) : Int) ≤ (i : Int) + 1)
    onFreshGoals f3 liReflexivity
    let f3b ← `(∀ (i : Nat), ((i + 1 : Nat) : Int) ≤ (i : Int) + 1 → (i : Int) + 1 ≤ (i : Int) + 1)
    onFreshGoals f3b liAssumption
  trivial
example : (1 : Int) + 1 ≤ 2 := by run_tac liReflexivity  -- z8: `1 + 1 ≡ 2`, the `Std.Refl` row through the arguments' conversion
example (i : Nat) : (i : Int) + 1 ≤ (i : Int) + 1 := by run_tac liReflexivity  -- z9: `a ≡ a`

/-! ## `contradiction`'s arm (c) through the `Z` order rule (`liIntOrderConv?`)
before the host's `isDefEq` — the negated upper bound against the bound (c1) and the negated membership against the
conjunction (c3) fail at level 0 under `contradiction` and under `done`, as Coq's do
(`contradiction.ml`'s `is_conv`); the same proposition on both sides closes (c1p). -/
example : True := by
  run_tac do
    let c1 ← `(∀ i : Nat, ¬ ((i : Int) + 1 ≤ RefinedC.Caesium.max_int RefinedC.Caesium.i32) → (i : Int) ≤ RefinedC.Caesium.max_int RefinedC.Caesium.i32 → False)
    let c3 ← `(∀ i : Nat, ¬ ((i : Int) + 1 ∈ RefinedC.Caesium.i32) → (RefinedC.Caesium.min_int RefinedC.Caesium.i32 ≤ (i : Int) + 1 ∧ (i : Int) ≤ RefinedC.Caesium.max_int RefinedC.Caesium.i32) → False)
    let c1p ← `(∀ i : Nat, ¬ ((i : Int) + 1 ≤ RefinedC.Caesium.max_int RefinedC.Caesium.i32) → (i : Int) + 1 ≤ RefinedC.Caesium.max_int RefinedC.Caesium.i32 → False)
    onFreshGoals c1 (raises "c1 contradiction, the negated upper bound against the bound" liIsNoMatch liContradiction)
    onFreshGoals c1 (raises "c1d done on the same" liIsNoMatch RefinedC.Lithium.done)
    onFreshGoals c3 (raises "c3 contradiction, the negated membership against the conjunction" liIsNoMatch liContradiction)
    onFreshGoals c3 (raises "c3d done on the same" liIsNoMatch RefinedC.Lithium.done)
    onFreshGoals c1p liContradiction
    onFreshGoals c1p RefinedC.Lithium.done
  trivial

/-! ## The closing tactics on the engine's holes: the engine's holes are
`.syntheticOpaque` and a counterpart assigns them exactly where upstream's primitive instantiates evars —
`eassumption`'s unification pass (Coq's `e_assumption`), hence `fast_done`'s first arm — and never where it converts
(`assumption`'s passes, Coq's `infer_conv`). The shape: `h : f 3 = 7 ⊢ f ?x = 7` with `?x` a synthetic-opaque hole, as
`simplify_initialized_hyp`'s `TCFastDone` premises stand before the engine's `fast_done`. -/
example : True := by
  run_tac do
    let saved ← getGoals
    let fTy := mkForall `n .default (mkConst ``Nat) (mkConst ``Nat)
    withLocalDeclD `f fTy fun f => do
      let hTy ← mkEq (mkApp f (mkNatLit 3)) (mkNatLit 7)
      withLocalDeclD `h hTy fun _ => do
        let mkGoal : TacticM (Expr × MVarId) := do
          let x ← mkFreshExprMVar (some (mkConst ``Nat)) (kind := .syntheticOpaque)
          let g ← mkFreshExprSyntheticOpaqueMVar (← mkEq (mkApp f x) (mkNatLit 7))
          setGoals [g.mvarId!]
          return (x, g.mvarId!)
        -- i1: the conversion passes do not instantiate the hole
        let (x, _) ← mkGoal
        raises "i1: assumption (conversion) on the hole" liIsNoMatch (assumptionTactic false)
        if ← x.mvarId!.isAssigned then throwError "i1: the hole must stay unassigned under assumption"
        -- i2: eassumption's unification pass assigns it
        let (x, _) ← mkGoal
        assumptionTactic true
        unless (← getUnsolvedGoals).isEmpty do throwError "i2: eassumption should close the goal"
        let xv ← instantiateMVars x
        unless xv == mkNatLit 3 do throwError "i2: the hole should be 3, is {xv}"
        -- i3: fast_done through its eassumption arm
        let (x, _) ← mkGoal
        fast_done
        unless (← getUnsolvedGoals).isEmpty do throwError "i3: fast_done should close the goal"
        unless (← instantiateMVars x) == mkNatLit 3 do throwError "i3: the hole should be 3"
    setGoals saved
  trivial

end RefinedC.Tactics.Tests
