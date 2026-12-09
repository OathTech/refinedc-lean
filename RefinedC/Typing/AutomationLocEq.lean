import RefinedC.Typing.Base
import RefinedC.Typing.ProgramContext
import RefinedC.Typing.AutomationProofState
/-!
# `typing/automation/loc_eq.v`: the semantic location-equality solver and the `FICLocSemantic` route

FOLLOWED: RefinedC 2e89846b, typing/automation/loc_eq.v. The rewrite set `refinedc_loc_eq_rewrite` (its `register_simp_attr`
in `Base.lean`, the host's attribute registration being inert in its declaring module) with the file's five entries at
their core counterparts; `eq_loc`; `prepare_loc_eq` and `solve_loc_eq` as transcribed control flow over the counterparts
(`f_equal`, `unify`, `rewrite ?/c`, `notypeclasses refine`, `reflexivity`, `simpl`, `unfold … in *`, `autorewrite`,
`lia`); `FICLocSemantic` with the four `[instance … with FICLocSemantic]` registrations at upstream's costs 20 and 30;
the two lemmas and the two `FindHypEqual FICLocSemantic` externs at cost 10. The ledger section is
`RefinedC/Typing/CORRESPONDENCE.md`'s `automation/loc_eq.v`; the file's `Section test` is the test module
`RefinedCTest/Regressions/AutomationTests.lean`'s.
-/
namespace RefinedC.Typing
open Lean Elab Meta Tactic RefinedC.Lithium RefinedC.Caesium RefinedC.Iris _root_.Iris Iris.BI Iris.ProofMode

/-! loc_eq.v:14–20: the rewrite rules — the `nat` operations injected into `Z` (`Nat2Z.inj_mul`, `Nat2Z.inj_add`,
`Nat2Z.inj_sub using lia`, `Z2Nat.id using lia`) and `Z.shiftl` eliminated (`Z.shiftl_mul_pow2 using lia`), at their
core counterparts: `Int.natCast_mul`, `Int.natCast_add`, `Int.natCast_sub` (`n ≤ m → ↑(m - n) = ↑m - ↑n`, upstream's
hypothesis), `Int.toNat_of_nonneg` (`0 ≤ a → ↑a.toNat = a`), and `RefinedC.Caesium.Z.shiftl_eq_mul_pow` (`0 ≤ n → a ≪ n = a * 2 ^
n.toNat`: the port's spelling of `Z.pow` on a nonnegative exponent, recorded on the row). -/
hint_rewrite Int.natCast_mul : refinedc_loc_eq_rewrite
hint_rewrite Int.natCast_add : refinedc_loc_eq_rewrite
hint_rewrite using lia Int.natCast_sub : refinedc_loc_eq_rewrite
hint_rewrite using lia Int.toNat_of_nonneg : refinedc_loc_eq_rewrite
hint_rewrite using lia RefinedC.Caesium.Z.shiftl_eq_mul_pow : refinedc_loc_eq_rewrite

/-- loc_eq.v:24: `eq_loc`. -/
theorem eq_loc (l1 l2 : loc) : l1.1 = l2.1 → l1.2 = l2.2 → l1 = l2 := fun h1 h2 => Prod.ext h1 h2

/-- loc_eq.v:30: `prepare_loc_eq` — "turns an equality over locations into an equality over physical addresses (in
type `Z`) that has been simplified with `autorewrite`; only succeeds if the compared locations have convertible
allocation ids". The `lazymatch goal` (lines 32–37): `@eq val (val_of_loc _) (val_of_loc _)` ↦ `f_equal`; `@eq ?A _ _`
↦ `unify A loc` (the dictionary's `unify a b`: `isDefEq` at the default transparency; this arm matches every
equality, so upstream's third arm, `fail "[simpl_loc_eq]: goal not an equality between locations"`, is dead text —
a `lazymatch` commits to the first matching pattern — and the failure on a non-location equality is the unification's);
`_` ↦ `fail "[simpl_loc_eq]: goal not an equality"`. Then `rewrite ?/offset_loc ?shift_loc_assoc; rewrite ?/shift_loc`
(each `?` a `try`: zero rewrites succeed), `notypeclasses refine (eq_loc _ _ _ _); [reflexivity | simpl]`, `unfold addr
in *` (the port's `addr` an abbreviation of `Int`: the unfold counterpart on the goal and every hypothesis),
`autorewrite with refinedc_loc_eq_rewrite`. -/
def prepare_loc_eq : TacticM Unit := focus <| withMainContext do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData
  match t.eq? with
  | some (A, lhs, rhs) =>
    if A.consumeMData.isConstOf ``RefinedC.Caesium.val && lhs.consumeMData.isAppOfArity ``RefinedC.Caesium.val_of_loc 1
        && rhs.consumeMData.isAppOfArity ``RefinedC.Caesium.val_of_loc 1 then
      liFEqual
    else
      unless ← withAssignableSyntheticOpaque (isDefEq A (mkConst ``RefinedC.Caesium.loc)) do
        liNoMatch m!"unify: {A} and {mkConst ``RefinedC.Caesium.loc} do not unify"
  | none => liNoMatch m!"[simpl_loc_eq]: goal not an equality"
  -- rewrite ?/offset_loc ?shift_loc_assoc; rewrite ?/shift_loc
  liTry (liTacticCall `unfold (liRewrite (.unfoldSlash #[``RefinedC.Caesium.offset_loc])))
  liTry (liRewrite (.setoidGoal (← mkConstWithFreshMVarLevels ``RefinedC.Caesium.shift_loc_assoc) true))
  liTry (liTacticCall `unfold (liRewrite (.unfoldSlash #[``RefinedC.Caesium.shift_loc])))
  -- notypeclasses refine (eq_loc _ _ _ _); [reflexivity | simpl]
  let [g1, g2] ← liNotypeclassesRefine (← mkConstWithFreshMVarLevels ``eq_loc)
    | throwError "prepare_loc_eq: two goals expected from `eq_loc`"
  setGoals [g1]; liReflexivity
  unless (← getUnsolvedGoals).isEmpty do liNoMatch m!"prepare_loc_eq: the allocation ids are not convertible"
  setGoals [g2]; liSimplTac
  -- unfold addr in *; autorewrite with refinedc_loc_eq_rewrite
  liUnfoldInAll #[``RefinedC.Caesium.addr]
  liAutorewrite `refinedc_loc_eq_rewrite

scoped elab (name := prepare_loc_eq_tactic) "prepare_loc_eq" : tactic => withoutRecover prepare_loc_eq

/-- loc_eq.v:46: `solve_loc_eq := first [ reflexivity | prepare_loc_eq; lia ]` ("we try `reflexivity` first since it
very often suffices"). -/
def solve_loc_eq : TacticM Unit := focus <|
  liFirst #[liReflexivity, do prepare_loc_eq; liAllGoals liLia]

scoped elab (name := solve_loc_eq_tactic) "solve_loc_eq" : tactic => withoutRecover solve_loc_eq

/-- loc_eq.v:50: `Inductive FICLocSemantic : Set :=.` — the key of the semantic route, as `FICSyntactic` is the
syntactic one's. -/
inductive FICLocSemantic : Type

section
variable {GF : BundledGFunctors}
variable [TypeG GF]

/-! loc_eq.v:51–62: the `_id` lemmas of `programs.v` re-registered under the semantic key, at costs 20 and 30 — tried
on backtracking after the syntactic instances (costs 1 and 10). -/
@[reducible] def find_in_context_type_loc_semantic_inst := [instance find_in_context_type_loc_id with FICLocSemantic]
attribute [instance 1001 - 20, li_instance] find_in_context_type_loc_semantic_inst
@[reducible] def find_in_context_type_val_P_loc_semantic_inst := [instance find_in_context_type_val_P_loc_id with FICLocSemantic]
attribute [instance 1001 - 20, li_instance] find_in_context_type_val_P_loc_semantic_inst
@[reducible] def find_in_context_loc_in_bounds_semantic_inst := [instance find_in_context_loc_in_bounds with FICLocSemantic]
attribute [instance 1001 - 20, li_instance] find_in_context_loc_in_bounds_semantic_inst
@[reducible] def find_in_context_loc_in_bounds_type_semantic_inst := [instance find_in_context_loc_in_bounds_loc with FICLocSemantic]
attribute [instance 1001 - 30, li_instance] find_in_context_loc_in_bounds_type_semantic_inst

/-- loc_eq.v:64: `tac_solve_loc_eq`. -/
theorem tac_solve_loc_eq (l1 : loc) (β1 : OwnState) (ty1 : RefinedType GF) (l2 : loc) (β2 : OwnState) (ty2 : RefinedType GF) :
    l1 = l2 → FindHypEqual FICLocSemantic (l1 ◁ₗ{β1} ty1) (l2 ◁ₗ{β2} ty2) (l1 ◁ₗ{β2} ty2) := by
  intro h; subst h; exact ⟨rfl⟩

/-- loc_eq.v:69: `Hint Extern 10 (FindHypEqual FICLocSemantic (_ ◁ₗ{_} _) (_ ◁ₗ{_} _) _) => (notypeclasses refine
(tac_solve_loc_eq _ _ _ _ _ _ _); solve_loc_eq) : typeclass_instances` — the refinement's one goal, `l1 = l2`, to the
solver. -/
@[li_hint_extern 10 (FindHypEqual FICLocSemantic (RefinedType.ty_own _ _ _) (RefinedType.ty_own _ _ _) _) : typeclass_instances]
def solve_loc_eq_hint : TacticM Unit := do
  discard <| liNotypeclassesRefine (← mkConstWithFreshMVarLevels ``tac_solve_loc_eq)
  liAllGoals solve_loc_eq

/-- loc_eq.v:72: `tac_loc_in_bounds_solve_loc_eq`. -/
theorem tac_loc_in_bounds_solve_loc_eq (l1 l2 : loc) (n1 n2 : Nat) :
    l1 = l2 → FindHypEqual FICLocSemantic (loc_in_bounds (GF := GF) l1 n1) (loc_in_bounds l2 n2) (loc_in_bounds l1 n2) := by
  intro h; subst h; exact ⟨rfl⟩

/-- loc_eq.v:77: `Hint Extern 10 (FindHypEqual FICLocSemantic (loc_in_bounds _ _) (loc_in_bounds _ _) _) =>
(notypeclasses refine (tac_loc_in_bounds_solve_loc_eq _ _ _ _ _); solve_loc_eq) : typeclass_instances`. -/
@[li_hint_extern 10 (FindHypEqual FICLocSemantic (loc_in_bounds _ _) (loc_in_bounds _ _) _) : typeclass_instances]
def loc_in_bounds_solve_loc_eq_hint : TacticM Unit := do
  discard <| liNotypeclassesRefine (← mkConstWithFreshMVarLevels ``tac_loc_in_bounds_solve_loc_eq)
  liAllGoals solve_loc_eq

end

end RefinedC.Typing
