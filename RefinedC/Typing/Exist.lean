import RefinedC.Typing.Optional
import RefinedC.Typing.ProgramJudgements
import RefinedC.Typing.TypeBase
/-!
FOLLOWED: RefinedC 2e89846b, typing/exist.v (BSD). `ty_exists_rty` carries upstream's seal as `@[irreducible]`
(`ty_exists_rty_eq` its `seal_eq`; "unification goes crazy otherwise", exist.v:14), and `tyexists_type` is upstream's
record: the ownership predicates through the seal, `ty_has_op_type` the unsealed type's (exist.v:15–17). Proper laws are
pointwise theorems; the `[instance …]` definitions are instances through `i2p` at upstream's costs.
-/
namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode
variable {GF : BundledGFunctors} [TypeG GF]
variable {A : Type}
def ty_exists_rty_def (ty : A → RefinedType GF) (a : A) : RefinedType GF := ty a
/-- exist.v:6–7: `ty_exists_rty_aux : seal (@ty_exists_rty_def)` and `ty_exists_rty := ty_exists_rty_aux.(unseal)`; the
seal is `@[irreducible]`, as `type_fixpoint`'s (unification does not unfold it; `ty_exists_rty_eq` does). Upstream's
`Arguments ty_exists_rty {_ _ _} _ _` (line 9) is implicit-argument plumbing, not mirrored. -/
@[irreducible] def ty_exists_rty (ty : A → RefinedType GF) (a : A) : RefinedType GF := ty_exists_rty_def ty a
/-- exist.v:8 (the seal's `seal_eq`). -/
theorem ty_exists_rty_eq : @ty_exists_rty GF _ A = @ty_exists_rty_def GF _ A := by
  unfold ty_exists_rty; rfl

/-- exist.v:18: the record whose ownership predicates go through the seal and whose `ty_has_op_type` is the unsealed
type's; each obligation is upstream's `rewrite ty_exists_rty_eq. by apply: ty_*`. -/
def tyexists_type (ty : A → RefinedType GF) (x : A) : RefinedType GF where
  ty_has_op_type := (ty x).ty_has_op_type
  ty_own := (ty_exists_rty ty x).ty_own
  ty_own_val := (ty_exists_rty ty x).ty_own_val
  ty_share l E hE := by rw [ty_exists_rty_eq]; exact (ty x).ty_share l E hE
  ty_shr_pers l := by rw [ty_exists_rty_eq]; exact (ty x).ty_shr_pers l
  ty_aligned ot mt l h := by rw [ty_exists_rty_eq]; exact (ty x).ty_aligned ot mt l h
  ty_size_eq ot mt v h := by rw [ty_exists_rty_eq]; exact (ty x).ty_size_eq ot mt v h
  ty_deref ot mt l h := by rw [ty_exists_rty_eq]; exact (ty x).ty_deref ot mt l h
  ty_ref ot mt l v h := by rw [ty_exists_rty_eq]; exact (ty x).ty_ref ot mt l v h
  ty_memcast_compat v ot mt st h := by rw [ty_exists_rty_eq]; exact (ty x).ty_memcast_compat v ot mt st h

/-- exist.v:30: `tyexists`. The refinement type whose member at `x` is `ty x`. Under `ty_of_rty` it is the existential
type, written `∃ₜ x, ty x` (the notation below), which specifications use for `rc::exists` inside a type. -/
def tyexists (ty : A → RefinedType GF) : RType GF A := ⟨tyexists_type ty⟩

theorem tyexists_le_l (ty : A → RefinedType GF) (x : A) : TypeLe (x @@ tyexists ty) (ty x) := by
  constructor
  · intro β l; dsimp only [with_refinement_mk, tyexists, tyexists_type]; rw [ty_exists_rty_eq]; exact .rfl
  · intro v; dsimp only [with_refinement_mk, tyexists, tyexists_type]; rw [ty_exists_rty_eq]; exact .rfl
theorem tyexists_le_r (ty : A → RefinedType GF) (x : A) : TypeLe (ty x) (x @@ tyexists ty) := by
  constructor
  · intro β l; dsimp only [with_refinement_mk, tyexists, tyexists_type]; rw [ty_exists_rty_eq]; exact .rfl
  · intro v; dsimp only [with_refinement_mk, tyexists, tyexists_type]; rw [ty_exists_rty_eq]; exact .rfl
theorem tyexists_eq (ty : A → RefinedType GF) (x : A) : TypeEquiv (x @@ tyexists ty) (ty x) :=
  Iris.Std.antisymm (tyexists_le_l ty x) (tyexists_le_r ty x)
/-- exist.v:42: `Proper (pointwise_relation A (⊑) ==> (=) ==> (⊑)) tyexists_type` — the conclusion over the head
`tyexists_type` the instance names, as the dictionary reads a `Proper` (the
spelling `x @@ tyexists ty1`, the same term up to δ, meets no goal under `f_equiv'`'s `apply` once
`unfold_type_equiv`'s `@@` arm has reduced the goal to `tyexists_type ty1 x` — `btree`'s recursive typedef). -/
@[li_proper tyexists_type] theorem ty_exists_rty_le (ty1 ty2 : A → RefinedType GF) (h : ∀ x,TypeLe (ty1 x) (ty2 x)) (x y : A) (he : x = y) :
    TypeLe (tyexists_type ty1 x) (tyexists_type ty2 y) := by
  subst he; exact type_le_trans (tyexists_le_l ty1 x) (type_le_trans (h x) (tyexists_le_r ty2 x))
/-- exist.v:44: `Proper (pointwise_relation A (≡) ==> (=) ==> (≡)) tyexists_type` (the conclusion over the head, as above). -/
@[li_proper tyexists_type] theorem ty_exists_rty_proper (ty1 ty2 : A → RefinedType GF) (h : ∀ x,TypeEquiv (ty1 x) (ty2 x)) (x y : A) (he : x = y) :
    TypeEquiv (tyexists_type ty1 x) (tyexists_type ty2 y) := by
  subst he; exact type_equiv_trans (tyexists_eq ty1 x) (type_equiv_trans (h x) (type_equiv_symm (tyexists_eq ty2 x)))
@[li_instance] instance (priority := 1001 - 1) tyexists_loc_in_bounds (ty : A → RefinedType GF) (β : OwnState) (n : Nat) [∀ x,LocInBounds (ty x) β n] :
    LocInBounds (ty_of_rty (tyexists ty)) β n where
  loc_in_bounds_in_bounds l := by
    dsimp only [ty_of_rty, with_refinement_mk, tyexists, tyexists_type]
    rw [ty_exists_rty_eq]; dsimp only [ty_exists_rty_def]
    iintro ⟨%x,H⟩
    iapply LocInBounds.loc_in_bounds_in_bounds l $$ H

section
open Lean (explicitBinders)
open Lean.TSyntax.Compat in
/-- The levels of `∃ₜ x .. y , p`, innermost first: `ty_of_rty (tyexists (fun x => acc))` for each binder, as the
upstream's notation writes every level (exist.v:55) — the binder forms as core's `∃` (`Lean.expandExplicitBinders`:
`x y : T`, `x y`, `(x : T) (y : U)`). -/
private def expandTyexistsBinders (idents : Array Lean.Syntax) (type? : Option Lean.Syntax) (body : Lean.Syntax) :
    Lean.MacroM Lean.Syntax :=
  let rec loop (i : Nat) (acc : Lean.Syntax) : Lean.MacroM Lean.Syntax := do
    match i with
    | 0 => pure acc
    | i + 1 =>
      let ident := idents[i]![0]
      let acc ← match ident.isIdent, type? with
        | true,  none      => `(ty_of_rty (tyexists fun $ident => $acc))
        | true,  some type => `(ty_of_rty (tyexists fun $ident : $type => $acc))
        | false, none      => `(ty_of_rty (tyexists fun _ => $acc))
        | false, some type => `(ty_of_rty (tyexists fun _ : $type => $acc))
      loop i acc
  loop idents.size body
/-- exist.v:55: `Notation "'∃ₜ' x .. y , p" := (ty_of_rty (tyexists (fun x => .. (ty_of_rty (tyexists (fun y => p))) ..)))`
(`bi_scope`, level 200, `x binder`, as core's `∃`): every level wrapped in `ty_of_rty`, as upstream writes it — a macro wrapping the
outermost level alone would leave the inner ones to the `CoeOut` coercion (`TypeBase.lean`), which the elaborator does
not insert at a nested `tyexists` whose `GF` is still a metavariable (`RType ?GF A` against `RefinedType GF`: the
printed `∃ₜ (y : Int) (ys : List Int), …` of `examples/talk_demo3.c`'s `list_t_rec`, the witness in
`RefinedCTest/Regressions/AutomationTests.lean`, section `tyexists_notation`); upstream's `format` (its printing side) is not
mirrored. -/
scoped syntax (name := tyexists_notation) "∃ₜ " explicitBinders ", " term : term
macro_rules
  | `(∃ₜ $xs:explicitBinders, $b) => do
    let xs := xs.raw[0]
    if xs.getKind == ``Lean.unbracketedExplicitBinders then
      let idents := xs[0].getArgs
      let type? := if xs[1].isNone then none else some xs[1][1]
      expandTyexistsBinders idents type? b
    else if xs.getArgs.all (·.getKind == ``Lean.bracketedExplicitBinders) then
      let mut acc : Lean.Syntax := b
      for binder in xs.getArgs.reverse do
        acc ← expandTyexistsBinders binder[1].getArgs (some binder[3]) acc
      return acc
    else
      Lean.Macro.throwError "unexpected explicit binder"
end

theorem simplify_hyp_place_tyexists (x : A) (l : loc) (β : OwnState) (ty : A → RefinedType GF) (M : LiModal GF) (T : IProp GF) :
    iprop((ty x).ty_own β l -∗ M.li_modal T) ⊢ simplify_hyp ((x @@ tyexists ty).ty_own β l) M T := by
  dsimp only [simplify_hyp, with_refinement_mk, tyexists, tyexists_type]; rw [ty_exists_rty_eq]; exact .rfl
/-- exist.v:66, `[instance simplify_hyp_place_tyexists with 0%N]`; cost 0. -/
@[reducible] def simplify_hyp_place_tyexists_inst := [instance simplify_hyp_place_tyexists with 0]
attribute [instance 1001 - 0, li_instance] simplify_hyp_place_tyexists_inst
theorem simplify_goal_place_tyexists (x : A) (l : loc) (β : OwnState) (ty : A → RefinedType GF) (M : LiModal GF) (T : IProp GF) :
    iprop((ty x).ty_own β l ∗ T) ⊢ simplify_goal M ((x @@ tyexists ty).ty_own β l) T := by
  unfold simplify_goal
  refine Entails.trans ?_ (M.li_modal_intro _)
  iintro ⟨HP,HT⟩; iframe HT
  dsimp only [with_refinement_mk, tyexists, tyexists_type]; rw [ty_exists_rty_eq]; dsimp only [ty_exists_rty_def]
  iexact HP
/-- exist.v:73, `[instance simplify_goal_place_tyexists with 0%N]`; cost 0. -/
@[reducible] def simplify_goal_place_tyexists_inst := [instance simplify_goal_place_tyexists with 0]
attribute [instance 1001 - 0, li_instance] simplify_goal_place_tyexists_inst
theorem simplify_hyp_val_tyexists (x : A) (v : val) (ty : A → RefinedType GF) (M : LiModal GF) (T : IProp GF) :
    iprop((ty x).ty_own_val v -∗ M.li_modal T) ⊢ simplify_hyp ((x @@ tyexists ty).ty_own_val v) M T := by
  dsimp only [simplify_hyp, with_refinement_mk, tyexists, tyexists_type]; rw [ty_exists_rty_eq]; exact .rfl
/-- exist.v:79, `[instance simplify_hyp_val_tyexists with 0%N]`; cost 0. -/
@[reducible] def simplify_hyp_val_tyexists_inst := [instance simplify_hyp_val_tyexists with 0]
attribute [instance 1001 - 0, li_instance] simplify_hyp_val_tyexists_inst
theorem simplify_goal_val_tyexists (x : A) (v : val) (ty : A → RefinedType GF) (M : LiModal GF) (T : IProp GF) :
    iprop((ty x).ty_own_val v ∗ T) ⊢ simplify_goal M ((x @@ tyexists ty).ty_own_val v) T := by
  unfold simplify_goal
  refine Entails.trans ?_ (M.li_modal_intro _)
  iintro ⟨HP,HT⟩; iframe HT
  dsimp only [with_refinement_mk, tyexists, tyexists_type]; rw [ty_exists_rty_eq]; dsimp only [ty_exists_rty_def]
  iexact HP
/-- exist.v:85, `[instance simplify_goal_val_tyexists with 0%N]`; cost 0. -/
@[reducible] def simplify_goal_val_tyexists_inst := [instance simplify_goal_val_tyexists with 0]
attribute [instance 1001 - 0, li_instance] simplify_goal_val_tyexists_inst
@[li_instance] instance (priority := 1001 - 1) simple_subsume_place_tyexists_l (ty1 : A → RefinedType GF) (x : A) (ty2 : RefinedType GF) (P : IProp GF)
    [h : SimpleSubsumePlace (ty1 x) ty2 P] : SimpleSubsumePlace (x @@ tyexists ty1) ty2 P where
  simple_subsume_place l β := by
    dsimp only [with_refinement_mk, tyexists, tyexists_type]; rw [ty_exists_rty_eq]; exact h.simple_subsume_place l β
@[li_instance] instance (priority := 1001 - 1) simple_subsume_place_tyexists_r (ty2 : A → RefinedType GF) (x : A) (ty1 : RefinedType GF) (P : IProp GF)
    [h : SimpleSubsumePlace ty1 (ty2 x) P] : SimpleSubsumePlace ty1 (x @@ tyexists ty2) P where
  simple_subsume_place l β := by
    dsimp only [with_refinement_mk, tyexists, tyexists_type]; rw [ty_exists_rty_eq]; exact h.simple_subsume_place l β
/-- exist.v:98: `opt_pre v1 v2 := opt_pre (ty x) v1 v2`, the obligation upstream's `rewrite … ty_exists_rty_eq …; apply
opt_bin_op`. -/
@[li_instance] instance (priority := 1001 - 1) tyexist_optional (x : A) (ty : A → RefinedType GF) (optty : RefinedType GF) (ot1 ot2 : op_type)
    [h : ∀ x,Optionable (ty x) optty ot1 ot2] : Optionable (x @@ tyexists ty) optty ot1 ot2 where
  opt_pre v1 v2 := (h x).opt_pre v1 v2
  opt_bin_op bty beq v1 v2 σ v := by
    dsimp only [with_refinement_mk, tyexists, tyexists_type]; rw [ty_exists_rty_eq]
    exact (h x).opt_bin_op bty beq v1 v2 σ v
@[li_instance] instance (priority := 1001 - 1) optionable_agree_tyexists (ty2 : A → RefinedType GF) (ty1 : RefinedType GF)
    [∀ x,OptionableAgree (ty2 x) ty1] : OptionableAgree (ty_of_rty (tyexists ty2)) ty1 := ⟨trivial⟩
end RefinedC.Typing
