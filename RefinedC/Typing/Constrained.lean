import RefinedC.Typing.Optional
import RefinedC.Typing.ProgramJudgements
import RefinedC.Typing.TypeBase

/-!
FOLLOWED: RefinedC 2e89846b, typing/constrained.v (BSD).
The complete ownership-constraint record and logical rules retain arbitrary
modalities and both ownership modes. `copy_as_own_constrained` carries upstream's `CopyAs` class premise applied in
the statement; the `[instance …]` definitions are instances through `i2p` at upstream's costs.
-/
namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode
variable {GF : BundledGFunctors} [TypeG GF]

class OwnConstraint (P : OwnState → IProp GF) : Prop where
  own_constraint_persistent : Persistent (P .Shr)
  own_constraint_share (E : CoPset) : (↑shrN : CoPset) ⊆ E → P .Own ⊢ |={E}=> P .Shr
attribute [instance 1001 - 2, li_instance] OwnConstraint.own_constraint_persistent

def own_constrained (P : OwnState → IProp GF) [OwnConstraint P] (ty : RefinedType GF) : RefinedType GF where
  ty_has_op_type := ty.ty_has_op_type
  ty_own β l := iprop(ty.ty_own β l ∗ P β)
  ty_own_val v := iprop(ty.ty_own_val v ∗ P .Own)
  ty_share l E h := by
    iintro ⟨Hl,HP⟩
    imod ty.ty_share l E h $$ Hl with Hl
    imod OwnConstraint.own_constraint_share E h $$ HP with HP
    imodintro; iframe Hl HP
  ty_shr_pers _ := inferInstance
  ty_aligned ot mt l h := by iintro ⟨Hl,_⟩; iapply ty.ty_aligned ot mt l h $$ Hl
  ty_size_eq ot mt v h := by iintro ⟨Hv,_⟩; iapply ty.ty_size_eq ot mt v h $$ Hv
  ty_deref ot mt l h := by
    iintro ⟨Hl,HP⟩
    icases ty.ty_deref ot mt l h $$ Hl with ⟨%v,Hl,Hv⟩
    iexists v; iframe Hl Hv HP
  ty_ref ot mt l v h := by
    iintro Hly Hl ⟨Hv,HP⟩
    iframe HP
    iapply ty.ty_ref ot mt l v h $$ Hly Hl Hv
  ty_memcast_compat v ot mt st h := by
    iintro ⟨Hv,HP⟩
    cases mt with
    | MCNone => itrivial
    | MCCopy =>
      dsimp only
      iframe HP
      have hc := ty.ty_memcast_compat v ot .MCCopy st h
      dsimp only at hc
      iapply hc $$ Hv
    | MCId =>
      dsimp only
      have hc := ty.ty_memcast_compat v ot .MCId st h
      dsimp only at hc
      iapply hc $$ Hv

@[li_proper own_constrained] theorem own_constrained_rty_le (P : OwnState → IProp GF) [OwnConstraint P]
    (ty1 ty2 : RefinedType GF) (h : TypeLe ty1 ty2) : TypeLe (own_constrained P ty1) (own_constrained P ty2) := by
  constructor
  · intro β l; dsimp only [own_constrained]; iintro ⟨H,HP⟩; iframe HP; iapply h.own β l $$ H
  · intro v; dsimp only [own_constrained]; iintro ⟨H,HP⟩; iframe HP; iapply h.value v $$ H

@[li_proper own_constrained] theorem own_constrained_rty_proper (P : OwnState → IProp GF) [OwnConstraint P]
    (ty1 ty2 : RefinedType GF) (h : TypeEquiv ty1 ty2) : TypeEquiv (own_constrained P ty1) (own_constrained P ty2) :=
  Iris.Std.antisymm (own_constrained_rty_le P ty1 ty2 (type_le_of_equiv h))
    (own_constrained_rty_le P ty2 ty1 (type_le_of_equiv (type_equiv_symm h)))

@[li_instance] instance (priority := 1001 - 1) own_constrained_loc_in_bounds (ty : RefinedType GF) (β : OwnState) (n : Nat)
    (P : OwnState → IProp GF) [OwnConstraint P] [LocInBounds ty β n] : LocInBounds (own_constrained P ty) β n where
  loc_in_bounds_in_bounds l := by
    dsimp only [own_constrained]
    iintro ⟨H,_⟩
    iapply LocInBounds.loc_in_bounds_in_bounds l $$ H

/-- constrained.v:41, with upstream's `CopyAs` class premise applied in the statement (`(HC T).(i2p_P)` ↦
`(HC.copy_as_proof T).i2p_P`). -/
theorem copy_as_own_constrained (l : loc) (β : OwnState) (P : OwnState → IProp GF) [OwnConstraint P]
    (ty : RefinedType GF) [HC : CopyAs l β ty] (T : RefinedType GF → IProp GF) :
    iprop(P β -∗ (HC.copy_as_proof T).i2p_P) ⊢ copy_as l β (own_constrained P ty) T := by
  have h := (HC.copy_as_proof T).i2p_proof
  unfold copy_as
  dsimp only [own_constrained]
  iintro HT ⟨Hty,HP⟩
  ihave H := HT $$ HP
  ihave H := h $$ H
  isimp only [copy_as] at H
  iapply H $$ Hty
/-- constrained.v:46, `[instance copy_as_own_constrained]`; cost 1 (the `CopyAs` premise). -/
@[reducible] def copy_as_own_constrained_inst := [instance copy_as_own_constrained]
attribute [instance 1001 - 1, li_instance] copy_as_own_constrained_inst

theorem simplify_hyp_place_own_constrained (P : OwnState → IProp GF) (l : loc) (β : OwnState)
    (ty : RefinedType GF) [OwnConstraint P] (M : LiModal GF) (T : IProp GF) :
    iprop(P β -∗ ty.ty_own β l -∗ M.li_modal T) ⊢ simplify_hyp ((own_constrained P ty).ty_own β l) M T := by
  unfold simplify_hyp; dsimp only [own_constrained]
  iintro HT ⟨Hl,HP⟩; iapply HT $$ HP Hl
/-- constrained.v:52, `[instance simplify_hyp_place_own_constrained with 0%N]`; cost 0. -/
@[reducible] def simplify_hyp_place_own_constrained_inst := [instance simplify_hyp_place_own_constrained with 0]
attribute [instance 1001 - 0, li_instance] simplify_hyp_place_own_constrained_inst

theorem simplify_goal_place_own_constrained (P : OwnState → IProp GF) (l : loc) (β : OwnState)
    (ty : RefinedType GF) [OwnConstraint P] (M : LiModal GF) (T : IProp GF) :
    iprop(ty.ty_own β l ∗ P β ∗ T) ⊢ simplify_goal M ((own_constrained P ty).ty_own β l) T := by
  unfold simplify_goal
  refine Entails.trans ?_ (M.li_modal_intro _)
  dsimp only [own_constrained]
  iintro ⟨Hl,HP,HT⟩; iframe HT; iframe Hl HP
/-- constrained.v:59, `[instance simplify_goal_place_own_constrained with 0%N]`; cost 0. -/
@[reducible] def simplify_goal_place_own_constrained_inst := [instance simplify_goal_place_own_constrained with 0]
attribute [instance 1001 - 0, li_instance] simplify_goal_place_own_constrained_inst

theorem simplify_hyp_val_own_constrained (P : OwnState → IProp GF) (v : val)
    (ty : RefinedType GF) [OwnConstraint P] (M : LiModal GF) (T : IProp GF) :
    iprop(P .Own -∗ ty.ty_own_val v -∗ M.li_modal T) ⊢ simplify_hyp ((own_constrained P ty).ty_own_val v) M T := by
  unfold simplify_hyp; dsimp only [own_constrained]
  iintro HT ⟨Hv,HP⟩; iapply HT $$ HP Hv
/-- constrained.v:66, `[instance simplify_hyp_val_own_constrained with 0%N]`; cost 0. -/
@[reducible] def simplify_hyp_val_own_constrained_inst := [instance simplify_hyp_val_own_constrained with 0]
attribute [instance 1001 - 0, li_instance] simplify_hyp_val_own_constrained_inst

theorem simplify_goal_val_own_constrained (P : OwnState → IProp GF) (v : val)
    (ty : RefinedType GF) [OwnConstraint P] (M : LiModal GF) (T : IProp GF) :
    iprop(ty.ty_own_val v ∗ P .Own ∗ T) ⊢ simplify_goal M ((own_constrained P ty).ty_own_val v) T := by
  unfold simplify_goal
  refine Entails.trans ?_ (M.li_modal_intro _)
  dsimp only [own_constrained]
  iintro ⟨Hv,HP,HT⟩; iframe HT; iframe Hv HP
/-- constrained.v:73, `[instance simplify_goal_val_own_constrained with 0%N]`; cost 0. -/
@[reducible] def simplify_goal_val_own_constrained_inst := [instance simplify_goal_val_own_constrained with 0]
attribute [instance 1001 - 0, li_instance] simplify_goal_val_own_constrained_inst

@[li_instance] instance (priority := 1001 - 1) own_constrained_optional (ty : RefinedType GF) (P : OwnState → IProp GF) (optty : RefinedType GF)
    (ot1 ot2 : op_type) [OwnConstraint P] [Optionable ty optty ot1 ot2] : Optionable (own_constrained P ty) optty ot1 ot2 where
  opt_pre := Optionable.opt_pre (ty := ty) (optty := optty) (ot1 := ot1) (ot2 := ot2)
  opt_bin_op bty beq v1 v2 σ v := by
    dsimp only [own_constrained]
    iintro Hpre H1 H2 Hσ
    cases bty with
    | true =>
      isimp only [ite_true] at H1
      icases H1 with ⟨H1,_⟩
      have h := Optionable.opt_bin_op (ty := ty) (optty := optty) (ot1 := ot1) (ot2 := ot2) true beq v1 v2 σ v
      simp only [ite_true] at h
      iapply h $$ Hpre H1 H2 Hσ
    | false =>
      isimp only [Bool.false_eq_true,ite_false] at H1
      have h := Optionable.opt_bin_op (ty := ty) (optty := optty) (ot1 := ot1) (ot2 := ot2) false beq v1 v2 σ v
      simp only [Bool.false_eq_true,ite_false] at h
      iapply h $$ Hpre H1 H2 Hσ

@[li_instance] instance (priority := 1001 - 1) optionable_agree_own_constrained (P : OwnState → IProp GF) (ty1 ty2 : RefinedType GF)
    [OwnConstraint P] [OptionableAgree ty1 ty2] : OptionableAgree (own_constrained P ty1) ty2 := ⟨trivial⟩
def tyown_constraint (l : loc) (ty : RefinedType GF) (β : OwnState) : IProp GF := ty.ty_own β l
@[li_instance] instance (priority := 1001 - 0) tyown_constraint_own_constraint (l : loc) (ty : RefinedType GF) : OwnConstraint (tyown_constraint l ty) where
  own_constraint_persistent := by dsimp only [tyown_constraint]; infer_instance
  own_constraint_share E h := ty.ty_share l E h

theorem simplify_hyp_place_tyown_constrained (l : loc) (β : OwnState) (ty : RefinedType GF) (M : LiModal GF) (T : IProp GF) :
    iprop(ty.ty_own β l -∗ M.li_modal T) ⊢ simplify_hyp (tyown_constraint l ty β) M T := .rfl
/-- constrained.v:98, `[instance simplify_hyp_place_tyown_constrained with 0%N]`; cost 0. -/
@[reducible] def simplify_hyp_place_tyown_constrained_inst := [instance simplify_hyp_place_tyown_constrained with 0]
attribute [instance 1001 - 0, li_instance] simplify_hyp_place_tyown_constrained_inst
theorem simplify_goal_place_tyown_constrained (l : loc) (β : OwnState) (ty : RefinedType GF) (M : LiModal GF) (T : IProp GF) :
    iprop(ty.ty_own β l ∗ T) ⊢ simplify_goal M (tyown_constraint l ty β) T := by
  unfold simplify_goal
  refine Entails.trans ?_ (M.li_modal_intro _)
  unfold tyown_constraint
  iintro ⟨HP,HT⟩; iframe HT; iexact HP
/-- constrained.v:105, `[instance simplify_goal_place_tyown_constrained with 0%N]`; cost 0. -/
@[reducible] def simplify_goal_place_tyown_constrained_inst := [instance simplify_goal_place_tyown_constrained with 0]
attribute [instance 1001 - 0, li_instance] simplify_goal_place_tyown_constrained_inst

def persistent_own_constraint (P : IProp GF) (_β : OwnState) : IProp GF := iprop(□ P)
@[li_instance] instance (priority := 1001 - 0) persistent_own_constraint_inst (P : IProp GF) : OwnConstraint (persistent_own_constraint P) where
  own_constraint_persistent := by dsimp only [persistent_own_constraint]; infer_instance
  own_constraint_share _ _ := fupd_intro

omit [TypeG GF] in
theorem simplify_hyp_place_persistent_constrained (P : IProp GF) (β : OwnState) (M : LiModal GF) (T : IProp GF) :
    iprop(P -∗ M.li_modal T) ⊢ simplify_hyp (persistent_own_constraint P β) M T := by
  unfold simplify_hyp persistent_own_constraint
  iintro HT #HP; iapply HT $$ HP
omit [TypeG GF] in
/-- constrained.v:126, `[instance simplify_hyp_place_persistent_constrained with 0%N]`; cost 0. -/
@[reducible] def simplify_hyp_place_persistent_constrained_inst := [instance simplify_hyp_place_persistent_constrained with 0]
attribute [instance 1001 - 0, li_instance] simplify_hyp_place_persistent_constrained_inst

omit [TypeG GF] in
theorem simplify_goal_place_persistent_constrained (P : IProp GF) [Persistent P] (β : OwnState) (M : LiModal GF) (T : IProp GF) :
    iprop(P ∗ T) ⊢ simplify_goal M (persistent_own_constraint P β) T := by
  unfold simplify_goal
  refine Entails.trans ?_ (M.li_modal_intro _)
  unfold persistent_own_constraint
  iintro ⟨#HP,HT⟩; iframe HT; iintro !>; iexact HP
omit [TypeG GF] in
/-- constrained.v:133, `[instance simplify_goal_place_persistent_constrained with 0%N]`; cost 1 (the `Persistent` premise). -/
@[reducible] def simplify_goal_place_persistent_constrained_inst := [instance simplify_goal_place_persistent_constrained with 0]
attribute [instance 1001 - 1, li_instance] simplify_goal_place_persistent_constrained_inst

/-- constrained.v:141: `Notation constrained ty P`. The type `ty` with the proposition `P` attached, persistently:
owning a value or a location at `constrained ty P` is owning it at `ty` together with `□ P`. Specifications use it
for `rc::constraints`; with `tyexists` it builds a type from an invariant, as
`RefinedCTest/Guide/HandWritten.lean` does. -/
abbrev constrained (ty : RefinedType GF) (P : IProp GF) : RefinedType GF := own_constrained (persistent_own_constraint P) ty

def nonshr_constraint (P : IProp GF) (β : OwnState) : IProp GF := match β with | .Own => P | .Shr => iprop(True)
@[li_instance] instance (priority := 1001 - 0) nonshr_constraint_own_constraint (P : IProp GF) : OwnConstraint (nonshr_constraint P) where
  own_constraint_persistent := by dsimp only [nonshr_constraint]; infer_instance
  own_constraint_share _ _ := by dsimp only [nonshr_constraint]; iintro _; imodintro; itrivial

omit [TypeG GF] in
theorem simplify_hyp_place_nonshr_constrained (P : IProp GF) (M : LiModal GF) (T : IProp GF) :
    iprop(P -∗ M.li_modal T) ⊢ simplify_hyp (nonshr_constraint P .Own) M T := .rfl
omit [TypeG GF] in
/-- constrained.v:158, `[instance simplify_hyp_place_nonshr_constrained with 0%N]`; cost 0. -/
@[reducible] def simplify_hyp_place_nonshr_constrained_inst := [instance simplify_hyp_place_nonshr_constrained with 0]
attribute [instance 1001 - 0, li_instance] simplify_hyp_place_nonshr_constrained_inst

omit [TypeG GF] in
theorem simplify_goal_place_nonshr_constrained (P : IProp GF) (M : LiModal GF) (T : IProp GF) :
    iprop(P ∗ T) ⊢ simplify_goal M (nonshr_constraint P .Own) T := by
  unfold simplify_goal
  refine Entails.trans ?_ (M.li_modal_intro _)
  unfold nonshr_constraint
  iintro ⟨HP,HT⟩; iframe HT; iexact HP
omit [TypeG GF] in
/-- constrained.v:165, `[instance simplify_goal_place_nonshr_constrained with 0%N]`; cost 0. -/
@[reducible] def simplify_goal_place_nonshr_constrained_inst := [instance simplify_goal_place_nonshr_constrained with 0]
attribute [instance 1001 - 0, li_instance] simplify_goal_place_nonshr_constrained_inst
end RefinedC.Typing
