import RefinedC.Typing.Optional
import RefinedC.Typing.TypeBase
import RefinedC.Typing.ProgramJudgements
import RefinedC.Typing.Boolean
import RefinedC.Iris.OpLifting
/-!
FOLLOWED: RefinedC 2e89846b, typing/optional.v:102–474 (BSD). Full logical
subsumption/copy rules, option-indexed type record and comparison rules.
The operation predicate still quantifies over every possible witness, not only
the selected branch. Comparisons use Optionable's selected semantic certificate.
Trace/case wrappers are expanded, retaining case_destruct's existential Bool;
search registrations and trace payload declarations are deferred.
-/
namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode
variable {GF : BundledGFunctors} [TypeG GF]
@[li_instance] instance (priority := 1001 - 1) simple_subsume_place_optional (ty1 ty2 optty : RefinedType GF) (b1 b2 : Prop)
    (P : IProp GF) [SimpleSubsumePlace ty1 ty2 P] :
    SimpleSubsumePlace (b1 @@ optional ty1 optty) (b2 @@ optional ty2 optty) (iprop(⌜b1 ↔ b2⌝ ∗ P)) where
  simple_subsume_place l β := by
    dsimp only [with_refinement_mk, optional, optional_type]
    iintro ⟨%he,HP⟩ (⟨%hb,H⟩ | ⟨%hb,H⟩)
    · ileft; isplit; · exact pure_intro (he.mp hb)
      iapply SimpleSubsumePlace.simple_subsume_place (ty1 := ty1) (ty2 := ty2) l β $$ HP H
    · iright; iframe H; exact pure_intro (fun h => hb (he.mpr h))

@[li_instance] instance (priority := 1001 - 1) simple_subsume_val_optional (ty1 ty2 optty : RefinedType GF) (b1 b2 : Prop)
    (P : IProp GF) [SimpleSubsumeVal ty1 ty2 P] :
    SimpleSubsumeVal (b1 @@ optional ty1 optty) (b2 @@ optional ty2 optty) (iprop(⌜b1 ↔ b2⌝ ∗ P)) where
  simple_subsume_val v := by
    dsimp only [with_refinement_mk, optional, optional_type]
    iintro ⟨%he,HP⟩ (⟨%hb,H⟩ | ⟨%hb,H⟩)
    · ileft; isplit; · exact pure_intro (he.mp hb)
      iapply SimpleSubsumeVal.simple_subsume_val (ty1 := ty1) (ty2 := ty2) v $$ HP H
    · iright; iframe H; exact pure_intro (fun h => hb (he.mpr h))
theorem subsume_optional_optty_ref {A : Type} (M : LiModal GF) (b : A → Prop) (ty : A → RefinedType GF)
    (optty : RefinedType GF) (l : loc) (β : OwnState) (T : A → IProp GF) :
    iprop(∃ x,⌜¬ b x⌝ ∗ T x) ⊢ subsume (optty.ty_own β l) M (fun x => ((b x) @@ optional (ty x) optty).ty_own β l) T := by
  unfold subsume
  iintro ⟨%x,%hb,HT⟩ H
  iapply M.li_modal_intro; iexists x; iframe HT; dsimp only [with_refinement_mk, optional, optional_type]
  iright; iframe H %hb

/-- optional.v:122. -/
@[reducible] def subsume_optional_optty_ref_inst := [instance subsume_optional_optty_ref]
attribute [instance 1001 - 0, li_instance] subsume_optional_optty_ref_inst

theorem subsume_optional_ty_ref {A : Type} (M : LiModal GF) (b : A → Prop) (ty : A → RefinedType GF)
    (ty' : RefinedType GF) (optty : A → RefinedType GF) (l : loc) (β : OwnState)
    [∀ x,OptionableAgree (ty x) ty'] (T : A → IProp GF) :
    iprop(ty'.ty_own β l -∗ M.li_modal (iprop(∃ x,(ty x).ty_own β l ∗ ⌜b x⌝ ∗ T x))) ⊢
      subsume (ty'.ty_own β l) M (fun x => ((b x) @@ optional (ty x) (optty x)).ty_own β l) T := by
  unfold subsume
  iintro HT H
  ihave HM := HT $$ H
  iapply M.li_modal_bind; iframe HM
  iintro ⟨%x,H,%hb,HT⟩
  iapply M.li_modal_intro; iexists x; iframe HT; dsimp only [with_refinement_mk, optional, optional_type]
  ileft; iframe H %hb

/-- optional.v:133 (cost 1: the `OptionableAgree` premise). -/
@[reducible] def subsume_optional_ty_ref_inst := [instance subsume_optional_ty_ref]
attribute [instance 1001 - 1, li_instance] subsume_optional_ty_ref_inst
theorem subsume_optional_val_optty_ref {A : Type} (M : LiModal GF) (b : A → Prop) (ty : A → RefinedType GF)
    (optty : RefinedType GF) (v : val) (T : A → IProp GF) :
    iprop(∃ x,⌜¬ b x⌝ ∗ T x) ⊢ subsume (optty.ty_own_val v) M (fun x => ((b x) @@ optional (ty x) optty).ty_own_val v) T := by
  unfold subsume
  iintro ⟨%x,%hb,HT⟩ H
  iapply M.li_modal_intro; iexists x; iframe HT; dsimp only [with_refinement_mk, optional, optional_type]
  iright; iframe H %hb

/-- optional.v:139. -/
@[reducible] def subsume_optional_val_optty_ref_inst := [instance subsume_optional_val_optty_ref]
attribute [instance 1001 - 0, li_instance] subsume_optional_val_optty_ref_inst

theorem subsume_optional_val_ty_ref {A : Type} (M : LiModal GF) (b : A → Prop) (ty : A → RefinedType GF)
    (ty' : RefinedType GF) (optty : A → RefinedType GF) (v : val)
    [∀ x,OptionableAgree (ty x) ty'] (T : A → IProp GF) :
    iprop(ty'.ty_own_val v -∗ M.li_modal (iprop(∃ x,(ty x).ty_own_val v ∗ ⌜b x⌝ ∗ T x))) ⊢
      subsume (ty'.ty_own_val v) M (fun x => ((b x) @@ optional (ty x) (optty x)).ty_own_val v) T := by
  unfold subsume
  iintro HT H
  ihave HM := HT $$ H
  iapply M.li_modal_bind; iframe HM
  iintro ⟨%x,H,%hb,HT⟩
  iapply M.li_modal_intro; iexists x; iframe HT; dsimp only [with_refinement_mk, optional, optional_type]
  ileft; iframe H %hb

/-- optional.v:149 (cost 1: the `OptionableAgree` premise). -/
@[reducible] def subsume_optional_val_ty_ref_inst := [instance subsume_optional_val_ty_ref]
attribute [instance 1001 - 1, li_instance] subsume_optional_val_ty_ref_inst

private theorem optional_compare (bty beq : Bool) (v1 v2 : val) (ty optty : RefinedType GF) (ot1 ot2 : op_type)
    [Optionable ty optty ot1 ot2] (T : val → RefinedType GF → IProp GF) :
    iprop(Optionable.opt_pre (ty := ty) (optty := optty) (ot1 := ot1) (ot2 := ot2) v1 v2 ∧
      ((if bty then ty.ty_own_val v1 else optty.ty_own_val v1) -∗
        T (i2v (bool_to_Z (bty ^^ beq)) i32) ((bty ^^ beq) @@ boolean i32))) ⊢
    typed_bin_op v1 (if bty then ty.ty_own_val v1 else optty.ty_own_val v1) v2 (optty.ty_own_val v2)
      (if beq then EqOp i32 else NeOp i32) ot1 ot2 T := by
  unfold typed_bin_op typed_val_expr
  iintro HT H1 H2 %Φ HΦ
  iapply wp_binop_det (i2v (bool_to_Z (bty ^^ beq)) i32)
  iintro %σ Hσ
  iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
  iintro HE
  isplit
  · iintro %v
    ihave Hpre := and_elim_l $$ HT
    ihave %hb := Optionable.opt_bin_op (ty := ty) (optty := optty) (ot1 := ot1) (ot2 := ot2) bty beq v1 v2 σ v $$ Hpre H1 H2 Hσ
    ipureintro
    rw [val_of_Z_bool] at hb
    exact hb.trans (by simp only [Option.some.injEq,eq_comm])
  · inext; imod HE; imodintro; iframe Hσ
    ihave HT := and_elim_r $$ HT
    iapply HΦ $$ %(i2v (bool_to_Z (bty ^^ beq)) i32) %((bty ^^ beq) @@ boolean i32) [ ] [HT H1]
    · dsimp only [with_refinement_mk, boolean, generic_boolean, generic_boolean_type,represents_boolean]
      iexists (bool_to_Z (bty ^^ beq))
      isplit; · exact pure_intro (i2v_bool_Some (bty ^^ beq) i32)
      exact pure_intro rfl
    · iapply HT $$ H1
/-- optional.v:152: the trace payloads of `type_eq_optional_refined` and `type_neq_optional`. -/
inductive trace_optional where
  | TraceOptionalEq (P : Prop)
  | TraceOptionalNe (P : Prop)

/-- optional.v:156, in upstream's `case_if`/`li_trace` form. -/
theorem type_eq_optional_refined (v1 v2 : val) (ty optty : RefinedType GF) (ot1 ot2 : op_type)
    [Optionable ty optty ot1 ot2] (b : Prop) (T : val → RefinedType GF → IProp GF) :
    iprop(Optionable.opt_pre (ty := ty) (optty := optty) (ot1 := ot1) (ot2 := ot2) v1 v2 ∧
      case_if b
        (li_trace (trace_optional.TraceOptionalEq b)
          (iprop(ty.ty_own_val v1 -∗ T (i2v (bool_to_Z false) i32) (false @@ boolean i32))))
        (li_trace (trace_optional.TraceOptionalEq (¬ b))
          (iprop(optty.ty_own_val v1 -∗ T (i2v (bool_to_Z true) i32) (true @@ boolean i32))))) ⊢
    typed_bin_op v1 ((b @@ optional ty optty).ty_own_val v1) v2 (optty.ty_own_val v2)
      (EqOp i32) ot1 ot2 T := by
  dsimp only [case_if, li_trace]
  unfold typed_bin_op
  iintro HT H1 H2
  isimp only [with_refinement_mk, optional, optional_type] at H1
  icases H1 with (⟨%hb,H1⟩ | ⟨%hb,H1⟩)
  · have h := optional_compare (GF := GF) true true v1 v2 ty optty ot1 ot2 T
    simp only [typed_bin_op,↓reduceIte,Bool.xor_self] at h
    iapply h $$ [HT] H1 H2
    isplit
    · iapply and_elim_l $$ HT
    · ihave HT := and_elim_r $$ HT
      ihave HT := and_elim_l $$ HT
      iintro H; iapply HT $$ %hb H
  · have h := optional_compare (GF := GF) false true v1 v2 ty optty ot1 ot2 T
    simp only [typed_bin_op,Bool.false_eq_true,↓reduceIte,Bool.false_xor] at h
    iapply h $$ [HT] H1 H2
    isplit
    · iapply and_elim_l $$ HT
    · ihave HT := and_elim_r $$ HT
      ihave HT := and_elim_r $$ HT
      iintro H; iapply HT $$ %hb H

/-- optional.v:190 (cost 1: the `Optionable` premise). -/
@[reducible] def type_eq_optional_refined_inst := [instance type_eq_optional_refined]
attribute [instance 1001 - 1, li_instance] type_eq_optional_refined_inst

theorem type_eq_optional_neq (v1 v2 : val) (ty optty : RefinedType GF) (ot1 ot2 : op_type)
    [Optionable ty optty ot1 ot2] (T : val → RefinedType GF → IProp GF) :
    iprop(Optionable.opt_pre (ty := ty) (optty := optty) (ot1 := ot1) (ot2 := ot2) v1 v2 ∧
      (∀ v,ty.ty_own_val v1 -∗ T v (false @@ boolean i32))) ⊢
      typed_bin_op v1 (ty.ty_own_val v1) v2 (optty.ty_own_val v2) (EqOp i32) ot1 ot2 T := by
  have h := optional_compare (GF := GF) true true v1 v2 ty optty ot1 ot2 T
  simp only [↓reduceIte,Bool.xor_self] at h
  iintro H; iapply h
  isplit
  · iapply and_elim_l $$ H
  · ihave H := and_elim_r $$ H; iintro H1; iapply H $$ H1

/-- optional.v:209 (cost 1: the `Optionable` premise). -/
@[reducible] def type_eq_optional_neq_inst := [instance type_eq_optional_neq]
attribute [instance 1001 - 1, li_instance] type_eq_optional_neq_inst

/-- optional.v:212, in upstream's `case_if`/`li_trace` form. -/
theorem type_neq_optional (v1 v2 : val) (ty optty : RefinedType GF) (ot1 ot2 : op_type)
    [Optionable ty optty ot1 ot2] (b : Prop) (T : val → RefinedType GF → IProp GF) :
    iprop(Optionable.opt_pre (ty := ty) (optty := optty) (ot1 := ot1) (ot2 := ot2) v1 v2 ∧
      case_if b
        (li_trace (trace_optional.TraceOptionalNe b)
          (iprop(ty.ty_own_val v1 -∗ T (i2v (bool_to_Z true) i32) (true @@ boolean i32))))
        (li_trace (trace_optional.TraceOptionalNe (¬ b))
          (iprop(optty.ty_own_val v1 -∗ T (i2v (bool_to_Z false) i32) (false @@ boolean i32))))) ⊢
    typed_bin_op v1 ((b @@ optional ty optty).ty_own_val v1) v2 (optty.ty_own_val v2)
      (NeOp i32) ot1 ot2 T := by
  dsimp only [case_if, li_trace]
  unfold typed_bin_op
  iintro HT H1 H2
  isimp only [with_refinement_mk, optional, optional_type] at H1
  icases H1 with (⟨%hb,H1⟩ | ⟨%hb,H1⟩)
  · have h := optional_compare (GF := GF) true false v1 v2 ty optty ot1 ot2 T
    simp only [typed_bin_op,Bool.false_eq_true,↓reduceIte,Bool.xor_false] at h
    iapply h $$ [HT] H1 H2
    isplit
    · iapply and_elim_l $$ HT
    · ihave HT := and_elim_r $$ HT
      ihave HT := and_elim_l $$ HT
      iintro H; iapply HT $$ %hb H
  · have h := optional_compare (GF := GF) false false v1 v2 ty optty ot1 ot2 T
    simp only [typed_bin_op,Bool.false_eq_true,↓reduceIte,Bool.xor_self] at h
    iapply h $$ [HT] H1 H2
    isplit
    · iapply and_elim_l $$ HT
    · ihave HT := and_elim_r $$ HT
      ihave HT := and_elim_r $$ HT
      iintro H; iapply HT $$ %hb H

/-- optional.v:246 (cost 1: the `Optionable` premise). -/
@[reducible] def type_neq_optional_inst := [instance type_neq_optional]
attribute [instance 1001 - 1, li_instance] type_neq_optional_inst

@[li_instance] instance (priority := 1001 - 2) optional_copyable (b : Prop) (ty optty : RefinedType GF) [Copyable ty] [Copyable optty] :
    Copyable (b @@ optional ty optty) where
  copy_own_persistent _ := by dsimp only [with_refinement_mk, optional, optional_type]; infer_instance
  copy_shr_acc E ot l hE hot := by
    dsimp only [with_refinement_mk, optional, optional_type]
    iintro (⟨%hb,H⟩ | ⟨%hb,H⟩)
    · imod Copyable.copy_shr_acc (ty := ty) E ot l hE hot.1 $$ H with ⟨Hly,%q,%v,Hmt,Hv,Hclose⟩
      imodintro; iframe Hly; iexists q,v; iframe Hmt Hclose
      inext; ileft; iframe Hv %hb
    · imod Copyable.copy_shr_acc (ty := optty) E ot l hE hot.2 $$ H with ⟨Hly,%q,%v,Hmt,Hv,Hclose⟩
      imodintro; iframe Hly; iexists q,v; iframe Hmt Hclose
      inext; iright; iframe Hv %hb
end RefinedC.Typing
namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode
variable {GF : BundledGFunctors} [TypeG GF] {A : Type}
def optionalO_type (ty : A → RefinedType GF) (optty : RefinedType GF) (b : Option A) : RefinedType GF where
  ty_has_op_type ot mt := (∀ x,(ty x).ty_has_op_type ot mt) ∧ optty.ty_has_op_type ot mt
  ty_own β l := (b.elim optty ty).ty_own β l
  ty_own_val v := (b.elim optty ty).ty_own_val v
  ty_share l E h := (b.elim optty ty).ty_share l E h
  ty_shr_pers _ := inferInstance
  ty_aligned ot mt l h := by cases b with
    | none => exact optty.ty_aligned ot mt l h.2
    | some x => exact (ty x).ty_aligned ot mt l (h.1 x)
  ty_size_eq ot mt v h := by cases b with
    | none => exact optty.ty_size_eq ot mt v h.2
    | some x => exact (ty x).ty_size_eq ot mt v (h.1 x)
  ty_deref ot mt l h := by cases b with
    | none => exact optty.ty_deref ot mt l h.2
    | some x => exact (ty x).ty_deref ot mt l (h.1 x)
  ty_ref ot mt l v h := by cases b with
    | none => exact optty.ty_ref ot mt l v h.2
    | some x => exact (ty x).ty_ref ot mt l v (h.1 x)
  ty_memcast_compat v ot mt st h := by cases b with
    | none => exact optty.ty_memcast_compat v ot mt st h.2
    | some x => exact (ty x).ty_memcast_compat v ot mt st (h.1 x)
def optionalO (ty : A → RefinedType GF) (optty : RefinedType GF) : RType GF (Option A) := ⟨optionalO_type ty optty⟩
/-- optional.v:294: `Proper (pointwise_relation A (⊑) ==> (⊑) ==> (eq) ==> (⊑)) optionalO_type` — the conclusion over
the head `optionalO_type` the instance names (the `b1 @@ optionalO
ty1 ot1` spelling, the same term up to δ, meets no goal under `f_equiv'`'s `apply` after `unfold_type_equiv`'s `@@` arm). -/
@[li_proper optionalO_type] theorem optionalO_type_le (ty1 ty2 : A → RefinedType GF) (ot1 ot2 : RefinedType GF)
    (ht : ∀ x,TypeLe (ty1 x) (ty2 x)) (ho : TypeLe ot1 ot2) (b1 b2 : Option A) (hb : b1 = b2) :
    TypeLe (optionalO_type ty1 ot1 b1) (optionalO_type ty2 ot2 b2) := by
  subst b2; cases b1 with
  | none => exact ⟨ho.own,ho.value⟩
  | some x => exact ⟨(ht x).own,(ht x).value⟩
/-- optional.v:296: `Proper (pointwise_relation A (≡) ==> (≡) ==> (eq) ==> (≡)) optionalO_type` (the conclusion over
the head, as above). -/
@[li_proper optionalO_type] theorem optionalO_type_proper (ty1 ty2 : A → RefinedType GF) (ot1 ot2 : RefinedType GF)
    (ht : ∀ x,TypeEquiv (ty1 x) (ty2 x)) (ho : TypeEquiv ot1 ot2) (b1 b2 : Option A) (hb : b1 = b2) :
    TypeEquiv (optionalO_type ty1 ot1 b1) (optionalO_type ty2 ot2 b2) := by
  subst b2; cases b1 with
  | none => exact ⟨ho.own,ho.value⟩
  | some x => exact ⟨(ht x).own,(ht x).value⟩
@[li_instance] instance (priority := 1001 - 2) optionalO_loc_in_bounds (ty : A → RefinedType GF) (e : Option A) (ot : RefinedType GF) (β : OwnState) (n : Nat)
    [∀ x,LocInBounds (ty x) β n] [LocInBounds ot β n] : LocInBounds (e @@ optionalO ty ot) β n where
  loc_in_bounds_in_bounds l := by
    cases e with
    | none => exact LocInBounds.loc_in_bounds_in_bounds (ty := ot) l
    | some x => exact LocInBounds.loc_in_bounds_in_bounds (ty := ty x) l
@[li_instance] instance (priority := 1001 - 1) simple_subsume_place_optionalO (ty1 ty2 : A → RefinedType GF) (ot : RefinedType GF) (b : Option A)
    (P : IProp GF) [∀ x,SimpleSubsumePlace (ty1 x) (ty2 x) P] :
    SimpleSubsumePlace (b @@ optionalO ty1 ot) (b @@ optionalO ty2 ot) P where
  simple_subsume_place l β := by
    cases b with
    | none => dsimp only [with_refinement_mk, optionalO, optionalO_type,Option.elim]; iintro _ H; iexact H
    | some x => exact SimpleSubsumePlace.simple_subsume_place (ty1 := ty1 x) (ty2 := ty2 x) l β
theorem simpl_hyp_optionalO_Some (ty : A → RefinedType GF) (optty : RefinedType GF) (l : loc) (β : OwnState) (x : A)
    (M : LiModal GF) (T : IProp GF) :
    iprop((ty x).ty_own β l -∗ M.li_modal T) ⊢ simplify_hyp (((some x) @@ optionalO ty optty).ty_own β l) M T := .rfl

/-- optional.v:321: `[instance simpl_hyp_optionalO_Some with 0%N]`. -/
@[reducible] def simpl_hyp_optionalO_Some_inst := [instance simpl_hyp_optionalO_Some with 0]
attribute [instance 1001 - 0, li_instance] simpl_hyp_optionalO_Some_inst

theorem simpl_hyp_optionalO_None (ty : A → RefinedType GF) (optty : RefinedType GF) (l : loc) (β : OwnState)
    (M : LiModal GF) (T : IProp GF) :
    iprop(optty.ty_own β l -∗ M.li_modal T) ⊢ simplify_hyp (((none) @@ optionalO ty optty).ty_own β l) M T := .rfl

/-- optional.v:326: `[instance simpl_hyp_optionalO_None with 0%N]`. -/
@[reducible] def simpl_hyp_optionalO_None_inst := [instance simpl_hyp_optionalO_None with 0]
attribute [instance 1001 - 0, li_instance] simpl_hyp_optionalO_None_inst

theorem simpl_hyp_optionalO_Some_val (ty : A → RefinedType GF) (optty : RefinedType GF) (v : val) (x : A)
    (M : LiModal GF) (T : IProp GF) :
    iprop((ty x).ty_own_val v -∗ M.li_modal T) ⊢ simplify_hyp (((some x) @@ optionalO ty optty).ty_own_val v) M T := .rfl

/-- optional.v:331: `[instance simpl_hyp_optionalO_Some_val with 0%N]`. -/
@[reducible] def simpl_hyp_optionalO_Some_val_inst := [instance simpl_hyp_optionalO_Some_val with 0]
attribute [instance 1001 - 0, li_instance] simpl_hyp_optionalO_Some_val_inst

theorem simpl_hyp_optionalO_None_val (ty : A → RefinedType GF) (optty : RefinedType GF) (v : val)
    (M : LiModal GF) (T : IProp GF) :
    iprop(optty.ty_own_val v -∗ M.li_modal T) ⊢ simplify_hyp (((none) @@ optionalO ty optty).ty_own_val v) M T := .rfl

/-- optional.v:336: `[instance simpl_hyp_optionalO_None_val with 0%N]`. -/
@[reducible] def simpl_hyp_optionalO_None_val_inst := [instance simpl_hyp_optionalO_None_val with 0]
attribute [instance 1001 - 0, li_instance] simpl_hyp_optionalO_None_val_inst

theorem subsume_optionalO_optty {B : Type} (M : LiModal GF) (ty : B → A → RefinedType GF)
    (optty : RefinedType GF) (l : loc) (β : OwnState) (b : B → Option A) (T : B → IProp GF) :
    iprop(∃ x,⌜b x = none⌝ ∗ T x) ⊢ subsume (optty.ty_own β l) M (fun x => ((b x) @@ optionalO (ty x) optty).ty_own β l) T := by
  unfold subsume
  iintro ⟨%x,%he,HT⟩ H
  iapply M.li_modal_intro; iexists x; iframe HT
  dsimp only; rw [he]; dsimp only [with_refinement_mk, optionalO, optionalO_type,Option.elim]; iexact H

/-- optional.v:343. -/
@[reducible] def subsume_optionalO_optty_inst := [instance subsume_optionalO_optty]
attribute [instance 1001 - 0, li_instance] subsume_optionalO_optty_inst

theorem subsume_optionalO_ty {B : Type} (M : LiModal GF) (ty : B → A → RefinedType GF)
    (optty : B → RefinedType GF) (l : loc) (β : OwnState) (b : B → Option A) (ty' : RefinedType GF)
    [∀ y x,OptionableAgree (ty y x) ty'] (T : B → IProp GF) :
    iprop(ty'.ty_own β l -∗ M.li_modal (iprop(∃ y x,⌜b y = some x⌝ ∗ (ty y x).ty_own β l ∗ T y))) ⊢
      subsume (ty'.ty_own β l) M (fun y => ((b y) @@ optionalO (ty y) (optty y)).ty_own β l) T := by
  unfold subsume
  iintro HT H
  ihave HM := HT $$ H
  iapply M.li_modal_bind; iframe HM
  iintro ⟨%y,%x,%he,H,HT⟩
  iapply M.li_modal_intro; iexists y; iframe HT
  dsimp only; rw [he]; dsimp only [with_refinement_mk, optionalO, optionalO_type,Option.elim]; iexact H

/-- optional.v:354 (cost 1: the `OptionableAgree` premise). -/
@[reducible] def subsume_optionalO_ty_inst := [instance subsume_optionalO_ty]
attribute [instance 1001 - 1, li_instance] subsume_optionalO_ty_inst

theorem subsume_optionalO_optty_val {B : Type} (M : LiModal GF) (ty : B → A → RefinedType GF)
    (optty : RefinedType GF) (v : val) (b : B → Option A) (T : B → IProp GF) :
    iprop(∃ x,⌜b x = none⌝ ∗ T x) ⊢ subsume (optty.ty_own_val v) M (fun x => ((b x) @@ optionalO (ty x) optty).ty_own_val v) T := by
  unfold subsume
  iintro ⟨%x,%he,HT⟩ H
  iapply M.li_modal_intro; iexists x; iframe HT
  dsimp only; rw [he]; dsimp only [with_refinement_mk, optionalO, optionalO_type,Option.elim]; iexact H

/-- optional.v:360. -/
@[reducible] def subsume_optionalO_optty_val_inst := [instance subsume_optionalO_optty_val]
attribute [instance 1001 - 0, li_instance] subsume_optionalO_optty_val_inst

theorem subsume_optionalO_ty_val {B : Type} (M : LiModal GF) (ty : B → A → RefinedType GF)
    (optty : B → RefinedType GF) (v : val) (b : B → Option A) (ty' : RefinedType GF)
    [∀ y x,OptionableAgree (ty y x) ty'] (T : B → IProp GF) :
    iprop(ty'.ty_own_val v -∗ M.li_modal (iprop(∃ y x,⌜b y = some x⌝ ∗ (ty y x).ty_own_val v ∗ T y))) ⊢
      subsume (ty'.ty_own_val v) M (fun y => ((b y) @@ optionalO (ty y) (optty y)).ty_own_val v) T := by
  unfold subsume
  iintro HT H
  ihave HM := HT $$ H
  iapply M.li_modal_bind; iframe HM
  iintro ⟨%y,%x,%he,H,HT⟩
  iapply M.li_modal_intro; iexists y; iframe HT
  dsimp only; rw [he]; dsimp only [with_refinement_mk, optionalO, optionalO_type,Option.elim]; iexact H

/-- optional.v:371 (cost 1: the `OptionableAgree` premise). -/
@[reducible] def subsume_optionalO_ty_val_inst := [instance subsume_optionalO_ty_val]
attribute [instance 1001 - 1, li_instance] subsume_optionalO_ty_val_inst

theorem subsume_optional_optionalO_val {B : Type} (M : LiModal GF) (ty optty : RefinedType GF)
    (b : Prop) (v : val) (T : B → IProp GF) :
    iprop(∃ x,T x) ⊢ subsume ((b @@ optional ty optty).ty_own_val v) M
      (fun _ : B => (ty_of_rty (optionalO (fun _ : Unit => ty) optty)).ty_own_val v) T := by
  unfold subsume
  dsimp only [with_refinement_mk, optional, optional_type,ty_of_rty,optionalO]
  iintro ⟨%x,HT⟩ (⟨_,H⟩ | ⟨_,H⟩)
  · iapply M.li_modal_intro; iexists x; iframe HT; iexists some (); dsimp only [with_refinement_mk, optionalO, optionalO_type,Option.elim]; iexact H
  · iapply M.li_modal_intro; iexists x; iframe HT; iexists (none : Option Unit); dsimp only [with_refinement_mk, optionalO, optionalO_type,Option.elim]; iexact H


/-- optional.v:381. -/
@[reducible] def subsume_optional_optionalO_val_inst := [instance subsume_optional_optionalO_val]
attribute [instance 1001 - 0, li_instance] subsume_optional_optionalO_val_inst

/-- optional.v:384: the trace payload of the `optionalO` comparisons and `read_optionalO_case`. -/
inductive trace_optionalO where
  | TraceOptionalO

end RefinedC.Typing

namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode
variable {GF : BundledGFunctors} [TypeG GF]
/-- optional.v:387, in upstream's `case_destruct`/`li_trace` form (`default inhabitant b` ↦ `b.getD default`, the
`if b is Some x then … else …` forms through `Option.elim`/`isSome`: the dictionary). -/
theorem type_eq_optionalO {A : Type} (v1 v2 : val) (ty : A → RefinedType GF) (optty : RefinedType GF)
    (ot1 ot2 : op_type) [hopt : ∀ x,Optionable (ty x) optty ot1 ot2] (b : Option A) [Inhabited A]
    (T : val → RefinedType GF → IProp GF) :
    iprop(@Optionable.opt_pre GF _ (ty (b.getD default)) optty ot1 ot2 (hopt (b.getD default)) v1 v2 ∧
      case_destruct b (fun b _ => li_trace (trace_optionalO.TraceOptionalO, b)
        (iprop(∀ v,(b.elim optty ty).ty_own_val v1 -∗
          T v ((if b.isSome then false else true) @@ boolean i32))))) ⊢
      typed_bin_op v1 ((b @@ optionalO ty optty).ty_own_val v1) v2 (optty.ty_own_val v2)
        (EqOp i32) ot1 ot2 T := by
  dsimp only [case_destruct, li_trace]
  unfold typed_bin_op
  cases b with
  | none =>
    simp only [with_refinement_mk, optionalO, optionalO_type,Option.elim,Option.getD,Option.isSome]
    iintro HT H1 H2
    isimp only [Bool.false_eq_true,ite_false] at HT
    have h := @optional_compare GF _ false true v1 v2 (ty default) optty ot1 ot2 (hopt ((none : Option A).getD default)) T
    simp only [typed_bin_op,Bool.false_eq_true,↓reduceIte,Bool.false_xor] at h
    iapply h $$ [HT] H1 H2
    isplit
    · iapply and_elim_l $$ HT
    · ihave HT := and_elim_r $$ HT
      icases HT with ⟨%flag,HT⟩
      iintro H; iapply HT $$ H
  | some x =>
    simp only [with_refinement_mk, optionalO, optionalO_type,Option.elim,Option.getD,Option.isSome]
    iintro HT H1 H2
    isimp only [ite_true] at HT
    have h := @optional_compare GF _ true true v1 v2 (ty x) optty ot1 ot2 (hopt ((some x).getD default)) T
    simp only [typed_bin_op,↓reduceIte,Bool.xor_self] at h
    iapply h $$ [HT] H1 H2
    isplit
    · iapply and_elim_l $$ HT
    · ihave HT := and_elim_r $$ HT
      icases HT with ⟨%flag,HT⟩
      iintro H; iapply HT $$ H

/-- optional.v:419 (cost 2: the `Optionable` and `Inhabited` premises). -/
@[reducible] def type_eq_optionalO_inst := [instance type_eq_optionalO]
attribute [instance 1001 - 2, li_instance] type_eq_optionalO_inst

/-- optional.v:422, as `type_eq_optionalO`. -/
theorem type_neq_optionalO {A : Type} (v1 v2 : val) (ty : A → RefinedType GF) (optty : RefinedType GF)
    (ot1 ot2 : op_type) [hopt : ∀ x,Optionable (ty x) optty ot1 ot2] (b : Option A) [Inhabited A]
    (T : val → RefinedType GF → IProp GF) :
    iprop(@Optionable.opt_pre GF _ (ty (b.getD default)) optty ot1 ot2 (hopt (b.getD default)) v1 v2 ∧
      case_destruct b (fun b _ => li_trace (trace_optionalO.TraceOptionalO, b)
        (iprop(∀ v,(b.elim optty ty).ty_own_val v1 -∗
          T v ((if b.isSome then true else false) @@ boolean i32))))) ⊢
      typed_bin_op v1 ((b @@ optionalO ty optty).ty_own_val v1) v2 (optty.ty_own_val v2)
        (NeOp i32) ot1 ot2 T := by
  dsimp only [case_destruct, li_trace]
  unfold typed_bin_op
  cases b with
  | none =>
    simp only [with_refinement_mk, optionalO, optionalO_type,Option.elim,Option.getD,Option.isSome]
    iintro HT H1 H2
    isimp only [Bool.false_eq_true,ite_false] at HT
    have h := @optional_compare GF _ false false v1 v2 (ty default) optty ot1 ot2 (hopt ((none : Option A).getD default)) T
    simp only [typed_bin_op,Bool.false_eq_true,↓reduceIte,Bool.xor_self] at h
    iapply h $$ [HT] H1 H2
    isplit
    · iapply and_elim_l $$ HT
    · ihave HT := and_elim_r $$ HT
      icases HT with ⟨%flag,HT⟩
      iintro H; iapply HT $$ H
  | some x =>
    simp only [with_refinement_mk, optionalO, optionalO_type,Option.elim,Option.getD,Option.isSome]
    iintro HT H1 H2
    isimp only [ite_true] at HT
    have h := @optional_compare GF _ true false v1 v2 (ty x) optty ot1 ot2 (hopt ((some x).getD default)) T
    simp only [typed_bin_op,Bool.false_eq_true,↓reduceIte,Bool.xor_false] at h
    iapply h $$ [HT] H1 H2
    isplit
    · iapply and_elim_l $$ HT
    · ihave HT := and_elim_r $$ HT
      icases HT with ⟨%flag,HT⟩
      iintro H; iapply HT $$ H

/-- optional.v:453 (cost 2). -/
@[reducible] def type_neq_optionalO_inst := [instance type_neq_optionalO]
attribute [instance 1001 - 2, li_instance] type_neq_optionalO_inst

end RefinedC.Typing
namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode
variable {GF : BundledGFunctors} [TypeG GF] {A : Type}

/-- optional.v:456, in upstream's `case_destruct`/`li_trace` form. -/
theorem read_optionalO_case (E : CoPset) (l : loc) (b : Option A) (ty : A → RefinedType GF) (optty : RefinedType GF)
    (ot : op_type) (mc a : Bool) (T : val → RefinedType GF → RefinedType GF → IProp GF) :
    case_destruct b (fun b _ => li_trace (trace_optionalO.TraceOptionalO, b)
      (typed_read_end a E l .Own (b.elim optty ty) ot mc T)) ⊢
      typed_read_end a E l .Own (b @@ optionalO ty optty) ot mc T := by
  dsimp only [case_destruct, li_trace]
  dsimp only [typed_read_end,with_refinement_mk, optionalO, optionalO_type]
  iintro ⟨%flag,H⟩; iexact H

/-- optional.v:462, `| 1001`; cost 1001, upstream's maximum and the scale's base, so the instance sits below
`typed_read_end_simpl_inst` (cost 1000) as the upstream places it. -/
@[reducible] def read_optionalO_case_inst := [instance read_optionalO_case]
attribute [instance 1001 - 1001, li_instance] read_optionalO_case_inst

@[li_instance] instance (priority := 1001 - 2) optionalO_copyable (ty : A → RefinedType GF) (optty : RefinedType GF) (x : Option A)
    [∀ x,Copyable (ty x)] [Copyable optty] : Copyable (x @@ optionalO ty optty) where
  copy_own_persistent v := by cases x <;> dsimp only [with_refinement_mk, optionalO, optionalO_type,Option.elim] <;> infer_instance
  copy_shr_acc E ot l hE hot := by
    cases x with
    | none => exact Copyable.copy_shr_acc (ty := optty) E ot l hE hot.2
    | some x => exact Copyable.copy_shr_acc (ty := ty x) E ot l hE (hot.1 x)
end RefinedC.Typing
