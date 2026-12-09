import RefinedC.Typing.PointerBounds
import RefinedC.Typing.ProgramSubsumption
import RefinedC.Typing.OptionalExtras
import RefinedC.Typing.IntExtras
import RefinedC.Typing.PointerPlaces
import RefinedC.Iris.PointerCompare
/-!
FOLLOWED: RefinedC 2e89846b, typing/own.v:43–55,73–111,131–134,154–191,310–358 (BSD).
Ownership subsumption, pointer control and context rules retain the source
minimum ownership state, generic modalities and additive resource premises.
The source search seal place' is a transparent alias; search is deferred.
-/
namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode Iris.ProgramLogic
variable {GF : BundledGFunctors} [TypeG GF]

theorem frac_ptr_mono {A : Type} (M : LiModal GF) (ty1 : RefinedType GF) (ty2 : A → RefinedType GF)
    (l : loc) (β β' : OwnState) (p : loc) (p' : A → loc) (T : A → IProp GF) :
    iprop(ty1.ty_own (own_state_min β β') p -∗ M.li_modal (iprop(∃ x,⌜p = p' x⌝ ∗
      (ty2 x).ty_own (own_state_min β β') p ∗ T x))) ⊢
      subsume ((p @@ frac_ptr β' ty1).ty_own β l) M
        (fun x => ((p' x) @@ frac_ptr β' (ty2 x)).ty_own β l) T := by
  dsimp only [subsume,with_refinement_mk, frac_ptr, frac_ptr_type]
  iintro HT ⟨Hly,Hm,H⟩
  ihave HM := HT $$ H
  iapply M.li_modal_bind; iframe HM
  iintro ⟨%x,%he,H,HT⟩
  iapply M.li_modal_intro; iexists x; rw [← he]; iframe Hly Hm H HT


/-- own.v:50. -/
@[reducible] def frac_ptr_mono_inst := [instance frac_ptr_mono]
attribute [instance 1001 - 0, li_instance] frac_ptr_mono_inst

@[li_instance] instance (priority := 1001 - 1) frac_ptr_simple_mono (ty1 ty2 : RefinedType GF) (p : loc) (β : OwnState) (P : IProp GF)
    [SimpleSubsumePlace ty1 ty2 P] : SimpleSubsumePlace (p @@ frac_ptr β ty1) (p @@ frac_ptr β ty2) P where
  simple_subsume_place l β' := by
    dsimp only [with_refinement_mk, frac_ptr, frac_ptr_type]
    iintro HP ⟨Hly,Hm,H⟩; iframe Hly Hm
    iapply SimpleSubsumePlace.simple_subsume_place (ty1 := ty1) (ty2 := ty2) (P := P) p (own_state_min β' β) $$ HP H

theorem type_addr_of (e : expr) (T : val → RefinedType GF → IProp GF) :
    typed_addr_of e (fun l β ty => T (val_of_loc l) (l @@ frac_ptr β ty)) ⊢ typed_val_expr (AddrOf e) T := by
  unfold typed_val_expr typed_addr_of AddrOf
  iintro H %Φ HΦ
  iapply H
  iintro %l %β %ty Hl HT
  iapply HΦ $$ [Hl] HT
  dsimp only [with_refinement_mk, frac_ptr, frac_ptr_type]; iframe Hl; exact pure_intro rfl

theorem simplify_frac_ptr (v : val) (p : loc) (ty : RefinedType GF) (β : OwnState) (M : LiModal GF) (T : IProp GF) :
    iprop(⌜v = val_of_loc p⌝ -∗ ty.ty_own β p -∗ M.li_modal T) ⊢
      simplify_hyp ((p @@ frac_ptr β ty).ty_own_val v) M T := by
  dsimp only [simplify_hyp,with_refinement_mk, frac_ptr, frac_ptr_type]
  iintro HT ⟨Hv,H⟩; iapply HT $$ Hv H


/-- own.v:87: `[instance simplify_frac_ptr with 0%N]`. -/
@[reducible] def simplify_frac_ptr_inst := [instance simplify_frac_ptr with 0]
attribute [instance 1001 - 0, li_instance] simplify_frac_ptr_inst

theorem simplify_goal_frac_ptr_val (ty : RefinedType GF) (v : val) (β : OwnState) (p : loc)
    (M : LiModal GF) (T : IProp GF) :
    iprop(⌜v = val_of_loc p⌝ ∗ ty.ty_own β p ∗ T) ⊢ simplify_goal M ((p @@ frac_ptr β ty).ty_own_val v) T := by
  unfold simplify_goal
  refine Entails.trans ?_ (M.li_modal_intro _)
  dsimp only [with_refinement_mk, frac_ptr, frac_ptr_type]
  iintro ⟨Hv,H,HT⟩; iframe HT; iframe Hv H


/-- own.v:94: `[instance simplify_goal_frac_ptr_val with 0%N]`. -/
@[reducible] def simplify_goal_frac_ptr_val_inst := [instance simplify_goal_frac_ptr_val with 0]
attribute [instance 1001 - 0, li_instance] simplify_goal_frac_ptr_val_inst

theorem simplify_goal_frac_ptr_val_unrefined (ty : RefinedType GF) (v : val) (β : OwnState)
    (M : LiModal GF) (T : IProp GF) :
    iprop(∃ p,⌜v = val_of_loc p⌝ ∗ ty.ty_own β p ∗ T) ⊢
      simplify_goal M ((ty_of_rty (frac_ptr β ty)).ty_own_val v) T := by
  unfold simplify_goal
  refine Entails.trans ?_ (M.li_modal_intro _)
  dsimp only [ty_of_rty,frac_ptr,with_refinement_mk, frac_ptr, frac_ptr_type]
  iintro ⟨%p,Hv,H,HT⟩; iframe HT; iexists p; iframe Hv H


/-- own.v:101: `[instance simplify_goal_frac_ptr_val_unrefined with 0%N]`. -/
@[reducible] def simplify_goal_frac_ptr_val_unrefined_inst := [instance simplify_goal_frac_ptr_val_unrefined with 0]
attribute [instance 1001 - 0, li_instance] simplify_goal_frac_ptr_val_unrefined_inst

theorem simplify_frac_ptr_place_shr_to_own (l p1 p2 : loc) (β : OwnState) (M : LiModal GF) (T : IProp GF) :
    iprop(⌜p1 = p2⌝ -∗ (p1 @@ frac_ptr .Own (place p2)).ty_own β l -∗ M.li_modal T) ⊢
      simplify_hyp ((p1 @@ frac_ptr .Shr (place p2)).ty_own β l) M T := by
  dsimp only [simplify_hyp,with_refinement_mk, frac_ptr, frac_ptr_type,place]
  iintro HT ⟨Hly,Hm,%he⟩
  subst p2
  iapply HT $$ %(Eq.refl _) [Hly Hm]
  iframe Hly Hm; exact pure_intro rfl


/-- own.v:109: `[instance simplify_frac_ptr_place_shr_to_own with 50%N]`. -/
@[reducible] def simplify_frac_ptr_place_shr_to_own_inst := [instance simplify_frac_ptr_place_shr_to_own with 50]
attribute [instance 1001 - 0, li_instance] simplify_frac_ptr_place_shr_to_own_inst

theorem own_val_to_own_place_singleton (l : loc) (β : OwnState) (T : IProp GF) :
    T ⊢ iprop((l @@ frac_ptr β (place l)).ty_own_val (val_of_loc l) ∗ T) := by
  dsimp only [with_refinement_mk, frac_ptr, frac_ptr_type,place]
  iintro HT; iframe HT; isplit <;> exact pure_intro rfl

theorem type_cast_ptr_ptr (p : loc) (β : OwnState) (ty : RefinedType GF) (T : val → RefinedType GF → IProp GF) :
    T (val_of_loc p) (p @@ frac_ptr β ty) ⊢ typed_un_op (val_of_loc p) (ty.ty_own β p) (CastOp PtrOp) PtrOp T := by
  unfold typed_un_op typed_val_expr
  iintro HT H %Φ HΦ
  iapply wp_cast_loc Φ (val_of_loc p) p ⊤ (val_to_of_loc p)
  inext; iapply HΦ $$ [H] HT
  dsimp only [with_refinement_mk, frac_ptr, frac_ptr_type]; iframe H; exact pure_intro rfl


/-- own.v:162. -/
@[reducible] def type_cast_ptr_ptr_inst := [instance type_cast_ptr_ptr]
attribute [instance 1001 - 0, li_instance] type_cast_ptr_ptr_inst

theorem type_if_ptr_own (l : loc) (β : OwnState) (ty : RefinedType GF) (T1 T2 : IProp GF) :
    iprop(ty.ty_own β l -∗ (loc_in_bounds l 0 ∗ True) ∧ T1) ⊢ typed_if PtrOp (val_of_loc l) (ty.ty_own β l) T1 T2 := by
  dsimp only [typed_if]
  iintro HT H
  ihave HT := HT $$ H
  ihave #Hb : loc_in_bounds l 0 $$ [HT]
  · ihave H := and_elim_l $$ HT; icases H with ⟨H,_⟩; iexact H
  ihave HT := and_elim_r $$ HT
  ihave %⟨aid,hp⟩ := loc_in_bounds_has_alloc_id l 0 $$ Hb
  have hn : l ≠ NULL_loc := by intro h; subst l; cases hp
  imodintro; iexists l
  rw [ite_eq_left hn]; iframe HT
  isplit; exact pure_intro (val_to_of_loc l)
  iapply wp_if_precond_alloc l $$ Hb


/-- own.v:176. -/
@[reducible] def type_if_ptr_own_inst := [instance type_if_ptr_own]
attribute [instance 1001 - 0, li_instance] type_if_ptr_own_inst

theorem type_assert_ptr_own (l : loc) (β : OwnState) (ty : RefinedType GF) (s : stmt) (fn : function)
    (ls : List loc) (R : val → RefinedType GF → IProp GF) (Q : gmap label stmt) :
    iprop(ty.ty_own β l -∗ (loc_in_bounds l 0 ∗ True) ∧ typed_stmt s fn ls R Q) ⊢
      typed_assert PtrOp (val_of_loc l) (ty.ty_own β l) s fn ls R Q := by
  dsimp only [typed_assert]
  iintro HT H
  ihave HT := HT $$ H
  ihave #Hb : loc_in_bounds l 0 $$ [HT]
  · ihave H := and_elim_l $$ HT; icases H with ⟨H,_⟩; iexact H
  ihave HT := and_elim_r $$ HT
  ihave %⟨aid,hp⟩ := loc_in_bounds_has_alloc_id l 0 $$ Hb
  have hn : l ≠ NULL_loc := by intro h; subst l; cases hp
  imodintro; iexists l; iframe HT %hn
  isplit; exact pure_intro (val_to_of_loc l)
  iapply wp_if_precond_alloc l $$ Hb


/-- own.v:191. -/
@[reducible] def type_assert_ptr_own_inst := [instance type_assert_ptr_own]
attribute [instance 1001 - 0, li_instance] type_assert_ptr_own_inst

@[li_instance] instance (priority := 1001 - 0) shr_copyable (p : loc) (ty : RefinedType GF) : Copyable (p @@ frac_ptr .Shr ty) where
  copy_own_persistent _ := by dsimp only [with_refinement_mk, frac_ptr, frac_ptr_type]; infer_instance
  copy_shr_acc E ot l hE hot := by
    dsimp only [with_refinement_mk, frac_ptr, frac_ptr_type,own_state_min] at hot ⊢
    rw [is_ptr_ot_layout ot hot]
    iintro ⟨Hly,#Hm,#Hty⟩
    imod heap_mapsto_own_state_to_mt l (val_of_loc p) E .Shr hE $$ Hm with ⟨%q,_,H⟩
    imodintro; iframe Hly; iexists q,(val_of_loc p); iframe H
    isplit
    · inext; iframe Hty; exact pure_intro rfl
    · iintro _; imodintro; itrivial

theorem find_in_context_type_loc_own (l : loc) (T : OwnState × RefinedType GF → IProp GF) :
    iprop(∃ l1 β1 β ty,(l @@ frac_ptr β ty).ty_own β1 l1 ∗
      ((l @@ frac_ptr β (place l)).ty_own β1 l1 -∗ T (own_state_min β1 β,ty))) ⊢
      find_in_context (FindLoc l) T := by
  dsimp only [find_in_context,FindLoc,with_refinement_mk, frac_ptr, frac_ptr_type,place]
  iintro ⟨%l1,%β1,%β,%ty,⟨Hly,Hm,H⟩,HT⟩
  iexists (own_state_min β1 β,ty); iframe H
  iapply HT; iframe Hly Hm; exact pure_intro rfl


/-- own.v:328: `[instance find_in_context_type_loc_own with FICSyntactic]`, `| 10`. -/
@[reducible] def find_in_context_type_loc_own_inst := [instance find_in_context_type_loc_own with FICSyntactic]
attribute [instance 1001 - 10, li_instance] find_in_context_type_loc_own_inst

theorem find_in_context_type_val_own (l : loc) (T : RefinedType GF → IProp GF) :
    iprop(∃ ty,ty.ty_own .Own l ∗ T (l @@ frac_ptr .Own ty)) ⊢ find_in_context (FindVal (val_of_loc l)) T := by
  dsimp only [find_in_context,FindVal]
  iintro ⟨%ty,H,HT⟩; iexists (l @@ frac_ptr .Own ty); iframe HT
  dsimp only [with_refinement_mk, frac_ptr, frac_ptr_type]; iframe H; exact pure_intro rfl


/-- own.v:336: `[instance find_in_context_type_val_own with FICSyntactic]`, `| 10`. -/
@[reducible] def find_in_context_type_val_own_inst := [instance find_in_context_type_val_own with FICSyntactic]
attribute [instance 1001 - 10, li_instance] find_in_context_type_val_own_inst

theorem find_in_context_type_val_own_singleton (l : loc) (T : RefinedType GF → IProp GF) :
    iprop(True ∗ T (l @@ frac_ptr .Own (place l))) ⊢ find_in_context (FindVal (val_of_loc l)) T := by
  dsimp only [find_in_context,FindVal]
  iintro ⟨_,HT⟩; iexists (l @@ frac_ptr .Own (place l)); iframe HT
  dsimp only [with_refinement_mk, frac_ptr, frac_ptr_type,place]; isplit <;> exact pure_intro rfl


/-- own.v:344: `[instance find_in_context_type_val_own_singleton with FICSyntactic]`, `| 20`. -/
@[reducible] def find_in_context_type_val_own_singleton_inst := [instance find_in_context_type_val_own_singleton with FICSyntactic]
attribute [instance 1001 - 20, li_instance] find_in_context_type_val_own_singleton_inst

def place' (l : loc) : RefinedType GF := place l
theorem find_in_context_type_val_P_own_singleton (l : loc) (T : IProp GF → IProp GF) :
    iprop(True ∗ T ((place' l).ty_own .Own l)) ⊢ find_in_context (FindValP (val_of_loc l)) T := by
  dsimp only [find_in_context,FindValP,id,place',place]
  iintro ⟨_,HT⟩; iexists iprop(⌜l = l⌝); iframe HT; exact pure_intro rfl

/-- own.v:357: `[instance find_in_context_type_val_P_own_singleton with FICSyntactic]`, `| 30`. -/
@[reducible] def find_in_context_type_val_P_own_singleton_inst := [instance find_in_context_type_val_P_own_singleton with FICSyntactic]
attribute [instance 1001 - 30, li_instance] find_in_context_type_val_P_own_singleton_inst

end RefinedC.Typing
