import RefinedC.Typing.PointerBounds
import RefinedC.Typing.IntExtras
import RefinedC.Typing.PointerPlaces
import RefinedC.Iris.PointerCompare
/-!
FOLLOWED: RefinedC 2e89846b, typing/own.v:136–151,208–270,427–447 (BSD).
Pointer arithmetic, casts, allocation-id copy and ordered comparisons retain
the source bounds, liveness, provenance and additive resource premises.
-/
namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode Iris.ProgramLogic
variable {GF : BundledGFunctors} [TypeG GF]
theorem type_offset_of_sub (v1 : val) (l : loc) (s : struct_layout) (m : var_name) (P : IProp GF)
    (ly : layout) (T : val → RefinedType GF → IProp GF) :
    iprop(⌜ly.ly_size = 1⌝ ∗ ((P -∗ loc_in_bounds l 0 ∗ True) ∧
      (P -∗ T (val_of_loc l) (l @@ frac_ptr .Own (place l))))) ⊢
      typed_bin_op v1 ((offsetof s m).ty_own_val v1) (val_of_loc (GetMemberLoc l s m)) P
        (PtrNegOffsetOp ly) (IntOp size_t) PtrOp T := by
  unfold typed_bin_op typed_val_expr
  dsimp only [offsetof,with_refinement_mk, int, int_inner_type]
  iintro ⟨%hly,HT⟩ ⟨%n,%ho,%hi⟩ HP %Φ HΦ
  ihave #Hb : loc_in_bounds l 0 $$ [HT HP]
  · ihave H := and_elim_l $$ HT; icases H $$ HP with ⟨H,_⟩; iexact H
  ihave HT := and_elim_r $$ HT
  have he : GetMemberLoc l s m offset{ly}ₗ -(n : Int) = l := by
    rw [offset_loc_sz1 ly _ _ hly]
    simp only [GetMemberLoc,ho,Option.getD_some,shift_loc_assoc]
    have hn : (n : Int) + -(n : Int) = 0 := by omega
    rw [hn,shift_loc_0]
  iapply wp_ptr_neg_offset Φ _ (GetMemberLoc l s m) ⊤ size_t n ly v1 (val_to_of_loc _) hi $$ []
  · rw [he]; iexact Hb
  rw [he]
  inext; iapply HΦ $$ %(val_of_loc l) %(l @@ frac_ptr .Own (place l)) [] [HT HP]
  · dsimp only [with_refinement_mk, frac_ptr, frac_ptr_type,place]; isplit <;> exact pure_intro rfl
  · iapply HT $$ HP


/-- own.v:151. -/
@[reducible] def type_offset_of_sub_inst := [instance type_offset_of_sub]
attribute [instance 1001 - 0, li_instance] type_offset_of_sub_inst

theorem type_cast_int_ptr (n : Int) (v : val) (it : int_type) (T : val → RefinedType GF → IProp GF) :
    iprop(⌜n ∈ it⌝ -∗ ∀ p,T (val_of_loc (p,n)) ((p,n) @@ frac_ptr .Own (place (p,n)))) ⊢
      typed_un_op v ((n @@ int it).ty_own_val v) (CastOp PtrOp) (IntOp it) T := by
  unfold typed_un_op typed_val_expr
  dsimp only [with_refinement_mk, int, int_inner_type]
  iintro HT %hv %Φ HΦ
  ihave HT := HT $$ %(val_to_Z_in_range v it n hv)
  iapply wp_cast_int_ptr_weak Φ v n ⊤ it hv
  iintro %p; inext
  iapply HΦ $$ %(val_of_loc (p,n)) %((p,n) @@ frac_ptr .Own (place (p,n))) [] [HT]
  · dsimp only [with_refinement_mk, frac_ptr, frac_ptr_type,place]; isplit <;> exact pure_intro rfl
  · iapply HT


/-- own.v:219, `| 50`. -/
@[reducible] def type_cast_int_ptr_inst := [instance type_cast_int_ptr]
attribute [instance 1001 - 50, li_instance] type_cast_int_ptr_inst

theorem type_copy_aid (v : val) (a : Int) (it : int_type) (l : loc) (β : OwnState) (ty : RefinedType GF)
    (T : val → RefinedType GF → IProp GF) :
    iprop(ty.ty_own β l -∗ (loc_in_bounds (l.1,a) 0 ∗ True) ∧ (alloc_alive_loc l ∗ True) ∧
      T (val_of_loc (l.1,a)) ((l.1,a) @@ frac_ptr .Own (place (l.1,a)))) ⊢
      typed_copy_alloc_id v ((a @@ int it).ty_own_val v) (val_of_loc l) (ty.ty_own β l) (IntOp it) T := by
  unfold typed_copy_alloc_id typed_val_expr
  dsimp only [with_refinement_mk, int, int_inner_type]
  iintro HT %hv Hl %Φ HΦ
  ihave HT := HT $$ Hl
  ihave #Hb : loc_in_bounds (l.1,a) 0 $$ [HT]
  · ihave H := and_elim_l $$ HT; icases H with ⟨H,_⟩; iexact H
  ihave HT := and_elim_r $$ HT
  iapply wp_copy_alloc_id Φ it a l v (val_of_loc l) hv (val_to_of_loc l) $$ Hb
  isplit
  · ihave H := and_elim_l $$ HT; icases H with ⟨H,_⟩; iexact H
  · ihave HT := and_elim_r $$ HT
    inext; iapply HΦ $$ [] HT
    dsimp only [with_refinement_mk, frac_ptr, frac_ptr_type,place]; isplit <;> exact pure_intro rfl


/-- own.v:237. -/
@[reducible] def type_copy_aid_inst := [instance type_copy_aid]
attribute [instance 1001 - 0, li_instance] type_copy_aid_inst

theorem type_relop_ptr_ptr (l1 l2 : loc) (op : bin_op) (b : Bool) (β1 β2 : OwnState) (ty1 ty2 : RefinedType GF)
    (hop : (match op with
      | LtOp rit => some (decide (l1.2 < l2.2),rit)
      | GtOp rit => some (decide (l1.2 > l2.2),rit)
      | LeOp rit => some (decide (l1.2 ≤ l2.2),rit)
      | GeOp rit => some (decide (l1.2 ≥ l2.2),rit)
      | _ => none) = some (b,i32)) (T : val → RefinedType GF → IProp GF) :
    iprop(ty1.ty_own β1 l1 -∗ ty2.ty_own β2 l2 -∗ ⌜l1.1 = l2.1⌝ ∗
      ((loc_in_bounds l1 0 ∗ True) ∧ (loc_in_bounds l2 0 ∗ True) ∧ (alloc_alive_loc l1 ∗ True) ∧
        T (i2v (bool_to_Z b) i32) (b @@ boolean i32))) ⊢
      typed_bin_op (val_of_loc l1) (ty1.ty_own β1 l1) (val_of_loc l2) (ty2.ty_own β2 l2) op PtrOp PtrOp T := by
  unfold typed_bin_op typed_val_expr
  iintro HT H1 H2 %Φ HΦ
  icases HT $$ H1 H2 with ⟨%hp,HT⟩
  ihave #Hb1 : loc_in_bounds l1 0 $$ [HT]
  · ihave H := and_elim_l $$ HT; icases H with ⟨H,_⟩; iexact H
  ihave HT := and_elim_r $$ HT
  ihave #Hb2 : loc_in_bounds l2 0 $$ [HT]
  · ihave H := and_elim_l $$ HT; icases H with ⟨H,_⟩; iexact H
  ihave HT := and_elim_r $$ HT
  have he : ptr_rel_result op l1 l2 = some (b,i32) := by
    cases op <;> simp only at hop <;> try contradiction
    all_goals simpa only [ptr_rel_result,hp,ite_true] using hop
  iapply wp_ptr_relop Φ op (val_of_loc l1) (val_of_loc l2) (i2v (bool_to_Z b) i32)
    l1 l2 b i32 (val_to_of_loc l1) (val_to_of_loc l2) (val_of_Z_bool b i32) he $$ Hb1 Hb2
  isplit
  · ihave H := and_elim_l $$ HT; icases H with ⟨H,_⟩; iexact H
  isplit
  · ihave H := and_elim_l $$ HT; icases H with ⟨H,_⟩; iapply alloc_alive_loc_mono l1 l2 hp $$ H
  · ihave HT := and_elim_r $$ HT
    inext; iapply HΦ $$ [] HT
    dsimp only [with_refinement_mk, boolean, generic_boolean, generic_boolean_type]
    iexists bool_to_Z b
    isplit; exact pure_intro (i2v_bool_Some b i32)
    exact pure_intro rfl


/-! own.v:270–281: the four registrations of `type_relop_ptr_ptr`, upstream's `Hop` side condition by `rfl`. -/

@[reducible] def type_lt_ptr_ptr_inst (l1 l2 : loc) := [instance type_relop_ptr_ptr (GF := GF) l1 l2 (LtOp i32) (decide (l1.2 < l2.2))]
attribute [instance 1001 - 0, li_instance] type_lt_ptr_ptr_inst
@[reducible] def type_gt_ptr_ptr_inst (l1 l2 : loc) := [instance type_relop_ptr_ptr (GF := GF) l1 l2 (GtOp i32) (decide (l1.2 > l2.2))]
attribute [instance 1001 - 0, li_instance] type_gt_ptr_ptr_inst
@[reducible] def type_le_ptr_ptr_inst (l1 l2 : loc) := [instance type_relop_ptr_ptr (GF := GF) l1 l2 (LeOp i32) (decide (l1.2 ≤ l2.2))]
attribute [instance 1001 - 0, li_instance] type_le_ptr_ptr_inst
@[reducible] def type_ge_ptr_ptr_inst (l1 l2 : loc) := [instance type_relop_ptr_ptr (GF := GF) l1 l2 (GeOp i32) (decide (l1.2 ≥ l2.2))]
attribute [instance 1001 - 0, li_instance] type_ge_ptr_ptr_inst

theorem type_copy_aid_ptr (v1 : val) (a : Int) (it : int_type) (v2 : val) (l : loc) (n : Nat)
    (T : val → RefinedType GF → IProp GF) :
    iprop((a @@ int it).ty_own_val v1 -∗ (l @@ ptr n).ty_own_val v2 -∗
      ⌜l.2 ≤ a ∧ a ≤ l.2 + (n : Int)⌝ ∗ ((alloc_alive_loc l ∗ True) ∧
        T (val_of_loc (l.1,a)) (value PtrOp (val_of_loc (l.1,a))))) ⊢
      typed_copy_alloc_id v1 ((a @@ int it).ty_own_val v1) v2 ((l @@ ptr n).ty_own_val v2) (IntOp it) T := by
  unfold typed_copy_alloc_id typed_val_expr
  dsimp only [with_refinement_mk, int, int_inner_type,with_refinement_mk, ptr, ptr_type]
  iintro HT %hv1 ⟨%hv2,#Hb⟩ %Φ HΦ; subst v2
  ihave HT := HT $$ %hv1
  icases HT $$ [Hb] with ⟨%hr,HT⟩
  · iframe Hb; exact pure_intro rfl
  iapply wp_copy_alloc_id Φ it a l v1 _ hv1 (val_to_of_loc l) $$ []
  · iapply loc_in_bounds_offset l (l.1,a) n 0 rfl hr.1
      (by simp only [Int.natCast_zero,Int.add_zero]; exact hr.2) $$ Hb
  isplit
  · ihave H := and_elim_l $$ HT; icases H with ⟨H,_⟩; iexact H
  · ihave HT := and_elim_r $$ HT
    inext; iapply HΦ $$ [] HT
    dsimp only [value,ot_layout]
    isplit; exact pure_intro (mem_cast_id_loc (l.1,a))
    isplit; exact pure_intro (val_of_loc_n_length bytes_per_addr (l.1,a))
    exact pure_intro rfl

/-- own.v:445. -/
@[reducible] def type_copy_aid_ptr_inst := [instance type_copy_aid_ptr]
attribute [instance 1001 - 0, li_instance] type_copy_aid_ptr_inst

end RefinedC.Typing
