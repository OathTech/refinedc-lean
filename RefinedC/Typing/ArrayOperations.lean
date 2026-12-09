import RefinedC.Typing.ArrayStorage
/-!
FOLLOWED: RefinedC 2e89846b, typing/array.v:360–409,468–499,697–744 (BSD).
Offsets retain one-past bounds and alignment. Pointer difference retains
positive element size, liveness and integer range, proved from the port
operator relation. A private helper factors the two identical difference proofs. The `[instance …]` definitions are
instances through `i2p` at upstream's costs.
-/
namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode
variable {GF : BundledGFunctors} [TypeG GF]
private theorem array_offset_bounds (base : loc) (ly : layout) (n : Nat) (i : Int) (hi : 0 ≤ i) (hn : i ≤ (n : Int)) :
    loc_in_bounds (GF := GF) base (ly.ly_size * n) ⊢ loc_in_bounds (base offset{ly}ₗ i) 0 := by
  iintro Hb
  iapply loc_in_bounds_offset base (base offset{ly}ₗ i) (ly.ly_size * n) 0 rfl ?_ ?_ $$ Hb
  · have hp := Int.mul_nonneg (Int.natCast_nonneg ly.ly_size) hi
    dsimp only [offset_loc,shift_loc]; omega_loc
  · have hm := Int.mul_le_mul_of_nonneg_left hn (Int.natCast_nonneg ly.ly_size)
    dsimp only [offset_loc,shift_loc]
    rw [Int.natCast_mul]; omega_loc

theorem type_bin_op_offset_array (l : loc) (β : OwnState) (ly : layout) (it : int_type) (v : val)
    (tys : List (RefinedType GF)) (i : Int) (T : val → RefinedType GF → IProp GF) :
    iprop(⌜layout_wf ly⌝ ∗ ⌜0 ≤ i ∧ i ≤ (tys.length : Int)⌝ ∗
      ((array ly tys).ty_own β l -∗ T (val_of_loc (l offset{ly}ₗ i))
        ((l offset{ly}ₗ i) @@ frac_ptr .Own (array_ptr ly l i tys.length)))) ⊢
      typed_bin_op v ((i @@ int it).ty_own_val v) (val_of_loc l) ((array ly tys).ty_own β l)
        (PtrOffsetOp ly) (IntOp it) PtrOp T := by
  unfold typed_bin_op typed_val_expr
  dsimp only [with_refinement_mk, int, int_inner_type,array]
  iintro ⟨%hw,%hi,HT⟩ %hv ⟨%hly,#Hb,H⟩ %Φ HΦ
  iapply wp_ptr_offset Φ _ l ⊤ it i ly v (val_to_of_loc l) hv $$ []
  · iapply array_offset_bounds l ly tys.length i hi.1 hi.2 $$ Hb
  inext
  iapply HΦ $$ %(val_of_loc (l offset{ly}ₗ i)) %((l offset{ly}ₗ i) @@ frac_ptr .Own (array_ptr ly l i tys.length)) [] [HT H]
  · dsimp only [with_refinement_mk, frac_ptr, frac_ptr_type,array_ptr,mk_array_layout,ly_mult]
    iframe Hb %hi
    isplit; exact pure_intro rfl
    isplit; exact pure_intro rfl
    exact pure_intro (has_layout_loc_offset_loc l i ly hw hly)
  · iapply HT; iframe Hb H %hly

theorem type_bin_op_offset_array_ptr (l : loc) (β : OwnState) (ly : layout) (it : int_type) (v : val)
    (i idx : Int) (len : Nat) (base : loc) (T : val → RefinedType GF → IProp GF) :
    iprop(⌜layout_wf ly⌝ ∗ ⌜0 ≤ idx+i ∧ idx+i ≤ (len : Int)⌝ ∗
      ((array_ptr ly base idx len).ty_own β l -∗ T (val_of_loc (base offset{ly}ₗ (idx+i)))
        ((base offset{ly}ₗ (idx+i)) @@ frac_ptr .Own (array_ptr ly base (idx+i) len)))) ⊢
      typed_bin_op v ((i @@ int it).ty_own_val v) (val_of_loc l) ((array_ptr ly base idx len).ty_own β l)
        (PtrOffsetOp ly) (IntOp it) PtrOp T := by
  unfold typed_bin_op typed_val_expr
  iintro ⟨%hw,%hi,HT⟩ Hv Hp %Φ HΦ
  isimp only [with_refinement_mk, int, int_inner_type] at Hv
  icases Hv with %hv
  isimp only [array_ptr,mk_array_layout,ly_mult] at Hp
  icases Hp with ⟨%hl,%hly,%hidx,#Hb⟩
  subst l
  iapply wp_ptr_offset Φ _ (base offset{ly}ₗ idx) ⊤ it i ly v (val_to_of_loc _) hv $$ []
  · rw [offset_loc_offset_loc]
    iapply array_offset_bounds base ly len (idx+i) hi.1 hi.2 $$ Hb
  rw [offset_loc_offset_loc]
  inext
  iapply HΦ $$ %(val_of_loc (base offset{ly}ₗ (idx+i))) %((base offset{ly}ₗ (idx+i)) @@ frac_ptr .Own (array_ptr ly base (idx+i) len)) [] [HT]
  · dsimp only [with_refinement_mk, frac_ptr, frac_ptr_type,array_ptr,mk_array_layout,ly_mult]
    iframe Hb %hi
    isplit; exact pure_intro rfl
    isplit; exact pure_intro rfl
    exact pure_intro (by rw [← offset_loc_offset_loc]; exact has_layout_loc_offset_loc _ i ly hw hly)
  · iapply HT; dsimp only [array_ptr,mk_array_layout,ly_mult]; iframe Hb %hly %hidx; exact pure_intro rfl

theorem type_bin_op_neg_offset_array_ptr (l : loc) (β : OwnState) (ly : layout) (it : int_type) (v : val)
    (i idx : Int) (len : Nat) (base : loc) (T : val → RefinedType GF → IProp GF) :
    iprop(⌜layout_wf ly⌝ ∗ ⌜0 ≤ idx-i ∧ idx-i ≤ (len : Int)⌝ ∗
      ((array_ptr ly base idx len).ty_own β l -∗ T (val_of_loc (base offset{ly}ₗ (idx-i)))
        ((base offset{ly}ₗ (idx-i)) @@ frac_ptr .Own (array_ptr ly base (idx-i) len)))) ⊢
      typed_bin_op v ((i @@ int it).ty_own_val v) (val_of_loc l) ((array_ptr ly base idx len).ty_own β l)
        (PtrNegOffsetOp ly) (IntOp it) PtrOp T := by
  unfold typed_bin_op typed_val_expr
  iintro ⟨%hw,%hi,HT⟩ Hv Hp %Φ HΦ
  isimp only [with_refinement_mk, int, int_inner_type] at Hv
  icases Hv with %hv
  isimp only [array_ptr,mk_array_layout,ly_mult] at Hp
  icases Hp with ⟨%hl,%hly,%hidx,#Hb⟩
  subst l
  iapply wp_ptr_neg_offset Φ _ (base offset{ly}ₗ idx) ⊤ it i ly v (val_to_of_loc _) hv $$ []
  · rw [offset_loc_offset_loc,← Int.sub_eq_add_neg]
    iapply array_offset_bounds base ly len (idx-i) hi.1 hi.2 $$ Hb
  rw [offset_loc_offset_loc,← Int.sub_eq_add_neg]
  inext
  iapply HΦ $$ %(val_of_loc (base offset{ly}ₗ (idx-i))) %((base offset{ly}ₗ (idx-i)) @@ frac_ptr .Own (array_ptr ly base (idx-i) len)) [] [HT]
  · dsimp only [with_refinement_mk, frac_ptr, frac_ptr_type,array_ptr,mk_array_layout,ly_mult]
    iframe Hb %hi
    isplit; exact pure_intro rfl
    isplit; exact pure_intro rfl
    exact pure_intro (by rw [Int.sub_eq_add_neg,← offset_loc_offset_loc]; exact has_layout_loc_offset_loc _ (-i) ly hw hly)
  · iapply HT; dsimp only [array_ptr,mk_array_layout,ly_mult]; iframe Hb %hly %hidx; exact pure_intro rfl

theorem type_bin_op_offset_sized_array (l : loc) (β : OwnState) (ly : layout) (it : int_type) (v : val)
    (tys : List (RefinedType GF)) (len : Nat) (i : Int) (T : val → RefinedType GF → IProp GF) :
    iprop(⌜layout_wf ly⌝ ∗ ⌜0 ≤ i ∧ i ≤ (tys.length : Int)⌝ ∗
      ((sized_array ly tys len).ty_own β l -∗ T (val_of_loc (l offset{ly}ₗ i))
        ((l offset{ly}ₗ i) @@ frac_ptr .Own (array_ptr ly l i len)))) ⊢
      typed_bin_op v ((i @@ int it).ty_own_val v) (val_of_loc l) ((sized_array ly tys len).ty_own β l)
        (PtrOffsetOp ly) (IntOp it) PtrOp T := by
  unfold typed_bin_op typed_val_expr
  dsimp only [with_refinement_mk, int, int_inner_type,sized_array]
  iintro ⟨%hw,%hi,HT⟩ %hv ⟨%hly,%hlen,#Hb,H⟩ %Φ HΦ
  iapply wp_ptr_offset Φ _ l ⊤ it i ly v (val_to_of_loc l) hv $$ []
  · iapply array_offset_bounds l ly tys.length i hi.1 hi.2 $$ Hb
  subst len
  inext
  iapply HΦ $$ %(val_of_loc (l offset{ly}ₗ i)) %((l offset{ly}ₗ i) @@ frac_ptr .Own (array_ptr ly l i tys.length)) [] [HT H]
  · dsimp only [with_refinement_mk, frac_ptr, frac_ptr_type,array_ptr,mk_array_layout,ly_mult]
    iframe Hb %hi
    isplit; exact pure_intro rfl
    isplit; exact pure_intro rfl
    exact pure_intro (has_layout_loc_offset_loc l i ly hw hly)
  · iapply HT; iframe Hb H %hly; exact pure_intro rfl


private theorem array_diff_rule (l1 base : loc) (β : OwnState) (ly : layout) (idx : Int) (len count : Nat)
    (P : IProp GF) (T : val → RefinedType GF → IProp GF) :
    iprop((array_ptr ly base idx len).ty_own β l1 -∗ P -∗ ⌜0 < ly.ly_size⌝ ∗ ⌜0 < count⌝ ∗
      ⌜idx ≤ max_int ptrdiff_t⌝ ∗ ((alloc_alive_loc base ∗ True) ∧ T (i2v idx ptrdiff_t) (idx @@ int ptrdiff_t))) ⊢
      typed_bin_op (val_of_loc l1) ((array_ptr ly base idx len).ty_own β l1) (val_of_loc base) P (PtrDiffOp ly) PtrOp PtrOp T := by
  unfold typed_bin_op typed_val_expr
  dsimp only [array_ptr,mk_array_layout,ly_mult]
  iintro HT ⟨%hl,%hly,%hi,#Hb⟩ HP %Φ HΦ
  subst l1
  ihave HT := HT $$ [Hb]
  · iframe Hb %hly %hi; exact pure_intro rfl
  icases HT $$ HP with ⟨%hs,_,%hmax,HT⟩
  have hr : idx ∈ ptrdiff_t := ⟨Int.le_trans (min_int_le_0 ptrdiff_t) hi.1,hmax⟩
  obtain ⟨vo,hvo⟩ := val_of_Z_is_Some none ptrdiff_t idx hr
  simp only [i2v,hvo,Option.getD_some]
  have hd : Z.div ((base offset{ly}ₗ idx).2 - base.2) ly.ly_size = idx := by
    dsimp only [offset_loc,shift_loc,Z.div]
    have he : base.2 + (ly.ly_size : Int) * idx - base.2 = (ly.ly_size : Int) * idx := by omega_loc
    rw [he]
    exact Int.mul_fdiv_cancel_left idx (by omega)
  iapply wp_ptr_diff Φ _ (base offset{ly}ₗ idx) _ base ly vo (val_to_of_loc _) (val_to_of_loc base)
    (by rw [hd]; exact hvo) rfl hs $$ [] []
  · iapply array_offset_bounds base ly len idx hi.1 hi.2 $$ Hb
  · iapply loc_in_bounds_shorten base (ly.ly_size * len) 0 (Nat.zero_le _) $$ Hb
  isplit
  · ihave H := and_elim_l $$ HT; icases H with ⟨H,_⟩
    iapply alloc_alive_loc_mono base (base offset{ly}ₗ idx) rfl $$ H
  · ihave HT := and_elim_r $$ HT
    inext; iapply HΦ $$ [] HT
    dsimp only [with_refinement_mk, int, int_inner_type]
    exact pure_intro (val_to_of_Z idx ptrdiff_t vo none hvo)

theorem type_bin_op_diff_array_ptr_array (l1 : loc) (β : OwnState) (l2 : loc) (ly : layout)
    (idx : Int) (len : Nat) (tys : List (RefinedType GF)) (T : val → RefinedType GF → IProp GF) :
    iprop((array_ptr ly l2 idx len).ty_own β l1 -∗ (array ly tys).ty_own β l2 -∗
      ⌜0 < ly.ly_size⌝ ∗ ⌜0 < tys.length⌝ ∗ ⌜idx ≤ max_int ptrdiff_t⌝ ∗
      ((alloc_alive_loc l2 ∗ True) ∧ T (i2v idx ptrdiff_t) (idx @@ int ptrdiff_t))) ⊢
      typed_bin_op (val_of_loc l1) ((array_ptr ly l2 idx len).ty_own β l1) (val_of_loc l2) ((array ly tys).ty_own β l2)
        (PtrDiffOp ly) PtrOp PtrOp T := array_diff_rule l1 l2 β ly idx len tys.length _ T

theorem type_bin_op_diff_array_ptr_sized_array (l1 : loc) (β : OwnState) (l2 : loc) (ly : layout)
    (idx : Int) (len : Nat) (tys : List (RefinedType GF)) (T : val → RefinedType GF → IProp GF) :
    iprop((array_ptr ly l2 idx len).ty_own β l1 -∗ (sized_array ly tys len).ty_own β l2 -∗
      ⌜0 < ly.ly_size⌝ ∗ ⌜0 < tys.length⌝ ∗ ⌜idx ≤ max_int ptrdiff_t⌝ ∗
      ((alloc_alive_loc l2 ∗ True) ∧ T (i2v idx ptrdiff_t) (idx @@ int ptrdiff_t))) ⊢
      typed_bin_op (val_of_loc l1) ((array_ptr ly l2 idx len).ty_own β l1) (val_of_loc l2) ((sized_array ly tys len).ty_own β l2)
        (PtrDiffOp ly) PtrOp PtrOp T := array_diff_rule l1 l2 β ly idx len tys.length _ T

/-- array.v:374, `[instance type_bin_op_offset_array]`; cost 0. -/
@[reducible] def type_bin_op_offset_array_inst := [instance type_bin_op_offset_array]
attribute [instance 1001 - 0, li_instance] type_bin_op_offset_array_inst
/-- array.v:391, `[instance type_bin_op_offset_array_ptr]`; cost 0. -/
@[reducible] def type_bin_op_offset_array_ptr_inst := [instance type_bin_op_offset_array_ptr]
attribute [instance 1001 - 0, li_instance] type_bin_op_offset_array_ptr_inst
/-- array.v:408, `[instance type_bin_op_neg_offset_array_ptr]`; cost 0. -/
@[reducible] def type_bin_op_neg_offset_array_ptr_inst := [instance type_bin_op_neg_offset_array_ptr]
attribute [instance 1001 - 0, li_instance] type_bin_op_neg_offset_array_ptr_inst
/-- array.v:712, `[instance type_bin_op_offset_sized_array]`; cost 0. -/
@[reducible] def type_bin_op_offset_sized_array_inst := [instance type_bin_op_offset_sized_array]
attribute [instance 1001 - 0, li_instance] type_bin_op_offset_sized_array_inst
/-- array.v:498, `[instance type_bin_op_diff_array_ptr_array]`; cost 0. -/
@[reducible] def type_bin_op_diff_array_ptr_array_inst := [instance type_bin_op_diff_array_ptr_array]
attribute [instance 1001 - 0, li_instance] type_bin_op_diff_array_ptr_array_inst
/-- array.v:744, `[instance type_bin_op_diff_array_ptr_sized_array]`; cost 0. -/
@[reducible] def type_bin_op_diff_array_ptr_sized_array_inst := [instance type_bin_op_diff_array_ptr_sized_array]
attribute [instance 1001 - 0, li_instance] type_bin_op_diff_array_ptr_sized_array_inst
end RefinedC.Typing
