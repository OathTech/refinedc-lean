import RefinedC.Typing.PointerBounds
/-!
FOLLOWED: RefinedC 2e89846b, typing/intptr.v:8–190 (BSD).
The pointer-carrying integer type, its bounds, range, Copyable and Timeless instances, the cast, subsumption and
operation rules, and their registrations (`[instance …]` ↦ `def … := [instance …]` with `attribute [instance …]`, the port's elaborator; the `LearnAlignment`
premise of `type_cast_ptr_intptr` an instance-implicit binder, as upstream's class premise).
-/
namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode Iris.ProgramLogic
variable {GF : BundledGFunctors} [TypeG GF]
def intptr_type (it : int_type) (p : loc) : RefinedType GF where
  ty_has_op_type ot _ := is_int_ot ot it
  ty_own β l := iprop(∃ v aid,⌜p.1 = ProvAlloc (some aid)⌝ ∗ ⌜val_to_Z v it = some p.2⌝ ∗
    ⌜val_to_byte_prov v = some aid⌝ ∗ ⌜has_layout_loc l (it_layout it)⌝ ∗ loc_in_bounds p 0 ∗ heap_mapsto_own_state l β v)
  ty_own_val v := iprop(∃ aid,⌜p.1 = ProvAlloc (some aid)⌝ ∗ ⌜val_to_Z v it = some p.2⌝ ∗
    ⌜val_to_byte_prov v = some aid⌝ ∗ loc_in_bounds p 0)
  ty_share l E _ := by
    iintro ⟨%v,%aid,Hp,Hv,Ha,Hly,Hb,H⟩
    imod heap_mapsto_own_state_share l v E $$ H with H
    imodintro; iexists v,aid; iframe Hp Hv Ha Hly Hb H
  ty_shr_pers _ := inferInstance
  ty_aligned ot _ _ hot := by
    rw [is_int_ot_layout it ot hot]
    iintro ⟨%v,%aid,_,_,_,H,_⟩; iexact H
  ty_size_eq ot _ v hot := by
    rw [is_int_ot_layout it ot hot]
    iintro ⟨%aid,_,%hv,_⟩; exact pure_intro (val_to_Z_length v it p.2 hv)
  ty_deref _ _ _ _ := by
    dsimp only [heap_mapsto_own_state]
    iintro ⟨%v,%aid,Hp,Hv,Ha,_,Hb,H⟩
    iexists v; iframe H; iexists aid; iframe Hp Hv Ha Hb
  ty_ref ot _ _ v hot := by
    rw [is_int_ot_layout it ot hot]
    dsimp only [heap_mapsto_own_state]
    iintro Hly H ⟨%aid,Hp,Hv,Ha,Hb⟩
    iexists v,aid; iframe Hp Hv Ha Hly Hb H
  ty_memcast_compat v ot mt st hot := by
    apply mem_cast_compat_int _ v ot st mt it hot
    iintro ⟨%aid,_,%hv,_⟩; exact pure_intro ⟨p.2,hv⟩
def intptr (it : int_type) : RType GF loc := ⟨intptr_type it⟩

theorem intptr_loc_in_bounds (l : loc) (β : OwnState) (p : loc) (it : int_type) :
    (p @@ intptr (GF := GF) it).ty_own β l ⊢ loc_in_bounds l (bytes_per_int it) := by
  dsimp only [with_refinement_mk, intptr, intptr_type]
  iintro ⟨%v,%aid,_,%hv,_,_,_,H⟩
  rw [← val_to_Z_length v it p.2 hv]
  iapply heap_mapsto_own_state_loc_in_bounds $$ H
@[li_instance] instance (priority := 1001 - 0) loc_in_bounds_intptr (p : loc) (it : int_type) (β : OwnState) :
    LocInBounds (p @@ intptr (GF := GF) it) β (bytes_per_int it) := ⟨fun l => intptr_loc_in_bounds l β p it⟩
theorem ty_own_intptr_in_range (l : loc) (β : OwnState) (p : loc) (it : int_type) :
    (p @@ intptr (GF := GF) it).ty_own β l ⊢ ⌜p.2 ∈ it⌝ := by
  dsimp only [with_refinement_mk, intptr, intptr_type]
  iintro ⟨%v,%aid,_,%hv,_⟩; exact pure_intro (val_to_Z_in_range v it p.2 hv)
@[li_instance] instance (priority := 1001 - 0) intptr_copyable (p : loc) (it : int_type) : Copyable (p @@ intptr (GF := GF) it) where
  copy_own_persistent _ := by dsimp only [with_refinement_mk, intptr, intptr_type]; infer_instance
  copy_shr_acc E ot l hE hot := by
    dsimp only [with_refinement_mk, intptr, intptr_type] at hot ⊢
    rw [is_int_ot_layout it ot hot]
    iintro ⟨%v,%aid,Hp,Hv,Ha,Hly,#Hb,H⟩
    imod heap_mapsto_own_state_to_mt l v E .Shr hE $$ H with ⟨%q,_,H⟩
    imodintro; iframe Hly; iexists q,v; iframe H
    isplit
    · inext; iexists aid; iframe Hp Hv Ha Hb
    · iintro _; imodintro; itrivial
@[li_instance] instance (priority := 1001 - 0) intptr_timeless (l p : loc) (it : int_type) : Timeless ((p @@ intptr (GF := GF) it).ty_own .Own l) := by
  dsimp only [with_refinement_mk, intptr, intptr_type,heap_mapsto_own_state]; infer_instance

theorem type_cast_ptr_intptr (p : loc) (β : OwnState) (it : int_type) (ty : RefinedType GF) (m : Option Nat)
    [LearnAlignment β ty m] (T : val → RefinedType GF → IProp GF) :
    iprop(ty.ty_own β p -∗ ⌜match m with | some n => aligned_to p n | none => True⌝ -∗
      ∃ n,loc_in_bounds p n ∗ (⌜min_alloc_start ≤ p.2 ∧ p.2 + (n : Int) ≤ max_alloc_end⌝ -∗
        ⌜p.2 ∈ it⌝ ∗ ((alloc_alive_loc p ∗ True) ∧ ∀ v,T v (p @@ intptr it)))) ⊢
      typed_un_op (val_of_loc p) (ty.ty_own β p) (CastOp (IntOp it)) PtrOp T := by
  unfold typed_un_op typed_val_expr
  iintro HT Hp %Φ HΦ
  ihave %ha := LearnAlignment.learnalign_learn (β := β) (ty := ty) (n := m) p $$ Hp
  icases HT $$ Hp %ha with ⟨%n,#Hb,HT⟩
  ihave %hr := loc_in_bounds_ptr_in_range p n $$ Hb
  ihave %⟨aid,hp⟩ := loc_in_bounds_has_alloc_id p n $$ Hb
  icases HT $$ %hr with ⟨%hi,HT⟩
  obtain ⟨v,hv⟩ := val_of_Z_is_Some (some aid) it p.2 hi
  iapply wp_cast_ptr_int Φ (val_of_loc p) v p it (some aid) (val_to_of_loc p) hp hv
  isplit
  · ihave H := and_elim_l $$ HT; icases H with ⟨H,_⟩; iexact H
  · ihave HT := and_elim_r $$ HT
    inext; iapply HΦ $$ %v %(p @@ intptr it) [] [HT]
    · dsimp only [with_refinement_mk, intptr, intptr_type]
      iexists aid; iframe %hp
      isplit; exact pure_intro (val_to_of_Z p.2 it v (some aid) hv)
      isplit; exact pure_intro (val_of_Z_to_prov p.2 it (some aid) v hv)
      iapply loc_in_bounds_shorten p n 0 (Nat.zero_le n) $$ Hb
    · iapply HT

theorem type_cast_ptr_intptr_val (v : val) (p : loc) (it : int_type) (n : Nat)
    (T : val → RefinedType GF → IProp GF) :
    iprop(⌜min_alloc_start ≤ p.2 ∧ p.2 + (n : Int) ≤ max_alloc_end⌝ -∗
      (p @@ ptr n).ty_own_val v -∗ ⌜p.2 ∈ it⌝ ∗ ((alloc_alive_loc p ∗ True) ∧ ∀ v,T v (p @@ intptr it))) ⊢
      typed_un_op v ((p @@ ptr n).ty_own_val v) (CastOp (IntOp it)) PtrOp T := by
  unfold typed_un_op typed_val_expr
  dsimp only [with_refinement_mk, ptr, ptr_type]
  iintro HT ⟨%he,#Hb⟩ %Φ HΦ
  subst v
  ihave %hr := loc_in_bounds_ptr_in_range p n $$ Hb
  ihave %⟨aid,hp⟩ := loc_in_bounds_has_alloc_id p n $$ Hb
  ihave HT := HT $$ %hr
  icases HT $$ [Hb] with ⟨%hi,HT⟩
  · iframe Hb; exact pure_intro rfl
  obtain ⟨v,hv⟩ := val_of_Z_is_Some (some aid) it p.2 hi
  iapply wp_cast_ptr_int Φ (val_of_loc p) v p it (some aid) (val_to_of_loc p) hp hv
  isplit
  · ihave H := and_elim_l $$ HT; icases H with ⟨H,_⟩; iexact H
  · ihave HT := and_elim_r $$ HT
    inext; iapply HΦ $$ %v %(p @@ intptr it) [] [HT]
    · dsimp only [with_refinement_mk, intptr, intptr_type]
      iexists aid; iframe %hp
      isplit; exact pure_intro (val_to_of_Z p.2 it v (some aid) hv)
      isplit; exact pure_intro (val_of_Z_to_prov p.2 it (some aid) v hv)
      iapply loc_in_bounds_shorten p n 0 (Nat.zero_le n) $$ Hb
    · iapply HT

theorem type_cast_intptr_ptr (p : loc) (v : val) (it : int_type) (T : val → RefinedType GF → IProp GF) :
    iprop((alloc_alive_loc p ∗ True) ∧ T (val_of_loc p) (p @@ frac_ptr .Own (place p))) ⊢
      typed_un_op v ((p @@ intptr it).ty_own_val v) (CastOp PtrOp) (IntOp it) T := by
  unfold typed_un_op typed_val_expr
  dsimp only [with_refinement_mk, intptr, intptr_type]
  iintro HT ⟨%aid,%hp,%hv,%ha,#Hb⟩ %Φ HΦ
  iapply wp_cast_int_ptr_alive Φ v p.2 aid p it hv ha (Prod.ext hp rfl) $$ Hb
  isplit
  · ihave H := and_elim_l $$ HT; icases H with ⟨H,_⟩; iexact H
  · ihave HT := and_elim_r $$ HT
    inext; iapply HΦ $$ [] HT
    dsimp only [with_refinement_mk, frac_ptr, frac_ptr_type,place]
    isplit <;> exact pure_intro rfl

theorem intptr_wand_int (v : val) (p : loc) (it : int_type) :
    (p @@ intptr (GF := GF) it).ty_own_val v ⊢ (p.2 @@ int it).ty_own_val v := by
  dsimp only [with_refinement_mk, intptr, intptr_type,with_refinement_mk, int, int_inner_type]
  iintro ⟨%aid,_,H,_⟩; iexact H

theorem subsume_intptr_int_val {A : Type} (M : LiModal GF) (v : val) (it : int_type) (n : A → Int)
    (p : loc) (T : A → IProp GF) :
    iprop(∃ x,⌜n x = p.2⌝ ∗ T x) ⊢ subsume ((p @@ intptr it).ty_own_val v) M
      (fun x => ((n x) @@ int it).ty_own_val v) T := by
  unfold subsume
  iintro ⟨%x,%he,HT⟩ H
  iapply M.li_modal_intro; iexists x; iframe HT
  dsimp only; rw [he]; iapply intptr_wand_int $$ H

theorem subsume_intptr_int_place {A : Type} (M : LiModal GF) (l : loc) (β : OwnState) (it : int_type)
    (n : A → Int) (p : loc) (T : A → IProp GF) :
    iprop(∃ x,⌜n x = p.2⌝ ∗ T x) ⊢ subsume ((p @@ intptr it).ty_own β l) M
      (fun x => ((n x) @@ int it).ty_own β l) T := by
  dsimp only [subsume,with_refinement_mk, intptr, intptr_type,with_refinement_mk, int, int_inner_type]
  iintro ⟨%x,%he,HT⟩ ⟨%v,%aid,_,Hv,_,Hly,_,H⟩
  iapply M.li_modal_intro; iexists x; iframe HT
  rw [he]; iexists v; iframe Hv Hly H

theorem typed_un_op_intptr (it : int_type) (v : val) (l : loc) (op : un_op) (T : val → RefinedType GF → IProp GF) :
    typed_un_op v ((l.2 @@ int it).ty_own_val v) op (IntOp it) T ⊢
      typed_un_op v ((l @@ intptr it).ty_own_val v) op (IntOp it) T := by
  unfold typed_un_op
  iintro HT H; ihave H := intptr_wand_int $$ H; iapply HT $$ H

theorem typed_bin_op_intptr_l (it : int_type) (v1 : val) (l : loc) (v2 : val) (ty : RefinedType GF)
    (op : bin_op) (ot : op_type) (T : val → RefinedType GF → IProp GF) :
    typed_bin_op v1 ((l.2 @@ int it).ty_own_val v1) v2 (ty.ty_own_val v2) op (IntOp it) ot T ⊢
      typed_bin_op v1 ((l @@ intptr it).ty_own_val v1) v2 (ty.ty_own_val v2) op (IntOp it) ot T := by
  unfold typed_bin_op
  iintro HT H1 H2; ihave H1 := intptr_wand_int $$ H1; iapply HT $$ H1 H2

theorem typed_bin_op_intptr_r (it : int_type) (v1 : val) (ty : RefinedType GF) (v2 : val) (l : loc)
    (op : bin_op) (ot : op_type) (T : val → RefinedType GF → IProp GF) :
    typed_bin_op v1 (ty.ty_own_val v1) v2 ((l.2 @@ int it).ty_own_val v2) op ot (IntOp it) T ⊢
      typed_bin_op v1 (ty.ty_own_val v1) v2 ((l @@ intptr it).ty_own_val v2) op ot (IntOp it) T := by
  unfold typed_bin_op
  iintro HT H1 H2; ihave H2 := intptr_wand_int $$ H2; iapply HT $$ H1 H2

/-! intptr.v:97, 121, 134, 147, 157, 166, 176, 186: the registrations. -/

@[reducible] def type_cast_ptr_intptr_inst := [instance type_cast_ptr_intptr]
attribute [instance 1001 - 2, li_instance] type_cast_ptr_intptr_inst
@[reducible] def type_cast_ptr_intptr_val_inst := [instance type_cast_ptr_intptr_val]
attribute [instance 1001 - 0, li_instance] type_cast_ptr_intptr_val_inst
@[reducible] def type_cast_intptr_ptr_inst := [instance type_cast_intptr_ptr]
attribute [instance 1001 - 0, li_instance] type_cast_intptr_ptr_inst
@[reducible] def subsume_intptr_int_val_inst := [instance subsume_intptr_int_val]
attribute [instance 1001 - 0, li_instance] subsume_intptr_int_val_inst
@[reducible] def subsume_intptr_int_place_inst := [instance subsume_intptr_int_place]
attribute [instance 1001 - 0, li_instance] subsume_intptr_int_place_inst
@[reducible] def typed_un_op_intptr_inst := [instance typed_un_op_intptr]
attribute [instance 1001 - 50, li_instance] typed_un_op_intptr_inst
@[reducible] def typed_bin_op_intptr_l_inst := [instance typed_bin_op_intptr_l]
attribute [instance 1001 - 50, li_instance] typed_bin_op_intptr_l_inst
@[reducible] def typed_bin_op_intptr_r_inst := [instance typed_bin_op_intptr_r]
attribute [instance 1001 - 50, li_instance] typed_bin_op_intptr_r_inst

end RefinedC.Typing
