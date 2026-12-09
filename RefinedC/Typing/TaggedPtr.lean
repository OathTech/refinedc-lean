import RefinedC.Typing.IntPtr
/-!
FOLLOWED: RefinedC 2e89846b, typing/tagged_ptr.v (BSD). The record, its `Proper` laws as pointwise theorems, the
rules with upstream's `LearnAlignment` and `CanSolve` class premises, the registrations through `i2p` at upstream's
costs and the `&tagged` notation.
-/
namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode Iris.ProgramLogic
variable {GF : BundledGFunctors} [TypeG GF]
def tagged_ptr_type (β : OwnState) (align : Nat) (ty : RefinedType GF) (r : loc × Int) : RefinedType GF where
  ty_has_op_type ot _ := is_ptr_ot ot
  ty_own β' l := iprop(⌜has_layout_loc l void_ptr⌝ ∗ ⌜aligned_to r.1 align⌝ ∗ ⌜0 ≤ r.2 ∧ r.2 < (align : Int)⌝ ∗
    heap_mapsto_own_state l β' (val_of_loc (r.1 +ₗ r.2)) ∗ loc_in_bounds r.1 align ∗ ty.ty_own (own_state_min β' β) r.1)
  ty_own_val v := iprop(⌜v = val_of_loc (r.1 +ₗ r.2)⌝ ∗ ⌜aligned_to r.1 align⌝ ∗ ⌜0 ≤ r.2 ∧ r.2 < (align : Int)⌝ ∗
    loc_in_bounds r.1 align ∗ ty.ty_own β r.1)
  ty_share l E hE := by
    dsimp only [own_state_min]
    iintro ⟨Hly,Ha,Hr,Hm,Hb,H⟩
    imod heap_mapsto_own_state_share l (val_of_loc (r.1 +ₗ r.2)) E $$ Hm with Hm
    cases β with
    | Own =>
      imod ty.ty_share r.1 E hE $$ H with H
      imodintro; iframe Hly Ha Hr Hm Hb H
    | Shr => imodintro; iframe Hly Ha Hr Hm Hb H
  ty_shr_pers _ := by cases β <;> dsimp only [own_state_min] <;> infer_instance
  ty_aligned ot _ _ hot := by
    rw [is_ptr_ot_layout ot hot]
    iintro ⟨H,_⟩; iexact H
  ty_size_eq ot _ v hot := by
    rw [is_ptr_ot_layout ot hot]
    iintro ⟨%hv,_⟩; subst v
    exact pure_intro (val_of_loc_n_length bytes_per_addr (r.1 +ₗ r.2))
  ty_deref _ _ _ _ := by
    dsimp only [own_state_min,heap_mapsto_own_state]
    iintro ⟨_,Ha,Hr,Hm,Hb,H⟩
    iexists (val_of_loc (r.1 +ₗ r.2)); iframe Hm Ha Hr Hb H; exact pure_intro rfl
  ty_ref ot _ _ v hot := by
    rw [is_ptr_ot_layout ot hot]
    dsimp only [own_state_min,heap_mapsto_own_state]
    iintro Hly Hm ⟨%hv,Ha,Hr,Hb,H⟩; subst v; iframe Hly Hm Ha Hr Hb H
  ty_memcast_compat v ot mt st hot := by
    apply mem_cast_compat_loc _ v ot st mt hot
    iintro ⟨%hv,_⟩; exact pure_intro ⟨r.1 +ₗ r.2,hv⟩

def tagged_ptr (β : OwnState) (align : Nat) (ty : RefinedType GF) : RType GF (loc × Int) := ⟨tagged_ptr_type β align ty⟩

@[li_proper tagged_ptr_type] theorem tagged_ptr_type_le (β : OwnState) (align : Nat) {ty1 ty2 : RefinedType GF}
    (h : TypeLe ty1 ty2) (r : loc × Int) : TypeLe (r @@ tagged_ptr β align ty1) (r @@ tagged_ptr β align ty2) := by
  constructor
  · intro β' l
    dsimp only [with_refinement_mk, tagged_ptr, tagged_ptr_type]
    iintro ⟨Hly,Ha,Hr,Hm,Hb,H⟩; iframe Hly Ha Hr Hm Hb; iapply h.own $$ H
  · intro v
    dsimp only [with_refinement_mk, tagged_ptr, tagged_ptr_type]
    iintro ⟨Hv,Ha,Hr,Hb,H⟩; iframe Hv Ha Hr Hb; iapply h.own $$ H

@[li_proper tagged_ptr_type] theorem tagged_ptr_type_proper (β : OwnState) (align : Nat) {ty1 ty2 : RefinedType GF}
    (h : TypeEquiv ty1 ty2) (r : loc × Int) : TypeEquiv (r @@ tagged_ptr β align ty1) (r @@ tagged_ptr β align ty2) :=
  Iris.Std.antisymm (tagged_ptr_type_le β align (type_le_of_equiv h) r)
    (tagged_ptr_type_le β align (type_le_of_equiv (type_equiv_symm h)) r)
@[li_instance] instance (priority := 1001 - 0) tagged_ptr_loc_in_bounds (r : loc × Int) (ty : RefinedType GF) (align : Nat) (β1 β2 : OwnState) :
    LocInBounds (r @@ tagged_ptr β1 align ty) β2 bytes_per_addr where
  loc_in_bounds_in_bounds l := by
    dsimp only [with_refinement_mk, tagged_ptr, tagged_ptr_type]
    iintro ⟨_,_,_,H,_⟩
    ihave H := heap_mapsto_own_state_loc_in_bounds l β2 (val_of_loc (r.1 +ₗ r.2)) $$ H
    have hlen : (val_of_loc (r.1 +ₗ r.2)).length = bytes_per_addr := val_of_loc_n_length bytes_per_addr _
    isimp only [hlen] at H; iexact H
@[li_instance] instance (priority := 1001 - 1) tagged_ptr_related_to_frac_ptr {A : Type} (v : val) (r : loc × Int) (β : A → OwnState)
    (n : A → Nat) (ty : A → RefinedType GF) : RelatedTo (fun x => (r @@ tagged_ptr (β x) (n x) (ty x)).ty_own_val v) :=
  ⟨FindValOrLoc v r.1⟩

theorem subsume_tagged_ptr {A : Type} (M : LiModal GF) (v : val) (r1 : loc × Int) (r2 : A → loc × Int)
    (n1 : Nat) (n2 : A → Nat) (β1 : OwnState) (β2 : A → OwnState) (ty1 : RefinedType GF)
    (ty2 : A → RefinedType GF) (T : A → IProp GF) :
    iprop(ty1.ty_own β1 r1.1 -∗ M.li_modal (iprop(∃ x,⌜r1 = r2 x⌝ ∗ ⌜n1 = n2 x⌝ ∗ ⌜β1 = β2 x⌝ ∗
      (ty2 x).ty_own (β2 x) (r2 x).1 ∗ T x))) ⊢
      subsume ((r1 @@ tagged_ptr β1 n1 ty1).ty_own_val v) M
        (fun x => ((r2 x) @@ tagged_ptr (β2 x) (n2 x) (ty2 x)).ty_own_val v) T := by
  dsimp only [subsume,with_refinement_mk, tagged_ptr, tagged_ptr_type]
  iintro HT ⟨Hv,Ha,Hr,Hb,H⟩
  ihave HM := HT $$ H
  iapply M.li_modal_bind; iframe HM
  iintro ⟨%x,%hr,%hn,%hβ,H,HT⟩
  iapply M.li_modal_intro; iexists x
  rw [← hr,← hn]
  iframe Hv Ha Hr Hb H HT
/-- tagged_ptr.v:66, `[instance subsume_tagged_ptr]`; cost 0. -/
@[reducible] def subsume_tagged_ptr_inst := [instance subsume_tagged_ptr]
attribute [instance 1001 - 0, li_instance] subsume_tagged_ptr_inst

theorem subsume_frac_ptr_tagged_ptr {A : Type} (M : LiModal GF) (l : loc) (β : OwnState) (v : val)
    (r : A → loc × Int) (n : A → Nat) (ty1 : RefinedType GF) (ty2 : A → RefinedType GF) (m : Option Nat)
    [LearnAlignment β ty1 m] (T : A → IProp GF) :
    iprop(ty1.ty_own β l -∗ ⌜match m with | some n => aligned_to l n | none => True⌝ -∗
      M.li_modal (iprop(∃ x,⌜l = (r x).1⌝ ∗ ⌜v = val_of_loc ((r x).1 +ₗ (r x).2)⌝ ∗
        ⌜aligned_to l (n x)⌝ ∗ ⌜0 ≤ (r x).2 ∧ (r x).2 < (n x : Int)⌝ ∗
        loc_in_bounds l (n x) ∗ (ty2 x).ty_own β l ∗ T x))) ⊢
      subsume (ty1.ty_own β l) M (fun x => ((r x) @@ tagged_ptr β (n x) (ty2 x)).ty_own_val v) T := by
  dsimp only [subsume,with_refinement_mk, tagged_ptr, tagged_ptr_type]
  iintro HT H
  ihave %ha := LearnAlignment.learnalign_learn (β := β) (ty := ty1) (n := m) l $$ H
  ihave HM := HT $$ H %ha
  iapply M.li_modal_bind; iframe HM
  iintro ⟨%x,%hl,Hv,Ha,Hr,Hb,H,HT⟩
  iapply M.li_modal_intro; iexists x
  rw [← hl]; iframe Hv Ha Hr Hb H HT
/-- tagged_ptr.v:80, `[instance subsume_frac_ptr_tagged_ptr]`; cost 2 (the `LearnAlignment` premise and its alignment). -/
@[reducible] def subsume_frac_ptr_tagged_ptr_inst := [instance subsume_frac_ptr_tagged_ptr]
attribute [instance 1001 - 2, li_instance] subsume_frac_ptr_tagged_ptr_inst

/-- tagged_ptr.v:83, with upstream's class premise `CanSolve (r.2 = 0)`. -/
theorem simplify_hyp_tagged_ptr_0 (v : val) (r : loc × Int) (β : OwnState) (n : Nat) (ty : RefinedType GF)
    [hz : CanSolve (r.2 = 0)] (M : LiModal GF) (T : IProp GF) :
    iprop((r.1 @@ frac_ptr β ty).ty_own_val v -∗ M.li_modal T) ⊢
      simplify_hyp ((r @@ tagged_ptr β n ty).ty_own_val v) M T := by
  have hz := hz.can_solve_proof
  dsimp only [simplify_hyp,with_refinement_mk, tagged_ptr, tagged_ptr_type,with_refinement_mk, frac_ptr, frac_ptr_type]
  rw [hz,shift_loc_0]
  iintro HT ⟨Hv,_,_,_,H⟩; iapply HT; iframe Hv H
/-- tagged_ptr.v:90, `[instance simplify_hyp_tagged_ptr_0 with 0%N]`; cost 1 (the `CanSolve` premise). -/
@[reducible] def simplify_hyp_tagged_ptr_0_inst := [instance simplify_hyp_tagged_ptr_0 with 0]
attribute [instance 1001 - 1, li_instance] simplify_hyp_tagged_ptr_0_inst

theorem type_cast_tagged_ptr_intptr_val (v : val) (r : loc × Int) (β : OwnState) (align : Nat)
    (it : int_type) (ty : RefinedType GF) (T : val → RefinedType GF → IProp GF) :
    iprop(⌜v = val_of_loc (r.1 +ₗ r.2)⌝ -∗ ⌜aligned_to r.1 align⌝ -∗
      ⌜0 ≤ r.2 ∧ r.2 < (align : Int)⌝ -∗ ⌜min_alloc_start ≤ r.1.2 ∧ r.1.2 + (align : Int) ≤ max_alloc_end⌝ -∗
      loc_in_bounds r.1 align -∗ ty.ty_own β r.1 -∗
      (r @@ tagged_ptr β align (place r.1)).ty_own_val v -∗
      ⌜r.1.2 + r.2 ∈ it⌝ ∗ ((alloc_alive_loc r.1 ∗ True) ∧ ∀ v,T v ((r.1 +ₗ r.2) @@ intptr it))) ⊢
      typed_un_op v ((r @@ tagged_ptr β align ty).ty_own_val v) (CastOp (IntOp it)) PtrOp T := by
  unfold typed_un_op typed_val_expr
  dsimp only [with_refinement_mk, tagged_ptr, tagged_ptr_type]
  iintro HT ⟨%hv,%ha,%hr,#Hb,H⟩ %Φ HΦ
  subst v
  ihave %hrange := loc_in_bounds_ptr_in_range r.1 align $$ Hb
  ihave %⟨aid,hp⟩ := loc_in_bounds_has_alloc_id r.1 align $$ Hb
  ihave HT := HT $$ %(Eq.refl _) %ha %hr %hrange Hb H
  icases HT $$ [Hb] with ⟨%hi,HT⟩
  · dsimp only [place]; iframe Hb %ha %hr
    isplit <;> exact pure_intro rfl
  obtain ⟨v,hv⟩ := val_of_Z_is_Some (some aid) it (r.1.2 + r.2) hi
  iapply wp_cast_ptr_int Φ _ v (r.1 +ₗ r.2) it (some aid) (val_to_of_loc _) hp hv
  isplit
  · ihave H := and_elim_l $$ HT; icases H with ⟨H,_⟩
    iapply alloc_alive_loc_mono r.1 (r.1 +ₗ r.2) rfl $$ H
  · ihave HT := and_elim_r $$ HT
    inext
    iapply HΦ $$ %v %((r.1 +ₗ r.2) @@ intptr it) [] [HT]
    · dsimp only [with_refinement_mk, intptr, intptr_type]
      iexists aid
      dsimp only [shift_loc]
      iframe %hp
      isplit; exact pure_intro (val_to_of_Z _ it v (some aid) hv)
      isplit; exact pure_intro (val_of_Z_to_prov _ it (some aid) v hv)
      iapply loc_in_bounds_offset r.1 (r.1.1,r.1.2 + r.2) align 0 rfl
        (by dsimp only; omega_loc) (by dsimp only; omega_loc) $$ Hb
    · iapply HT
/-- tagged_ptr.v:121, `[instance type_cast_tagged_ptr_intptr_val]`; cost 0. -/
@[reducible] def type_cast_tagged_ptr_intptr_val_inst := [instance type_cast_tagged_ptr_intptr_val]
attribute [instance 1001 - 0, li_instance] type_cast_tagged_ptr_intptr_val_inst

theorem type_copy_aid_tagged_ptr (v1 : val) (a : Int) (it : int_type) (v2 : val) (r : loc × Int)
    (β : OwnState) (align : Nat) (ty : RefinedType GF) (T : val → RefinedType GF → IProp GF) :
    iprop((a @@ int it).ty_own_val v1 -∗ (r @@ tagged_ptr β align ty).ty_own_val v2 -∗
      ⌜r.1.2 ≤ a ∧ a ≤ r.1.2 + (align : Int)⌝ ∗ ((alloc_alive_loc r.1 ∗ True) ∧
        T (val_of_loc (r.1.1,a)) (value PtrOp (val_of_loc (r.1.1,a))))) ⊢
      typed_copy_alloc_id v1 ((a @@ int it).ty_own_val v1) v2
        ((r @@ tagged_ptr β align ty).ty_own_val v2) (IntOp it) T := by
  unfold typed_copy_alloc_id typed_val_expr
  dsimp only [with_refinement_mk, int, int_inner_type,with_refinement_mk, tagged_ptr, tagged_ptr_type]
  iintro HT %hv1 ⟨%hv2,%ha,%hr,#Hb,H⟩ %Φ HΦ
  subst v2
  ihave HT := HT $$ %hv1
  icases HT $$ [Hb H] with ⟨%hrange,HT⟩
  · iframe Hb H %ha %hr; exact pure_intro rfl
  iapply wp_copy_alloc_id Φ it a (r.1 +ₗ r.2) v1 _ hv1 (val_to_of_loc _) $$ []
  · dsimp only [shift_loc]
    iapply loc_in_bounds_offset r.1 (r.1.1,a) align 0 rfl hrange.1 (by simp only [Int.natCast_zero,Int.add_zero]; exact hrange.2) $$ Hb
  isplit
  · ihave H := and_elim_l $$ HT; icases H with ⟨H,_⟩
    iapply alloc_alive_loc_mono r.1 (r.1 +ₗ r.2) rfl $$ H
  · ihave HT := and_elim_r $$ HT
    inext
    dsimp only [shift_loc]
    iapply HΦ $$ [] HT
    dsimp only [value,ot_layout]
    isplit; exact pure_intro (mem_cast_id_loc (r.1.1,a))
    isplit; exact pure_intro (val_of_loc_n_length bytes_per_addr (r.1.1,a))
    exact pure_intro rfl
/-- tagged_ptr.v:143, `[instance type_copy_aid_tagged_ptr]`; cost 0. -/
@[reducible] def type_copy_aid_tagged_ptr_inst := [instance type_copy_aid_tagged_ptr]
attribute [instance 1001 - 0, li_instance] type_copy_aid_tagged_ptr_inst

/-- tagged_ptr.v:155: `Notation "&tagged" := (tagged_ptr Own)` (`bi_scope`), as `&own` is. -/
scoped notation:max "&tagged" => tagged_ptr OwnState.Own
end RefinedC.Typing
