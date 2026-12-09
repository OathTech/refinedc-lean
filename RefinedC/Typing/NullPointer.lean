import RefinedC.Typing.PointerPlaces
import RefinedC.Typing.OptionalExtras
import RefinedC.Typing.IntExtras
/-!
FOLLOWED: RefinedC 2e89846b, typing/own.v:451–713 (BSD).
Complete null record, Copyable, comparison, cast and optional-pointer rules.
The comparison certificate uses port heap equality; generic modalities and
source bounds/ownership premises are retained.
-/
namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode Iris.ProgramLogic
variable {GF : BundledGFunctors} [TypeG GF]
def null : RefinedType GF where
  ty_has_op_type ot _ := is_ptr_ot ot
  ty_own β l := iprop(⌜has_layout_loc l void_ptr⌝ ∗ heap_mapsto_own_state l β NULL)
  ty_own_val v := iprop(⌜v = NULL⌝)
  ty_share l E _ := by
    iintro ⟨Hly,H⟩
    imod heap_mapsto_own_state_share l NULL E $$ H with H
    imodintro; iframe Hly H
  ty_shr_pers _ := inferInstance
  ty_aligned ot _ _ hot := by
    rw [is_ptr_ot_layout ot hot]
    iintro ⟨H,_⟩; iexact H
  ty_size_eq ot _ v hot := by
    rw [is_ptr_ot_layout ot hot]
    iintro %hv; subst v; exact pure_intro (val_of_loc_n_length bytes_per_addr NULL_loc)
  ty_deref _ _ _ _ := by
    dsimp only [heap_mapsto_own_state]
    iintro ⟨_,H⟩; iexists NULL; iframe H; exact pure_intro rfl
  ty_ref ot _ _ v hot := by
    rw [is_ptr_ot_layout ot hot]
    dsimp only [heap_mapsto_own_state]
    iintro Hly H %hv; subst v; iframe Hly H
  ty_memcast_compat v ot mt st hot := by
    apply mem_cast_compat_loc _ v ot st mt hot
    iintro %hv; exact pure_intro ⟨NULL_loc,hv⟩
@[li_instance] instance (priority := 1001 - 0) null_loc_in_bounds (β : OwnState) : LocInBounds (null (GF := GF)) β bytes_per_addr where
  loc_in_bounds_in_bounds l := by
    dsimp only [null]
    iintro ⟨_,H⟩
    ihave H := heap_mapsto_own_state_loc_in_bounds l β NULL $$ H
    have hlen : NULL.length = bytes_per_addr := val_of_loc_n_length bytes_per_addr NULL_loc
    isimp only [hlen] at H; iexact H

theorem type_null (T : RefinedType GF → IProp GF) : T null ⊢ typed_value NULL T := by
  unfold typed_value
  iintro HT; iexists null; iframe HT; dsimp only [null]; exact pure_intro rfl

/-- own.v:474. -/
@[reducible] def type_null_inst := [instance type_null]
attribute [instance 1001 - 0, li_instance] type_null_inst

@[li_instance] instance (priority := 1001 - 0) null_copyable : Copyable (null (GF := GF)) where
  copy_own_persistent _ := by dsimp only [null]; infer_instance
  copy_shr_acc E ot l hE hot := by
    dsimp only [null] at hot ⊢
    rw [is_ptr_ot_layout ot hot]
    iintro ⟨Hly,H⟩
    imod heap_mapsto_own_state_to_mt l NULL E .Shr hE $$ H with ⟨%q,_,H⟩
    imodintro; iframe Hly; iexists q,NULL; iframe H
    isplit
    · inext; exact pure_intro rfl
    · iintro _; imodintro; itrivial

theorem eval_bin_op_ptr_cmp (l1 l2 : loc) (op : bin_op) (h : state) (v : val) (b : Bool) (it : int_type)
    (hop : match op with | EqOp it' | NeOp it' => it' = it | _ => False)
    (he : heap_loc_eq l1 l2 h.st_heap = some b) :
    eval_bin_op op PtrOp PtrOp h (val_of_loc l1) (val_of_loc l2) v ↔
      val_of_Z (bool_to_Z (match op with | EqOp _ => b | _ => !b)) it none = some v := by
  cases op <;> dsimp only at hop
  all_goals try contradiction
  all_goals subst it
  all_goals constructor
  all_goals first
    | (intro hs; cases hs <;> simp_all only [val_to_of_loc,Option.some.injEq,Prod.mk.injEq,reduceCtorEq])
    | (intro hv; exact CmpOpPP _ _ h l1 l2 v _ b _ _ (val_to_of_loc l1) (val_to_of_loc l2) he rfl hv)

private theorem wp_ptr_cmp_certificate (l1 l2 : loc) (op : bin_op) (b : Bool)
    (hop : match op with | EqOp it' | NeOp it' => it' = i32 | _ => False) (Φ : val → IProp GF) :
    iprop(∀ σ,state_ctx σ -∗ ⌜heap_loc_eq l1 l2 σ.st_heap = some b⌝) -∗
    iprop(▷ Φ (i2v (bool_to_Z (match op with | EqOp _ => b | _ => !b)) i32)) -∗
      WP (to_rtexpr (BinOp op PtrOp PtrOp (Val (val_of_loc l1)) (Val (val_of_loc l2)))) {{ Φ }} := by
  iintro He HT
  iapply wp_binop_det (i2v (bool_to_Z (match op with | EqOp _ => b | _ => !b)) i32)
  iintro %σ Hσ
  ihave %he := He $$ %σ Hσ
  iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
  iintro HE
  isplit
  · ipureintro; intro v
    rw [eval_bin_op_ptr_cmp l1 l2 op σ v b i32 hop he,val_of_Z_bool]
    simp only [Option.some.injEq,eq_comm]
    cases op <;> rfl
  iintro !>
  imod HE; imodintro; iframe Hσ HT

private theorem bool_result (b : Bool) :
    ⊢ (b @@ generic_boolean (GF := GF) .StrictBool i32).ty_own_val (i2v (bool_to_Z b) i32) := by
  dsimp only [with_refinement_mk, generic_boolean, generic_boolean_type]
  iexists bool_to_Z b
  isplit; exact pure_intro (i2v_bool_Some b i32)
  exact pure_intro rfl

theorem type_binop_null_null (v1 v2 : val) (op : bin_op) (T : val → RefinedType GF → IProp GF) :
    iprop(⌜match op with | EqOp rit | NeOp rit => rit = i32 | _ => False⌝ ∗ ∀ v,
      T v ((match op with | EqOp _ => true | _ => false) @@ boolean i32)) ⊢
      typed_bin_op v1 (null.ty_own_val v1) v2 (null.ty_own_val v2) op PtrOp PtrOp T := by
  unfold typed_bin_op typed_val_expr
  dsimp only [null]
  iintro ⟨%hop,HT⟩ %h1 %h2 %Φ HΦ; subst v1 v2
  dsimp only [NULL]
  iapply wp_ptr_cmp_certificate NULL_loc NULL_loc op true hop Φ $$ []
  · iintro %σ _; exact pure_intro (heap_loc_eq_NULL_NULL σ.st_heap)
  inext
  cases op <;> dsimp only at hop
  all_goals try contradiction
  all_goals
    dsimp only [Bool.not]
    iapply HΦ $$ [] [HT]
    · iapply bool_result
    · iapply HT


/-- own.v:508. -/
@[reducible] def type_binop_null_null_inst := [instance type_binop_null_null]
attribute [instance 1001 - 0, li_instance] type_binop_null_null_inst

theorem type_binop_ptr_null (v : val) (op : bin_op) (l : loc) (ty : RefinedType GF) (β : OwnState) (n : Nat)
    [LocInBounds ty β n] (T : val → RefinedType GF → IProp GF) :
    iprop(⌜match op with | EqOp rit | NeOp rit => rit = i32 | _ => False⌝ ∗ ∀ v,ty.ty_own β l -∗
      T v ((match op with | EqOp _ => false | _ => true) @@ boolean i32)) ⊢
      typed_bin_op (val_of_loc l) (ty.ty_own β l) v (null.ty_own_val v) op PtrOp PtrOp T := by
  unfold typed_bin_op typed_val_expr
  dsimp only [null]
  iintro ⟨%hop,HT⟩ Hl %hv %Φ HΦ; subst v
  ihave #Hb := LocInBounds.loc_in_bounds_in_bounds (ty := ty) (β := β) (n := n) l $$ Hl
  ihave #Hb0 := loc_in_bounds_shorten l n 0 (Nat.zero_le n) $$ Hb
  ihave %⟨aid,hp⟩ := loc_in_bounds_has_alloc_id l n $$ Hb
  have hn : l ≠ NULL_loc := by intro h; subst l; cases hp
  dsimp only [NULL]
  iapply wp_ptr_cmp_certificate l NULL_loc op false hop Φ $$ []
  · iintro %σ Hσ
    ihave Hpre := wp_if_precond_alloc l $$ Hb0
    ihave %he := wp_if_precond_heap_loc_eq l σ $$ Hpre Hσ
    exact pure_intro (by simpa only [hn,decide_false] using he)
  inext
  cases op <;> dsimp only at hop
  all_goals try contradiction
  all_goals
    dsimp only [Bool.not]
    iapply HΦ $$ [] [HT Hl]
    · iapply bool_result
    · iapply HT $$ Hl


/-- own.v:529 (cost 2: the `LocInBounds` premise). -/
@[reducible] def type_binop_ptr_null_inst := [instance type_binop_ptr_null]
attribute [instance 1001 - 2, li_instance] type_binop_ptr_null_inst

theorem type_binop_null_ptr (v : val) (op : bin_op) (l : loc) (ty : RefinedType GF) (β : OwnState) (n : Nat)
    [LocInBounds ty β n] (T : val → RefinedType GF → IProp GF) :
    iprop(⌜match op with | EqOp rit | NeOp rit => rit = i32 | _ => False⌝ ∗ ∀ v,ty.ty_own β l -∗
      T v ((match op with | EqOp _ => false | _ => true) @@ boolean i32)) ⊢
      typed_bin_op v (null.ty_own_val v) (val_of_loc l) (ty.ty_own β l) op PtrOp PtrOp T := by
  unfold typed_bin_op typed_val_expr
  dsimp only [null]
  iintro ⟨%hop,HT⟩ %hv Hl %Φ HΦ; subst v
  ihave #Hb := LocInBounds.loc_in_bounds_in_bounds (ty := ty) (β := β) (n := n) l $$ Hl
  ihave #Hb0 := loc_in_bounds_shorten l n 0 (Nat.zero_le n) $$ Hb
  ihave %⟨aid,hp⟩ := loc_in_bounds_has_alloc_id l n $$ Hb
  have hn : l ≠ NULL_loc := by intro h; subst l; cases hp
  dsimp only [NULL]
  iapply wp_ptr_cmp_certificate NULL_loc l op false hop Φ $$ []
  · iintro %σ Hσ
    ihave Hpre := wp_if_precond_alloc l $$ Hb0
    ihave %he := wp_if_precond_heap_loc_eq l σ $$ Hpre Hσ
    exact pure_intro (by rw [heap_loc_eq_symmetric]; simpa only [hn,decide_false] using he)
  inext
  cases op <;> dsimp only at hop
  all_goals try contradiction
  all_goals
    dsimp only [Bool.not]
    iapply HΦ $$ [] [HT Hl]
    · iapply bool_result
    · iapply HT $$ Hl



/-- own.v:551 (cost 2: the `LocInBounds` premise). -/
@[reducible] def type_binop_null_ptr_inst := [instance type_binop_null_ptr]
attribute [instance 1001 - 2, li_instance] type_binop_null_ptr_inst

theorem type_cast_null_int (it : int_type) (v : val) (T : val → RefinedType GF → IProp GF) :
    T (i2v 0 it) (0 @@ int it) ⊢ typed_un_op v (null.ty_own_val v) (CastOp (IntOp it)) PtrOp T := by
  unfold typed_un_op typed_val_expr
  dsimp only [null]
  iintro HT %hv %Φ HΦ; subst v
  iapply wp_cast_null_int Φ (i2v 0 it) ⊤ it (val_of_Z_bool false it)
  inext; iapply HΦ $$ [] HT
  exact pure_intro (i2v_bool_Some false it)


/-- own.v:564. -/
@[reducible] def type_cast_null_int_inst := [instance type_cast_null_int]
attribute [instance 1001 - 0, li_instance] type_cast_null_int_inst

theorem type_cast_zero_ptr (v : val) (it : int_type) (T : val → RefinedType GF → IProp GF) :
    T (val_of_loc NULL_loc) null ⊢ typed_un_op v ((0 @@ int it).ty_own_val v) (CastOp PtrOp) (IntOp it) T := by
  unfold typed_un_op typed_val_expr
  dsimp only [with_refinement_mk, int, int_inner_type]
  iintro HT %hv %Φ HΦ
  iapply wp_cast_int_null Φ v ⊤ it hv
  inext; iapply HΦ $$ [] HT
  exact pure_intro rfl


/-- own.v:576, `| 10`. -/
@[reducible] def type_cast_zero_ptr_inst := [instance type_cast_zero_ptr]
attribute [instance 1001 - 10, li_instance] type_cast_zero_ptr_inst

theorem type_cast_null_ptr (v : val) (T : val → RefinedType GF → IProp GF) :
    T v null ⊢ typed_un_op v (null.ty_own_val v) (CastOp PtrOp) PtrOp T := by
  unfold typed_un_op typed_val_expr
  dsimp only [null]
  iintro HT %hv %Φ HΦ; subst v
  iapply wp_cast_loc Φ NULL NULL_loc ⊤ (val_to_of_loc NULL_loc)
  inext; iapply HΦ $$ [] HT; exact pure_intro rfl


/-- own.v:587. -/
@[reducible] def type_cast_null_ptr_inst := [instance type_cast_null_ptr]
attribute [instance 1001 - 0, li_instance] type_cast_null_ptr_inst

theorem type_if_null (v : val) (T1 T2 : IProp GF) :
    T2 ⊢ typed_if PtrOp v (null.ty_own_val v) T1 T2 := by
  dsimp only [typed_if,null]
  iintro HT %hv; subst v
  imodintro; iexists NULL_loc
  simp only [ne_eq,not_true_eq_false,ite_false]
  iframe HT; isplit; exact pure_intro (val_to_of_loc NULL_loc)
  iapply wp_if_precond_null

omit [TypeG GF] in

/-- own.v:598. -/
@[reducible] def type_if_null_inst := [instance type_if_null]
attribute [instance 1001 - 0, li_instance] type_if_null_inst

@[li_instance] instance (priority := 1001 - 0) frac_ptr_optional (p : loc) (ty : RefinedType GF) (β : OwnState) :
    Optionable (p @@ frac_ptr β ty) null PtrOp PtrOp where
  opt_pre _ _ := iprop(ty.ty_own β p -∗ loc_in_bounds p 0 ∗ True)
  opt_bin_op bty beq v1 v2 σ v := by
    dsimp only [null]
    iintro Hpre H1 %h2 Hσ; subst v2
    cases bty with
    | true =>
      isimp only [ite_true,with_refinement_mk, frac_ptr, frac_ptr_type] at H1
      icases H1 with ⟨%h1,H1⟩; subst v1
      icases Hpre $$ H1 with ⟨#Hb,_⟩
      ihave %⟨aid,hp⟩ := loc_in_bounds_has_alloc_id p 0 $$ Hb
      have hn : p ≠ NULL_loc := by intro h; subst p; cases hp
      ihave Hpre := wp_if_precond_alloc p $$ Hb
      ihave %he := wp_if_precond_heap_loc_eq p σ $$ Hpre Hσ
      have he' : heap_loc_eq p NULL_loc σ.st_heap = some false := by simpa only [hn,decide_false] using he
      ipureintro
      cases beq <;> exact eval_bin_op_ptr_cmp p NULL_loc _ σ v false i32 rfl he'
    | false =>
      isimp only [Bool.false_eq_true,ite_false] at H1
      icases H1 with %h1; subst v1
      ipureintro
      cases beq <;> exact eval_bin_op_ptr_cmp NULL_loc NULL_loc _ σ v true i32 rfl (heap_loc_eq_NULL_NULL σ.st_heap)
@[li_instance] instance (priority := 1001 - 0) frac_ptr_optional_agree (ty1 ty2 : RefinedType GF) (β : OwnState) :
    OptionableAgree (ty_of_rty (frac_ptr β ty1)) (ty_of_rty (frac_ptr β ty2)) := ⟨trivial⟩

theorem subsume_optional_place_val_null {A : Type} (M : LiModal GF) (ty : A → RefinedType GF)
    (l : loc) (β : OwnState) (b : A → Prop) (ty' : RefinedType GF) (T : A → IProp GF) :
    iprop(ty'.ty_own β l -∗ M.li_modal (iprop(∃ x,⌜b x⌝ ∗ (ty x).ty_own_val (val_of_loc l) ∗ T x))) ⊢
      subsume (ty'.ty_own β l) M (fun x => ((b x) @@ optional (ty x) null).ty_own_val (val_of_loc l)) T := by
  unfold subsume
  iintro H Hl
  ihave HM := H $$ Hl
  iapply M.li_modal_bind; iframe HM
  iintro ⟨%x,Hb,Hl,HT⟩
  iapply M.li_modal_intro; iexists x; iframe HT
  dsimp only [with_refinement_mk, optional, optional_type]; ileft; iframe Hb Hl


/-- own.v:639, `| 20`. -/
@[reducible] def subsume_optional_place_val_null_inst := [instance subsume_optional_place_val_null]
attribute [instance 1001 - 20, li_instance] subsume_optional_place_val_null_inst

theorem subsume_optionalO_place_val_null {A B : Type} (M : LiModal GF) (ty : B → A → RefinedType GF)
    (l : loc) (β : OwnState) (b : B → Option A) (ty' : RefinedType GF) (T : B → IProp GF) :
    iprop(ty'.ty_own β l -∗ M.li_modal (iprop(∃ y x,⌜b y = some x⌝ ∗ (ty y x).ty_own_val (val_of_loc l) ∗ T y))) ⊢
      subsume (ty'.ty_own β l) M (fun y => ((b y) @@ optionalO (ty y) null).ty_own_val (val_of_loc l)) T := by
  unfold subsume
  iintro H Hl
  ihave HM := H $$ Hl
  iapply M.li_modal_bind; iframe HM
  iintro ⟨%y,%x,%he,Hl,HT⟩
  iapply M.li_modal_intro; iexists y; iframe HT
  dsimp only; rw [he]; dsimp only [with_refinement_mk, optionalO, optionalO_type,Option.elim]; iexact Hl


/-- own.v:649, `| 20`. -/
@[reducible] def subsume_optionalO_place_val_null_inst := [instance subsume_optionalO_place_val_null]
attribute [instance 1001 - 20, li_instance] subsume_optionalO_place_val_null_inst

theorem type_cast_optional_own_ptr (b : Prop) (v : val) (β : OwnState) (ty : RefinedType GF)
    (T : val → RefinedType GF → IProp GF) :
    T v (b @@ optional (ty_of_rty (frac_ptr β ty)) null) ⊢
      typed_un_op v ((b @@ optional (ty_of_rty (frac_ptr β ty)) null).ty_own_val v) (CastOp PtrOp) PtrOp T := by
  unfold typed_un_op typed_val_expr
  iintro HT Hv %Φ HΦ
  isimp only [with_refinement_mk, optional, optional_type,ty_of_rty,frac_ptr,with_refinement_mk, frac_ptr, frac_ptr_type,null] at Hv
  icases Hv with (⟨Hb,%l,%hv,Hl⟩ | ⟨Hb,%hv⟩)
  · subst v
    iapply wp_cast_loc Φ (val_of_loc l) l ⊤ (val_to_of_loc l)
    inext; iapply HΦ $$ [Hb Hl] HT
    dsimp only [with_refinement_mk, optional, optional_type,ty_of_rty,frac_ptr,with_refinement_mk, frac_ptr, frac_ptr_type]; ileft; iframe Hb; iexists l; iframe Hl; exact pure_intro rfl
  · subst v
    iapply wp_cast_loc Φ NULL NULL_loc ⊤ (val_to_of_loc NULL_loc)
    inext; iapply HΦ $$ [Hb] HT
    dsimp only [with_refinement_mk, optional, optional_type,null]; iright; iframe Hb; exact pure_intro rfl


/-- own.v:663. -/
@[reducible] def type_cast_optional_own_ptr_inst := [instance type_cast_optional_own_ptr]
attribute [instance 1001 - 0, li_instance] type_cast_optional_own_ptr_inst

theorem type_cast_optionalO_own_ptr {A : Type} (b : Option A) (v : val) (β : OwnState) (ty : A → RefinedType GF)
    (T : val → RefinedType GF → IProp GF) :
    T v (b @@ optionalO (fun x => ty_of_rty (frac_ptr β (ty x))) null) ⊢
      typed_un_op v ((b @@ optionalO (fun x => ty_of_rty (frac_ptr β (ty x))) null).ty_own_val v) (CastOp PtrOp) PtrOp T := by
  unfold typed_un_op typed_val_expr
  iintro HT Hv %Φ HΦ
  cases b with
  | some x =>
    isimp only [with_refinement_mk, optionalO, optionalO_type,Option.elim,ty_of_rty,frac_ptr,with_refinement_mk, frac_ptr, frac_ptr_type] at Hv
    icases Hv with ⟨%l,%hv,Hl⟩; subst v
    iapply wp_cast_loc Φ (val_of_loc l) l ⊤ (val_to_of_loc l)
    inext; iapply HΦ $$ [Hl] HT
    dsimp only [with_refinement_mk, optionalO, optionalO_type,Option.elim,ty_of_rty,frac_ptr,with_refinement_mk, frac_ptr, frac_ptr_type]; iexists l; iframe Hl; exact pure_intro rfl
  | none =>
    isimp only [with_refinement_mk, optionalO, optionalO_type,Option.elim,null] at Hv
    icases Hv with %hv; subst v
    iapply wp_cast_loc Φ NULL NULL_loc ⊤ (val_to_of_loc NULL_loc)
    inext; iapply HΦ $$ [] HT
    dsimp only [with_refinement_mk, optionalO, optionalO_type,Option.elim,null]; exact pure_intro rfl


/-- own.v:679. -/
@[reducible] def type_cast_optionalO_own_ptr_inst := [instance type_cast_optionalO_own_ptr]
attribute [instance 1001 - 0, li_instance] type_cast_optionalO_own_ptr_inst

theorem type_place_optional_null (K : List (place_ectx_item GF)) (l : loc) (β : OwnState) (b : Prop)
    (ty : RefinedType GF)
    (T : loc → OwnState → RefinedType GF → (RefinedType GF → RefinedType GF) → (RefinedType GF → IProp GF) → IProp GF) :
    iprop(⌜b⌝ ∗ typed_place K l β ty T) ⊢ typed_place K l β (b @@ optional ty null) T := by
  unfold typed_place
  dsimp only [with_refinement_mk, optional, optional_type]
  iintro ⟨%hb,H⟩ %Φ (⟨_,Hl⟩ | ⟨%hn,_⟩) HΦ
  · iapply H $$ Hl HΦ
  · exact False.elim (hn hb)


/-- own.v:700, `| 100`. -/
@[reducible] def type_place_optional_null_inst := [instance type_place_optional_null]
attribute [instance 1001 - 100, li_instance] type_place_optional_null_inst

theorem type_place_optionalO_null {A : Type} (K : List (place_ectx_item GF)) (l : loc) (β : OwnState)
    (b : Option A) (ty : A → RefinedType GF)
    (T : loc → OwnState → RefinedType GF → (RefinedType GF → RefinedType GF) → (RefinedType GF → IProp GF) → IProp GF) :
    iprop(⌜∃ x,b = some x⌝ ∗ ∀ x,⌜b = some x⌝ -∗ typed_place K l β (ty x) T) ⊢
      typed_place K l β (b @@ optionalO ty null) T := by
  iintro ⟨%⟨x,he⟩,H⟩
  subst b
  unfold typed_place
  dsimp only [with_refinement_mk, optionalO, optionalO_type,Option.elim]
  iintro %Φ Hl HΦ
  iapply H $$ %x %rfl Hl HΦ

/-- own.v:711, `| 100`. -/
@[reducible] def type_place_optionalO_null_inst := [instance type_place_optionalO_null]
attribute [instance 1001 - 100, li_instance] type_place_optionalO_null_inst

end RefinedC.Typing
