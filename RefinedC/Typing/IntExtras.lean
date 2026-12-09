import RefinedC.Typing.BooleanExtras
import RefinedC.Typing.ProgramJudgements
import RefinedC.Typing.TypeBase
import RefinedC.Typing.Annotations
import RefinedC.Iris.PointerLifting
import Iris.BI.BigOp.BigAndMap
/-!
FOLLOWED: RefinedC 2e89846b, typing/int.v:48–50,199–237,253–393,407–447 (BSD).
The remaining integer rules and the offsetof record. `type_switch_int` in upstream's `li_trace` form with its
trace payload (the port's map enumerated through the lawful finite-map interface), `annot_reduce_int` in its
`li_tactic (li_vm_compute …)` form, and the registrations (`[instance …]` ↦ `def … := [instance …]` with `attribute [instance …]`, the port's elaborator).
-/
namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode Iris.ProgramLogic
variable {GF : BundledGFunctors} [TypeG GF]
@[li_instance] instance (priority := 1001 - 0) learn_align_int (β : OwnState) (it : int_type) (n : Int) :
    LearnAlignment β (n @@ int (GF := GF) it) (some (ly_align (it_layout it))) where
  learnalign_learn l := by
    dsimp only [with_refinement_mk, int, int_inner_type]
    iintro ⟨%v,_,%h,_⟩
    exact pure_intro h

/-- int.v:199: the trace payload of `type_switch_int`'s `li_trace`. -/
inductive trace_switch_int where
  | TraceSwitchIntCase (n : Int)
  | TraceSwitchIntDefault

theorem type_switch_int (v : val) (n : Int) (it : int_type) (m : gmap Int Nat) (ss : List stmt)
    (deflt : stmt) (fn : function) (ls : List loc) (R : val → RefinedType GF → IProp GF) (Q : gmap label stmt) :
    iprop(([∧map] i ↦ mi ∈ m, li_trace (trace_switch_int.TraceSwitchIntCase i)
        iprop(⌜n = i⌝ -∗ ∃ s,⌜ss[mi]? = some s⌝ ∗ typed_stmt s fn ls R Q)) ∧
      li_trace trace_switch_int.TraceSwitchIntDefault
        iprop(⌜n ∉ (Iris.Std.LawfulFiniteMap.toList m).map Prod.fst⌝ -∗ typed_stmt deflt fn ls R Q)) ⊢
      typed_switch v (n @@ int it) it m ss deflt fn ls R Q := by
  unfold li_trace typed_switch
  dsimp only [with_refinement_mk, int, int_inner_type]
  iintro HT %hv
  iexists n; iframe %hv
  dsimp only [Lookup.lookup]
  cases hm : m[n]? with
  | some i =>
    dsimp only
    ihave HT := and_elim_l $$ HT
    ihave HT := BigAndM.bigAndM_lookup (m := m) hm $$ HT
    iapply HT $$ %rfl
  | none =>
    dsimp only
    ihave HT := and_elim_r $$ HT
    iapply HT $$ %_
    intro hn
    obtain ⟨⟨i,j⟩,hij,hi⟩ := List.mem_map.mp hn
    dsimp only at hi; subst i
    have he := Iris.Std.LawfulFiniteMap.toList_get.mp hij
    change m[n]? = some j at he
    rw [hm] at he
    cases he

theorem type_neg_int (n : Int) (it : int_type) (v : val) (T : val → RefinedType GF → IProp GF) :
    iprop(⌜n ∈ it⌝ -∗ ⌜it.it_signed = true⌝ ∗ ⌜n ≠ min_int it⌝ ∗ T (i2v (-n) it) ((-n) @@ int it)) ⊢
    typed_un_op v ((n @@ int it).ty_own_val v) NegOp (IntOp it) T := by
  unfold typed_un_op typed_val_expr
  dsimp only [with_refinement_mk, int, int_inner_type]
  iintro HT %hv %Φ HΦ
  have hn := val_to_Z_in_range v it n hv
  icases HT $$ %hn with ⟨%hs,%hne,HT⟩
  have hneg : -n ∈ it := by
    change min_int it ≤ -n ∧ -n ≤ max_int it
    change min_int it ≤ n ∧ n ≤ max_int it at hn
    simp only [min_int,max_int,hs,↓reduceIte] at hn hne ⊢
    omega
  obtain ⟨v',hv'⟩ := val_of_Z_is_Some none it (-n) hneg
  isimp only [i2v,hv',Option.getD_some] at HT
  iapply wp_neg_int Φ v v' n ⊤ it hv hv'
  iintro !>
  iapply HΦ $$ [ ] HT
  exact pure_intro (val_to_of_Z _ _ _ _ hv')

theorem type_not_int (n1 : Int) (it : int_type) (v1 : val) (T : val → RefinedType GF → IProp GF) :
    let n := if it.it_signed then Z.lnot n1 else Z_lunot (bits_per_int it) n1
    iprop(⌜n1 ∈ it⌝ -∗ T (i2v n it) (n @@ int it)) ⊢
      typed_un_op v1 ((n1 @@ int it).ty_own_val v1) NotIntOp (IntOp it) T := by
  dsimp only
  unfold typed_un_op typed_val_expr
  dsimp only [with_refinement_mk, int, int_inner_type]
  iintro HT %hv1 %Φ HΦ
  have hn1 := val_to_Z_in_range v1 it n1 hv1
  have hn : (if it.it_signed then Z.lnot n1 else Z_lunot (bits_per_int it) n1) ∈ it := by
    cases hs : it.it_signed with
    | false =>
      simpa only [hs,Bool.false_eq_true,↓reduceIte,Z_lunot,int_modulus] using int_modulus_mod_in_range (Z.lnot n1) it hs
    | true =>
      change min_int it ≤ n1 ∧ n1 ≤ max_int it at hn1
      change min_int it ≤ _ ∧ _ ≤ max_int it
      simp only [min_int,max_int,hs,↓reduceIte,Z.lnot_eq] at hn1 ⊢
      omega
  obtain ⟨v,hv⟩ := val_of_Z_is_Some none it _ hn
  ihave HT := HT $$ %hn1
  isimp only [i2v,hv,Option.getD_some] at HT
  iapply wp_unop_det_pure v v1 Φ NotIntOp ⊤ (IntOp it) (fun σ w => ?_)
  · constructor
    · intro h; cases h with
      | NotIntOpI _ _ _ _ n hn hw =>
        have he := Option.some.inj (hn.symm.trans hv1)
        subst n
        exact Option.some.inj (hw.symm.trans hv)
    · intro hw; subst w; exact NotIntOpI it σ v1 v n1 hv1 hv
  · iintro !>
    iapply HΦ $$ [ ] HT
    exact pure_intro (val_to_of_Z _ _ _ _ hv)


theorem wp_cas_suc_int (it : int_type) (z1 z2 zd : Int) (l1 l2 : loc) (vd : val)
    (Φ : val → IProp GF) (E : CoPset) (hsize : bytes_per_int it ≤ bytes_per_addr) (hz : z1 = z2) :
    (z1 @@ int it).ty_own .Own l1 -∗ (z2 @@ int it).ty_own .Own l2 -∗
    (zd @@ int it).ty_own_val vd -∗
    ▷ ((zd @@ int it).ty_own .Own l1 -∗ (z2 @@ int it).ty_own .Own l2 -∗ Φ (val_of_bool true)) -∗
    WP (to_rtexpr (CAS (IntOp it) (Val (val_of_loc l1)) (Val (val_of_loc l2)) (Val vd))) @ E {{ Φ }} := by
  dsimp only [with_refinement_mk, int, int_inner_type,heap_mapsto_own_state]
  iintro ⟨%v1,%hv1,%hl1,H1⟩ ⟨%v2,%hv2,%hl2,H2⟩ %hvd HΦ
  iapply wp_cas_suc (val_of_loc l1) (val_of_loc l2) vd v1 v2 z1 z2 Φ l1 l2 (IntOp it) 1 E
    (val_to_of_loc l1) (val_to_of_loc l2) hl1 hl2 hv1 hv2 (val_to_Z_length vd it zd hvd) hsize hz $$ H1 H2 [HΦ]
  iintro !> H1 H2
  iapply HΦ $$ [H1] [H2]
  · iexists vd; iframe H1 %hvd %hl1
  · iexists v2; iframe H2 %hv2 %hl2

theorem wp_cas_fail_int (it : int_type) (z1 z2 zd : Int) (l1 l2 : loc) (vd : val)
    (Φ : val → IProp GF) (E : CoPset) (hsize : bytes_per_int it ≤ bytes_per_addr) (hz : z1 ≠ z2) :
    (z1 @@ int it).ty_own .Own l1 -∗ (z2 @@ int it).ty_own .Own l2 -∗
    (zd @@ int it).ty_own_val vd -∗
    ▷ ((z1 @@ int it).ty_own .Own l1 -∗ (z1 @@ int it).ty_own .Own l2 -∗ Φ (val_of_bool false)) -∗
    WP (to_rtexpr (CAS (IntOp it) (Val (val_of_loc l1)) (Val (val_of_loc l2)) (Val vd))) @ E {{ Φ }} := by
  dsimp only [with_refinement_mk, int, int_inner_type,heap_mapsto_own_state]
  iintro ⟨%v1,%hv1,%hl1,H1⟩ ⟨%v2,%hv2,%hl2,H2⟩ %hvd HΦ
  iapply wp_cas_fail (val_of_loc l1) (val_of_loc l2) vd v1 v2 z1 z2 Φ l1 l2 (IntOp it) 1 E
    (val_to_of_loc l1) (val_to_of_loc l2) hl1 hl2 hv1 hv2 (val_to_Z_length vd it zd hvd) hsize hz $$ H1 H2 [HΦ]
  iintro !> H1 H2
  iapply HΦ $$ [H1] [H2]
  · iexists v1; iframe H1 %hv1 %hl1
  · iexists v1; iframe H2 %hv1 %hl2

theorem subsume_int_boolean_place {A : Type} (M : LiModal GF) (l : loc) (β : OwnState) (n : Int)
    (b : A → Bool) (it : int_type) (T : A → IProp GF) :
    iprop(∃ x,⌜n = bool_to_Z (b x)⌝ ∗ T x) ⊢
    subsume ((n @@ int it).ty_own β l) M (fun x => ((b x) @@ boolean it).ty_own β l) T := by
  unfold subsume
  dsimp only [with_refinement_mk, int, int_inner_type,with_refinement_mk, boolean, generic_boolean, generic_boolean_type]
  iintro ⟨%x,%he,HT⟩ ⟨%v,%hv,Hly,Hl⟩
  subst n
  iapply M.li_modal_intro
  iexists x; iframe HT
  iexists v, bool_to_Z (b x); iframe Hly Hl %hv
  exact pure_intro rfl

theorem subsume_int_boolean_val {A : Type} (M : LiModal GF) (v : val) (n : Int) (b : A → Bool)
    (it : int_type) (T : A → IProp GF) :
    iprop(∃ x,⌜n = bool_to_Z (b x)⌝ ∗ T x) ⊢
    subsume ((n @@ int it).ty_own_val v) M
      (fun x => ((b x) @@ boolean it).ty_own_val v) T := by
  unfold subsume
  dsimp only [with_refinement_mk, int, int_inner_type,with_refinement_mk, boolean, generic_boolean, generic_boolean_type]
  iintro ⟨%x,%he,HT⟩ %hv
  subst n
  iapply M.li_modal_intro
  iexists x; iframe HT
  iexists bool_to_Z (b x); iframe %hv
  exact pure_intro rfl

theorem subsume_strict_bool_int_val {A : Type} (M : LiModal GF) (v : val) (b : Bool) (i : A → Int)
    (it : int_type) (T : A → IProp GF) :
    iprop(∃ x,⌜i x = bool_to_Z b⌝ ∗ T x) ⊢
    subsume ((b @@ boolean it).ty_own_val v) M
      (fun x => ((i x) @@ int it).ty_own_val v) T := by
  unfold subsume
  dsimp only [with_refinement_mk, int, int_inner_type,with_refinement_mk, boolean, generic_boolean, generic_boolean_type,represents_boolean]
  iintro ⟨%x,%he,HT⟩ ⟨%n,%hv,%hn⟩
  iapply M.li_modal_intro
  iexists x; iframe HT
  exact pure_intro (by simpa only [he,hn] using hv)

private theorem strict_bool_value_int (it : int_type) (b : Bool) (v : val) :
    (b @@ generic_boolean (GF := GF) .StrictBool it).ty_own_val v ⊢
      ((bool_to_Z b) @@ int it).ty_own_val v := by
  dsimp only [with_refinement_mk, generic_boolean, generic_boolean_type,represents_boolean,with_refinement_mk, int, int_inner_type]
  iintro ⟨%n,%hv,%hn⟩
  exact pure_intro (hn ▸ hv)

theorem type_binop_boolean_int (it1 it2 it3 it4 : int_type) (v1 : val) (b1 : Bool) (v2 : val)
    (n2 : Int) (op : bin_op) (T : val → RefinedType GF → IProp GF) :
    typed_bin_op v1 (((bool_to_Z b1) @@ int it1).ty_own_val v1) v2 ((n2 @@ int it2).ty_own_val v2)
      op (IntOp it3) (IntOp it4) T ⊢
    typed_bin_op v1 ((b1 @@ boolean it1).ty_own_val v1) v2 ((n2 @@ int it2).ty_own_val v2)
      op (IntOp it3) (IntOp it4) T := by
  unfold typed_bin_op
  iintro HT H1 H2
  ihave H1 := strict_bool_value_int it1 b1 v1 $$ H1
  iapply HT $$ H1 H2

theorem type_binop_int_boolean (it1 it2 it3 it4 : int_type) (v1 : val) (b1 : Bool) (v2 : val)
    (n2 : Int) (op : bin_op) (T : val → RefinedType GF → IProp GF) :
    typed_bin_op v1 ((n2 @@ int it2).ty_own_val v1) v2 (((bool_to_Z b1) @@ int it1).ty_own_val v2)
      op (IntOp it3) (IntOp it4) T ⊢
    typed_bin_op v1 ((n2 @@ int it2).ty_own_val v1) v2 ((b1 @@ boolean it1).ty_own_val v2)
      op (IntOp it3) (IntOp it4) T := by
  unfold typed_bin_op
  iintro HT H1 H2
  ihave H2 := strict_bool_value_int it1 b1 v2 $$ H2
  iapply HT $$ H1 H2

theorem type_binop_boolean_boolean (op : bin_op) (it1 it2 it3 it4 : int_type) (v1 : val) (b1 : Bool)
    (v2 : val) (b2 : Bool) (T : val → RefinedType GF → IProp GF) :
    typed_bin_op v1 (((bool_to_Z b1) @@ int it1).ty_own_val v1) v2 (((bool_to_Z b2) @@ int it2).ty_own_val v2)
      op (IntOp it3) (IntOp it4) T ⊢
    typed_bin_op v1 ((b1 @@ boolean it1).ty_own_val v1) v2 ((b2 @@ boolean it2).ty_own_val v2)
      op (IntOp it3) (IntOp it4) T := by
  unfold typed_bin_op
  iintro HT H1 H2
  ihave H1 := strict_bool_value_int it1 b1 v1 $$ H1
  ihave H2 := strict_bool_value_int it2 b2 v2 $$ H2
  iapply HT $$ H1 H2

theorem type_cast_int_builtin_boolean (n : Int) (it : int_type) (v : val)
    (T : val → RefinedType GF → IProp GF) :
    iprop(∀ v,T v ((decide (n ≠ 0)) @@ builtin_boolean)) ⊢
    typed_un_op v ((n @@ int it).ty_own_val v) (CastOp BoolOp) (IntOp it) T := by
  unfold typed_un_op typed_val_expr
  dsimp only [with_refinement_mk, int, int_inner_type]
  iintro HT %hv %Φ HΦ
  iapply wp_cast_int_bool Φ v n ⊤ it hv
  iintro !>
  ihave HT := HT $$ %(val_of_bool (decide (n ≠ 0)))
  iapply HΦ $$ [ ] HT
  dsimp only [with_refinement_mk, builtin_boolean, generic_boolean, generic_boolean_type]
  iexists bool_to_Z (decide (n ≠ 0))
  isplit
  · exact pure_intro ((val_to_bool_iff_val_to_Z _ _).mp (val_to_of_bool _))
  · exact pure_intro rfl

theorem annot_reduce_int (v : val) (n : Int) (it : int_type) (T : IProp GF) :
    li_tactic (li_vm_compute some n) (fun n' => iprop((n' @@ int it).ty_own_val v -∗ T)) ⊢
    typed_annot_expr 1 reduce_annot.ReduceAnnot v ((n @@ int it).ty_own_val v) T := by
  unfold li_tactic li_vm_compute typed_annot_expr
  iintro ⟨%n',%he,HT⟩ Hv
  cases Option.some.inj he
  iapply step_fupdN_intro Iris.Std.LawfulSet.empty_subset
  iintro !>
  imodintro
  iapply HT $$ Hv

def offsetof (s : struct_layout) (m : var_name) : RefinedType GF where
  ty_has_op_type ot _ := is_int_ot ot size_t
  ty_own β l := iprop(∃ n : Nat,⌜offset_of s.sl_members m = some n⌝ ∗ (n @@ int size_t).ty_own β l)
  ty_own_val v := iprop(∃ n : Nat,⌜offset_of s.sl_members m = some n⌝ ∗ (n @@ int size_t).ty_own_val v)
  ty_share l E hE := by
    iintro ⟨%n,Hn,H⟩
    imod (n @@ int size_t).ty_share l E hE $$ H with H
    imodintro; iexists n; iframe Hn H
  ty_shr_pers _ := by dsimp only [with_refinement_mk, int, int_inner_type]; infer_instance
  ty_aligned ot mt l hot := by
    iintro ⟨%n,_,H⟩; iapply (n @@ int size_t).ty_aligned ot mt l hot $$ H
  ty_size_eq ot mt v hot := by
    iintro ⟨%n,_,H⟩; iapply (n @@ int size_t).ty_size_eq ot mt v hot $$ H
  ty_deref ot mt l hot := by
    iintro ⟨%n,Hn,H⟩
    icases (n @@ int size_t).ty_deref ot mt l hot $$ H with ⟨%v,Hl,Hv⟩
    iexists v; iframe Hl
    iexists n; iframe Hn Hv
  ty_ref ot mt l v hot := by
    iintro Hly Hl ⟨%n,Hn,Hv⟩
    iexists n; iframe Hn
    iapply (n @@ int size_t).ty_ref ot mt l v hot $$ Hly Hl Hv
  ty_memcast_compat v ot mt st hot := by
    iintro ⟨%n,Hn,H⟩
    ihave H := (n @@ int size_t).ty_memcast_compat v ot mt st hot $$ H
    cases mt with
    | MCNone => itrivial
    | MCId => iexact H
    | MCCopy => iexists n; iframe Hn H

@[li_instance] instance (priority := 1001 - 0) offsetof_copyable (s : struct_layout) (m : var_name) : Copyable (offsetof (GF := GF) s m) where
  copy_own_persistent _ := by dsimp only [offsetof,with_refinement_mk, int, int_inner_type]; infer_instance
  copy_shr_acc E ot l hE hot := by
    dsimp only [offsetof] at hot ⊢
    iintro ⟨%n,Hn,Hl⟩
    imod Copyable.copy_shr_acc (ty := n @@ int size_t) E ot l hE hot $$ Hl with ⟨Hly,%q,%v,Hl,Hv,Hclose⟩
    imodintro; iframe Hly
    iexists q,v; iframe Hl Hclose
    iintro !>; iexists n; iframe Hn Hv

theorem type_offset_of (s : struct_layout) (m : var_name) (T : val → RefinedType GF → IProp GF) :
    iprop(⌜some m ∈ s.sl_members.map Prod.fst⌝ ∗ ∀ v,T v (offsetof s m)) ⊢ typed_val_expr (OffsetOf s m) T := by
  unfold typed_val_expr
  iintro ⟨%hin,HT⟩ %Φ HΦ
  obtain ⟨n,hn⟩ := offset_of_from_in m s.sl_members hin
  iapply wp_offset_of Φ s m n ⊤ hn
  iintro %v %hv
  ihave HT := HT $$ %v
  iapply HΦ $$ [ ] HT
  dsimp only [offsetof,with_refinement_mk, int, int_inner_type]
  iexists n; iframe %hn
  exact pure_intro (val_to_of_Z _ _ _ _ hv)

/-! int.v:220, 237, 278, 320, 329, 339, 350, 361, 372, 382, 393: the registrations. -/

@[reducible] def type_switch_int_inst := [instance type_switch_int]
attribute [instance 1001 - 0, li_instance] type_switch_int_inst
@[reducible] def type_neg_int_inst := [instance type_neg_int]
attribute [instance 1001 - 0, li_instance] type_neg_int_inst
@[reducible] def type_not_int_inst := [instance type_not_int]
attribute [instance 1001 - 0, li_instance] type_not_int_inst
@[reducible] def subsume_int_boolean_place_inst := [instance subsume_int_boolean_place]
attribute [instance 1001 - 0, li_instance] subsume_int_boolean_place_inst
@[reducible] def subsume_int_boolean_val_inst := [instance subsume_int_boolean_val]
attribute [instance 1001 - 0, li_instance] subsume_int_boolean_val_inst
@[reducible] def subsume_strict_bool_int_val_inst := [instance subsume_strict_bool_int_val]
attribute [instance 1001 - 0, li_instance] subsume_strict_bool_int_val_inst
@[reducible] def type_binop_boolean_int_inst := [instance type_binop_boolean_int]
attribute [instance 1001 - 0, li_instance] type_binop_boolean_int_inst
@[reducible] def type_binop_int_boolean_inst := [instance type_binop_int_boolean]
attribute [instance 1001 - 0, li_instance] type_binop_int_boolean_inst
@[reducible] def type_binop_boolean_boolean_sub_inst := [instance type_binop_boolean_boolean (GF := GF) SubOp]
attribute [instance 1001 - 0, li_instance] type_binop_boolean_boolean_sub_inst
@[reducible] def type_cast_int_builtin_boolean_inst := [instance type_cast_int_builtin_boolean]
attribute [instance 1001 - 0, li_instance] type_cast_int_builtin_boolean_inst
@[reducible] def annot_reduce_int_inst := [instance annot_reduce_int]
attribute [instance 1001 - 0, li_instance] annot_reduce_int_inst

end RefinedC.Typing
