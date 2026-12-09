import RefinedC.Typing.IntegerRules
import RefinedC.Iris.CASLifting

/-!
FOLLOWED: RefinedC 2e89846b, typing/boolean.v:151–222 (BSD).
Strict Boolean comparison and both CAS outcomes. Pure premises are explicit;
CAS retains full ownership of both cells, and the failed comparison writes the
observed value back to the expected-value cell, as in the source.
-/

namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode Iris.ProgramLogic
variable {GF : BundledGFunctors} [TypeG GF]

theorem type_relop_boolean (b1 b2 : Bool) (op : bin_op) (b : Bool) (it : int_type) (v1 v2 : val)
    (hop : (match op with
      | EqOp rit => some (b1 == b2, rit)
      | NeOp rit => some (!(b1 == b2), rit)
      | _ => none) = some (b, i32)) (T : val → RefinedType GF → IProp GF) :
    T (i2v (bool_to_Z b) i32) (b @@ boolean i32) ⊢
    typed_bin_op v1 ((b1 @@ generic_boolean (GF := GF) .StrictBool it).ty_own_val v1)
      v2 ((b2 @@ boolean it).ty_own_val v2) op (IntOp it) (IntOp it) T := by
  unfold typed_bin_op
  dsimp only [with_refinement_mk, boolean, generic_boolean, generic_boolean_type, represents_boolean]
  iintro HT ⟨%n1, %hv1, %hb1⟩ ⟨%n2, %hv2, %hb2⟩
  subst n1 n2
  have h := type_relop_int_int (GF := GF) (bool_to_Z b1) (bool_to_Z b2) op b it v1 v2 T
    (by cases op <;> cases b1 <;> cases b2 <;> simp_all [bool_to_Z])
  unfold typed_bin_op at h
  iapply h $$ [HT] [ ] [ ]
  · iintro _ _; dsimp only [with_refinement_mk, boolean, generic_boolean, generic_boolean_type, represents_boolean]; iexact HT
  · exact pure_intro hv1
  · exact pure_intro hv2

private theorem bool_ot_layout (ot : op_type) (it : int_type)
    (hot : match ot with | BoolOp => it = u8 | IntOp it' => it = it' | _ => False) :
    ot_layout ot = it_layout it := by
  apply is_bool_ot_layout ot it .StrictBool
  cases ot <;> simp_all [is_bool_ot]

private theorem bool_ot_decode (v : val) (ot : op_type) (it : int_type) (b : Bool)
    (hot : match ot with | BoolOp => it = u8 | IntOp it' => it = it' | _ => False)
    (hv : val_to_Z v it = some (bool_to_Z b)) : val_to_Z_ot v ot = some (bool_to_Z b) := by
  apply val_to_Z_ot_to_Z v it ot (bool_to_Z b) hv
  cases ot with
  | BoolOp => exact ⟨b, hot, rfl⟩
  | IntOp _ => exact hot
  | PtrOp => exact hot
  | StructOp _ _ => exact hot
  | UntypedOp _ => exact hot

theorem wp_cas_suc_boolean (it : int_type) (ot : op_type) (b1 b2 bd : Bool) (l1 l2 : loc)
    (vd : val) (Φ : val → IProp GF) (E : CoPset)
    (hot : match ot with | BoolOp => it = u8 | IntOp it' => it = it' | _ => False)
    (hsize : (ot_layout ot).ly_size ≤ bytes_per_addr)
    (hb : b1 = b2) :
    (b1 @@ boolean it).ty_own .Own l1 -∗
    (b2 @@ boolean it).ty_own .Own l2 -∗
    (bd @@ boolean it).ty_own_val vd -∗
    ▷ ((bd @@ boolean it).ty_own .Own l1 -∗
      (b2 @@ boolean it).ty_own .Own l2 -∗ Φ (val_of_bool true)) -∗
    WP (to_rtexpr (CAS ot (Val (val_of_loc l1)) (Val (val_of_loc l2)) (Val vd))) @ E {{ Φ }} := by
  dsimp only [with_refinement_mk, boolean, generic_boolean, generic_boolean_type, represents_boolean, heap_mapsto_own_state]
  iintro ⟨%v1, %n1, %hv1, %hn1, %hl1, H1⟩ ⟨%v2, %n2, %hv2, %hn2, %hl2, H2⟩
    ⟨%nd, %hvd, %hnd⟩ HΦ
  subst n1 n2 nd
  have hly := bool_ot_layout ot it hot
  iapply wp_cas_suc (val_of_loc l1) (val_of_loc l2) vd v1 v2 (bool_to_Z b1) (bool_to_Z b2)
    Φ l1 l2 ot 1 E (val_to_of_loc l1) (val_to_of_loc l2) (hly.symm ▸ hl1) (hly.symm ▸ hl2)
    (bool_ot_decode v1 ot it b1 hot hv1) (bool_ot_decode v2 ot it b2 hot hv2)
    (by rw [hly]; exact val_to_Z_length vd it (bool_to_Z bd) hvd) hsize (congrArg bool_to_Z hb) $$ H1 H2 [HΦ]
  iintro !> H1 H2
  iapply HΦ $$ [H1] [H2]
  · iexists vd, bool_to_Z bd; iframe H1 %hvd %hl1; exact pure_intro rfl
  · iexists v2, bool_to_Z b2; iframe H2 %hv2 %hl2; exact pure_intro rfl

theorem wp_cas_fail_boolean (ot : op_type) (it : int_type) (b1 b2 bd : Bool) (l1 l2 : loc)
    (vd : val) (Φ : val → IProp GF) (E : CoPset)
    (hot : match ot with | BoolOp => it = u8 | IntOp it' => it = it' | _ => False)
    (hsize : (ot_layout ot).ly_size ≤ bytes_per_addr)
    (hb : b1 ≠ b2) :
    (b1 @@ boolean it).ty_own .Own l1 -∗
    (b2 @@ boolean it).ty_own .Own l2 -∗
    (bd @@ boolean it).ty_own_val vd -∗
    ▷ ((b1 @@ boolean it).ty_own .Own l1 -∗
      (b1 @@ boolean it).ty_own .Own l2 -∗ Φ (val_of_bool false)) -∗
    WP (to_rtexpr (CAS ot (Val (val_of_loc l1)) (Val (val_of_loc l2)) (Val vd))) @ E {{ Φ }} := by
  dsimp only [with_refinement_mk, boolean, generic_boolean, generic_boolean_type, represents_boolean, heap_mapsto_own_state]
  iintro ⟨%v1, %n1, %hv1, %hn1, %hl1, H1⟩ ⟨%v2, %n2, %hv2, %hn2, %hl2, H2⟩
    ⟨%nd, %hvd, %hnd⟩ HΦ
  subst n1 n2 nd
  have hly := bool_ot_layout ot it hot
  have hz : bool_to_Z b1 ≠ bool_to_Z b2 := by cases b1 <;> cases b2 <;> simp_all [bool_to_Z]
  iapply wp_cas_fail (val_of_loc l1) (val_of_loc l2) vd v1 v2 (bool_to_Z b1) (bool_to_Z b2)
    Φ l1 l2 ot 1 E (val_to_of_loc l1) (val_to_of_loc l2) (hly.symm ▸ hl1) (hly.symm ▸ hl2)
    (bool_ot_decode v1 ot it b1 hot hv1) (bool_ot_decode v2 ot it b2 hot hv2)
    (by rw [hly]; exact val_to_Z_length vd it (bool_to_Z bd) hvd) hsize hz $$ H1 H2 [HΦ]
  iintro !> H1 H2
  iapply HΦ $$ [H1] [H2]
  · iexists v1, bool_to_Z b1; iframe H1 %hv1 %hl1; exact pure_intro rfl
  · iexists v1, bool_to_Z b1; iframe H2 %hv1 %hl2; exact pure_intro rfl

/-! boolean.v:170, 173: `[instance type_relop_boolean b1 b2 (EqOp i32) (eqb b1 b2)]` and the `NeOp` one; the `Hop`
side condition closes by `rfl`, as the elaborator's `eq_refl` step. -/

@[reducible] def type_eq_boolean_inst (b1 b2 : Bool) := [instance type_relop_boolean (GF := GF) b1 b2 (EqOp i32) (b1 == b2)]
attribute [instance 1001 - 0, li_instance] type_eq_boolean_inst
@[reducible] def type_ne_boolean_inst (b1 b2 : Bool) := [instance type_relop_boolean (GF := GF) b1 b2 (NeOp i32) (!(b1 == b2))]
attribute [instance 1001 - 0, li_instance] type_ne_boolean_inst

end RefinedC.Typing
