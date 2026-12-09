import RefinedC.Typing.Boolean
import RefinedC.Iris.ArithmeticLifting

/-!
FOLLOWED: RefinedC 2e89846b, typing/int.v:81–196, 240–250 (BSD).
The relation and arithmetic rules with upstream's premises (the relation rule's inline `match` hypothesis as
written), `type_if_int` in upstream's `case_if`/`li_trace` form with its trace payload, and the registrations
(`[instance …]` ↦ `def … := [instance …]` with `attribute [instance …]`, the port's elaborator, upstream's `Hop` side conditions by `rfl`).
Policy A1 (signed remainder): `type_mod_int_int_inst` now inherits quotient
representability from the strengthened `int_arithop_sidecond`. Its soundness
is proved by the corrected `wp_int_arithop`; other registrations are unchanged.
-/

namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode Iris.ProgramLogic
variable {GF : BundledGFunctors} [TypeG GF]

theorem type_arithop_int_int (n1 n2 n : Int) (op : bin_op) (it : int_type) (v1 v2 : val)
    (hop : int_arithop_result it n1 n2 op = some n) (T : val → RefinedType GF → IProp GF) :
    (⌜n1 ∈ it⌝ -∗ ⌜n2 ∈ it⌝ -∗ ⌜int_arithop_sidecond it n1 n2 n op⌝ ∗ T (i2v n it) (n @@ int it)) ⊢
    typed_bin_op v1 ((n1 @@ int it).ty_own_val v1)
      v2 ((n2 @@ int it).ty_own_val v2) op (IntOp it) (IntOp it) T := by
  unfold typed_bin_op typed_val_expr
  dsimp only [with_refinement_mk, int, int_inner_type]
  iintro HT %hv1 %hv2 %Φ HΦ
  icases HT $$ %(val_to_Z_in_range v1 it n1 hv1) %(val_to_Z_in_range v2 it n2 hv2) with ⟨%hsc, HT⟩
  iapply wp_int_arithop Φ op v1 v2 n1 n2 n it hv1 hv2 hop hsc
  iintro %v %hv !>
  isimp only [i2v, hv, Option.getD_some] at HT
  iapply HΦ $$ [ ] HT
  exact pure_intro (val_to_of_Z n it v none hv)

private theorem rel_eval (op : bin_op) (n1 n2 : Int) (b : Bool) (it : int_type) (v1 v2 v : val)
    (hop : (match op with
      | EqOp rit => some (decide (n1 = n2), rit)
      | NeOp rit => some (decide (n1 ≠ n2), rit)
      | LtOp rit => some (decide (n1 < n2), rit)
      | GtOp rit => some (decide (n1 > n2), rit)
      | LeOp rit => some (decide (n1 ≤ n2), rit)
      | GeOp rit => some (decide (n1 ≥ n2), rit)
      | _ => none : Option (Bool × int_type)) = some (b, i32))
    (h1 : val_to_Z v1 it = some n1) (h2 : val_to_Z v2 it = some n2)
    (hv : val_of_Z (bool_to_Z b) i32 none = some v) (σ : state) (w : val) :
    eval_bin_op op (IntOp it) (IntOp it) σ v1 v2 w ↔ w = v := by
  constructor
  · intro hs
    cases hs with
    | RelOpII _ _ _ _ _ n1' n2' _ b' rit hm h1' h2' hw =>
      have he1 := Option.some.inj (h1'.symm.trans h1)
      have he2 := Option.some.inj (h2'.symm.trans h2)
      subst n1' n2'
      have he : b' = b ∧ rit = i32 := by
        cases op <;> simp_all
      obtain ⟨rfl, rfl⟩ := he
      exact Option.some.inj (hw.symm.trans hv)
    | ArithOpII _ _ _ _ _ _ _ _ _ hg _ _ _ =>
      cases op <;> simp_all
    | CommaOp => cases hop
  · intro hw
    subst w
    exact RelOpII op v1 v2 v σ n1 n2 it b i32 hop h1 h2 hv

theorem type_relop_int_int (n1 n2 : Int) (op : bin_op) (b : Bool) (it : int_type) (v1 v2 : val)
    (T : val → RefinedType GF → IProp GF) (hop : (match op with
      | EqOp rit => some (decide (n1 = n2), rit)
      | NeOp rit => some (decide (n1 ≠ n2), rit)
      | LtOp rit => some (decide (n1 < n2), rit)
      | GtOp rit => some (decide (n1 > n2), rit)
      | LeOp rit => some (decide (n1 ≤ n2), rit)
      | GeOp rit => some (decide (n1 ≥ n2), rit)
      | _ => none : Option (Bool × int_type)) = some (b, i32)) :
    (⌜n1 ∈ it⌝ -∗ ⌜n2 ∈ it⌝ -∗ T (i2v (bool_to_Z b) i32) (b @@ boolean i32)) ⊢
    typed_bin_op v1 ((n1 @@ int it).ty_own_val v1)
      v2 ((n2 @@ int it).ty_own_val v2) op (IntOp it) (IntOp it) T := by
  unfold typed_bin_op typed_val_expr
  dsimp only [with_refinement_mk, int, int_inner_type]
  iintro HT %hv1 %hv2 %Φ HΦ
  ihave HT := HT $$ %(val_to_Z_in_range v1 it n1 hv1) %(val_to_Z_in_range v2 it n2 hv2)
  obtain ⟨v, hv⟩ := val_of_Z_bool_is_Some none i32 b
  isimp only [i2v, hv, Option.getD_some] at HT
  iapply wp_binop_det_pure v v1 v2 Φ op ⊤ (IntOp it) (IntOp it) (rel_eval op n1 n2 b it v1 v2 v hop hv1 hv2 hv)
  iintro !>
  iapply HΦ $$ [ ] HT
  dsimp only [with_refinement_mk, boolean, generic_boolean, generic_boolean_type]
  iexists bool_to_Z b
  isplit
  · exact pure_intro (val_to_of_Z _ _ _ _ hv)
  · exact pure_intro rfl

/-- int.v:174: the trace payload of `type_if_int`'s `li_trace`. -/
inductive trace_if_int where
  | TraceIfInt (n : Int)

theorem type_if_int (it : int_type) (n : Int) (v : val) (T1 T2 : IProp GF) :
    case_if (n ≠ 0) (li_trace (trace_if_int.TraceIfInt n, true) T1) (li_trace (trace_if_int.TraceIfInt n, false) T2) ⊢
      typed_if (IntOp it) v ((n @@ int it).ty_own_val v) T1 T2 := by
  unfold typed_if case_if li_trace
  dsimp only [with_refinement_mk, int, int_inner_type]
  iintro HT %hv
  imodintro; iexists n
  by_cases h : n ≠ 0
  · rw [ite_eq_left h]
    ihave HT := and_elim_l $$ HT
    ihave HT := HT $$ %h
    iframe HT %hv
  · rw [ite_eq_right h]
    ihave HT := and_elim_r $$ HT
    ihave HT := HT $$ %h
    iframe HT %hv

theorem type_assert_int (it : int_type) (n : Int) (v : val) (s : stmt) (fn : function)
    (ls : List loc) (R : val → RefinedType GF → IProp GF) (Q : gmap label stmt) :
    ⌜n ≠ 0⌝ ∗ typed_stmt s fn ls R Q ⊢
    typed_assert (IntOp it) v ((n @@ int it).ty_own_val v) s fn ls R Q := by
  unfold typed_assert
  dsimp only [with_refinement_mk, int, int_inner_type]
  iintro ⟨%hn, Hs⟩ %hv
  imodintro; iexists n; iframe Hs %hv %hn

theorem type_cast_int (n : Int) (it1 it2 : int_type) (v : val) (T : val → RefinedType GF → IProp GF) :
    (⌜n ∈ it1⌝ -∗ ⌜n ∈ it2⌝ ∗ ∀ v, T v (n @@ int it2)) ⊢
    typed_un_op v ((n @@ int it1).ty_own_val v) (CastOp (IntOp it2)) (IntOp it1) T := by
  unfold typed_un_op typed_val_expr
  dsimp only [with_refinement_mk, int, int_inner_type]
  iintro HT %hv %Φ HΦ
  icases HT $$ %(val_to_Z_in_range v it1 n hv) with ⟨%hn, HT⟩
  obtain ⟨v', hv'⟩ := val_of_Z_is_Some (val_to_byte_prov v) it2 n hn
  iapply wp_cast_int Φ v v' n ⊤ it1 it2 hv hv'
  iintro !>
  ihave HT := HT $$ %v'
  iapply HΦ $$ [ ] HT
  exact pure_intro (val_to_of_Z _ _ _ _ hv')

/-! int.v:92, 122–171, 189, 196, 250: the registrations. -/

@[reducible] def type_val_int_inst := [instance type_val_int]
attribute [instance 1001 - 0, li_instance] type_val_int_inst
@[reducible] def type_eq_int_int_inst (n1 n2 : Int) := [instance type_relop_int_int (GF := GF) n1 n2 (EqOp i32) (decide (n1 = n2))]
attribute [instance 1001 - 0, li_instance] type_eq_int_int_inst
@[reducible] def type_ne_int_int_inst (n1 n2 : Int) := [instance type_relop_int_int (GF := GF) n1 n2 (NeOp i32) (decide (n1 ≠ n2))]
attribute [instance 1001 - 0, li_instance] type_ne_int_int_inst
@[reducible] def type_lt_int_int_inst (n1 n2 : Int) := [instance type_relop_int_int (GF := GF) n1 n2 (LtOp i32) (decide (n1 < n2))]
attribute [instance 1001 - 0, li_instance] type_lt_int_int_inst
@[reducible] def type_gt_int_int_inst (n1 n2 : Int) := [instance type_relop_int_int (GF := GF) n1 n2 (GtOp i32) (decide (n1 > n2))]
attribute [instance 1001 - 0, li_instance] type_gt_int_int_inst
@[reducible] def type_le_int_int_inst (n1 n2 : Int) := [instance type_relop_int_int (GF := GF) n1 n2 (LeOp i32) (decide (n1 ≤ n2))]
attribute [instance 1001 - 0, li_instance] type_le_int_int_inst
@[reducible] def type_ge_int_int_inst (n1 n2 : Int) := [instance type_relop_int_int (GF := GF) n1 n2 (GeOp i32) (decide (n1 ≥ n2))]
attribute [instance 1001 - 0, li_instance] type_ge_int_int_inst
@[reducible] def type_add_int_int_inst (n1 n2 : Int) := [instance type_arithop_int_int (GF := GF) n1 n2 (n1 + n2) AddOp]
attribute [instance 1001 - 0, li_instance] type_add_int_int_inst
@[reducible] def type_sub_int_int_inst (n1 n2 : Int) := [instance type_arithop_int_int (GF := GF) n1 n2 (n1 - n2) SubOp]
attribute [instance 1001 - 0, li_instance] type_sub_int_int_inst
@[reducible] def type_mul_int_int_inst (n1 n2 : Int) := [instance type_arithop_int_int (GF := GF) n1 n2 (n1 * n2) MulOp]
attribute [instance 1001 - 0, li_instance] type_mul_int_int_inst
@[reducible] def type_div_int_int_inst (n1 n2 : Int) := [instance type_arithop_int_int (GF := GF) n1 n2 (Z.quot n1 n2) DivOp]
attribute [instance 1001 - 0, li_instance] type_div_int_int_inst
@[reducible] def type_mod_int_int_inst (n1 n2 : Int) := [instance type_arithop_int_int (GF := GF) n1 n2 (Z.rem n1 n2) ModOp]
attribute [instance 1001 - 0, li_instance] type_mod_int_int_inst
@[reducible] def type_and_int_int_inst (n1 n2 : Int) := [instance type_arithop_int_int (GF := GF) n1 n2 (Z.land n1 n2) RefinedC.Caesium.AndOp]
attribute [instance 1001 - 0, li_instance] type_and_int_int_inst
@[reducible] def type_or_int_int_inst (n1 n2 : Int) := [instance type_arithop_int_int (GF := GF) n1 n2 (Z.lor n1 n2) RefinedC.Caesium.OrOp]
attribute [instance 1001 - 0, li_instance] type_or_int_int_inst
@[reducible] def type_xor_int_int_inst (n1 n2 : Int) := [instance type_arithop_int_int (GF := GF) n1 n2 (Z.lxor n1 n2) RefinedC.Caesium.XorOp]
attribute [instance 1001 - 0, li_instance] type_xor_int_int_inst
@[reducible] def type_shl_int_int_inst (n1 n2 : Int) := [instance type_arithop_int_int (GF := GF) n1 n2 (n1 ≪ n2) ShlOp]
attribute [instance 1001 - 0, li_instance] type_shl_int_int_inst
@[reducible] def type_shr_int_int_inst (n1 n2 : Int) := [instance type_arithop_int_int (GF := GF) n1 n2 (n1 ≫ n2) ShrOp]
attribute [instance 1001 - 0, li_instance] type_shr_int_int_inst
@[reducible] def type_if_int_inst := [instance type_if_int]
attribute [instance 1001 - 0, li_instance] type_if_int_inst
@[reducible] def type_assert_int_inst := [instance type_assert_int]
attribute [instance 1001 - 0, li_instance] type_assert_int_inst
@[reducible] def type_cast_int_inst := [instance type_cast_int]
attribute [instance 1001 - 0, li_instance] type_cast_int_inst

end RefinedC.Typing
