import RefinedC.Typing.ArrayExtras
import RefinedC.Typing.Bytes
import RefinedC.Typing.BooleanExtras
import RefinedC.Iris.PointerCompare

/-! Extension: typing rules for equality and inequality of array pointers with a common
base and element layout. A rule of this project's earlier, unpublished
Coq verification of libxml2 with RefinedC (`storage_compare`) types byte pointers
using RefinedC's `wp_ptr_relop`. Here a positive element size lets the same
argument compare indices for any element layout. The rule asks for a liveness witness
of the base; for owned bytes the extension `RefinedC.LeanSupport.BytewiseAlive` supplies one. -/

namespace RefinedC.LeanSupport.PointerComparison
open RefinedC.Caesium RefinedC.Iris RefinedC.Typing RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode
variable {GF : BundledGFunctors} [TypeG GF]

private theorem array_ptr_facts (ly : layout) (base l : loc) (i : Int) (n : Nat) (β : OwnState) :
    (array_ptr (GF := GF) ly base i n).ty_own β l ⊢
      iprop(⌜l = base offset{ly}ₗ i⌝ ∗ loc_in_bounds l 0) := by
  iintro H
  ihave #Hb := LocInBounds.loc_in_bounds_in_bounds (ty := array_ptr ly base i n) (β := β) l $$ H
  isimp only [array_ptr] at H
  icases H with ⟨%h, _, _, _⟩
  isplit
  · exact pure_intro h
  · iapply loc_in_bounds_shorten l _ 0 (Nat.zero_le _) $$ Hb

/-- Compare indices in a common array of positive-sized elements. The additive
    liveness premise leaves the backing storage available to the continuation. -/
theorem type_compare_array_ptr (ne : Bool) (l1 l2 base : loc) (ly : layout) (i j : Int) (n m : Nat)
    (β1 β2 : OwnState) (T : val → RefinedType GF → IProp GF) :
    let b := if ne then decide (i ≠ j) else decide (i = j)
    iprop(⌜0 < ly.ly_size⌝ ∗ ((array_ptr ly base i n).ty_own β1 l1 -∗
      (array_ptr ly base j m).ty_own β2 l2 -∗ (alloc_alive_loc base ∗ True) ∧
        T (i2v (bool_to_Z b) i32) (b @@ boolean i32))) ⊢
      typed_bin_op (val_of_loc l1) ((array_ptr ly base i n).ty_own β1 l1)
        (val_of_loc l2) ((array_ptr ly base j m).ty_own β2 l2)
        (if ne then NeOp i32 else EqOp i32) PtrOp PtrOp T := by
  intro b
  unfold typed_bin_op typed_val_expr
  iintro ⟨%hs,HT⟩ H1 H2 %Φ HΦ
  ihave #Hf1 := array_ptr_facts ly base l1 i n β1 $$ H1
  ihave #Hf2 := array_ptr_facts ly base l2 j m β2 $$ H2
  ihave HT := HT $$ H1 H2
  icases Hf1 with ⟨%hl1,#Hb1⟩
  icases Hf2 with ⟨%hl2,#Hb2⟩
  subst l1 l2
  have hoff : (base offset{ly}ₗ i).2 = (base offset{ly}ₗ j).2 ↔ i = j := by
    change base.2 + (ly.ly_size : Int) * i = base.2 + (ly.ly_size : Int) * j ↔ _
    rw [Int.add_right_inj, Int.mul_eq_mul_left_iff (by omega : (ly.ly_size : Int) ≠ 0)]
  iapply wp_ptr_relop Φ _ _ _ (i2v (bool_to_Z b) i32) _ _ b i32 (val_to_of_loc _) (val_to_of_loc _)
    (val_of_Z_bool b i32) ?_ $$ Hb1 Hb2
  · cases ne <;> simp [ptr_rel_result, hoff, ne_eq, b]
  isplit
  · ihave H := and_elim_l $$ HT; icases H with ⟨Ha,_⟩
    iapply alloc_alive_loc_mono base (base offset{ly}ₗ i) rfl $$ Ha
  isplit
  · ihave H := and_elim_l $$ HT; icases H with ⟨Ha,_⟩
    iapply alloc_alive_loc_mono base (base offset{ly}ₗ j) rfl $$ Ha
  · ihave H := and_elim_r $$ HT
    inext; iapply HΦ $$ %(i2v (bool_to_Z b) i32) %(b @@ boolean i32) [] H
    · dsimp only [with_refinement_mk, boolean, generic_boolean, generic_boolean_type]
      iexists bool_to_Z b
      isplit; exact pure_intro (i2v_bool_Some _ i32)
      exact pure_intro rfl

@[reducible] def type_eq_array_ptr_inst := [instance type_compare_array_ptr (GF := GF) false]
attribute [instance 1001 - 0, li_instance] type_eq_array_ptr_inst

@[reducible] def type_ne_array_ptr_inst := [instance type_compare_array_ptr (GF := GF) true]
attribute [instance 1001 - 0, li_instance] type_ne_array_ptr_inst

end RefinedC.LeanSupport.PointerComparison
