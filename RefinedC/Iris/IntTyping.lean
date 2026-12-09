import RefinedC.Iris.Typing
import RefinedC.Iris.ReadLifting
import RefinedC.Iris.WriteLifting

/-!
FOLLOWED: RefinedC 2e89846b, typing/programs.v:1099–1113, 1381–1400,
typing/int.v:10–26, 66–73, 81–91 (BSD).
These are the fully owned integer/place specializations of type_assign and
type_use/type_read_copy. Location and literal expressions are already values;
no place-search automation or shared-read rule is assumed. The conclusions are
the transcribed typed_stmt/typed_val_expr judgments, derived through lifting.
-/

namespace RefinedC.Iris
open RefinedC.Caesium _root_.Iris Iris.BI Iris.ProofMode Iris.ProgramLogic
variable {GF : BundledGFunctors} [TypeG GF]

theorem type_use_int_full (g : loc) (n : Int) (T : val → RefinedType GF → IProp GF) :
    IntOwn g n -∗
    (∀ v, ⌜val_to_Z v i32 = some n⌝ -∗ IntOwn g n -∗ T v (n @@ int i32)) -∗
      typed_val_expr (Deref Na1Ord (IntOp i32) true (Val (val_of_loc g))) T := by
  unfold IntOwn typed_val_expr
  iintro ⟨%v, %hv, %hl, Hmapsto⟩ HT %Φ HΦ
  have hsize : has_layout_val v (ot_layout (IntOp i32)) := val_to_Z_length v i32 n hv
  iapply wp_deref_na_full g (val_of_loc g) v (IntOp i32) _
    (val_to_of_loc g) hl hsize (mem_cast_id_int i32 v n hv) $$ Hmapsto
  iintro !> Hmapsto
  iapply HΦ $$ %v %(n @@ int i32)
  · exact pure_intro hv
  · iapply HT $$ %v %hv
    iexists v
    iframe Hmapsto %hv %hl

theorem type_assign_int_full (g : loc) (n m : Int) (s : stmt) (fn : function) (ls : List loc)
    (R : val → RefinedType GF → IProp GF) (Q : gmap label stmt) (hm : m ∈ i32) :
    IntOwn g n -∗ (IntOwn g m -∗ typed_stmt s fn ls R Q) -∗
      typed_stmt (Assign Na1Ord (IntOp i32) (Val (val_of_loc g)) (Val (i2v m i32)) s) fn ls R Q := by
  unfold IntOwn typed_stmt stmt_wp
  iintro ⟨%v, %hv, %hl, Hmapsto⟩ Hnext %hlen %Φ %rf %hQ Hret
  have hsize : has_layout_val v (ot_layout (IntOp i32)) := val_to_Z_length v i32 n hv
  have hdecode := i2v_decode m i32 hm
  have hsize' : has_layout_val (i2v m i32) (ot_layout (IntOp i32)) :=
    val_to_Z_length _ i32 m hdecode
  iapply wp_assign_na_full rf s g (val_of_loc g) v (i2v m i32) (IntOp i32) Φ
    (val_to_of_loc g) hl hsize hsize' $$ Hmapsto
  iintro !> Hmapsto
  iapply Hnext $$ [Hmapsto] %hlen %Φ %rf %hQ Hret
  iexists i2v m i32
  iframe Hmapsto %hdecode %hl

end RefinedC.Iris
