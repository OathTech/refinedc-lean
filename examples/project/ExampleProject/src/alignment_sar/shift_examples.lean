import RefinedC.Caesium.Exec

/-!
Illustrations for `src/alignment_sar.c`: what the arithmetic right shift computes on negative and extreme operands,
as integers and through Caesium's executable stepper. The proof of `sar` does not use them, and the source does not
import this file: its typing rule is the library's `RefinedC.LeanSupport.ArithShift`, which `import RefinedC` brings
in. `ExampleProject.lean` lists this module so that it is built.
-/
namespace ExampleProject.src.alignment_sar.shift_examples
open RefinedC.Caesium

theorem negative_odd : (-3 : Int) ≫ (1 : Int) = -2 := by decide
theorem minimum_zero : (-2147483648 : Int) ≫ (0 : Int) = -2147483648 := by decide
theorem minimum_last : (-2147483648 : Int) ≫ (31 : Int) = -1 := by decide
theorem maximum_last : (2147483647 : Int) ≫ (31 : Int) = 0 := by decide

theorem executable_negative_odd (σ : state) :
    Exec.eval_bin_op? ShrOp (IntOp i32) (IntOp i32) σ
      (i2v (-3) i32) (i2v 1 i32) = some (i2v (-2) i32) := rfl

theorem executable_negative_count (σ : state) :
    Exec.eval_bin_op? ShrOp (IntOp i32) (IntOp i32) σ
      (i2v (-3) i32) (i2v (-1) i32) = none := rfl

theorem executable_width_count (σ : state) :
    Exec.eval_bin_op? ShrOp (IntOp i32) (IntOp i32) σ
      (i2v (-3) i32) (i2v 32 i32) = none := rfl

end ExampleProject.src.alignment_sar.shift_examples
