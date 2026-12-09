import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.tutorial.t04_alloc.generated_code
import RefinedCExamples.tutorial.t04_alloc.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
import RefinedCExamples.examples.spinlock.spinlock_def
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.tutorial.t04_alloc.generated_code RefinedCExamples.tutorial.t04_alloc.generated_spec
open RefinedCExamples.examples.spinlock.spinlock_def
namespace RefinedCExamples.tutorial.t04_alloc.generated_proof_talloc_array

/- Generated from [tutorial/t04_alloc.c]. -/
section proof_talloc_array
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [LockG GF]

  /- Typing proof for [talloc_array]. -/
  rc_omit_unused [LockG GF] in
  theorem type_talloc_array (global_talloc : loc)  :
    ⊢ global_talloc ◁ᵥ global_talloc @@ function_ptr type_of_talloc -∗
    typed_function (GF := GF) (impl_talloc_array global_talloc) (type_of_talloc_array ) := by
    start_function "talloc_array" ([size n]) => arg_size arg_n
    prepare_parameters (size n)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "talloc_array" ["#0"] [
      (liAllGoals (liTry (liUnfold layout_wf <;> liRw [Int.dvd_iff_emod_eq_zero] <;> liSimp only [ly_align] <;> liOmega))),
      (liAllGoals (liTry (liRw [Int.natCast_mul]; liExact Int.dvd_trans (Int.dvd_of_emod_eq_zero (by liOmega)) (Int.dvd_mul_left _ _)))),
    ]
end proof_talloc_array
end RefinedCExamples.tutorial.t04_alloc.generated_proof_talloc_array
