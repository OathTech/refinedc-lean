import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.examples.spinlock.generated_code
import RefinedCExamples.examples.spinlock.generated_spec
import RefinedCExamples.examples.spinlock.spinlock_def
import RefinedCExamples.examples.spinlock.spinlock_proof
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.examples.spinlock.generated_code RefinedCExamples.examples.spinlock.generated_spec
open RefinedCExamples.examples.spinlock.spinlock_def RefinedCExamples.examples.spinlock.spinlock_proof
namespace RefinedCExamples.examples.spinlock.generated_proof_sl_unlock

/- Generated from [examples/spinlock.c]. -/
section proof_sl_unlock
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [LockG GF]

  /- Typing proof for [sl_unlock]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_sl_unlock  :
    ⊢ typed_function (GF := GF) impl_sl_unlock (type_of_sl_unlock ) := by
    start_function "sl_unlock" ([[p gamma] beta]) => arg_lock
    prepare_parameters (p gamma beta)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "sl_unlock" ["#0"]
end proof_sl_unlock
end RefinedCExamples.examples.spinlock.generated_proof_sl_unlock
