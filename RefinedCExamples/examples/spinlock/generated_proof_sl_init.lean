import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedCExamples.examples.spinlock.generated_code
import RefinedCExamples.examples.spinlock.generated_spec
import RefinedCExamples.examples.spinlock.spinlock_def
import RefinedCExamples.examples.spinlock.spinlock_proof
import RefinedCExamples.examples.spinlock.spinlock_proof
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.examples.spinlock.generated_code RefinedCExamples.examples.spinlock.generated_spec
open RefinedCExamples.examples.spinlock.spinlock_def RefinedCExamples.examples.spinlock.spinlock_proof
namespace RefinedCExamples.examples.spinlock.generated_proof_sl_init

/- Generated from [examples/spinlock.c]. -/
section proof_sl_init
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [LockG GF]

  /- Typing proof for [sl_init]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_sl_init  :
    ⊢ typed_function (GF := GF) impl_sl_init (type_of_sl_init ) := by
    refine RefinedCExamples.examples.spinlock.spinlock_proof.type_sl_init
end proof_sl_init
end RefinedCExamples.examples.spinlock.generated_proof_sl_init
