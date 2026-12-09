import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import ExampleProject.src.spinlock.generated_code
import ExampleProject.src.spinlock.generated_spec
import ExampleProject.src.spinlock.spinlock_def
import ExampleProject.src.spinlock.spinlock_proof
import ExampleProject.src.spinlock.spinlock_proof
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open ExampleProject.src.spinlock.generated_code ExampleProject.src.spinlock.generated_spec
open ExampleProject.src.spinlock.spinlock_def ExampleProject.src.spinlock.spinlock_proof
namespace ExampleProject.src.spinlock.generated_proof_sl_init

/- Generated from [src/spinlock.c]. -/
section proof_sl_init
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [LockG GF]

  /- Typing proof for [sl_init]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_sl_init  :
    ⊢ typed_function (GF := GF) impl_sl_init (type_of_sl_init ) := by
    refine ExampleProject.src.spinlock.spinlock_proof.type_sl_init
end proof_sl_init
end ExampleProject.src.spinlock.generated_proof_sl_init
