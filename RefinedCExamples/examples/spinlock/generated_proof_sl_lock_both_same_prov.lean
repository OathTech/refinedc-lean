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
namespace RefinedCExamples.examples.spinlock.generated_proof_sl_lock_both_same_prov

/- Generated from [examples/spinlock.c]. -/
section proof_sl_lock_both_same_prov
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [LockG GF]

  /- Typing proof for [sl_lock_both_same_prov]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_sl_lock_both_same_prov (global_sl_lock : loc)  :
    ⊢ global_sl_lock ◁ᵥ global_sl_lock @@ function_ptr type_of_sl_lock -∗
    typed_function (GF := GF) (impl_sl_lock_both_same_prov global_sl_lock) (type_of_sl_lock_both_same_prov ) := by
    start_function "sl_lock_both_same_prov" ([[[[[p2 gamma2] beta2] p1] gamma1] beta1]) => arg_a arg_b
    prepare_parameters (p2 gamma2 beta2 p1 gamma1 beta1)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "sl_lock_both_same_prov" ["#0"]
end proof_sl_lock_both_same_prov
end RefinedCExamples.examples.spinlock.generated_proof_sl_lock_both_same_prov
