import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.examples.lock.generated_code
import RefinedCExamples.examples.lock.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
import RefinedCExamples.examples.spinlock.spinlock_def
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.examples.lock.generated_code RefinedCExamples.examples.lock.generated_spec
open RefinedCExamples.examples.spinlock.spinlock_def
namespace RefinedCExamples.examples.lock.generated_proof_increment

/- Generated from [examples/lock.c]. -/
section proof_increment
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [LockG GF]

  /- Typing proof for [increment]. -/
  -- maxHeartbeats 280000 for this theorem (the source's recipe.env): the locked struct's increment (two field updates under the lock, the ensures' n ≤ n3) closes at about 230000 heartbeats (that rung closed three times) and stops at 220000 (bisection to about 5%, 2026-12-01); 280000 is 27% above the highest stop seen
  set_option maxHeartbeats 280000 in
  rc_omit_unused [GlobalG GF] in
  theorem type_increment (global_sl_lock global_sl_unlock : loc)  :
    ⊢ global_sl_lock ◁ᵥ global_sl_lock @@ function_ptr type_of_sl_lock -∗
    global_sl_unlock ◁ᵥ global_sl_unlock @@ function_ptr type_of_sl_unlock -∗
    typed_function (GF := GF) (impl_increment global_sl_lock global_sl_unlock) (type_of_increment ) := by
    start_function "increment" ([[[[p q] n1] n2] n3]) => arg_t local_ret
    prepare_parameters (p q n1 n2 n3)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "increment" ["#0"]
end proof_increment
end RefinedCExamples.examples.lock.generated_proof_increment
