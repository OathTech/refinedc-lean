import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.examples.mpool.generated_code
import RefinedCExamples.examples.mpool.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
import RefinedCExamples.examples.spinlock.spinlock_def
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.examples.mpool.generated_code RefinedCExamples.examples.mpool.generated_spec
open RefinedCExamples.examples.spinlock.spinlock_def
namespace RefinedCExamples.examples.mpool.generated_proof_mpool_free

/- Generated from [examples/mpool.c]. -/
/- The source is under the Apache License 2.0 (Copyright 2018 The Hafnium Authors): see RefinedCExamples/examples/LICENSE.md and docs/licenses/Apache-2.0.txt. -/
section proof_mpool_free
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [LockG GF]

  /- Typing proof for [mpool_free]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_mpool_free (global_sl_lock global_sl_unlock : loc)  :
    ⊢ global_sl_lock ◁ᵥ global_sl_lock @@ function_ptr type_of_sl_lock -∗
    global_sl_unlock ◁ᵥ global_sl_unlock @@ function_ptr type_of_sl_unlock -∗
    typed_function (GF := GF) (impl_mpool_free global_sl_lock global_sl_unlock) (type_of_mpool_free ) := by
    start_function "mpool_free" ([[[[p q] n] entry_size] ptr]) => arg_p arg_ptr local_e
    prepare_parameters (p q n entry_size ptr)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "mpool_free" ["#0"]
end proof_mpool_free
end RefinedCExamples.examples.mpool.generated_proof_mpool_free
