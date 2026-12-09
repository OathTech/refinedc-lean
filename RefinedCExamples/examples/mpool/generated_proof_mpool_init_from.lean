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
namespace RefinedCExamples.examples.mpool.generated_proof_mpool_init_from

/- Generated from [examples/mpool.c]. -/
/- The source is under the Apache License 2.0 (Copyright 2018 The Hafnium Authors): see RefinedCExamples/examples/LICENSE.md and docs/licenses/Apache-2.0.txt. -/
section proof_mpool_init_from
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [LockG GF]

  /- Typing proof for [mpool_init_from]. -/
  -- maxHeartbeats 280000 for this theorem (the source's recipe.env): the pool initialised from another under its lock (the lock's unlock annotation, four field moves) closes at about 230000 heartbeats (that rung closed three times) and stops at 220000 (bisection to about 5%, 2026-12-01); 280000 is 27% above the highest stop seen
  set_option maxHeartbeats 280000 in
  rc_omit_unused [GlobalG GF] in
  theorem type_mpool_init_from (global_mpool_init global_sl_lock global_sl_unlock : loc)  :
    ⊢ global_mpool_init ◁ᵥ global_mpool_init @@ function_ptr type_of_mpool_init -∗
    global_sl_lock ◁ᵥ global_sl_lock @@ function_ptr type_of_sl_lock -∗
    global_sl_unlock ◁ᵥ global_sl_unlock @@ function_ptr type_of_sl_unlock -∗
    typed_function (GF := GF) (impl_mpool_init_from global_mpool_init global_sl_lock global_sl_unlock) (type_of_mpool_init_from ) := by
    start_function "mpool_init_from" ([[[[p entry_size] q] entries] «from»]) => arg_p arg_from
    prepare_parameters (p entry_size q entries «from»)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "mpool_init_from" ["#0"]
end proof_mpool_init_from
end RefinedCExamples.examples.mpool.generated_proof_mpool_init_from
