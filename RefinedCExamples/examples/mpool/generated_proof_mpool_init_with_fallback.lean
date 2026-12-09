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
namespace RefinedCExamples.examples.mpool.generated_proof_mpool_init_with_fallback

/- Generated from [examples/mpool.c]. -/
/- The source is under the Apache License 2.0 (Copyright 2018 The Hafnium Authors): see RefinedCExamples/examples/LICENSE.md and docs/licenses/Apache-2.0.txt. -/
section proof_mpool_init_with_fallback
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [LockG GF]

  /- Typing proof for [mpool_init_with_fallback]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_mpool_init_with_fallback (global_mpool_init : loc)  :
    ⊢ global_mpool_init ◁ᵥ global_mpool_init @@ function_ptr type_of_mpool_init -∗
    typed_function (GF := GF) (impl_mpool_init_with_fallback global_mpool_init) (type_of_mpool_init_with_fallback ) := by
    start_function "mpool_init_with_fallback" ([[[[p entry_size] _q] entries] fallback]) => arg_p arg_fallback
    prepare_parameters (p entry_size _q entries fallback)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "mpool_init_with_fallback" ["#0"]
end proof_mpool_init_with_fallback
end RefinedCExamples.examples.mpool.generated_proof_mpool_init_with_fallback
