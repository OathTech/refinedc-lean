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
namespace RefinedCExamples.examples.mpool.generated_proof_mpool_alloc

/- Generated from [examples/mpool.c]. -/
/- The source is under the Apache License 2.0 (Copyright 2018 The Hafnium Authors): see RefinedCExamples/examples/LICENSE.md and docs/licenses/Apache-2.0.txt. -/
section proof_mpool_alloc
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [LockG GF]

  /- Typing proof for [mpool_alloc]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_mpool_alloc (global_mpool_alloc_no_fallback : loc)  :
    ⊢ global_mpool_alloc_no_fallback ◁ᵥ global_mpool_alloc_no_fallback @@ function_ptr type_of_mpool_alloc_no_fallback -∗
    typed_function (GF := GF) (impl_mpool_alloc global_mpool_alloc_no_fallback) (type_of_mpool_alloc ) := by
    start_function "mpool_alloc" ([[[p q] n] entry_size]) => arg_p local_ret
    prepare_parameters (p q n entry_size)
    split_blocks ((
      <[ "#2" := iprop(
        local_ret ◁ₗ uninit void* ∗
        arg_p ◁ₗ (ty_of_rty (optionalO (fun _ : Unit =>
          ty_of_rty (&shr (ty_of_rty (mpool (entry_size))))
        ) null)) ∗
        (p ◁ₗ{q} ((n - 1) @@ (mpool (entry_size)))) ∗
        ⌜q = .Own → n = 0⌝
    )]> 
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "mpool_alloc" ["#0", "#2"]
end proof_mpool_alloc
end RefinedCExamples.examples.mpool.generated_proof_mpool_alloc
