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
namespace RefinedCExamples.examples.mpool.generated_proof_mpool_fini

/- Generated from [examples/mpool.c]. -/
/- The source is under the Apache License 2.0 (Copyright 2018 The Hafnium Authors): see RefinedCExamples/examples/LICENSE.md and docs/licenses/Apache-2.0.txt. -/
section proof_mpool_fini
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [LockG GF]

  /- Typing proof for [mpool_fini]. -/
  -- maxHeartbeats 460000 for this theorem (the source's recipe.env): the pool's finalisation (two loops over the entry and chunk lists, each body a call into the fallback pool) closes at about 370000 heartbeats (that rung closed three times) and stops at 360000 (bisection to about 5%, 2026-12-01); 460000 is 28% above the highest stop seen
  set_option maxHeartbeats 460000 in
  rc_omit_unused [GlobalG GF] in
  theorem type_mpool_fini (global_mpool_add_chunk global_mpool_free : loc)  :
    ⊢ global_mpool_add_chunk ◁ᵥ global_mpool_add_chunk @@ function_ptr type_of_mpool_add_chunk -∗
    global_mpool_free ◁ᵥ global_mpool_free @@ function_ptr type_of_mpool_free -∗
    typed_function (GF := GF) (impl_mpool_fini global_mpool_add_chunk global_mpool_free) (type_of_mpool_fini ) := by
    start_function "mpool_fini" ([[p n] entry_size]) => arg_p local_size local_ptr1 local_ptr2 local_entry local_chunk
    prepare_parameters (p n entry_size)
    split_blocks ((
      <[ "#5" := iprop(
        local_size ◁ₗ uninit (it_layout size_t) ∗
        local_ptr1 ◁ₗ uninit void* ∗
        local_ptr2 ◁ₗ uninit void* ∗
        local_entry ◁ₗ (ty_of_rty (mpool_entry_t (entry_size))) ∗
        local_chunk ◁ₗ (ty_of_rty (mpool_chunk_t (entry_size))) ∗
        arg_p ◁ₗ (p @@ (&own (struct (struct_mpool) [ entry_size @@ (int (size_t)) , uninit (struct_spinlock) , uninit (struct_mpool_locked_inner) , ty_of_rty (&shr (∃ₜ n, n @@ (mpool (entry_size)))) ])))
    )]> (
      <[ "#2" := iprop(
        local_size ◁ₗ uninit (it_layout size_t) ∗
        local_ptr1 ◁ₗ uninit void* ∗
        local_ptr2 ◁ₗ uninit void* ∗
        local_entry ◁ₗ (ty_of_rty (mpool_entry_t (entry_size))) ∗
        local_chunk ◁ₗ (ty_of_rty (mpool_chunk_t (entry_size))) ∗
        arg_p ◁ₗ (p @@ (&own (struct (struct_mpool) [ entry_size @@ (int (size_t)) , uninit (struct_spinlock) , uninit (struct_mpool_locked_inner) , ty_of_rty (&shr (∃ₜ n, n @@ (mpool (entry_size)))) ])))
    )]> 
      ∅)
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "mpool_fini" ["#0", "#5", "#2"]
end proof_mpool_fini
end RefinedCExamples.examples.mpool.generated_proof_mpool_fini
