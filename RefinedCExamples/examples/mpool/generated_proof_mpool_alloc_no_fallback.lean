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
namespace RefinedCExamples.examples.mpool.generated_proof_mpool_alloc_no_fallback

/- Generated from [examples/mpool.c]. -/
/- The source is under the Apache License 2.0 (Copyright 2018 The Hafnium Authors): see RefinedCExamples/examples/LICENSE.md and docs/licenses/Apache-2.0.txt. -/
section proof_mpool_alloc_no_fallback
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [LockG GF]

  /- Typing proof for [mpool_alloc_no_fallback]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_mpool_alloc_no_fallback (global_sl_lock global_sl_unlock : loc)  :
    ⊢ global_sl_lock ◁ᵥ global_sl_lock @@ function_ptr type_of_sl_lock -∗
    global_sl_unlock ◁ᵥ global_sl_unlock @@ function_ptr type_of_sl_unlock -∗
    typed_function (GF := GF) (impl_mpool_alloc_no_fallback global_sl_lock global_sl_unlock) (type_of_mpool_alloc_no_fallback ) := by
    start_function "mpool_alloc_no_fallback" ([[[p q] n] entry_size]) => arg_p local_new_chunk local_entry local_ret local_chunk
    prepare_parameters (p q n entry_size)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "mpool_alloc_no_fallback" ["#0"] [
      (liAllGoals (liTry (liRw [Z_distr_mul_sub_1]; normalize_and_simpl_goal))),
      (liAllGoals ((liTry solve_goal) <;> (liTry (etrans; [done|])))),
      (liAllGoals (liTry (liUnfold ly_size; liSimp only []; liUnfold ly_size; liSimp only []; nia; liAllGoals done))),
    ]
end proof_mpool_alloc_no_fallback
end RefinedCExamples.examples.mpool.generated_proof_mpool_alloc_no_fallback
