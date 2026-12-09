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
namespace RefinedCExamples.examples.mpool.generated_proof_mpool_alloc_contiguous_no_fallback

/- Generated from [examples/mpool.c]. -/
/- The source is under the Apache License 2.0 (Copyright 2018 The Hafnium Authors): see RefinedCExamples/examples/LICENSE.md and docs/licenses/Apache-2.0.txt. -/
section proof_mpool_alloc_contiguous_no_fallback
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [LockG GF]

  /- Typing proof for [mpool_alloc_contiguous_no_fallback]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_mpool_alloc_contiguous_no_fallback (global_round_pointer_up global_sl_lock global_sl_unlock : loc)  :
    ⊢ global_round_pointer_up ◁ᵥ global_round_pointer_up @@ function_ptr type_of_round_pointer_up -∗
    global_sl_lock ◁ᵥ global_sl_lock @@ function_ptr type_of_sl_lock -∗
    global_sl_unlock ◁ᵥ global_sl_unlock @@ function_ptr type_of_sl_unlock -∗
    typed_function (GF := GF) (impl_mpool_alloc_contiguous_no_fallback global_round_pointer_up global_sl_lock global_sl_unlock) (type_of_mpool_alloc_contiguous_no_fallback ) := by
    start_function "mpool_alloc_contiguous_no_fallback" ([[[[[p q] n] entry_size] count] align]) => arg_p arg_count arg_align local_prev local_before_start local_chunk_next local_new_chunk local_start local_ret local_chunk_size local_chunk
    prepare_parameters (p q n entry_size count align)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      IPROP_HINT (GF := GF) (BLOCK_PRECOND "#1") (fun _ : Unit => iprop(
        ∃ pc : loc,
        ∃ p_chunks : loc,
        ∃ entries_in_chunks2 : Nat,
        ∃ entries_in_entry_list : Nat,
        arg_align ◁ₗ ((align * entry_size) @@ (int (size_t))) ∗
        local_ret ◁ₗ (null) ∗
        arg_p ◁ₗ (∃ₜ l, place (l)) ∗
        local_prev ◁ₗ (pc @@ (&own (entries_in_chunks2 @@ (mpool_chunk_t (entry_size))))) ∗
        (p at{struct_mpool}ₗ "locked" ◁ₗ struct struct_mpool_locked_inner [place p_chunks, entries_in_entry_list @@ mpool_entry_t entry_size]) ∗
        (p_chunks ◁ₗ (wand_ex (fun x =>
          pc ◁ₗ x @@ mpool_chunk_t entry_size
        ) (fun x =>
          ∃ₜ entries_in_chunks1, constrained ((entries_in_chunks1 + x) @@ (mpool_chunk_t (entry_size))) iprop(⌜q = .Own → n = entries_in_chunks1 + entries_in_chunks2 + entries_in_entry_list⌝)
        )))
        )) ::
      ([] : List Prop)
    )
    generated_proof_script "mpool_alloc_contiguous_no_fallback" ["#0"] [
      (liAllGoals ((liTry (etrans; [eassumption|])) <;> liRepeat (liUnfold has_layout_loc ly_size; liSimp only []))),
      (liAllGoals ((liTry (liRw [← Nat.sub_mul])) <;> (liTry (liApply Nat.mul_le_mul_right)) <;> (liTry (liApply mul_le_mono_r_1)))),
      (liAllGoals (liTry (destruct o'; solve_goal; liAllGoals done))),
    ]
end proof_mpool_alloc_contiguous_no_fallback
end RefinedCExamples.examples.mpool.generated_proof_mpool_alloc_contiguous_no_fallback
