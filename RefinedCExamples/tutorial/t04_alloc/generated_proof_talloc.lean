import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.tutorial.t04_alloc.generated_code
import RefinedCExamples.tutorial.t04_alloc.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
import RefinedCExamples.examples.spinlock.spinlock_def
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.tutorial.t04_alloc.generated_code RefinedCExamples.tutorial.t04_alloc.generated_spec
open RefinedCExamples.examples.spinlock.spinlock_def
namespace RefinedCExamples.tutorial.t04_alloc.generated_proof_talloc

/- Generated from [tutorial/t04_alloc.c]. -/
section proof_talloc
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [LockG GF]

  /- Typing proof for [talloc]. -/
  theorem type_talloc (global_allocator_state global_sl_lock global_sl_unlock : loc)  :
    GlobalG.global_locs (GF := GF) !! "allocator_state" = some global_allocator_state →
    (GlobalG.global_initialized_types (GF := GF))["allocator_state"]? = some (GlobalType.mk (Unit) (fun () => ((ty_of_rty (alloc_state)) : RefinedType GF))) →
    ⊢ global_sl_lock ◁ᵥ global_sl_lock @@ function_ptr type_of_sl_lock -∗
    global_sl_unlock ◁ᵥ global_sl_unlock @@ function_ptr type_of_sl_unlock -∗
    typed_function (GF := GF) (impl_talloc global_allocator_state global_sl_lock global_sl_unlock) (type_of_talloc ) := by
    start_function "talloc" (size) => arg_size local_prev local_cur local_ret
    prepare_parameters (size)
    split_blocks ((
      <[ "#1" := iprop(
        arg_size ◁ₗ (size @@ (int (size_t))) ∗
        local_prev ◁ₗ uninit void* ∗
        local_cur ◁ₗ uninit void* ∗
        local_ret ◁ₗ uninit void* ∗
        (initialized "allocator_state" ())
    )]> 
      ∅
    ) : gmap label (IProp GF)) (
      IPROP_HINT (GF := GF) (BLOCK_PRECOND "#4") (fun _ : Unit => iprop(
        ∃ pc : loc,
        local_prev ◁ₗ (pc @@ (&own (ty_of_rty (alloc_entry_t)))) ∗
        (global_allocator_state at{struct_alloc_state}ₗ "data" ◁ₗ wand (pc ◁ₗ ty_of_rty alloc_entry_t) (ty_of_rty alloc_entry_t))
        )) ::
      ([] : List Prop)
    )
    generated_proof_script "talloc" ["#0", "#1"] [
      (liAllGoals (liTry (liApply has_layout_loc_trans' <;> (liTry done) <;> normalize_and_simpl_goal <;> (liTry done) <;> liApply keep_factor2_leq <;> liFirst | solve_goal | (liApply Nat.dvd_sub <;> liApply Int.natCast_dvd_natCast.mpr <;> liSimp only [ly_align, ly_align_log] <;> solve_goal)))),
    ]
end proof_talloc
end RefinedCExamples.tutorial.t04_alloc.generated_proof_talloc
