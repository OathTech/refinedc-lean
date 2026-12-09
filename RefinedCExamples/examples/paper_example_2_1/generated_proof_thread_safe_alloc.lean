import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.examples.paper_example_2_1.generated_code
import RefinedCExamples.examples.paper_example_2_1.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
import RefinedCExamples.examples.spinlock.spinlock_def
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.examples.paper_example_2_1.generated_code RefinedCExamples.examples.paper_example_2_1.generated_spec
open RefinedCExamples.examples.spinlock.spinlock_def
namespace RefinedCExamples.examples.paper_example_2_1.generated_proof_thread_safe_alloc

/- Generated from [examples/paper_example_2_1.c]. -/
section proof_thread_safe_alloc
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [LockG GF]

  /- Typing proof for [thread_safe_alloc]. -/
  theorem type_thread_safe_alloc (global_data global_lock global_alloc global_sl_lock global_sl_unlock : loc)  :
    GlobalG.global_locs (GF := GF) !! "data" = some global_data →
    GlobalG.global_locs (GF := GF) !! "lock" = some global_lock →
    (GlobalG.global_initialized_types (GF := GF))["data"]? = some (GlobalType.mk (lock_id) (fun lid => ((tylocked (lid) ("data") (ty_of_rty (mem_t))) : RefinedType GF))) →
    (GlobalG.global_initialized_types (GF := GF))["lock"]? = some (GlobalType.mk (lock_id) (fun lid => ((spinlock (lid)) : RefinedType GF))) →
    ⊢ global_alloc ◁ᵥ global_alloc @@ function_ptr type_of_alloc -∗
    global_sl_lock ◁ᵥ global_sl_lock @@ function_ptr type_of_sl_lock -∗
    global_sl_unlock ◁ᵥ global_sl_unlock @@ function_ptr type_of_sl_unlock -∗
    typed_function (GF := GF) (impl_thread_safe_alloc global_data global_lock global_alloc global_sl_lock global_sl_unlock) (type_of_thread_safe_alloc ) := by
    start_function "thread_safe_alloc" ([lid n]) => arg_size local_ret
    prepare_parameters (lid n)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "thread_safe_alloc" ["#0"]
end proof_thread_safe_alloc
end RefinedCExamples.examples.paper_example_2_1.generated_proof_thread_safe_alloc
