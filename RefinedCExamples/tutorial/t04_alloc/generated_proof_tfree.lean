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
namespace RefinedCExamples.tutorial.t04_alloc.generated_proof_tfree

/- Generated from [tutorial/t04_alloc.c]. -/
section proof_tfree
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [LockG GF]

  /- Typing proof for [tfree]. -/
  theorem type_tfree (global_allocator_state global_sl_lock global_sl_unlock : loc)  :
    GlobalG.global_locs (GF := GF) !! "allocator_state" = some global_allocator_state →
    (GlobalG.global_initialized_types (GF := GF))["allocator_state"]? = some (GlobalType.mk (Unit) (fun () => ((ty_of_rty (alloc_state)) : RefinedType GF))) →
    ⊢ global_sl_lock ◁ᵥ global_sl_lock @@ function_ptr type_of_sl_lock -∗
    global_sl_unlock ◁ᵥ global_sl_unlock @@ function_ptr type_of_sl_unlock -∗
    typed_function (GF := GF) (impl_tfree global_allocator_state global_sl_lock global_sl_unlock) (type_of_tfree ) := by
    start_function "tfree" (size) => arg_size arg_ptr local_entry
    prepare_parameters (size)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "tfree" ["#0"]
end proof_tfree
end RefinedCExamples.tutorial.t04_alloc.generated_proof_tfree
