import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.tutorial.t05_main.generated_code
import RefinedCExamples.tutorial.t05_main.generated_spec
import RefinedCExamples.examples.spinlock.spinlock_def
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.tutorial.t05_main.generated_code RefinedCExamples.tutorial.t05_main.generated_spec
open RefinedCExamples.examples.spinlock.spinlock_def
namespace RefinedCExamples.tutorial.t05_main.generated_proof_main

/- Generated from [tutorial/t05_main.c]. -/
section proof_main
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [LockG GF]

  /- Typing proof for [main]. -/
  rc_omit_unused [LockG GF] in
  theorem type_main (global_allocator_data global_initialized global_init_talloc global_latch_release global_test global_tfree : loc)  :
    GlobalG.global_locs (GF := GF) !! "allocator_data" = some global_allocator_data →
    GlobalG.global_locs (GF := GF) !! "initialized" = some global_initialized →
    (GlobalG.global_initialized_types (GF := GF))["initialized"]? = some (GlobalType.mk (Unit) (fun () => (((talloc_initialized) @@ (latch)) : RefinedType GF))) →
    ⊢ global_init_talloc ◁ᵥ global_init_talloc @@ function_ptr type_of_init_talloc -∗
    global_latch_release ◁ᵥ global_latch_release @@ function_ptr type_of_latch_release -∗
    global_test ◁ᵥ global_test @@ function_ptr type_of_test -∗
    global_tfree ◁ᵥ global_tfree @@ function_ptr type_of_tfree -∗
    typed_function (GF := GF) (impl_main global_allocator_data global_initialized global_init_talloc global_latch_release global_test global_tfree) (type_of_main ) := by
    start_function "main" ([])
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "main" ["#0"]
end proof_main
end RefinedCExamples.tutorial.t05_main.generated_proof_main
