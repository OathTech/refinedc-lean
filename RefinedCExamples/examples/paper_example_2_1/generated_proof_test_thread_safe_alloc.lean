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
namespace RefinedCExamples.examples.paper_example_2_1.generated_proof_test_thread_safe_alloc

/- Generated from [examples/paper_example_2_1.c]. -/
section proof_test_thread_safe_alloc
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [LockG GF]

  /- Typing proof for [test_thread_safe_alloc]. -/
  rc_omit_unused [LockG GF] in
  theorem type_test_thread_safe_alloc (global_param global_fork global_test_thread_safe_alloc_fork_fn global_thread_safe_alloc : loc)  :
    GlobalG.global_locs (GF := GF) !! "param" = some global_param →
    ⊢ global_fork ◁ᵥ global_fork @@ function_ptr type_of_fork -∗
    global_test_thread_safe_alloc_fork_fn ◁ᵥ global_test_thread_safe_alloc_fork_fn @@ function_ptr type_of_test_thread_safe_alloc_fork_fn -∗
    global_thread_safe_alloc ◁ᵥ global_thread_safe_alloc @@ function_ptr type_of_thread_safe_alloc -∗
    typed_function (GF := GF) (impl_test_thread_safe_alloc global_param global_fork global_test_thread_safe_alloc_fork_fn global_thread_safe_alloc) (type_of_test_thread_safe_alloc ) := by
    start_function "test_thread_safe_alloc" (lid)
    prepare_parameters (lid)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "test_thread_safe_alloc" ["#0"]
end proof_test_thread_safe_alloc
end RefinedCExamples.examples.paper_example_2_1.generated_proof_test_thread_safe_alloc
