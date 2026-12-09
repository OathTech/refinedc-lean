import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import ExampleProject.src.paper_example_2_1.generated_code
import ExampleProject.src.paper_example_2_1.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
import ExampleProject.src.spinlock.spinlock_def
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open ExampleProject.src.paper_example_2_1.generated_code ExampleProject.src.paper_example_2_1.generated_spec
open ExampleProject.src.spinlock.spinlock_def
namespace ExampleProject.src.paper_example_2_1.generated_proof_alloc_from_start

/- Generated from [src/paper_example_2_1.c]. -/
section proof_alloc_from_start
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [LockG GF]

  /- Typing proof for [alloc_from_start]. -/
  rc_omit_unused [GlobalG GF] [LockG GF] in
  theorem type_alloc_from_start  :
    ⊢ typed_function (GF := GF) impl_alloc_from_start (type_of_alloc_from_start ) := by
    start_function "alloc_from_start" ([[a n] p]) => arg_d arg_sz local_res
    prepare_parameters (a n p)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "alloc_from_start" ["#0"]
end proof_alloc_from_start
end ExampleProject.src.paper_example_2_1.generated_proof_alloc_from_start
