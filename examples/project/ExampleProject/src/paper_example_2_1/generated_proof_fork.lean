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
namespace ExampleProject.src.paper_example_2_1.generated_proof_fork

/- Generated from [src/paper_example_2_1.c]. -/
section proof_fork
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [LockG GF]

  /- Typing proof for [fork]. -/
  rc_omit_unused [GlobalG GF] [LockG GF] in
  theorem type_fork  :
    ⊢ typed_function (GF := GF) impl_fork (type_of_fork ) := by
    start_function "fork" ([ty P]) => arg_fn arg_arg
    prepare_parameters (ty P)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "fork" ["#0"]
end proof_fork
end ExampleProject.src.paper_example_2_1.generated_proof_fork
