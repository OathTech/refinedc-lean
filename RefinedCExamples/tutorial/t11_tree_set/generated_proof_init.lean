import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.tutorial.t11_tree_set.generated_code
import RefinedCExamples.tutorial.t11_tree_set.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.tutorial.t11_tree_set.generated_code RefinedCExamples.tutorial.t11_tree_set.generated_spec
namespace RefinedCExamples.tutorial.t11_tree_set.generated_proof_init

/- Generated from [tutorial/t11_tree_set.c]. -/
section proof_init
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [init]. -/
  theorem type_init (global_talloc : loc)  :
    ⊢ global_talloc ◁ᵥ global_talloc @@ function_ptr type_of_talloc -∗
    typed_function (GF := GF) (impl_init global_talloc) (type_of_init ) := by
    start_function "init" (k) => arg_key local_node
    prepare_parameters (k)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "init" ["#0"] [
      (liAllGoals (liTry set_solver)),
    ]
end proof_init
end RefinedCExamples.tutorial.t11_tree_set.generated_proof_init
