import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.tutorial.t08_tree.generated_code
import RefinedCExamples.tutorial.t08_tree.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
import RefinedCExamples.tutorial.t08_tree.t08_tree_extra
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.tutorial.t08_tree.generated_code RefinedCExamples.tutorial.t08_tree.generated_spec
open RefinedCExamples.tutorial.t08_tree.t08_tree_extra
namespace RefinedCExamples.tutorial.t08_tree.generated_proof_node

/- Generated from [tutorial/t08_tree.c]. -/
section proof_node
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [node]. -/
  theorem type_node (global_talloc : loc)  :
    ⊢ global_talloc ◁ᵥ global_talloc @@ function_ptr type_of_talloc -∗
    typed_function (GF := GF) (impl_node global_talloc) (type_of_node ) := by
    start_function "node" ([[l k] r]) => arg_left arg_key arg_right local_node
    prepare_parameters (l k r)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "node" ["#0"]
end proof_node
end RefinedCExamples.tutorial.t08_tree.generated_proof_node
