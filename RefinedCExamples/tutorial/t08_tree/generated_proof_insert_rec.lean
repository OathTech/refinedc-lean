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
namespace RefinedCExamples.tutorial.t08_tree.generated_proof_insert_rec

/- Generated from [tutorial/t08_tree.c]. -/
section proof_insert_rec
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [insert_rec]. -/
  theorem type_insert_rec (global_insert_rec global_node : loc)  :
    ⊢ global_insert_rec ◁ᵥ global_insert_rec @@ function_ptr type_of_insert_rec -∗
    global_node ◁ᵥ global_node @@ function_ptr type_of_node -∗
    typed_function (GF := GF) (impl_insert_rec global_insert_rec global_node) (type_of_insert_rec ) := by
    start_function "insert_rec" ([[p t] k]) => arg_t arg_k
    prepare_parameters (p t k)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "insert_rec" ["#0"]
end proof_insert_rec
end RefinedCExamples.tutorial.t08_tree.generated_proof_insert_rec
