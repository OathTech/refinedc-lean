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
namespace RefinedCExamples.tutorial.t08_tree.generated_proof_main

/- Generated from [tutorial/t08_tree.c]. -/
section proof_main
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [main]. -/
  theorem type_main (global_sempty global_sfree_tree global_sinit global_sinsert global_smember global_sremove : loc)  :
    ⊢ global_sempty ◁ᵥ global_sempty @@ function_ptr type_of_sempty -∗
    global_sfree_tree ◁ᵥ global_sfree_tree @@ function_ptr type_of_sfree_tree -∗
    global_sinit ◁ᵥ global_sinit @@ function_ptr type_of_sinit -∗
    global_sinsert ◁ᵥ global_sinsert @@ function_ptr type_of_sinsert -∗
    global_smember ◁ᵥ global_smember @@ function_ptr type_of_smember -∗
    global_sremove ◁ᵥ global_sremove @@ function_ptr type_of_sremove -∗
    typed_function (GF := GF) (impl_main global_sempty global_sfree_tree global_sinit global_sinsert global_smember global_sremove) (type_of_main ) := by
    start_function "main" ([]) => local_t
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "main" ["#0"]
end proof_main
end RefinedCExamples.tutorial.t08_tree.generated_proof_main
