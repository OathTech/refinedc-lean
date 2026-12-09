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
namespace RefinedCExamples.tutorial.t11_tree_set.generated_proof_main

/- Generated from [tutorial/t11_tree_set.c]. -/
section proof_main
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [main]. -/
  theorem type_main (global_empty global_free_tree global_init global_insert global_member global_remove : loc)  :
    ⊢ global_empty ◁ᵥ global_empty @@ function_ptr type_of_empty -∗
    global_free_tree ◁ᵥ global_free_tree @@ function_ptr type_of_free_tree -∗
    global_init ◁ᵥ global_init @@ function_ptr type_of_init -∗
    global_insert ◁ᵥ global_insert @@ function_ptr type_of_insert -∗
    global_member ◁ᵥ global_member @@ function_ptr type_of_member -∗
    global_remove ◁ᵥ global_remove @@ function_ptr type_of_remove -∗
    typed_function (GF := GF) (impl_main global_empty global_free_tree global_init global_insert global_member global_remove) (type_of_main ) := by
    start_function "main" ([]) => local_t
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "main" ["#0"]
end proof_main
end RefinedCExamples.tutorial.t11_tree_set.generated_proof_main
