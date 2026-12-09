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
namespace RefinedCExamples.tutorial.t08_tree.generated_proof_tree_max

/- Generated from [tutorial/t08_tree.c]. -/
section proof_tree_max
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [tree_max]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_tree_max (global_tree_max : loc)  :
    ⊢ global_tree_max ◁ᵥ global_tree_max @@ function_ptr type_of_tree_max -∗
    typed_function (GF := GF) (impl_tree_max global_tree_max) (type_of_tree_max ) := by
    start_function "tree_max" ([[[p l] k] r]) => arg_t
    prepare_parameters (p l k r)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "tree_max" ["#0"]
end proof_tree_max
end RefinedCExamples.tutorial.t08_tree.generated_proof_tree_max
