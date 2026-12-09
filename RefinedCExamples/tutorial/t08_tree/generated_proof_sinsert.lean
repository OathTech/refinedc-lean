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
namespace RefinedCExamples.tutorial.t08_tree.generated_proof_sinsert

/- Generated from [tutorial/t08_tree.c]. -/
section proof_sinsert
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [sinsert]. -/
  theorem type_sinsert (global_insert : loc)  :
    ⊢ global_insert ◁ᵥ global_insert @@ function_ptr type_of_insert -∗
    typed_function (GF := GF) (impl_sinsert global_insert) (type_of_sinsert ) := by
    start_function "sinsert" ([[p s] k]) => arg_t arg_k
    prepare_parameters (p s k)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "sinsert" ["#0"] [
      tree_rel_insert,
    ]
end proof_sinsert
end RefinedCExamples.tutorial.t08_tree.generated_proof_sinsert
