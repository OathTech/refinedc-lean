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
namespace RefinedCExamples.tutorial.t08_tree.generated_proof_sempty

/- Generated from [tutorial/t08_tree.c]. -/
section proof_sempty
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [sempty]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_sempty (global_empty : loc)  :
    ⊢ global_empty ◁ᵥ global_empty @@ function_ptr type_of_empty -∗
    typed_function (GF := GF) (impl_sempty global_empty) (type_of_sempty ) := by
    start_function "sempty" ([])
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "sempty" ["#0"] [
      LeafRel,
    ]
end proof_sempty
end RefinedCExamples.tutorial.t08_tree.generated_proof_sempty
