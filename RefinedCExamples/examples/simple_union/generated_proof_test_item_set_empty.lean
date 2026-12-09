import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.examples.simple_union.generated_code
import RefinedCExamples.examples.simple_union.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.examples.simple_union.generated_code RefinedCExamples.examples.simple_union.generated_spec
namespace RefinedCExamples.examples.simple_union.generated_proof_test_item_set_empty

/- Generated from [examples/simple_union.c]. -/
section proof_test_item_set_empty
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [test_item_set_empty]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_test_item_set_empty  :
    ⊢ typed_function (GF := GF) impl_test_item_set_empty (type_of_test_item_set_empty ) := by
    start_function "test_item_set_empty" (i) => arg_i
    prepare_parameters (i)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "test_item_set_empty" ["#0"]
end proof_test_item_set_empty
end RefinedCExamples.examples.simple_union.generated_proof_test_item_set_empty
