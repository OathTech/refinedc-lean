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
namespace RefinedCExamples.examples.simple_union.generated_proof_test_item_modify_entry

/- Generated from [examples/simple_union.c]. -/
section proof_test_item_modify_entry
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [test_item_modify_entry]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_test_item_modify_entry  :
    ⊢ typed_function (GF := GF) impl_test_item_modify_entry (type_of_test_item_modify_entry ) := by
    start_function "test_item_modify_entry" ([[i x] k]) => arg_i arg_key local_old_key
    prepare_parameters (i x k)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "test_item_modify_entry" ["#0"]
end proof_test_item_modify_entry
end RefinedCExamples.examples.simple_union.generated_proof_test_item_modify_entry
