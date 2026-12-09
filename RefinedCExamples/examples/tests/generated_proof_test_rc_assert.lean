import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.examples.tests.generated_code
import RefinedCExamples.examples.tests.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.examples.tests.generated_code RefinedCExamples.examples.tests.generated_spec
namespace RefinedCExamples.examples.tests.generated_proof_test_rc_assert

/- Generated from [examples/tests.c]. -/
section proof_test_rc_assert
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [test_rc_assert]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_test_rc_assert  :
    ⊢ typed_function (GF := GF) impl_test_rc_assert (type_of_test_rc_assert ) := by
    start_function "test_rc_assert" (i) => arg_i
    prepare_parameters (i)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      IPROP_HINT (GF := GF) (ASSERT_COND "1") (fun j : Int =>
        iprop(
        
        arg_i ◁ₗ (j @@ (int (i32)))
        )) ::
      IPROP_HINT (GF := GF) (ASSERT_COND "0") (fun patt__ : Int × Int =>
        let j := patt__.1;
        let k := patt__.2;
        iprop(
        
        arg_i ◁ₗ (j @@ (int (i32))) ∗
        ⌜k = j⌝
        )) ::
      ([] : List Prop)
    )
    generated_proof_script "test_rc_assert" ["#0"]
end proof_test_rc_assert
end RefinedCExamples.examples.tests.generated_proof_test_rc_assert
