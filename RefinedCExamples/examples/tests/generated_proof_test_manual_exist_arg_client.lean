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
namespace RefinedCExamples.examples.tests.generated_proof_test_manual_exist_arg_client

/- Generated from [examples/tests.c]. -/
section proof_test_manual_exist_arg_client
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [test_manual_exist_arg_client]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_test_manual_exist_arg_client (global_test_manual_exist_arg : loc)  :
    ⊢ global_test_manual_exist_arg ◁ᵥ global_test_manual_exist_arg @@ function_ptr type_of_test_manual_exist_arg -∗
    typed_function (GF := GF) (impl_test_manual_exist_arg_client global_test_manual_exist_arg) (type_of_test_manual_exist_arg_client ) := by
    start_function "test_manual_exist_arg_client" ([]) => local_x
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      IPROP_HINT (GF := GF) (ASSERT_COND "1") (fun _ : Unit =>
        iprop(
        
        (set_lvar "k" (4 : Int))
        )) ::
      IPROP_HINT (GF := GF) (ASSERT_COND "0") (fun x_val : Int =>
        iprop(
        
        local_x ◁ₗ (x_val @@ (int (i32))) ∗
        (set_lvar "k" x_val)
        )) ::
      ([] : List Prop)
    )
    generated_proof_script "test_manual_exist_arg_client" ["#0"]
end proof_test_manual_exist_arg_client
end RefinedCExamples.examples.tests.generated_proof_test_manual_exist_arg_client
