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
namespace RefinedCExamples.examples.tests.generated_proof_context_caller

/- Generated from [examples/tests.c]. -/
section proof_context_caller
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [context_caller]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_context_caller (global_context_noop : loc)  :
    ⊢ global_context_noop ◁ᵥ global_context_noop @@ function_ptr (type_of_context_noop Int) -∗
    typed_function (GF := GF) (impl_context_caller global_context_noop) (type_of_context_caller ) := by
    start_function "context_caller" ([]) => local_n
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      IPROP_HINT (GF := GF) (ASSERT_COND "0") (fun _ : Unit =>
        iprop(
        
        (set_lvar "tyl" (fun z : Int => z @@ (int (GF := GF) i32)))
        )) ::
      ([] : List Prop)
    )
    generated_proof_script "context_caller" ["#0"]
end proof_context_caller
end RefinedCExamples.examples.tests.generated_proof_context_caller
