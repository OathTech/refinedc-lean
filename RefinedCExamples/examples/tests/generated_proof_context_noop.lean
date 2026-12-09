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
namespace RefinedCExamples.examples.tests.generated_proof_context_noop

/- Generated from [examples/tests.c]. -/
section proof_context_noop
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [context_noop]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_context_noop  (A : Type)  :
    ⊢ typed_function (GF := GF) impl_context_noop (type_of_context_noop A) := by
    start_function "context_noop" ([[ty a] l]) => arg_a
    prepare_parameters (ty a l)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "context_noop" ["#0"]
end proof_context_noop
end RefinedCExamples.examples.tests.generated_proof_context_noop
