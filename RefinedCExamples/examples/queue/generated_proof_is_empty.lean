import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.examples.queue.generated_code
import RefinedCExamples.examples.queue.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
import RefinedC.Typing.Malloc
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.examples.queue.generated_code RefinedCExamples.examples.queue.generated_spec
namespace RefinedCExamples.examples.queue.generated_proof_is_empty

/- Generated from [examples/queue.c]. -/
section proof_is_empty
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [MallocG GF]

  /- Typing proof for [is_empty]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_is_empty  :
    ⊢ typed_function (GF := GF) impl_is_empty (type_of_is_empty ) := by
    start_function "is_empty" ([p tys]) => arg_q
    prepare_parameters (p tys)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "is_empty" ["#0"]
end proof_is_empty
end RefinedCExamples.examples.queue.generated_proof_is_empty
