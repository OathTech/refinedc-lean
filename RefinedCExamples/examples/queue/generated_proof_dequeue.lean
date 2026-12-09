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
namespace RefinedCExamples.examples.queue.generated_proof_dequeue

/- Generated from [examples/queue.c]. -/
section proof_dequeue
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [MallocG GF]

  /- Typing proof for [dequeue]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_dequeue (global_free : loc)  :
    ⊢ global_free ◁ᵥ global_free @@ function_ptr type_of_free -∗
    typed_function (GF := GF) (impl_dequeue global_free) (type_of_dequeue ) := by
    start_function "dequeue" ([p tys]) => arg_q local_elem local_ret
    prepare_parameters (p tys)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "dequeue" ["#0"]
end proof_dequeue
end RefinedCExamples.examples.queue.generated_proof_dequeue
