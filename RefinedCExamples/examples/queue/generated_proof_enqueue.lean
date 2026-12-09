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
namespace RefinedCExamples.examples.queue.generated_proof_enqueue

/- Generated from [examples/queue.c]. -/
section proof_enqueue
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [MallocG GF]

  /- Typing proof for [enqueue]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_enqueue (global_xmalloc : loc)  :
    ⊢ global_xmalloc ◁ᵥ global_xmalloc @@ function_ptr type_of_xmalloc -∗
    typed_function (GF := GF) (impl_enqueue global_xmalloc) (type_of_enqueue ) := by
    start_function "enqueue" ([[p tys] ty]) => arg_q arg_v local_elem
    prepare_parameters (p tys ty)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "enqueue" ["#0"]
end proof_enqueue
end RefinedCExamples.examples.queue.generated_proof_enqueue
