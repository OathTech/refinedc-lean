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
namespace RefinedCExamples.examples.queue.generated_proof_init_queue

/- Generated from [examples/queue.c]. -/
section proof_init_queue
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [MallocG GF]

  /- Typing proof for [init_queue]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_init_queue (global_xmalloc : loc)  :
    ⊢ global_xmalloc ◁ᵥ global_xmalloc @@ function_ptr type_of_xmalloc -∗
    typed_function (GF := GF) (impl_init_queue global_xmalloc) (type_of_init_queue ) := by
    start_function "init_queue" ([]) => local_queue
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "init_queue" ["#0"]
end proof_init_queue
end RefinedCExamples.examples.queue.generated_proof_init_queue
