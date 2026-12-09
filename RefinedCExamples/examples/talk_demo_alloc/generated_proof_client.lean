import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.examples.talk_demo_alloc.generated_code
import RefinedCExamples.examples.talk_demo_alloc.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
import RefinedCExamples.examples.spinlock.spinlock_def
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.examples.talk_demo_alloc.generated_code RefinedCExamples.examples.talk_demo_alloc.generated_spec
open RefinedCExamples.examples.spinlock.spinlock_def
namespace RefinedCExamples.examples.talk_demo_alloc.generated_proof_client

/- Generated from [examples/talk_demo_alloc.c]. -/
section proof_client
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [LockG GF]

  /- Typing proof for [client]. -/
  rc_omit_unused [GlobalG GF] [LockG GF] in
  theorem type_client (global_alloc : loc)  :
    ⊢ global_alloc ◁ᵥ global_alloc @@ function_ptr type_of_alloc -∗
    typed_function (GF := GF) (impl_client global_alloc) (type_of_client ) := by
    start_function "client" ([]) => arg_d local_x local_a
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "client" ["#0"]
end proof_client
end RefinedCExamples.examples.talk_demo_alloc.generated_proof_client
