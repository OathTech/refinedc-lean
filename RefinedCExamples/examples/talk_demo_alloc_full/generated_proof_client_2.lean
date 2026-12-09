import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.examples.talk_demo_alloc_full.generated_code
import RefinedCExamples.examples.talk_demo_alloc_full.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
import RefinedCExamples.examples.spinlock.spinlock_def
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.examples.talk_demo_alloc_full.generated_code RefinedCExamples.examples.talk_demo_alloc_full.generated_spec
open RefinedCExamples.examples.spinlock.spinlock_def
namespace RefinedCExamples.examples.talk_demo_alloc_full.generated_proof_client_2

/- Generated from [examples/talk_demo_alloc_full.c]. -/
section proof_client_2
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [LockG GF]

  /- Typing proof for [client_2]. -/
  rc_omit_unused [GlobalG GF] [LockG GF] in
  theorem type_client_2 (global_alloc_2 : loc)  :
    ⊢ global_alloc_2 ◁ᵥ global_alloc_2 @@ function_ptr type_of_alloc_2 -∗
    typed_function (GF := GF) (impl_client_2 global_alloc_2) (type_of_client_2 ) := by
    start_function "client_2" ([]) => arg_d local_s
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "client_2" ["#0"]
end proof_client_2
end RefinedCExamples.examples.talk_demo_alloc_full.generated_proof_client_2
