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
namespace RefinedCExamples.examples.talk_demo_alloc_full.generated_proof_alloc_full

/- Generated from [examples/talk_demo_alloc_full.c]. -/
section proof_alloc_full
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [LockG GF]

  /- Typing proof for [alloc_full]. -/
  rc_omit_unused [GlobalG GF] [LockG GF] in
  theorem type_alloc_full  :
    ⊢ typed_function (GF := GF) impl_alloc_full (type_of_alloc_full ) := by
    start_function "alloc_full" ([[a n] p]) => arg_d arg_sz
    prepare_parameters (a n p)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "alloc_full" ["#0"]
end proof_alloc_full
end RefinedCExamples.examples.talk_demo_alloc_full.generated_proof_alloc_full
