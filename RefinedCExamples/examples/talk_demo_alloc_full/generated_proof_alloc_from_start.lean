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
namespace RefinedCExamples.examples.talk_demo_alloc_full.generated_proof_alloc_from_start

/- Generated from [examples/talk_demo_alloc_full.c]. -/
section proof_alloc_from_start
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [LockG GF]

  /- Typing proof for [alloc_from_start]. -/
  rc_omit_unused [GlobalG GF] [LockG GF] in
  theorem type_alloc_from_start  :
    ⊢ typed_function (GF := GF) impl_alloc_from_start (type_of_alloc_from_start ) := by
    start_function "alloc_from_start" ([[a n] p]) => arg_d arg_sz local_res
    prepare_parameters (a n p)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "alloc_from_start" ["#0"]
end proof_alloc_from_start
end RefinedCExamples.examples.talk_demo_alloc_full.generated_proof_alloc_from_start
