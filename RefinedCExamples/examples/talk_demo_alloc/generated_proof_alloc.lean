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
namespace RefinedCExamples.examples.talk_demo_alloc.generated_proof_alloc

/- Generated from [examples/talk_demo_alloc.c]. -/
section proof_alloc
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [LockG GF]

  /- Typing proof for [alloc]. -/
  rc_omit_unused [GlobalG GF] [LockG GF] in
  theorem type_alloc  :
    ⊢ typed_function (GF := GF) impl_alloc (type_of_alloc ) := by
    start_function "alloc" ([[p a] n]) => arg_d arg_sz
    prepare_parameters (p a n)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "alloc" ["#0"]
end proof_alloc
end RefinedCExamples.examples.talk_demo_alloc.generated_proof_alloc
