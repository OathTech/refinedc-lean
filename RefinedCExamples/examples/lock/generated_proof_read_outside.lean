import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.examples.lock.generated_code
import RefinedCExamples.examples.lock.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
import RefinedCExamples.examples.spinlock.spinlock_def
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.examples.lock.generated_code RefinedCExamples.examples.lock.generated_spec
open RefinedCExamples.examples.spinlock.spinlock_def
namespace RefinedCExamples.examples.lock.generated_proof_read_outside

/- Generated from [examples/lock.c]. -/
section proof_read_outside
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [LockG GF]

  /- Typing proof for [read_outside]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_read_outside  :
    ⊢ typed_function (GF := GF) impl_read_outside (type_of_read_outside ) := by
    start_function "read_outside" ([[[p n1] n2] n3]) => arg_t
    prepare_parameters (p n1 n2 n3)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "read_outside" ["#0"]
end proof_read_outside
end RefinedCExamples.examples.lock.generated_proof_read_outside
