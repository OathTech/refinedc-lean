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
namespace RefinedCExamples.examples.lock.generated_proof_init

/- Generated from [examples/lock.c]. -/
section proof_init
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [LockG GF]

  /- Typing proof for [init]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_init (global_sl_init : loc)  :
    ⊢ global_sl_init ◁ᵥ global_sl_init @@ function_ptr type_of_sl_init -∗
    typed_function (GF := GF) (impl_init global_sl_init) (type_of_init ) := by
    start_function "init" (p) => arg_t
    prepare_parameters (p)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "init" ["#0"]
end proof_init
end RefinedCExamples.examples.lock.generated_proof_init
