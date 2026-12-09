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
namespace RefinedCExamples.examples.lock.generated_proof_write_locked

/- Generated from [examples/lock.c]. -/
section proof_write_locked
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [LockG GF]

  /- Typing proof for [write_locked]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_write_locked (global_sl_lock global_sl_unlock : loc)  :
    ⊢ global_sl_lock ◁ᵥ global_sl_lock @@ function_ptr type_of_sl_lock -∗
    global_sl_unlock ◁ᵥ global_sl_unlock @@ function_ptr type_of_sl_unlock -∗
    typed_function (GF := GF) (impl_write_locked global_sl_lock global_sl_unlock) (type_of_write_locked ) := by
    start_function "write_locked" ([[[[[p n] q] n1] n2] n3]) => arg_t arg_n
    prepare_parameters (p n q n1 n2 n3)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "write_locked" ["#0"]
end proof_write_locked
end RefinedCExamples.examples.lock.generated_proof_write_locked
