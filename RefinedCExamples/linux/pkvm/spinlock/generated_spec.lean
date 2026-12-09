import RefinedC.Compat  -- the verifier's library: registers the proof search and the tactics
import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedCExamples.linux.pkvm.spinlock.generated_code
import RefinedCExamples.linux.pkvm.spinlock.spinlock_def
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedCExamples.linux.pkvm.spinlock.generated_code
open RefinedCExamples.linux.pkvm.spinlock.spinlock_def
namespace RefinedCExamples.linux.pkvm.spinlock.generated_spec

/- Generated from [linux/pkvm/spinlock.c]. -/
/- The source is under GPL-2.0 terms (Linux-derived; upstream RefinedC's linux/ folder): see RefinedCExamples/linux/LICENSE.md and docs/licenses/GPL-2.0.txt. -/
section spec
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [LockG GF] [SpinlockG GF]

  /- Function [atomic_thread_fence] has been skipped. -/

  /- Function [atomic_signal_fence] has been skipped. -/

  /- Specifications for function [hyp_spin_lock_init]. -/
  def type_of_hyp_spin_lock_init : loc → FnParams GF :=
    fn(∀ p : loc; (p @@ (&own (uninit (struct_hyp_spinlock)))); True)
      → ∃ id : (spinlock_def.lock_id), (void); (p ◁ₗ (hyp_spinlock_t (id)))

  /- Specifications for function [hyp_spin_lock]. -/
  def type_of_hyp_spin_lock : loc × (spinlock_def.lock_id) × OwnState → FnParams GF :=
    fn(∀ (p, id, s) : loc × (spinlock_def.lock_id) × OwnState; (p @@ (&frac{s} (hyp_spinlock_t (id)))); True)
      → ∃ () : Unit, (void); (p ◁ₗ{s} (hyp_spinlock_t (id))) ∗ (spinlock_token id [])

  /- Specifications for function [hyp_spin_unlock]. -/
  def type_of_hyp_spin_unlock : loc × (spinlock_def.lock_id) × OwnState → FnParams GF :=
    fn(∀ (p, id, s) : loc × (spinlock_def.lock_id) × OwnState; (p @@ (&frac{s} (hyp_spinlock_t (id)))); (spinlock_token id []))
      → ∃ () : Unit, (void); (p ◁ₗ{s} (hyp_spinlock_t (id)))
end spec
end RefinedCExamples.linux.pkvm.spinlock.generated_spec
