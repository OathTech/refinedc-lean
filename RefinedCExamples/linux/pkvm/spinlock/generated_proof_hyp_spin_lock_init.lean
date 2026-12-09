import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedCExamples.linux.pkvm.spinlock.generated_code
import RefinedCExamples.linux.pkvm.spinlock.generated_spec
import RefinedCExamples.linux.pkvm.spinlock.spinlock_def
import RefinedCExamples.linux.pkvm.spinlock.spinlock_proof
import RefinedCExamples.linux.pkvm.spinlock.spinlock_addition
import RefinedCExamples.linux.pkvm.spinlock.spinlock_proof
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.linux.pkvm.spinlock.generated_code RefinedCExamples.linux.pkvm.spinlock.generated_spec
open RefinedCExamples.linux.pkvm.spinlock.spinlock_def RefinedCExamples.linux.pkvm.spinlock.spinlock_proof RefinedCExamples.linux.pkvm.spinlock.spinlock_addition
namespace RefinedCExamples.linux.pkvm.spinlock.generated_proof_hyp_spin_lock_init

/- Generated from [linux/pkvm/spinlock.c]. -/
/- The source is under GPL-2.0 terms (Linux-derived; upstream RefinedC's linux/ folder): see RefinedCExamples/linux/LICENSE.md and docs/licenses/GPL-2.0.txt. -/
section proof_hyp_spin_lock_init
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [LockG GF] [SpinlockG GF]

  /- Typing proof for [hyp_spin_lock_init]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_hyp_spin_lock_init  :
    ⊢ typed_function (GF := GF) impl_hyp_spin_lock_init (type_of_hyp_spin_lock_init ) := by
    refine RefinedCExamples.linux.pkvm.spinlock.spinlock_proof.type_hyp_spin_lock_init
end proof_hyp_spin_lock_init
end RefinedCExamples.linux.pkvm.spinlock.generated_proof_hyp_spin_lock_init
