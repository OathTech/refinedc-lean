import RefinedC.Typing
import RefinedCExamples.examples.spinlock.generated_code
/-!
The side file the Lean-annotated copies import (`//@rc::import spinlock_def from RefinedCExamples.examples.spinlock` in
`examples/spinlock.c` and `tutorial/t04_alloc.c`): upstream's `examples/proofs/spinlock/spinlock_def.v`
(RefinedC 2e89846b, BSD: docs/licenses/RefinedC-BSD.txt) transcribed into Lean by hand — the `spinlock` type over
this source's printed `struct_spinlock`, its `AllocAlive` instance, its subsumption rule registered as upstream's
`[instance spinlock_subsume]`, its `WithLockId` instance; the proofs Lean's. Upstream's `Global Typeclasses Opaque
spinlock` is the port's `hint_opaque` registration. Every instance is written at upstream's cost in the port's
convention (`priority := 1001 - c`, `attribute [instance 1001 - c]`; the engine reads cost as `1001 − priority`): upstream's
priority-less `Global Instance`/`Global Existing Instance` without non-dependent premises is cost 0.
-/
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing Iris Iris.BI Iris.ProofMode
open RefinedCExamples.examples.spinlock.generated_code
-- L-namespace: a side file declares in the namespace of its module path, as the printed modules do
namespace RefinedCExamples.examples.spinlock.spinlock_def

section type
variable {GF : BundledGFunctors} [TypeG GF] [LockG GF]

-- upstream's name repeats its module's namespace component; iris-lean's dupNamespace linter is off for this declaration only (L-dupns)
set_option linter.iris.dupNamespace false in
/-- `spinlock_def.v:8`: the lock, an atomic boolean holding the lock token when clear. -/
def spinlock (γ : lock_id) : RefinedType GF :=
  struct struct_spinlock [atomic_bool u8 iprop(True) (lock_token γ [])]

/-- `spinlock_def.v:11`: `AllocAlive (spinlock γ) β True`, found as upstream's `apply: _` finds it. -/
@[li_instance] instance (priority := 1001 - 0) alloc_alive_spinlock (γ : lock_id) (β : OwnState) : AllocAlive (spinlock (GF := GF) γ) β iprop(True) := by
  unfold spinlock; infer_instance

/-- `spinlock_def.v:14`: subsumption between two spinlocks is the equality of their lock ids. -/
theorem spinlock_subsume {A : Type} (M : LiModal GF) (γ1 : lock_id) (γ2 : A → lock_id) (l : loc) (β : OwnState)
    (T : A → IProp GF) :
    iprop(∃ x, ⌜γ1 = γ2 x⌝ ∗ T x) ⊢ subsume ((spinlock γ1).ty_own β l) M (fun x => (spinlock (γ2 x)).ty_own β l) T := by
  unfold subsume
  iintro ⟨%x, %he, HT⟩ H
  iapply M.li_modal_intro; iexists x; iframe HT
  rw [he]; iexact H
/-- `spinlock_def.v:18`: `[instance spinlock_subsume]`, `Global Existing Instance`. -/
@[reducible] def spinlock_subsume_inst := [instance spinlock_subsume]
attribute [instance 1001 - 0, li_instance] spinlock_subsume_inst

/-- `spinlock_def.v:21`. -/
@[li_instance] instance (priority := 1001 - 0) spinlock_with_lock_id (γ : lock_id) : WithLockId (spinlock (GF := GF) γ) γ := ⟨trivial⟩
end type

/-! `spinlock_def.v:24`: `Global Typeclasses Opaque spinlock`. -/
hint_opaque spinlock : typeclass_instances
end RefinedCExamples.examples.spinlock.spinlock_def
