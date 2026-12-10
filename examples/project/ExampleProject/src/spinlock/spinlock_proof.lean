import RefinedC.Typing
import ExampleProject.src.spinlock.spinlock_def
import ExampleProject.src.spinlock.generated_code
import ExampleProject.src.spinlock.generated_spec
/-!
The manual proof `src/spinlock.c` names (`rc::manual_proof("ExampleProject.src.spinlock:spinlock_proof, type_sl_init")`): the
upstream's `examples/proofs/spinlock/spinlock_proof.v` (RefinedC 2e89846b, BSD: docs/licenses/RefinedC-BSD.txt) in
Lean, as the corpus copy `RefinedCExamples/examples/spinlock/spinlock_proof.lean` transcribes it — the typing of
`sl_init`, which allocates the lock token by hand (`imod alloc_lock_token`) between `split_blocks` and the automation
and instantiates the existential lock id (`liInst (fun x => x.1ₗ = γ)`), then runs the generated tail. The lemma is
declared in this module's namespace, as everything in a side file is: the annotation names the module and the lemma, and
the generated `generated_proof_sl_init.lean` refers to it as `ExampleProject.src.spinlock.spinlock_proof.type_sl_init`.
-/
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing Iris Iris.BI Iris.ProofMode
open ExampleProject.src.spinlock.generated_code ExampleProject.src.spinlock.generated_spec
open ExampleProject.src.spinlock.spinlock_def
-- L-namespace: a side file declares in the namespace of its module path, as the printed modules do
namespace ExampleProject.src.spinlock.spinlock_proof

/-! `spinlock_proof.v:9`: `Global Typeclasses Transparent spinlock`. -/
hint_transparent spinlock : typeclass_instances

section type
variable {GF : BundledGFunctors} [TypeG GF] [LockG GF]

/-- `spinlock_proof.v:13–23`: `Lemma type_sl_init: ⊢ typed_function impl_sl_init type_of_sl_init`, its allocation
strategy — `start_function "sl_init" (p) => vl`; `split_blocks (∅ : gmap label (iProp Σ)) (@nil Prop)`; `iMod
alloc_lock_token as (γ) "?"` (iris-lean's `imod … with ⟨%γ, H⟩`: upstream's anonymous `"?"` is a named hypothesis here,
which the automation's `liFindHyp` finds by its type as upstream's finds the anonymous one); `repeat liRStep; liShow`;
`liInst (λ x, x.1ₗ = γ)`; then `repeat liRStep` closes the proof.
The final display and side-condition tail are unnecessary in this handwritten proof. -/
theorem type_sl_init : ⊢ typed_function (GF := GF) impl_sl_init type_of_sl_init := by
  start_function "sl_init" (p) => vl
  split_blocks ((∅ : gmap label (IProp GF))) (([] : List Prop))
  imod alloc_lock_token with ⟨%γ, H⟩
  repeat liRStep
  liShow
  liInst (fun x => x.1ₗ = γ)
  repeat liRStep
end type
end ExampleProject.src.spinlock.spinlock_proof
