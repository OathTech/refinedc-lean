import RefinedC.Typing
import RefinedCExamples.examples.spinlock.spinlock_def
import RefinedCExamples.examples.spinlock.generated_code
import RefinedCExamples.examples.spinlock.generated_spec
/-!
The manual proof the Lean-annotated `examples/spinlock.c` names (`rc::manual_proof("RefinedCExamples.examples.spinlock:spinlock_proof,
type_sl_init")`): upstream's `examples/proofs/spinlock/spinlock_proof.v` (RefinedC 2e89846b, BSD:
docs/licenses/RefinedC-BSD.txt) — the typing of `sl_init`, which allocates the lock token by hand (`iMod alloc_lock_token as (γ)
"?"`) between `split_blocks` and the automation and instantiates the existential lock id (`liInst (λ x, x.1ₗ = γ)`),
ported step for step below.

What the port of this proof needed: the first attempt stopped at its first step — iris-lean's `imod` of the
`|==>`-lemma against the port's block goal (`icases: … is not a modality`), closed by the five update-elimination
instances (upstream's `elim_modal_bupd_typed_stmt` over `elim_modal_bupd_wps`); the second
ran to upstream's `liInst` point and met three stops, each matched to upstream's mechanism: (a) the port's
`liInst` front elaborated its `open_constr` outside the goal's context (`Unknown identifier γ`; Coq's elaborates in it,
and the front — every front taking a `constr` — now does); (b) the three `don't know how to synthesize placeholder for
argument h` reported at `start_function` were no stop of that step but the host's report of the two `inv_vec`
`refine … ?_` holes when the block ends on an open goal with no exception — the same with the generated form's
`prepare_parameters (p)`, gone once the proof closes — so the manual proof omits `prepare_parameters` as upstream's
does; (c) the second `repeat liRStep` left the exhale of `lock_token γ []` untaken because `liInst`'s `try liToSyntax`
had run upstream's `change` chain over the whole goal, iris-lean's hypothesis tree included (a `∗` tree with the
names in `mdata`, where upstream's `Envs` is a constructor tree the chain never matches), after which no step could
read the context; the chain now runs on the goal's side and on the hypotheses' types, the tree kept.

The lemma is declared in this module's namespace, as every declaration of a side file is (L-namespace). The annotation
names it by a bare `ident` (the grammar `thm:ident`, `rc_annot.ml:309` and the port's `annotManual`, admits no dot) and
the module that holds it, and the printed `generated_proof_sl_init.lean` refers to it by both:
`RefinedCExamples.examples.spinlock.spinlock_proof.type_sl_init` (the printer's P-manual: inside `theorem type_sl_init`
the bare name is the theorem's own).
-/
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing Iris Iris.BI Iris.ProofMode
open RefinedCExamples.examples.spinlock.generated_code RefinedCExamples.examples.spinlock.generated_spec
open RefinedCExamples.examples.spinlock.spinlock_def
-- L-namespace: a side file declares in the namespace of its module path, as the printed modules do
namespace RefinedCExamples.examples.spinlock.spinlock_proof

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
end RefinedCExamples.examples.spinlock.spinlock_proof
