# Multiset integration: composition review

This records the finding on the original candidate. The subsequent
[instance boundary](../INSTANCE-BOUNDARY.md) implements its authorized correction;
that document carries the current validation and review status.
The later [project-local Iris interface](../MATHLIB-INTEGRATION.md#current-project-local-interface)
also supersedes this candidate's dependency-publication prerequisite.

Reviewed candidate `2186d9b` against main `ad78247`, using an independent
worktree and the committed dependency pins. This follow-up examines whether the
integration remains maintainable when models and libraries are composed.

[AGENT] 2026-11-16: withhold the landing recommendation. Importing the new
multiset support regresses ordinary nested-collection instance search. Resolve
the integration boundary before extending the compatibility exception list.

## Blocking finding: imported instances recurse without progress

**P1.** `CaesiumLithium.Multiset` imports Mathlib through
`CaesiumLithium/LeanSupport/MathlibImports.lean:3`. The current adapter at
`LeanSupport/Mathlib.lean:20` protects two type wrappers, but the imported
`Functor.Comp.instInhabited` creates the same failure on ordinary nested types.

The independent reviewer measured these controls at the same declaration-local
5,000-heartbeat budget used by the existing compatibility tests:

| Lithium goal | Consumer alone | Consumer plus multiset support |
| --- | --- | --- |
| `Inhabited (List (List Nat))` | Pass | Timeout |
| `Inhabited (Option (List Nat))` | Pass | Timeout |
| `Inhabited (List (gmultiset Nat))` | Model not imported | Timeout |

Lean's ordinary `inferInstance` succeeds on the nested-list control even with
the multiset import. A trace shows Lithium repeatedly applying
`Functor.Comp.instInhabited`, each time recreating the same goal, until the
budget expires. This is a search regression, not an unimplemented mathematical
operation or an invalid specification. The failure also appears when composing
the two wrapper types already tested separately; reversing import order does
not remove it.

At the pinned Mathlib revision, `Mathlib/Control/Functor.lean:133` defines
`Functor.Comp F G A` as `F (G A)`. Its instance at line 161 turns an
`Inhabited (F (G A))` premise into `Inhabited (Functor.Comp F G A)`. Lithium's
database transparency unfolds that wrapper when matching the instance, allowing
it to apply to its own premise. The two current opacity registrations address
particular instances of the mismatch but do not establish a composable import
boundary. No new Mathlib module was needed to expose this third case.

## Small reproduction

Save the following as `.tmp/multiset-composition.lean` in the feature checkout:

```lean
import CaesiumConsumer
import CaesiumLithium.Multiset

open CaesiumLithium

example : Inhabited (List (List Nat)) := inferInstance

set_option maxHeartbeats 5000 in
example : Inhabited (List (List Nat)) := by run_tac liTypeclassesEauto

set_option maxHeartbeats 5000 in
example : Inhabited (Option (List Nat)) := by run_tac liTypeclassesEauto
```

After ordinary setup, run from the checkout root:

```bash
scripts/caesium-consumer-lake.sh env lean -DautoImplicit=false ../.tmp/multiset-composition.lean
```

It fails on the two Lithium proofs. Remove only the multiset import and rerun:
both succeed. To inspect the recursive application, place
`set_option trace.CaesiumLithiumEngine.search true in` immediately before one
of the declaration-scoped budget options. Delete the scratch source and trace
afterward; the source above is sufficient to reproduce the finding.

## Architectural assessment and disposition

The allocator contract and its mathematical proof remain intact. The reviewer
independently passed allocator and renamed-consumer re-elaboration, the five
committed Mathlib regressions, and separate fresh kernel replays of the allocator
and regression module. The allocator and count theorems use only the standard
trio; the three instance witnesses have no axioms. The mathematical carrier,
source annotation and preserved ownership rules are separate from this failing
instance-search integration. The earlier trust gate still establishes the
accepted theorems; it did not test this library-composition behavior.

The candidate is not ready to land. A third opacity entry would not, by itself,
settle the concern about extending support through a growing list of discovered
wrappers. No such workaround, resource increase or engine change was made during
this review.

The recommended next step is a bounded design investigation of the boundary
between imported Lean/Mathlib instances and Lithium's database transparency.
Establish the intended composition behavior and whether the existing interfaces
can express it before choosing a repair. Preserve donor search behavior and
require the ordinary nested-collection controls above to pass. This review does
not establish that an engine redesign is necessary or authorize one; work that
adds machinery or changes search policy requires an owner decision under the
existing freeze.

**Separate P1 landing prerequisite:** the Iris correction `8fc6ee33` remains
recorded as unpublished while the manifests name the community remote. It must
be available from an approved dependency remote before remote-only setup and
landing can be validated. No network publication check was made in this review.

**P3, nonblocking:** the source-range whitespace check reports one trailing
space in the new generated allocator fixture. It comes from the existing
printer's map-entry format at `LeanPp.lean:1553`. The generated file was not
hand-edited and no formatter change was included; any later correction belongs
in the printer followed by regeneration.

The reviewer did not repeat the whole trust gate, frontend regeneration, corpus
reports or public CLI negative controls. No implementation change was made.

## Follow-up: the instance boundary, not a leaking scope

The diagnostic investigation on 2026-11-16 reproduced the failure and isolated
two deliberately different mechanisms that the current adapter conflates:

1. `CaesiumLithiumEngine/Hint.lean`, `instanceSignature`, obtains **all active
   Lean instances of a class** by querying Lean's index with fresh argument
   metavariables. `dbNet` treats that set as the `typeclass_instances` hint set.
   There is no separate opt-in to Lithium's matching contract.
2. `CaesiumLithium/base.lean`, `liWithHintDb`, overrides Lean's unfolding
   predicate with the donor database's rules. Apart from irreducible seals,
   classes and explicit opaque entries, definitions are transparent by default.
   `Apply.lean`, `applyHint`, uses that predicate to match every instance.

Mathlib's `Functor.Comp` is an ordinary, semireducible definition. Its source
comment explicitly explains that the wrapper constrains instance search.
Normal Lean synthesis keeps it folded; the port's matching policy unfolds it.
The imported declaration is valid under its intended contract. The integration
reinterprets that declaration under another contract without the library opting
in. This is an architectural defect exposed by Mathlib, not a multiset theorem
defect or a malformed Mathlib instance.

The pinned Lean implementation is independently informative here:
`Lean/Meta/SynthInstance.lean`, `getInstances`, queries the actual goal, and
`Lean/Meta/GetUnfoldableConst.lean`, `canUnfoldDefault`, keeps semireducible
definitions folded at `.instances`. See also the
[Lean instance-synthesis reference](https://lean-lang.org/doc/reference/latest/Type-Classes/Instance-Synthesis/).
The diagnostic match of `Functor.Comp.instInhabited` against
`Inhabited (List (List Nat))` returns **false** at Lean's instance transparency
and **true** under Lithium's database predicate. Merely lowering the ambient
transparency does not repair an inner call that replaces its unfolding predicate.

### Controls and limits

All Lean processes used an 8 GiB cap; search examples used 5,000 heartbeats per
declaration, with no resource-limit increase or production-source edit.

| Control | Observed result |
| --- | --- |
| Consumer alone: `Inhabited Unit`, nested list and option/list | Pass |
| Consumer plus multiset model: nested list and option/list | Timeout; normal Lean `inferInstance` on the nested list passes |
| Same imports, scratch `attribute [-instance] Functor.Comp.instInhabited` | Both nested collection searches pass; diagnostic isolation, not a proposed fix |
| Consumer alone, ordinary user-defined wrapper instance below | Lean synthesis passes; Lithium times out |
| Scoped wrapper registration, before / inside / after its scope | Absent / present / absent in the instance table and the warmed Lithium candidate cache; searches before and after pass |
| Existing donor-style unfolding, as in engine test P09 | Lithium succeeds; matching at Lean's instance transparency fails |

Normal scoped-instance handling therefore works in these controls. A namespace
alone does not make an ordinary instance scoped. Likewise, an import legitimately
adds its global instances to Lean's environment. The defective boundary is the
automatic reinterpretation of those instances by Lithium, not a demonstrated
scope leak or stale candidate cache. Intended rule imports can still extend
automation; arbitrary import-insensitivity is not the proposed contract.

This reproduction needs no Mathlib import. Save it under
`.tmp/instance-boundary.lean` and run
`scripts/caesium-consumer-lake.sh env lean -DautoImplicit=false ../.tmp/instance-boundary.lean`:

```lean
import CaesiumConsumer
open CaesiumLithium

namespace InstanceBoundary
def Wrapped (α : Type) : Type := α
instance wrappedInhabited {α : Type} [Inhabited α] : Inhabited (Wrapped α) :=
  ⟨(default : α)⟩
end InstanceBoundary

example : Inhabited Unit := inferInstance

set_option maxHeartbeats 5000 in
example : Inhabited Unit := by run_tac liTypeclassesEauto
```

The final example fails by timeout. Remove the wrapper instance and it passes.
The namespace is deliberately never opened: name lookup is not instance scope.

### Proposed correction contract

Prefer separating ordinary Lean instance participation from **explicit Lithium
rule registration**. Ordinary library instances should retain Lean's
applicability and transparency contract. Rules registered for the donor-style
engine should retain its database transparency, priorities, modes and
continuation-sensitive search. Extension authors need a clear registration
interface, not a namespace whitelist or a growing inventory of foreign type
synonyms. This boundary should survive replacement of the search implementation.

The precise registration mechanism and migration remain design work. Do not
infer the distinction from package names, and do not replace Lithium search
wholesale with `synthInstance`: its enumeration and continuation behavior are
part of the existing contract. Conversely, changing all matching to Lean's
instance transparency breaks the deliberately supported P09 unfolding behavior.
Adding a cycle detector could improve search, but alone would not repair this
library contract. A third opaque name only treats another symptom.

A bounded implementation proposal should cover admission and matching together
(including candidate indexing and cache validity), how existing donor rules and
dependency support enter that boundary, and regressions for nested wrappers,
scope changes and retained donor unfolding. It should then validate the
allocator and existing consumer proofs. The evidence identifies these
responsibilities; it does not establish a need to replace the search algorithm
or authorize new registration machinery under the freeze. Landing remains
blocked pending that reviewed design and correction.
