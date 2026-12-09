# Mathlib integration investigation

The validated candidate is [landed on local main](history/LANDING-MULTISET.md).

The authorized multiset increment starts with Mathlib `v4.35.0`, resolved by
Lake to `56a005855ea17e0b0958f73ec801ae140b0a1679`, alongside Iris
`8293092f09bd32ec60640f4267e7b7cd98bfe024` and Lean `4.35.0`. The candidate retains
that unmodified upstream Iris pin; the project-local interface below supersedes
the earlier unpublished dependency correction. Batteries and Qq
retain their existing commits. The dependency is declared in
`lakefile.toml`; downstream manifests are resolved with targeted
Lake updates. This report records the compatibility interface and historical integration checkpoints.
See [MULTISET-RESULT](MULTISET-RESULT.md) for the current deliverable and validation status.
The wrapper-opacity adapter investigated below is superseded by the explicit
[Lean-instance/Lithium-rule boundary](INSTANCE-BOUNDARY.md).

## Current project-local interface

[USER] 2026-11-17: keep the shared Iris dependency unmodified and resolve this
integration problem within RefinedC.

[AGENT] 2026-11-17: restore upstream Iris `8293092f` in every package and provide
two forwarding theorems in `RefinedC.Caesium.LeanSupport.Forall2`. Fully explicit proof
applications tolerate the dependencies' differing binder metadata; unique names
and fixed binders give RefinedC a stable source interface without duplicating
list proofs or modifying either library.

`RefinedC.Caesium.LeanSupport.Forall2.imp` takes an implicit-element transformation,
`H : ∀ {a b}, R a b → S a b`; adapt an explicit-element function with
`fun {a b} hab => H a b hab`. `RefinedC.Caesium.LeanSupport.Forall2.length_eq` exposes
the named arguments `R`, `xs` and `ys`. The two stepper soundness calls use this
interface, which the explicit multiset model import also exports.

This is a project API boundary, not a global repair of either library. Direct
calls to the raw `List.Forall₂.imp` and `List.Forall₂.length_eq`, including method
notation, still expose the upstream collision. Mixed-library code should use
the project names for those two operations. No import order is required for
those names. Dependency proofs remain kernel-compatible; no environment
mutation, declaration replacement, new instance, solver change or limit increase
is involved. The separate Lithium instance correction remains unchanged.

Regression modules `RefinedC.MathlibTests` and
`RefinedC.MathlibFirstTests` exercise both import orders, both forms of
transformation function, named length arguments, instance search and multiset
counting. Reproduce with:

```sh
lake build \
  RefinedC.MathlibTests RefinedC.MathlibFirstTests
lake env leanchecker --fresh RefinedCTest.Mathlib
lake env leanchecker --fresh RefinedCTest.MathlibFirst
scripts/check.sh
```

### Validation and independent review

Candidate `afe5765` (tree `8210cefa3053e9b78c946848f90887eb2c97487d`) passes the
complete `scripts/check.sh` trust gate in 949 seconds: all required packages,
enforcing axiom censuses and fresh theorem-root replays. The allocator rebuild
passes at its existing budget; the existing libxml2 shrink proof takes 310
seconds. The clean dependency checkout and all twelve Iris manifest entries
match upstream `8293092f`; the two direct Lake requirements match as well.
The dependency-boundary report also passes. Inherited frontend/LemLib warnings
remain visible; there are no new project warnings or suppressions.

[AGENT] 2026-11-17: the independent implementation reviewer accepts `afe5765`
within the documented project-local API scope, with no findings. The review
checks the source, pins, build roots, documentation and both import closures.
Independent fresh kernel replay passes for both test modules. Its census covers
the adapter's two declarations and the two test modules' thirteen and five
declarations, with no declared or nonstandard axioms. Both forwarding lemmas
and all six list-interface witnesses are axiom-free.

Independent signature probes confirm that the raw dependency interface really
does differ between the two tests, while both project signatures remain
identical. Thus the tests exercise the collision, rather than accidentally
selecting the same upstream declaration twice. For direct axiom inspection,
import the adapter and use `#print axioms RefinedC.Caesium.LeanSupport.Forall2.imp` and
`#print axioms RefinedC.Caesium.LeanSupport.Forall2.length_eq`.

The full non-blocking corpus report was not repeated for this correction; its
previous RED run and focused expected-diagnostic resolution remain recorded in
[INSTANCE-BOUNDARY](INSTANCE-BOUNDARY.md). No remote acquisition, publication or
merge is claimed. The historical checkpoints below describe the earlier
investigation, not an additional dependency or publication requirement.

## Setup

From the feature checkout, standard Lake acquisition is:

```sh
source scripts/env.sh
cd CaesiumLithium
MATHLIB_NO_CACHE_ON_UPDATE=1 cap lake update mathlib
cap lake exe cache get
cap lake build Mathlib.Data.Multiset.UnionInter
```

The last command builds dependency artifacts missing from the downloaded cache.
Both the original Lithium library build (1020 jobs) and that selected Mathlib
build (606 jobs) passed without warnings. Neither build imports Mathlib into
the existing Lithium source modules; the combined probe below tests that boundary.
The public Consumer assembly also built successfully (1196 jobs), and the same
five mathematical probes elaborated without warnings with `RefinedC`
instead of `RefinedC.Lithium` imported, retaining the standard-axiom result.
Caches and dependency clones belong to this checkout, including when the caller
has a user-level `MATHLIB_CACHE_DIR` setting.

## Mathematical composition

A combined module importing `RefinedC.Lithium`,
`Mathlib.Data.Multiset.UnionInter` and `Iris.Std.GenMultiSetsInstances` proves:

- `Iris.Std.ListPerm Nat = Multiset Nat` by `rfl`;
- `({n} + s).count n = 1 + s.count n`;
- `({n} + {n} : Multiset Nat).count n = 2`;
- `({n} + {n} : Multiset Nat) ⊆ {n}`;
- `¬ ({n} + {n} : Multiset Nat) ≤ {n}`.

All five proofs elaborated without warnings. Explicit axiom inspection found
only the allowed standard axioms; the representation equality has none.
`leanchecker --fresh` on the combined probe returned zero. This establishes
kernel compatibility for that import closure and the tested operations, not
source-API compatibility or completion of the allocator theorem.

For a compact reproduction, save this as `.tmp/mathlib-integration/Probe.lean`:

```lean
import RefinedC.Lithium
import Mathlib.Data.Multiset.UnionInter
import Iris.Std.GenMultiSetsInstances

theorem sameRepresentation : Iris.Std.ListPerm Nat = Multiset Nat := rfl
theorem duplicateCount (n : Nat) :
    ({n} + {n} : Multiset Nat).count n = 2 := by simp
theorem countNotIncluded (n : Nat) :
    ¬ ({n} + {n} : Multiset Nat) ≤ {n} := by
  intro h
  have hc := Multiset.le_iff_count.mp h n
  simp at hc

#print axioms sameRepresentation
#print axioms duplicateCount
#print axioms countNotIncluded
```

From the checkout root after setup:

```sh
cap lake -d CaesiumLithium env lean -DautoImplicit=false \
  -R .tmp/mathlib-integration -o .tmp/mathlib-integration/Probe.olean \
  .tmp/mathlib-integration/Probe.lean
cap lake -d CaesiumLithium env bash -c \
  'export LEAN_PATH="$PWD/.tmp/mathlib-integration:$LEAN_PATH"; leanchecker --fresh Probe'
```

## Source compatibility failure at the original Iris pin

Both libraries declare `List.Forall₂.imp` and `List.Forall₂.length_eq` in the
global `List` namespace. The kernel types are compatible in the combined probe,
but `imp` has implicit element arguments in Iris and explicit ones in Mathlib.
The declaration selected for source elaboration changes with import order.

The smallest multiset definition import already reaches Mathlib's declarations:
`Mathlib.Data.Multiset.Defs` → `Mathlib.Data.List.Perm.Subperm` →
`Mathlib.Data.List.Perm.Basic` → `Mathlib.Data.List.Forall2`.
Narrowing the imported multiset module therefore does not remove this conflict.

Both directions were tested. Save the following in a scratch `.lean` file and
run `cap lake -d CaesiumLithium env lean -DautoImplicit=false <file>`:

```lean
import RefinedC.Lithium
import Mathlib.Data.Multiset.Defs

example {R S : Nat → Nat → Prop} (H : ∀ {a b}, R a b → S a b)
    {xs ys : List Nat} (h : List.Forall₂ R xs ys) : List.Forall₂ S xs ys :=
  List.Forall₂.imp H h
```

This fails because elaboration selects Mathlib's explicit-argument interface.
Reverse the two imports and change the assumption to
`H : ∀ a b, R a b → S a b`: this fails against Iris's implicit-argument interface.
The failures are ordinary source failures, not failed mathematical statements
or a kernel-replay failure. Import ordering must not become a user requirement.

## Earlier dependency correction (superseded)

Iris branch `fix/mathlib-forall2-namespace`, commit
`8fc6ee3338bed230450de4e37054f1c11c6f7da8`, moves the two helpers into the existing
`FromMathlib.List.Forall₂` namespace, preserving their statements and proofs.
Three callers in `Iris/Algebra/List.lean`, one additional caller found by the
build in `Iris/Algebra/Vector.lean`, and two downstream calls in
`RefinedC/Caesium/ExecSound.lean` use the distinct names. No colliding compatibility alias
is retained. No solver, semantic rule, axiom or resource limit changes.

On Lean `4.35.0`, the Iris library, IrisTest and IrisMathTest builds passed without
warnings. The two new IrisMath tests cover both import orders, both argument
conventions and named length-lemma parameters. Each test module passed
`leanchecker --fresh`. The `iris_namespace_review` reviewer independently checked
both test files and the moved lemmas' axiom reports: neither lemma has any axiom.
That review found no remaining issue. The RefinedC Consumer assembly and the
explicit multiset-support module also build against the new pin.

Reproduce in the Iris correction checkout from the named package directories:

```sh
(cd Iris && cap lake build && cap lake build IrisTest)
(cd IrisMath && cap lake build IrisMathTest)
(cd IrisMath && cap lake env leanchecker --fresh IrisMathTest.Forall2IrisFirst)
(cd IrisMath && cap lake env leanchecker --fresh IrisMathTest.Forall2MathlibFirst)
```

The repository root has no `lean-toolchain`; run these commands from the package
directories so elan selects Lean 4.35.0. Define `cap` as documented in RefinedC's
setup instructions, or use plain Lake on an ordinary machine.

That corrected Iris commit was local and unpublished. The candidate no longer
depends on it: the project-local interface above restores the already selected
upstream revision. No publication of the correction is needed.

## Allocator proof checkpoint

The subsequent owner-authorized [budget diagnostic](ALLOCATOR-DIAGNOSTIC.md)
closes the complete theorem in scratch at 300,000 and 400,000 heartbeats with
ordinary Mathlib/Lean annotation steps. Production remains at 200,000 and is
still unfinished; that report records trust checks, warnings and the proposed
implementation step. The earlier observations below explain the diagnosis.

`RefinedC.Lithium.Multiset` explicitly imports Mathlib's additive-multiset library
and provides the upstream-facing `gmultiset` alias. The annotated allocator uses
`{n}` and `+`, preserving occurrence counts, the ordered-tail constraint and the
ownership/wand invariant. Its generated specification builds without warnings.
Both `chunks_t_rec_le` and `chunks_t_unfold` report only the standard three
axioms, and fresh kernel replay of the generated specification passes. Reproduce
with `#print axioms` on those fully qualified declarations and
`lake env leanchecker --fresh
RefinedCExamples.examples.paper_example_2_2.generated_spec`.
The generated body does **not** check and is not an accepted theorem root.
The untranslated `multiset_solver` payload is removed while the earlier typing
failure is investigated; no replacement side-condition proof is claimed yet.

Mathlib's name linter also diagnoses the preserved upstream RefinedC builtin name
`type_of___builtin_ffsll`. The printer extends the existing declaration-scoped
name exception to Mathlib's corresponding check. `RefinedC.Lithium.Linters`
imports its option definitions through a module boundary; generated legacy Lean
modules can then use the option without importing all Mathlib mathematics.
(Note, 2026-12-01: this is no longer so. `RefinedC.Lithium.Linters` is deleted and
`type_of___builtin_ffsll` is declared once, in `RefinedC/Typing/BuiltinsSpecs.lean`;
Mathlib's name option is printed only in a module of a source that imports the
multiset library. See `frontend/LEAN-PRINTER.md`, L-namecheck and L-builtin-spec.)
Consumer inputs and the six example-project entry sources are regenerated.
`scripts/reports/corpus-drift.sh` passes against the committed regenerated files.

The first complete body attempt at checkpoint `a87f526` fails at the default 200,000 heartbeats in
block `#0`. Search tracing isolates repeated application of
`OrderDual.instInhabited`: the imported definition `OrderDual α := α` is unfolded
by the upstream-style search, so the instance recreates `Inhabited Unit` instead of
being restricted to an order-dual goal. Ordinary Lean instance synthesis closes
that goal. The failure reproduces independently of C or multiset arithmetic:

```lean
import RefinedC
import RefinedC.Lithium.LeanSupport.MathlibImports
open RefinedC.Lithium

example : Inhabited Unit := inferInstance

set_option maxHeartbeats 5000 in
example : Inhabited Unit := by run_tac liTypeclassesEauto
```

Save this under `.tmp/mathlib-integration/InhabitedLoop.lean` and run
`lake env lean
../.tmp/mathlib-integration/InhabitedLoop.lean`. The second example times out;
the first succeeds. This deliberately imports the raw mathematics without the
compatibility adapter. Add `set_option trace.RefinedC.Search.search true`
before the second example to inspect the recursive instance application.

Two registrations through the existing interface repair that failure:

```lean
hint_opaque OrderDual : typeclass_instances
hint_opaque Plausible.NoShrink : typeclass_instances
```

The first alone exposes the same loop through `Plausible.NoShrink.inhabited`.
Both together close the minimal goal at 5,000 heartbeats. Independent review also
checked their intended uses on `OrderDual Unit` and `Plausible.NoShrink Unit`:
both succeed, with no axioms, and the probe passes fresh kernel replay.
The entries now live in `RefinedC.Lithium.LeanSupport.Mathlib`, separate from the
generated upstream RefinedC opacity module. `RefinedC.Lithium.Multiset` imports this adapter;
`RefinedC.MathlibTests` exercises the three goals through that public path.
`MathlibImports` is the module-system facade: a `module` file cannot import
Lithium's legacy modules, so the legacy adapter owns the hint registrations.
No global reducibility attribute or instance priority changes.

The generated allocator now closes block `#0`, but block
`#1` still times out at 200,000 heartbeats. The traced run reaches rebuilding
`chunks_t` after the inserted node's field writes, with the ordered-tail and
multiset constraints still present. This is a failed complete proof, not a
successful performance result. It does not establish that more opacity entries,
a larger budget or an engine change would complete it.

Reproduce the current body failure with
`lake env lean
examples/paper_example_2_2/generated_proof_free.lean`.
A discarded scratch experiment also made `Multiset.add`, `Mem`, `Le` and `zero`
opaque, corresponding to upstream RefinedC multiset operations already listed as opaque;
it still failed in block `#1`. None of those additional entries is installed.

One bounded phase diagnostic, using the recipe in
[the earlier diagnostic report](history/SMALL-CONSUMER-OBSTRUCTIONS.md#validation-at-the-investigation-checkpoint-and-reproduction)
on a scratch copy of this proof, reports 91 reasoning steps in block `#0` and
1,122 in block `#1` before timeout. Approximate block `#1` heartbeats are 18,886
for invariant maintenance, 152 for let introduction, 116,686 for dispatch/search
and 41,849 for simplification. Exhaustion occurs during dispatch; the full trace
above locates the node-reconstruction stage. These instrumentation totals are
diagnostic, not a benchmark or an explanation of all remaining cost. They show
a separate budget obstruction after the demonstrated instance loops are removed;
they do not identify a further small repair or the complete residual obligations.

No generated production file is hand-edited, and no resource limit or
search or tactic implementation changes. Generalized compatibility policy and
substantial performance work remain scope discussions under the charter.

## Independent review

The `mathlib_foundation_review` reviewer inspected the charter, setup changes,
actual dependency sources and the source-compatibility finding independently.
Two findings were fixed: a remaining starter-roadmap reference to the Iris
carrier, and explicit project-local `MATHLIB_CACHE_DIR` assignment because it
takes precedence over `XDG_CACHE_HOME`. The reviewer checked both corrections.

Review supports retaining Mathlib and resolving the Iris namespace collision
before claiming a composable public integration. Narrow imports cannot avoid
the collision. Passing `@H` at selected calls is ordinary Lean but would leave
the shared public interface dependent on import order. No new solver or search
machinery is indicated. This review does not approve a completed allocator
implementation or landing; those remain unfinished.

The follow-up review independently reproduced the import-induced search loop,
both wrapper controls and the complete body's second-block failure. It cleared
the implemented compatibility bridge as a narrow correction through the existing
interface. Two findings were fixed and rechecked: the charter's stale claim that
the body had not run, and omission of `MathlibTests` from normal package builds.
The tests are now an explicit Consumer build root, without importing fixtures
into the public assembly or treating them as allocator body theorems.

## Validation at this checkpoint

The Iris/printer integration's existing `scripts/check.sh` run passed in 924
seconds: package builds, enforcing axiom censuses and fresh replay of accepted
theorem roots. Its warnings were confined to the documented pinned frontend
dependencies. Consumer source regeneration also passed. These checks retain the
existing accepted body-theorem set; they do not include a proved allocator body.

The subsequent compatibility bridge and test-root wiring passed the normal
Consumer build and the focused build of `RefinedC.MathlibTests`. All
three regression definitions have no axioms, and that module passed fresh
kernel replay. The raw-mathematics negative control still fails at 5,000
heartbeats; the corrected module succeeds at the same budget. The updated
allocator specification builds, and the complete allocator remains a failure.
This is an independently reviewed development checkpoint, not the completed
charter or its pre-landing validation.

Reproduce the bridge checks after ordinary setup:

```sh
lake build
lake env leanchecker --fresh RefinedCTest.Mathlib
```

For the axiom check, import `RefinedC.MathlibTests` in a scratch Lean file
and print axioms for `RefinedC.MathlibTests.unitWitness`,
`orderDualWitness` and `noShrinkWitness` (all with that namespace prefix).
