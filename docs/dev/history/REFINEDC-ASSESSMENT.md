# RefinedC-lean: assessment against upstream

This is a historical assessment of the baseline named below. Its counts,
failures and proposed sequence are not the current release status. The
[release roadmap](../AUTOMATION-ROADMAP.md) supersedes its sequencing;
[the pointer repair](PTRS2-REPAIR.md) records the latest completed increment.

Assessment date: 2026-11-13. This is a development recommendation, not a change
to the existing scope restrictions or trust policy.

RefinedC-lean has a substantial semantic and typing foundation, an independent
consumer interface, and unusually explicit proof checks. Its main limitation is
that ordinary verification work still encounters gaps in automation and in the
tools around that automation. Making the common examples dependable, making
extensions practical, and explaining unsuccessful verification at the C source
level would deliver more immediate value than pursuing every internal detail of
Coq's search machinery.

## Comparison boundary and evidence

The port examined is published baseline
`44881224b37c20296126f2857d4d7d798708b993`. Concurrent setup improvements in the
primary checkout are outside this assessment. The remediation branch is also
outside the default product and its proof claims.

The pinned upstream donor is
[`2e89846baeaa7f65cbe17e3ae7297a8ed5b4feca`](https://gitlab.mpi-sws.org/iris/refinedc/-/commit/2e89846baeaa7f65cbe17e3ae7297a8ed5b4feca)
(2026-09-11). On the assessment date, a fresh remote query and isolated fetch
identified upstream `master` as
[`d057583986651a28047164581f05fbee3a83ed9d`](https://gitlab.mpi-sws.org/iris/refinedc/-/commit/d057583986651a28047164581f05fbee3a83ed9d)
(2026-10-29). The two intervening commits change only `coq-lithium.opam`,
`theories/caesium/lifting.v`, and `tutorial/lithium/primitive_laws.v`: nine lines
added and nine removed for Iris compatibility. The frontend and C tutorial and
example inputs are unchanged. This establishes the source comparison boundary;
it does not establish that the latest upstream builds or has identical timings.

Evidence below distinguishes **inspection** of the checked-out implementation,
**recorded results** inherited from the repository or reproduced in the separate
setup run, and **recommendations**. This assessment itself ran no new Lean or
Rocq proof builds and no performance benchmark. The remote comparison is freshly
measured; proof results identify their provenance below.
Separately, the concurrent primary-checkout setup validation reproduced the
small-consumer outcomes below on 2026-11-13: all six per-source replays and the
aggregate replay passed, and `scripts/report.sh` exited zero. Its evidence is
recorded in `docs/dev/EXTRACTION.md` at local commit
`ab78b202b413e18c3aaf5d52bf92429e5dcd4ba7` on
`handoff/independent-validation`. That run included setup/reporting changes but
unchanged Lean sources and pins. It did not run the optional donor comparisons
and is not a fresh measurement of the 296-target population.

The upstream project promises ownership and refinement typing, extensibility
through sound semantic rules, and automation with interactive proofs for
remaining conditions. It does not promise automatic verification of arbitrary
C. Its [README](https://gitlab.mpi-sws.org/iris/refinedc/-/blob/2e89846baeaa7f65cbe17e3ae7297a8ed5b4feca/README.md)
and [project description](https://plv.mpi-sws.org/refinedc/) provide the relevant
product baseline.

## What already works, and what the numbers mean

The port contains the Caesium semantics, Iris integration, Lithium rules,
refinement typing, search and tactic implementations, annotated C translation,
and function adequacy. The [typing package](../../CaesiumTyping/README.md) has a
classified inventory for the donor's 34 typing source files and implements
rules for calls, type formers and arrays.
The retained spinlock and paper allocator examples exercise concurrency-related
reasoning. It would be inaccurate to describe this as just a scalar verifier or
to list concurrency as an entirely missing feature.

The [consumer](../../CaesiumConsumer/README.md) is assembled separately from the
logic. Its theorem root contains accepted proofs; expected failures remain
tracked outside that root. The [trust gate](../../../README.md#checks-and-current-limits)
checks builds, theorem axioms and fresh kernel replay. Those checks support the
accepted Lean results, but a green gate does not imply parity across the donor
corpus.

| Population | Recorded outcome | Interpretation |
| --- | --- | --- |
| Upstream's 57 C inputs | 296 theorem-bearing proof files compile: 291 automated, five manual; also 15 trusted and 37 unannotated proof files | A passing source need not prove every body; three sources prove no function. Some side files have additional assumptions. |
| Port's imported donor comparison | 206 of those 296 targets close by the donor route; five more close with additions | Historical port outcome, not a fresh count or an equivalence claim for all assumptions. |
| Five donor sources in the small consumer | 27 ordinary closures, two addition-assisted closures, four stops, out of 33 functions | A concrete, approachable parity target. Ordinary closures include the port of the donor's manual spinlock proof. |
| Separate owned alignment example | One checked proof | Useful additional coverage, outside the donor numerator. |

Sources: [donor baseline](../donor-baseline.md), [port baseline](../../../README.md),
[small consumer outcomes](../../examples-consumer/EXPECTED). The separate libxml2
slice records 18 donor-route closures, two with additions and five stops out of
25; it is not the whole library. The frontend package's `pending-engine` entries
are not consumer failures: that package does not install the consumer engine.
Denominators and proof routes should stay visible in future reporting.

## Highest-value capability improvements

### 1. Make basic pointer and list verification dependable

**Parity gap; highest implementation priority.** The small consumer retains four
failures which upstream closes:

| Witness | Recorded port outcome | Improvement to validate |
| --- | --- | --- |
| `t03_list.c`: `member`, `test` | `unknown tactic` for `set_unfold` | Support the required set/membership reasoning and document the user-facing tactic or its Lean replacement. |
| `pointers.c`: `ptr_id_test` | An address-of plus arithmetic call argument leaves `W.to_expr_list` unreduced; `of_expr` raises an implementation error | Normalize call arguments robustly, including mixed expression forms. |
| `pointers.c`: `ptrs2` | Kernel deterministic timeout | Diagnose proof-term construction and reduction cost; increasing the tactic budget is not evidence of a fix. |
| `t03_list.c`: `reverse`, `rev_append` | Close only with an added `reverse_cons_append` lemma | Make ordinary recursive-list normalization sufficient without source-specific additions. |

The first four failures and the two extra-lemma cases are recorded in
[the example README](../../examples-consumer/README.md#expected-stops) and
[carrier status](../../CaesiumLithiumCarriers/STATUS.md). Inspection of
[`liListRowGuard`](../../CaesiumLithiumCarriers/CaesiumLithiumCarriers/Reduction.lean)
confirms that reverse reduction is restricted to literal lists. The historical
four-times-budget experiment on `ptrs2` is reported there; it was not repeated
for this assessment.

Success means all 33 donor-example targets close without the two port-only
reversal additions, preserving the donor's manual proof category. Also test a
few nearby expression and list shapes so that the improvement generalizes.
Preserve axiom checking and fresh replay of the resulting proofs.

### 2. Make user-defined models and automation extensions routine

**Parity gap and a product requirement.** Upstream explicitly supports custom
typing rules, simplification rules and interactive proofs. Its
[FAQ](https://gitlab.mpi-sws.org/iris/refinedc/-/blob/2e89846baeaa7f65cbe17e3ae7297a8ed5b4feca/FAQ.md)
explains the `SimplBoth`, `SimplAnd` and `SimplImpl` extension points and how to
step through stuck simplification. The port has corresponding logic and hooks,
but a user also encounters restrictions in the surrounding tactic execution:

- [Reduction](../../CaesiumLithiumCarriers/CaesiumLithiumCarriers/Reduction.lean)
  recognizes counterpart definitions and an explicit list of host list
  fixpoints. A user's recursive model does not automatically receive the same
  treatment. The carrier status records tree-model examples affected by this.
- [`NaiveSolver.lean`](../../CaesiumLithiumCarriers/CaesiumLithiumCarriers/NaiveSolver.lean)
  implements a restricted `eauto` core and explicitly refuses other hint heads.
  Recorded quicksort witnesses need permutation reasoning or application of
  quantified hypotheses that this route does not support.
- [Engine status](../../CaesiumLithiumEngine/STATUS.md) records unsupported hint
  forms and extern continuation behavior, and a `normalize_bitfield` goal that
  succeeds at top level but fails inside nested search in `kvm_pte_table`.
  These are distinct issues, not evidence that all search must be replaced.

Provide documented, stable ways to register model simplification, pure-goal
solvers and sound typing extensions. A user should be able to implement a tree
model, a permutation invariant, and a domain-specific rule in an external
package without editing engine tables. Verify extensions through complete C
examples as well as focused Lean obligations.

There is a strategic choice beyond local bug fixes: continue the compatibility
backend or add a Lean-native backend producing proofs for the same typing
judgments. Evaluate that choice on closure rate, authoring effort, diagnostic
quality and kernel cost. Exact Coq search traces are useful diagnostics, not the
product objective. The current engine/carrier freeze remains in force; this
assessment does not authorize a redesign.

### 3. Expand practical C coverage deliberately

**Some parity work, some improvement beyond both implementations.** The CLI
explicitly lacks upstream's warnings about escaped block-local addresses and
nondeterministic expression evaluation order. Restore those analyses or provide
equivalent diagnostics: they help explain difficult C behavior before proof
search starts. [CLI evidence](../../../scripts/refinedc-lean)

There is also a recorded semantic compatibility gap for character-sensitive
constant expressions. Desugaring uses signed `char`, whereas RefinedC's selected
implementation and the port's layout/translation helpers use unsigned `char`.
The acceptance witnesses produce different case labels and array bounds. This
is not a harmless text difference or one of the intentional A1/B1 policies.
The [normalization account](../../AilToCaesium/NORMALISATION.md) identifies the
required upstream implementation-selection support; the
[helper's source](../../AilToCaesium/AilToCaesium/HafniumImpl.lean) documents the split.
Resolve the implementation choice consistently across the frontend pipeline and
validate those witnesses before claiming donor equivalence for this input
class. Until then, make the limitation visible in supported-C documentation.

Do not call every unsupported construct a port regression. The
[acceptance corpus](../../AilToCaesium/tests/acceptance/EXPECTED) records both
frontends rejecting nested assignments, `_Generic`, and C struct bitfields.
Supporting those would broaden both products; the existing logical bitfield
library is not evidence that C bitfield syntax is supported. The same corpus
records intentional port policies for pointer compound subtraction and null
pointer conversion, and a stricter refusal of ambiguous source locations.

Choose new language support from real consumer code and publish a compact
supported-C matrix: accepted syntax, semantic assumptions, verification support
and known diagnostics. Preserve the documented [normalization policies](../../AilToCaesium/NORMALISATION.md)
and [A1/B1 semantics](../../Caesium/CORRESPONDENCE.md); blind agreement with a donor
bug is not progress. [Note, 2026-12-10: "donor" is this record's word for
upstream RefinedC. The cases meant are A1 and B1: A1 adds a side condition
that upstream's own source marks as a TODO, and B1 adds a behaviour where
upstream defines none.]

## User-facing improvements

### 4. Distinguish proof success from verification coverage

**Assurance usability, partly beyond upstream.** Inspection of the CLI's
per-function loop shows that `rc::trust_me` and unannotated functions are
reported but do not make `check` fail. The final success branch permits zero
checked theorems. This behavior is documented in the script and resembles the
upstream treatment of these bodies; it is not a kernel soundness finding.
Nevertheless, a CI job can be green while proving nothing.

An independent primary-checkout run confirmed this on local commit `ab78b202`.
The setup agent temporarily added a C file containing only
`int omitted(void) { return 0; }` to the already built example consumer and
checked it under an 8 GiB memory cap. To reproduce from the repository root,
with that source in place and an optional local cap:

```bash
cap() { if command -v capped >/dev/null 2>&1; then capped "$@"; else "$@"; fi; }
CAPPED_MEM_MAX=8G cap scripts/refinedc-lean check \
  examples-consumer/src/handoff_coverage_probe.c
```

The command exited zero, classified `omitted` as unannotated, and reported zero
checked theorems and one body without a theorem. It emitted no fresh-replay
message. This was a separately executed CLI reproducer, not a proof build run
by this assessment. The corresponding implementation is the
`trusted`/`unannotated` early `continue` branches and final `red = 0` branch in
[the script](../../../scripts/refinedc-lean).

Add a structured coverage report and an explicit project policy for required
functions, trusted bodies and unannotated bodies. A fully verified project mode
should fail when its declared coverage requirement is unmet. Tutorial and
partial-verification workflows can remain explicit choices. Report external
contracts and theorem premises as well: an axiom census alone cannot detect a
weak specification or an omitted function. Validate policy behavior on mixed,
trusted-only, unannotated-only and failing-proof inputs.

### 5. Make the authoring loop explain the problem and preserve the work

**Primarily a quality improvement beyond the common command-line baseline.**
The current command exposes one-file checks, C preprocessing, generation and
cleanup. Side files live beside C files, while generated Lean is copied under a
module hierarchy. Annotation holes, tactics and manual proofs must be Lean
terms, not copied Coq text. The CLI reports per-function outcomes and logs, but
failed proof builds are flattened into `STUCK`, including implementation errors
and resource failures. No structured diagnostics or C-aware editor protocol is
exposed by this command. Lean's existing editor support still applies to the
generated Lean files. [CLI evidence](../../../scripts/refinedc-lean)

Expose stable diagnostic categories for unsupported C, malformed annotations,
unproved obligations, unsupported automation, internal errors and exhausted
resources. Attach the C span, current specification and relevant proof goal.
Explain which side file or extension point the user can edit; generated code
should not become the only convenient place to repair a proof. Provide
machine-readable results before investing in a custom editor interface.

A project check should discover and order dependencies and report all selected
files. The existing example requires generating the spinlock before the paper
example; its shell recipe currently owns that ordering. Incremental checks and
progress reporting would make larger projects much easier to use. A source
annotation change should invalidate the relevant proofs while reusing unaffected
builds; final checked results must retain the required proof audits.

### 6. Teach and package the Lean workflow as its own product

**Parity in documentation, then better onboarding.** Upstream provides an
annotation reference, FAQ, architecture guide, installation instructions and
progressive tutorials. The port has useful setup and correspondence material,
but the CLI refers users to the donor annotation reference while changing the
embedded language. Several package documents still refer to omitted historical
files: for example, the typing README links to `docs/2026-10-20_W5-full.md`,
which is absent from this extraction.

Supply a Lean annotation reference and migration guide, followed by tutorials
for arithmetic, ownership, loops, lists, a manual side proof, custom automation
and concurrency. Distinguish a supported tutorial from a retained failing
regression. Document exported extension APIs and replace absent operational
references with current guidance or explicit historical links.

The existing exact-revision consumer dependency is a strong starting point.
Translation still requires a separate tool checkout with the pinned Cerberus
frontend; importing the Lean library alone does not supply that executable.
Offer a documented installable command or release bundle, with reproducible
frontend provisioning and a tested compatibility policy. Measure onboarding by
having a new user verify and then modify an external example using only the
published instructions, without sibling repositories or internal module edits.

## Measurement, performance and stronger claims

### 7. Make comparative claims reproducible

The [optional donor reports](../DONOR-REPORTS.md) require independently provisioned
Rocq dependencies and built donor theories. They explicitly lack a complete,
validated reconstruction of the historical opam environment. Thus the current
standalone setup alone cannot substantiate a fresh whole-corpus parity claim.

Provide a project-local locked donor environment and one documented comparison
recipe. Report each target by source, function, route, result and assumptions;
keep expected failures visible. Run the pinned comparison at meaningful release
points and a separate current-upstream compatibility check when upstream moves.
These are reports, not additional trust gates. Avoid making expensive driver or
trace comparisons prerequisites for ordinary development.

The engine status records an old `fsm_insert` profile dominated by metaprogram
interpretation and a historical donor speed advantage. The package manifests
currently do not enable `precompileModules`. Precompiling the engine/carriers
is a plausible experiment, not a measured speedup. The CLI also starts separate
Lake builds per proof and fresh replay per checked C source. Benchmark frontend,
elaboration/search, proof size and replay separately, with cold and warm caches,
fixed resource limits and peak memory. Optimize repeated orchestration and
expensive proof terms while retaining a fresh audit of the final aggregate
theorem closure. Do not advertise a speed ratio from the historical profile.

### 8. Provide a usable path from function proofs to application claims

The [adequacy package](../../CaesiumAdequacy/README.md) proves conditional
function-level safety and postconditions over the clone semantics. Users must
still discharge installed-frame, precondition and function-table premises.
Concrete Cerberus driver transfer and the frontend-correctness development are
outside this repository. A proof of a generated function specification is not
automatically a proof about a compiled executable.

First provide a small standalone example that constructs the initial resources,
composes function contracts and exports a readable application theorem. Then,
if executable correspondence is a product goal, expose a versioned optional
bridge to the parent project's refinement development. This is a stronger
integration goal, not an established feature missing only relative to upstream;
the upstream source description also uses a translating frontend and Caesium
embedding. Keep those trust boundaries explicit.

## Recommended sequence and validation

1. **A dependable first project:** close the four small-consumer stops, eliminate
   the two reversal additions, implement explicit coverage policy, and publish
   the Lean authoring guide with the character-sensitive frontend limitation
   visible. Validate all 33 donor-example targets and a fresh external consumer,
   including deliberate proof and coverage failures.
2. **Useful extensibility and scale:** demonstrate user-defined recursive models,
   permutation/quantifier reasoning and sound typing extensions; add structured
   diagnostics and project dependency handling. Use an independent external
   example and hold-out variations, not only the motivating corpus inputs.
3. **Evidence for a better engine and broader product:** reconstruct the donor
   environment, measure the full corpus and stage costs, then choose targeted
   backend improvements. Add wider C support and application adequacy examples
   according to actual consumer needs.

Commands to reproduce the existing comparison inputs, after the documented
independent setup, are:

```bash
# Current small-consumer outcomes, including its explicitly expected failures:
(cd examples-consumer && ./check.sh)

# Broader comparisons require the additional inputs in DONOR-REPORTS.md:
scripts/report.sh --donor --differentials --automation-diagnostics

# Source-only time-boundary check in an upstream clone containing both commits:
git ls-remote https://gitlab.mpi-sws.org/iris/refinedc.git HEAD refs/heads/master
git diff --stat 2e89846baeaa7f65cbe17e3ae7297a8ed5b4feca \
  d057583986651a28047164581f05fbee3a83ed9d
```

Run builds through an available resource cap and budget concurrent jobs. The
broader comparisons were not run for this assessment. No solver change,
resource-budget increase, policy change or new trust gate is proposed as already
approved by this report.
