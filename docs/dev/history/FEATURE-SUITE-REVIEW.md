# Feature-suite review dispositions

Independent reviewers examined the initial taxonomy, checkpoint `a172471`, and
checkpoint `1ff106b`. Their scope was unrestricted. These are conclusions and
reproduction pointers; generated outputs and review scratch data are disposable.

## Initial taxonomy review

| Finding | Disposition |
| --- | --- |
| Ownership, initialization and annotation interfaces were underspecified. | Added ownership-mode polymorphism, sharing, initialization/weakening, byte splitting/merging, dependent optionals, structure parameters/existentials and annotation examples. `&frac` uses `Own`/`Shr`, not a numeric fraction. |
| Successful compilation can conceal a weakened annotation. | Required generated-contract review; raw outcomes never automatically become support claims. Malformed annotations are separate controls. |
| Broad source-form names hide different frontend behavior. | Split compound literals, assignment expressions, atomic address forms, aggregate passing and initialization variants. |
| Compare-exchange appears to ignore the failure-order argument. | Added sequentially consistent and relaxed-failure sentinels, including matching and mismatching expected values. Record translation inspection separately from proof outcomes. |
| Contracts must expose the named behavior; safety is not termination. | Symbolic array updates preserve other elements, pointer contracts preserve location/mode, model updates preserve contents, and callbacks establish caller postconditions. No termination claim is made. |
| Private upstream copies need provenance and actual assumption inspection. | The runner records source hashes, revisions, tool versions and invocation/limits; uses fresh body compilation, axiom inspection and kernel replay. Upstream reconstruction limits remain explicit. |
| Avoid a second gating framework. | One inventory and a diagnostic runner; no repository-wide gate or exhaustive cross-product of cases was added. |

## Checkpoint review: `a172471`

| Finding | Disposition |
| --- | --- |
| Timeout could leave a prover child running. | Each attempt owns a process group; timeout kills that group and reaps the wrapper. A capped parent/child experiment confirmed that the delayed child write did not occur. |
| Two preprocessor directives and the deallocator witness were malformed. | Corrected directive placement; renamed the witness `free_owned`, retaining the external `free` call. Reran the affected sources. |
| Missing positive theorems and unexpectedly proved controls were not flagged. | Added explicit findings for both, alongside raw phase outcomes. |
| Alphabetical side-module order breaks manual proofs. | Resolve local import dependencies before compilation; the manual example imports the generated specification through the normal interface. |
| Several witnesses did not observe the full operation. | Added/strengthened increment effects and CAS observations; distinguish immovable pointer reads from copying. The single-type `unfold_order` case is explicitly an acceptance example. |
| Multiplication by eight was incorrectly called noninjective. | Renamed it `witnesses.arithmetic_witness`; it tests inference through arithmetic, not mathematical noninjectivity. |
| Important interfaces had no examples. | Added callbacks, recursive trees, tagged unions, side lemmas/instances, manual proofs, abstract instantiation, arrays in loops, lock resource transfer, thread contracts and tagged-pointer provenance. |
| Provenance and stale result handling were inadequate. | Record provenance at run start; replace the prior result with an explicitly incomplete report before execution. |

## Fresh review: `1ff106b`

| Finding | Disposition |
| --- | --- |
| Resource exhaustion or another compiler failure could appear to validate a negative control. | Distinguish resource/internal failures. Every negative control keeps `control_review: required`; rejection counts as validated only after inspecting the relevant obligation. |
| Upstream warnings do not always contain the word “warning.” | Recognize ignored/invalid annotations, ignored attributes and nondeterminism diagnostics, retaining continuation lines. Logs remain available for complete inspection. |
| Removed authored inputs could survive in staging. | Replace each staged source tree before copying. Rocq side modules are copied from that snapshot, not from live authored inputs. |
| Composed extensions expressed definitionally identical obligations. | Use distinct named arithmetic predicates and separate registrations. The composed example proves; omitting either registration leaves that predicate open in both backends. Lean uses the existing `li_instance` registration interface. The named-lemma route and explicit-tactic route also have matching omission cases: both backends stop at `marked n` without its lemma and at the existential witness without its tactic. |
| Break/continue did not affect the observed result. | Break exits while the condition still holds; continue skips a wrong return value. Dropping either transfer changes the safety/result argument. |
| Exchange/fetch-add checked only the old value. | Contracts now observe both the old value and a subsequent atomic read. |
| Rocq axioms were collected without a finding. | Classify closed assumption output separately; any non-closed result produces an explicit assumption-review finding. Kernel replay is not presented as an axiom policy. |
| Several taxonomy edges remained absent. | Added weak CAS with matching values, a relaxed-order failure path, negative denominator/remainder variants, global arrays, separate provider/client sources, defined unspecified call order and a model-bearing callback. Relative unfolding-priority behavior remains unmeasured; renamed support tests moving a module with consistent names, not an import-alias feature. |

These reviews did not authorize engine, counterpart, semantic-policy or dependency
changes. The branch changes examples, their measurement and documentation only.

## Final candidate review: `a6ccb71` and `18d2f34`

The reviewer reconciled all 251 inventory outcomes against the completed full
and follow-up measurements, including the category counts, theorem totals and
reported assumptions. The review did not independently rebuild the suite.

| Finding | Disposition |
| --- | --- |
| The tree-preservation wording exceeds a size-only model's contract. | Narrowed the source comment, inventory and assessment to ownership at the original pointer slot and preservation of total node count. Shape, child identities and the original subtree partition are not specified. |
| An unmatched repeated selector is silently ignored if another selector matches. | Validate each requested selector before measurement. Checked mixed valid/invalid selectors, an invalid selector alone, exact/family selection, overlapping selectors and the full listing without starting provers. |

The reviewer checked the dispositions at `4a56686`, independently exercised the
selector cases, and reported no remaining actionable findings. The documented
coverage limits remain; this follow-up did not rebuild the proofs.

## Fresh upstream and workflow review: `92589f4`

A new independent reviewer compared the suite directly with upstream's
annotation interfaces, tutorials and libraries. The six findings and individual
dispositions are in [FEATURE-SUITE-UPSTREAM-REVIEW.md](FEATURE-SUITE-UPSTREAM-REVIEW.md). One confirmed manual
namespace defect is now a permanent paired regression. That review also found missing ownership reconstruction, existential-guiding
rules, custom typing macros, symbolic bitfields and a masked array-field witness.
The following expansion addresses those coverage findings.

## Workflow expansion review: `31597f2`

An independent reviewer examined the immutable candidate, upstream definitions
and generated diagnostics with unrestricted scope. It requested four changes:

| Finding | Disposition |
| --- | --- |
| Macro omission imports the positive case's generated namespace. | Added a case-local macro definition and measured the omission alone at `3b4873c`; both backends reach the missing-rule obligation. No shared generated output is needed. |
| Compact protected-write and debug bodies fail before their intended workflows. | Retained both compact frontend regressions and added multiline forms. Both backends prove the multiline write and print the intentional stopped proof state. |
| Mixed raw/integer bitfield operands mask descriptor reconstruction. | Retained that failure and added modeled operands. The wider-mask variant reaches an unresolved final equality; the field-aligned variant proves reconstruction and neighbor preservation on both backends. |
| Isolated symbolic field examples omit the builtin declarations. | Included `refinedc.h` and reran both; extraction and preparation prove with the existing upstream/ported proof route. The initial fixture errors are not support findings. |

The reviewer found the added ownership, model, mathematical and macro rules
consistent with RefinedC's architecture and found no further major missing
reasoning family. Relative unfolding priorities, flexible-array tails and
immovability enforcement remain narrower disclosed limits. The review did not
perform an independent build; final measured conclusions and disposition checks
are assessed in the closing review.

The closing review of `fd255f4` reconciled all 33 additions with the completed
reports and checked the four dispositions. Two documentation points were
corrected during closing review: the inventory has 27 source families, and
the debugging locations use
preprocessed coordinates rather than authored-source lines. Both are corrected
in the assessment. The latter was confirmed in the generated `LocationInfo`
and the translator's `rawLine` convention; `debug_stop` remains the minimal
permanent witness. Its proof-state output is not claimed as accurate source
navigation. Direct axiom inspection of the model's `leftmost_iff` theorem also
reported no axioms; its module had already passed the body audit's replay.

After checking `97ff098`, the reviewer reported no remaining substantive
findings. Its final attribution correction is reflected above: the directory
count was found by the author and independently confirmed by the reviewer.
No further major coverage or architecture issue remained; the narrower limits
and failed proof routes stay explicit. This review did not independently
rebuild the proofs.
