# Roadmap to upstream parity

The target is an idiomatic Lean implementation of RefinedC’s semantics, logic,
typing rules and proof workflow. The public research alpha is an earlier
milestone. The [release punch list](../PUBLIC-ALPHA.md) defines its open work,
and the [architecture and migration design](history/AUTOMATION-DESIGN.md) records
the reasoning behind the longer-term plan.

## Where the port stands

| Capability | Evidence and limits |
| --- | --- |
| Source proofs | A consumer can translate annotated C, supply Lean side modules, and build, replay and audit the generated proofs with Lake (`lake build`, `lake check`); the translator replays nothing. The external tree tutorial exercises all three stages on a recursive model. [Consumer setup](../SETUP.md#your-own-project) · [Tree tutorial](../../examples/tree-model/README.md) |
| Automation | The public assembly combines RefinedC-style rules and ordered search with identified Lean support. The ordered allocator uses Mathlib multisets. Ground-bound normalization closed six arithmetic proofs at their existing budgets. [Consumer assembly](../../RefinedC/README.md) · [Allocator](history/MULTISET-RESULT.md) · [Arithmetic results](history/GROUND-BOUNDS.md) |
| Upstream examples | The counts are in `RefinedCExamples/PROOFS.tsv`, one row for each of upstream's 296 function theorems; the twenty scheduler bodies are in it as stored proofs. Since the layout fixes reviewed as `4572443` those stored proofs replay, but the C frontend refuses the scheduler’s folded sizes. [Scheduler proofs and source status](SCHEDULER-CHARTER.md#checked-scheduler-bodies-and-call-chains) |
| What still stops | The paired feature suite records which source constructs and proof routes succeed on either prover. The historical corpus sweep classifies missing bodies and distinguishes a failed proof from a missing specification or source. [Feature assessment](../../tests/features/COVERAGE.md) · [Dated corpus refresh](history/CORPUS-REFRESH.md) |

## Next delivery sequence

1. **Make the alpha usable and sound on its stated inputs.** Done for the pre-alpha: the annotation and layout
   corrections are integrated and the false plain-`char` theorem is closed (plain `char` is fixed). The earlier
   `--require` option went with the checker script; the translator lists, for each function, whether a theorem is
   stated. The rehearsal from a fresh checkout has run, source refusals are reported, and the comparisons with
   upstream are qualified. What remains open is
   tracked in the [public alpha punch list](../PUBLIC-ALPHA.md).
2. **Advance whole upstream proof families.** The tree and tree-set tutorials
   exercise recursive models, constructor views and reusable side proofs.
   Run the complete generated obligations against the upstream contracts.
   Isolate rough edges with the [feature suite](../../tests/features/README.md)
   and keep authored side proofs visible. Remeasure coverage when promoting a
   family. The independent external tree tutorial establishes an authoring
   pattern, while the upstream tutorial bodies require their own evidence.
3. **Scope changes to automation around composition failures.** The current
   instance boundary separates Lean typeclass search from Lithium rules.
   Two corpus side modules still replace a process-wide hook. Test their
   behavior together and across imports before proposing module-local
   registration. Broader engine and counterpart work requires a reviewed decision.
   [Instance boundary](INSTANCE-BOUNDARY.md) · [Proposed registration and migration design](history/AUTOMATION-DESIGN.md#import-registration-and-migration-semantics)
4. **Extend the supported domain on an explicit route.** Preserve upstream
   defaults and the ratified A1/B1 policies. Any future Cerberus-compat
   features need separate selection, correspondence obligations and evidence.
   Driver certification belongs downstream. The libxml2 workload can expose
   missing general features, and its verification claims have their own
   denominator. [Working practices](../../AGENTS.md) · [Dependency handoff](history/HANDOFF.md)

## Possible extensions raised by the libxml2 client

[USER 2026-11-24] Recorded as candidates, not immediate blockers. They come
from proving one client against an assumed libxml2 contract, which needed one
example-local typing rule and one redundant precondition. Upstream RefinedC
shares both limits. [AGENT 2026-11-24, the libxml2 work] recommends acting on
none of them on the strength of one example: the accessor-body proofs and the
mutation step will show whether the gaps recur.

1. **Subsumption between optional pointers that descends into the pointee.**
   A specification parameter that occurs only inside a type cannot be inferred
   at a call: passing an optional shared pointer to a type indexed by `d1`
   where the callee expects one indexed by `d2 x` gets stuck, because the
   value rule needs the two types syntactically equal and the only `optionalO`
   rule is for places with the same refinement. Upstream's remedy is a
   hand-written rule per indexed type. A general rule reducing
   `optionalO`-to-`optionalO` to “refinements agree and the inner types subsume
   pointwise” would leave each indexed type needing only its one-line
   “indices agree” rule. It will recur for any library with opaque handles
   tied to an owner: DOM nodes, iterators, streams, cursors.
2. **Learn an integer's range when it is read.** An `int<i32>` argument passed
   straight to a callee yields no bound hypothesis; range facts appear only
   from arithmetic and literals. The client carries a redundant precondition
   instead.
3. **Document the owner-indexed handle idiom.** Resources are found by
   address. An accessor that needs the owning resource but takes no argument
   that is the owner's address has to name the owner inside the handle type.
   This is the root of item 1. Changing how resources are found would be
   engine design and is not proposed.

Earlier alternatives, budgets and proof campaigns remain available in the
[historical records](history/README.md). Performance reengineering remains parked.
