# Multiset allocator implementation

Planning against main `8c5a242`, with source inspection at RefinedC
`2e89846baeaa7f65cbe17e3ae7297a8ed5b4feca` and pinned Iris
`9a4ae0df7ea421267d6cbed9496a3845dd14e1e1`. No proof or corpus run was performed
for the initial charter. The coordinated [corpus refresh](CORPUS-REFRESH.md)
supplies the current execution baseline, including a direct specification
failure. That measurement predates the landed Iris update to `8293092f`.

[USER] 2026-11-16: execute the Mathlib version of this increment, beginning with
dependency/import compatibility and mathematical correspondence checks, then
complete the allocator proof. Preserve the existing engine/carrier boundaries;
new machinery or a changed source contract still requires discussion. The
subsequently approved Iris namespace correction is now superseded by the
project-local interface in the [integration report](../MATHLIB-INTEGRATION.md),
which retains the original upstream Iris pin.

## Outcome and architectural fit

Complete the generated `paper_example_2_2/free` theorem with the donor's
multiset-valued, ordered free-list contract. Ship the reusable mathematical
support that makes it work through the existing RefinedC typing rules and proof
decomposition. This is a bounded upstream capability increment, not an allocator
library or a new automation engine.

Use Mathlib's existing `Multiset` as the proposed mathematical foundation, with
an explicit, small RefinedC compatibility module. Both it and Iris's `ListPerm`
use lists quotiented by permutation. Iris already supplies adequate finite-multiset
laws, but that alone does not settle the best library for reusable mathematics.
Mathlib supplies the broader mathematical interface; Iris retains its role in
separation logic. Neither a new quotient nor a set/list substitute is appropriate.

First test Mathlib `v4.35.0` with the current proof stack. Its published toolchain,
Batteries and Qq pins match this repository's. Use ordinary Lake dependencies and
narrow module imports; assess import/instance compatibility and build cost before
expanding the proof. Do not replace Iris collection instances globally. In
particular, Mathlib's `+` adds occurrence counts, `∪` takes their maximum, and
`≤` compares counts; Mathlib's `⊆` compares membership only. Preserve the
donor operations by explicit correspondence, not by matching notation alone.

The historical [baseline](../donor-baseline.md) says no carrier exists. That premise
is stale: the [Lean C source](../../AilToCaesium/examples-lean/examples/paper_example_2_2.c)
now uses Mathlib, and its generated specification builds. The complete proof now closes through the normal source annotation;
[MULTISET-RESULT](../MULTISET-RESULT.md) tracks integration and acceptance. The
[integration report](../MATHLIB-INTEGRATION.md) records the preceding failures and
bounded experiments. A broad
port of Rocq's `multiset_solver` is not justified by a missing identifier.

## Contract that must survive

Review the source, [donor spec](../../AilToCaesium/oracle/examples/paper_example_2_2/generated_spec.v)
and [donor proof](../../AilToCaesium/oracle/examples/paper_example_2_2/generated_proof_free.v)
together. Preserve all of the following:

- The refinement is a finite multiset of natural chunk sizes. Empty means null;
  a nonempty node decomposes as one occurrence of its size plus its tail.
  Additive union sums multiplicities; maximum-count union is different.
- Every tail size is at least the current size. This ordered-tail property is
  part of recursive `chunks_t`, not a consequence of multiset equality alone.
- `free` takes exclusive ownership of the list cell and the new uninitialized
  block, preserves the existing size/layout coercion and minimum-header-size
  precondition, and returns the list with **exactly one** extra occurrence of
  the inserted size. It does not deallocate memory or prove general `malloc`.
- The loop maintains ownership of the current tail and a wand rebuilding the
  whole list after insertion. Preserve both the wand and all padding/layout,
  integer and pointer obligations; do not replace them with pure list facts.
- Preserve C bodies, control flow, invariants and A1/B1 policies. Lean syntax
  and proof terms may change; stronger preconditions or weaker postconditions
  are outside this scope.

## Proposed implementation sequence

1. **Connect the existing mathematics.** Add a small, explicitly imported
   compatibility module under `CaesiumLithium`, where donor-facing mathematical
   support already enters Typing. Propose `CaesiumLithium.Multiset` as its home;
   it depends on Mathlib, not Consumer or the native assembly. Declare Mathlib
   in this package's Lake configuration and propagate its resolved dependency
   manifest through the dependent packages. Use a donor-facing alias only where
   helpful, and translate annotation operations to their precise Mathlib meaning.
   Lean notation may differ from Rocq notation. Keep namespace/instance selection
   deliberate and preserve the required `DecidableEq` assumptions. Do not
   duplicate library laws. Keep Iris unmodified; project-owned forwarding
   lemmas isolate the two colliding list interfaces.
2. **Prove the whole witness.** Import that module through a source-owned side
   module or existing explicit import route. Replace the untranslated
   `liAllGoals multiset_solver` payload with Lean proof steps using count
   extensionality, existing membership/union laws, and ordinary arithmetic.
   Finish the generated `type_free`, not just spec elaboration or its first
   moved failure. Add reusable missing transport/order lemmas only as the
   complete proof demonstrates need. Keep allocator-specific reasoning beside
   its source; general laws belong in the library. Distinguish donor-facing
   compatibility/ported support from new Lean lemmas in modules and provenance;
   use the existing `_extra`/`_addition` convention for source side files.
3. **Package the result.** Regenerate the committed Consumer code/spec/proof
   inputs from the C annotations and side support. Add the successful theorem
   to existing accepted roots and update the source's current status, stale
   carrier commentary and short usage/correspondence account. Generated files
   are outputs, never the primary edit location.

A short named tactic combining existing proved lemmas is optional only if the
completed witness exposes repetition worth sharing. Prefer explicit theorem
application first. No search callback, provider profile, global hook mutation,
reifier or parallel partial solver is in this scope. A new inference mechanism
would need a separate proposal; a renamed failure is not progress acceptance.

## Acceptance and validation

The deliverable is one completed donor theorem plus a reusable library, not a
new count of successful source commands.

- Regenerate from the annotated source, build the complete `type_free`, and
  inspect its elaborated statement against the donor counterpart. The original
  two generated C definitions, `copy_alloc_id` and `free`, remain
  code-comparison inputs; do not claim two allocator proofs. The target is the
  single intended allocator theorem; `copy_alloc_id` takes the donor's inlined
  proof route.
- Exercise empty, equal-size and strictly ordered insertion branches. The
  generic theorem covers duplicate sizes; add a small count-level witness
  showing `{n} ⊎ {n}` has multiplicity two and differs from `{n}`. A deliberately
  changed insertion postcondition that loses or duplicates an occurrence must
  fail. The ordered-tail invariant must still be present in the accepted spec.
- Document count interpretation of the donor operations and prove any required
  Lean transport property. This is reviewed correspondence with stdpp, not a
  cross-kernel equivalence theorem. Quotient use may rely only on the standard
  allowed axioms.
- An independently named consumer imports the library and regenerates the
  same complete proof without filename/namespace-specific tactic behavior.
  Removing the support import fails explicitly. Reuse the existing consumer
  fixture pattern; no new test framework or gate is needed.
- At the landing claim, run the existing `scripts/check.sh` trust gate after
  adding the headline theorem to its accepted roots: package builds, axiom
  audit and fresh kernel replay. Run source/regeneration and corpus reports as
  speedbumps, disposition drift, and report timeouts/cap kills as failures.

Useful existing reproduction entry points are
`scripts/check-consumer-input.sh --refresh examples/paper_example_2_2.c`,
the public `scripts/refinedc-lean check` path, and
`scripts/check-ail-to-caesium-lean.sh -c paper_example_2_2` for its printer/corpus
report. Printer status alone is not a Consumer proof result. Run builds through
the documented cap and preserve declaration budgets.

## Dependencies, uncertainty and approval boundary

No registration migration, solver rewrite or newly implemented carrier is a
prerequisite.
The existing spinlock import/context and recursive-type generation must remain
valid even though this body does not use locking. The initial corpus refresh
rejected the specification before the body could run. The Mathlib checkpoint
now builds that specification and measures the first-block instance-search loop
and second-block timeout; see [the integration report](../MATHLIB-INTEGRATION.md).
The subsequent [authorized diagnostic](../ALLOCATOR-DIAGNOSTIC.md) reaches all six
residual pure goals and closes the complete scratch theorem at 300,000 and
400,000 heartbeats. The subsequently approved production recipe uses 400,000 heartbeats on this
declaration; the [result report](../MULTISET-RESULT.md) tracks the remaining acceptance work. An unexpected typing,
recursive-type or ownership failure is a real finding to diagnose before expanding
the scope.

The authorized work is the Mathlib integration, ordinary library/annotation/proof
work, source regeneration and focused validation under the frozen engine/carrier
interfaces. No engine/carrier exception is granted. Stop for owner discussion
if completing the contract requires new machinery, a semantic/interface change,
a different invariant, a further dependency repin or performance work beyond a narrow
durable correction. Scheduler work is independent; this mathematical result
survives future changes to how automation is registered or executed.
