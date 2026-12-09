# Iris dependency integration

Landed on local main by fast-forward after owner approval. The approved candidate
was `74598f2`. Publication requires separate approval.

[USER] 2026-11-16: integrate the fetched Iris update before continuing feature
development. This prioritizes the dependency bump over the earlier recommendation
to leave it separate from the next parity workstream.

The candidate moves Iris from `9a4ae0df7ea421267d6cbed9496a3845dd14e1e1` to
`8293092f09bd32ec60640f4267e7b7cd98bfe024`, retaining Lean 4.35.0 and the existing
Qq and Batteries pins. No solver, carrier, semantic policy, resource budget or
accepted theorem list changes. The [initial assessment](IRIS-UPDATE-ASSESSMENT.md)
describes the new upstream facilities and the unchanged list-client timeout.

## Integration changes

Iris now precompiles its library. Lake consequently initializes dependency plugins
that activate Batteries' existing tactic linters. Handwritten arithmetic,
atomicity, stepper soundness and spinlock proofs remove redundant sequencing or unused finishing
steps. Negative and callback tests retain their existing checks through the
metaprogram APIs, including `withoutRecover`, where unused callbacks are
intentional. The tagged-union printer uses ordinary sequencing after a constructor with
one field and omits the final `done` after the closing `eauto` carrier.

The automatic function-proof template retains the donor's all-goal sequencing,
fallback stages and error reports. Which stages execute depends on the generated
obligations, so it cannot be specialized just because one successful proof skips
a stage. Under the existing project-reason exception, the generator scopes
`linter.unreachableTactic false` and `linter.unnecessarySeqFocus false` to each
automatic theorem, prints the reason beside it, and explicitly imports the two
linters so the option names work in direct Lean/editor checking too. These two
exceptions also cover inline `rc::tactics` inside that theorem; reusable handwritten
proofs in side modules retain normal lint coverage. Manual forwarding proofs do
not receive the exceptions. Seven donor replay specimens likewise retain their
complete common tail with only a theorem-scoped unreachable-tactic exception.
The replay implementation has no exemption. All other warnings and trust checks
remain enabled.

The working-practices document and printer correspondence table describe that
exception. Generated changes come from the printer, not hand edits. The Iris
README now gives the current pin and independent setup commands.

## Validation

`CAPPED_MEM_MAX=24G scripts/check.sh` passed on code candidate `3dde0f2`
(tree `4855108892f2fe8c7e0e1dcd5ab04c01e64d4acc`) in 510 seconds: all required
package builds, enforcing axiom censuses and six fresh kernel replays passed.
There were no project-code warnings. The 821 distinct warning locations in the
pinned Cerberus/Lem frontend are inherited and remain visible under the existing
working-practices exception. Subsequent changes are the expected diagnostic in
`2e35fd0` and documentation only. Landing adds no further code changes.

- Generated-input drift: all 503 consumer modules match the printer output.
- The full `scripts/report.sh` invocation returned **RED**: the list-client stop
  now reports a direct `whnf` timeout instead of a nested `simp` timeout. All
  other selected reports passed, and all 33 accepted example proofs passed their
  axiom checks and fresh replay. Commit `2e35fd0` updates only that expected
  diagnostic, still requiring `STUCK` at 200,000 heartbeats. Re-running
  `python3 examples-consumer/check-rows.py --compare examples-consumer/EXPECTED
  examples-consumer/.lake/check/observed` against the completed run passed;
  independent review also checked the raw diagnostics and comparison. The full
  report command was not repeated after this expectation-only correction. This
  establishes preserved acceptance coverage, not identical performance or proof
  progress under the two Iris revisions.
- Direct Lean smoke check: the generated theorem elaborates without native plugin
  initialization; two deliberate warnings immediately after it establish that
  both linter options return to their ordinary settings.
- The additional proof/test cleanup files, including the pKVM manual proof and
  replay specimens, pass direct Lean checking with the native plugins initialized
  and no warnings.
- Two distinct independent read-only reviewers (`iris_integration_review` and
  `iris_adoption_review`) each covered `47f3d5e`, `a39e017` and final code
  candidate `3dde0f2`.
  Their code and architecture reviews found no remaining issue. Findings were
  fixed individually: add the missing typing build before its axiom census;
  remove obsolete readout commands and a stale extracted-theorem availability
  claim; correct the tagged-union correspondence description after omitting the
  redundant closing tactic. `iris_adoption_review` also reviewed the one-line
  outcome correction in `2e35fd0` against the raw diagnostics, with no new finding.
  Reviews were independent of the completed trust gate.

Reproduce with the independent setup in SETUP.md, then:

```sh
scripts/check-consumer-input.sh --refresh
scripts/check.sh
scripts/report.sh
```

The example report regenerates its own inputs; after a printer change, regenerate
its six entry sources with `scripts/refinedc-lean check --no-build` and commit
the output before asking the report to verify that it matches the committed tree.
The expected list-client timeout remains a failure in its own proof report and
is checked as an expected outcome by the example report.
