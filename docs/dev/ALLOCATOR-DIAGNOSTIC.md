# Allocator proof: diagnostic budget experiment

Investigated at `39541d4` on `feature/multiset-mathlib`, after the Iris namespace
and Mathlib instance-wrapper corrections. The dependency pins, source contract
and original obstruction are described in [MATHLIB-INTEGRATION](MATHLIB-INTEGRATION.md).

[USER] 2026-11-16: authorize increased heartbeat limits for this diagnostic
campaign only. This does not change production limits or grant a standing
exception for later work.

The owner subsequently approved the production recipe and template lint exception;
see [MULTISET-RESULT](MULTISET-RESULT.md). The experiment below remains a record
of the diagnostic, including its unsuppressed warnings.

## Result and recommendation

The complete allocator theorem closes in a scratch copy at both 300,000 and
400,000 heartbeats, using the existing typing engine and a short composition of
Mathlib lemmas and Lean tactics. At 400,000, `#print axioms` reports only
`propext`, `Classical.choice` and `Quot.sound`; `leanchecker --fresh` passes for
the complete proof module and its import closure. Its statement is the original
`typed_function impl_free type_of_free`, with only the existing `TypeG` parameter.
The C body, specification and loop invariant are unchanged.

This example now provides evidence for finishing the ordinary mathematical
annotation port with a measured per-function budget. It does not justify a
performance campaign or engine redesign to complete this allocator. It also does
not establish performance suitability for other examples or future libraries.

**Recommendation:** seek separate approval for a production recipe of 400,000
heartbeats on this theorem, with headroom over the observed 300,000 success.
Then put the annotation below into the source, resolve the generated-template
linter finding, and complete the charter's regeneration, duplicate/wrong-count
controls, independent consumer, theorem-root promotion and pre-landing checks.
No production budget or accepted theorem root changed in this campaign.

## What was missing

At 400,000 heartbeats, the existing ownership automation completes and leaves
six pure goals:

- Two ordered-tail obligations: insertion before a larger/equal head preserves
  the lower bound on the whole tail; traversal past a smaller head preserves
  that head's bound after insertion into its tail.
- Three nonemptiness obligations: adding a singleton leaves a nonempty multiset,
  including the null-tail branch.
- One rearrangement: `{n} + ({h} + tail) = {h} + ({n} + tail)`.

The successful annotation is:

```lean
liAllGoals (first
  | exact Multiset.cons_ne_zero
  | exact Multiset.cons_swap _ _ _
  | (simp_all only [Multiset.singleton_add, Multiset.mem_cons]; grind only))
```

The first two arms are direct library proofs. The last turns membership in a
singleton-plus-tail into the two ordinary cases; `grind only` uses the local
ordering hypotheses and arithmetic. There is no new solver, hook, registration,
helper theorem or function-specific metaprogram. The diagnostic inserts this at
the printer's existing `rc::tactics` position after its standard side-condition
processing. This is a Lean annotation composition, not a port of the Rocq
`multiset_solver` implementation.

## Measurements and limitation

The following runs use the **same** completed proof script; only its
declaration-scoped heartbeat limit changes. Each ran under an 8 GiB process cap.
Wall times are observations on this machine, not a benchmark contract.

| Heartbeats | Outcome | Wall time | Peak process RSS |
| ---: | --- | ---: | ---: |
| 200,000 | Failure: second-block timeout before the annotation | 20.50 s | 2,513,768 KiB |
| 300,000 | Complete theorem elaborates | 23.00 s | 2,603,256 KiB |
| 400,000 | Complete theorem elaborates; axioms and fresh replay pass | 22.13 s | 2,611,692 KiB |

Both successful compilations emit **16 warnings** from Mathlib's
`linter.unusedTactic`: fallback/reporting steps in the generic generated template
do nothing for this now-closed example. The warning-producing sites are the
template, not the new annotation. These are findings, and the diagnostic is not
a warning-free landing candidate. Nothing is suppressed in these runs.

The printer already documents declaration-scoped exceptions for
`linter.unreachableTactic` and `linter.unnecessarySeqFocus`, because it preserves
upstream's generic conditional fallback stages. The proposed correction is to
cover Mathlib's corresponding check under that same narrow rationale, register
its option through the explicit linter-import module, and update the printer
contract and working-practices exception together. This is a proposal for the
implementation increment, not an unrecorded policy change in this diagnostic.

## Reproduction

After the feature worktree's ordinary setup/build, run from its root. This
reconstructs scratch evidence from the committed generated proof; it does not
edit generated production files. Set `budget` to 200000 or 300000 for the controls.

```sh
python3 - <<'PY'
from pathlib import Path
budget = 400000
root = Path('.tmp/allocator-diagnostic')
root.mkdir(parents=True, exist_ok=True)
src = Path('RefinedCExamples/examples/paper_example_2_2/generated_proof_free.lean').read_text()
theorem = '  omit [GlobalG GF] [LockG GF] in\n  theorem type_free'
tail = '    liAllGoals print_sidecondition_goal "free"'
assert src.count(theorem) == src.count(tail) == 1
src = src.replace(theorem, f'  set_option maxHeartbeats {budget} in\n' + theorem)
annotation = '    liAllGoals (first | exact Multiset.cons_ne_zero | exact Multiset.cons_swap _ _ _ | (simp_all only [Multiset.singleton_add, Multiset.mem_cons]; grind only))'
src = src.replace(tail, annotation + '\n' + tail)
src += '\n#print axioms RefinedCExamples.examples.paper_example_2_2.generated_proof_free.type_free\n'
(root / 'AllocatorDiagnostic.lean').write_text(src)
PY
lake env lean -R .tmp/allocator-diagnostic \
  -o ../.tmp/allocator-diagnostic/AllocatorDiagnostic.olean \
  ../.tmp/allocator-diagnostic/AllocatorDiagnostic.lean
lake env bash -c \
  'export LEAN_PATH="$PWD/../.tmp/allocator-diagnostic:$LEAN_PATH"; leanchecker --fresh AllocatorDiagnostic'
```

Define `cap` as in the setup instructions, or use plain commands on an ordinary
machine. For timing, prefix the Lean invocation with `/usr/bin/time`; its output
and all scratch proofs/logs are reconstructible and are not committed.

## Independent review

An independent reviewer reconstructed the documented 400,000-heartbeat proof
in a separate worktree, inspected its exact type and axioms, and passed fresh
kernel replay under an 8 GiB cap. The reviewer also reproduced all 16 warnings
and confirmed that their sites belong to the unchanged generic template. The
review did not independently repeat the 300,000 case or timing measurements.

No blocking findings remained. The review supports the proposed bounded
implementation increment, subject to owner approval of the production budget
and declaration-scoped lint exception. The charter's remaining acceptance work
is still required; this diagnostic does not authorize landing or publication.
