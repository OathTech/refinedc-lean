# Upstream parity: Lean corpus refresh

This November 14, 2026 sweep used `8c5a242`, Lean 4.35.0 and the committed
dependency pins. It reconciled generated Lean proofs against the RefinedC
comparison pin `2e89846baeaa7f65cbe17e3ae7297a8ed5b4feca`. Subsequent
theorem promotions and source regressions are summarized in the
[release roadmap](../AUTOMATION-ROADMAP.md#next-delivery-sequence).

## Comparison population

The pinned native Makefile's 57 C input paths match the 57 committed oracle
source paths exactly. The oracle contains 296 theorem-bearing proof files:
291 automatic and five manual. Its other 52 proof files contain no theorem:
15 trusted and 37 unannotated/skipped. These categories are unchanged by the
Lean measurement; a successful source command does not turn them into proofs.

At the measured revision Consumer input represented 54 of those sources, with 275 intended
theorem counterparts and 25 files without theorems. The 21 absent intended
counterparts are the scheduler's twenty and the Lithium tutorial's one manual
proof. The third absent source is the page allocator, whose donor body files
carry no theorems. Its admitted side definitions still require substantive
treatment for source parity. The separate adequacy and Lithium theory groups
also remain release obligations; this function sweep does not establish their
parity. The four C files outside the donor Makefile retain their documented
harness/no-proof classification in [the historical baseline](../donor-baseline.md).

Libxml2, the small consumer's separately owned alignment theorem, and the
Consumer's three local demonstration/negative-control proofs are outside the
296. The sweep includes the last three as controls; its raw aggregate is not
the upstream numerator. Its raw `trusted` bucket also combines all files without
theorems; the oracle categories above retain the trusted/unannotated distinction.

## Fresh outcomes

**At `8c5a242`, 220 of the 296 intended upstream body theorems elaborated.** The following rows partition the whole denominator:

| Outcome | Automatic | Donor-manual | Total |
| --- | ---: | ---: | ---: |
| Successful, no retained per-function addition | 215 | 2 | 217 |
| Successful, retains per-function addition | 2 | 1 | 3 |
| Proof attempted and failed | 53 | 1 | 54 |
| Blocked by rejected specification | 1 | 0 | 1 |
| No Lean counterpart at that revision | 20 | 1 | 21 |
| **Total** | **291** | **5** | **296** |

All 216 upstream body theorems already in the accepted roots passed. Four more
unchanged generated proofs passed outside those roots at the time:

- `examples/reverse/test`;
- `examples/tests/test1` and `examples/tests/test_bits`;
- `tutorial/VerifyThis/t04_loops/reverse_2`.

The refresh changes no build target or accepted root. Promote these four only
in an approved implementation candidate after regeneration/source checks and
normal landing validation. All four also passed explicit axiom checks and fresh
kernel replay of their combined import closure in temporary audit modules.
The two local positive controls passed; the deliberate
negative control failed as intended. No wall-clock timeout, cap kill, process
failure or unclassified first error occurred in the completed sweep.

The extraction baseline at `4488122` imported 211 upstream body theorems
(historically 206 without local additions plus five with them). Every one still
passes. The nine further successes are the four discoveries above and the five
already landed closures: `ptrs2`, `ptr_id_test`, `kvm_pte_table`, tutorial
`quicksort`, and list `member`. Two previously local tutorial reversal additions
have become shared Lean support, explaining the provenance change from five
retained additions to three. These are identity-reconciled gains; no historical
percentage is blindly added to a current count.

There are **76 open obligations**: 55 represented failures and 21 absent
counterparts. The 54 proof failures group by their observed first stop as follows:

| Observed first stop | Count | Representative scope |
| --- | ---: | --- |
| Untranslated tactic syntax/name | 17 | Binary search, reverse membership, tree/set annotations, challenge1 and mpool holes |
| Heartbeat limit / recursion-depth limit | 10 / 3 | Various allocator, map, page-table and list clients; causes not re-diagnosed here |
| Ground arithmetic bounds | 6 | `tag`, `tag_of`, `BIT`, `FIELD_GET`, `FIELD_PREP`, `GENMASK` |
| Folded model/record expressions and rewrite transparency | 10 | Five tree operations, two page-table projections, three allocation proofs |
| Ownership subsumption | 2 | `slab_alloc`, `fsm_init` |
| Implementation/reification boundaries | 2 | `key_index` unknown free variable; tree-set `tree_max` nondependent-let refusal |
| Limited compatibility `eauto` | 1 | Array quicksort `qsort` |
| Universe restriction | 1 | `test_fn_params` |
| Missing side lemma / manual proof | 1 / 1 | Tree `sremove`; `hyp_spin_lock` |

These are first-error groups, not a claim that one repair closes every member.
In particular, an unported tactic may hide a later proof failure, and a
resource stop does not identify an architectural defect. The existing sweep's
class labels supply the grouping; its old obligation descriptions are not new
diagnoses. The specification failure is the multiset allocator, discussed below.

## Findings used to scope the multiset and scheduler work

- **Multisets:** the generated specification at `8c5a242` failed directly on the
  `{[+n+]}` singleton syntax and the unresolved `gmultiset` name. A separate
  direct check reproduced those errors in under one second with an 8 GiB cap.
  Later diagnostics contain recovery `sorryAx` and undefined generated names;
  this is a rejected elaboration, not an accepted proof or a missing-artifact
  success. Pinned Iris already supplies the finite-multiset carrier and laws.
  The [charter](MULTISET-CHARTER.md) therefore starts with integration and requires
  the complete ordered free-list proof.
- **Scheduler:** all twenty intended counterparts were absent, rather than
  twenty measured Lean proof failures. Existing explicit function context and
  instantiation paths are present, but recursive-type parameter propagation is
  unestablished. The first executable step in the [charter](../SCHEDULER-CHARTER.md)
  tests a recursive model, a proof-only property and a call before expanding the
  port. Any required interface change needs its own scoped approval.
- **Remaining proof families:** classify fresh failures by their actual first
  error. Historical diagnoses remain evidence to investigate, not proof that
  every failure still has its old cause. A timeout is not a diagnosed semantic,
  solver or search defect. No budget ladder or repair is part of this refresh.

The roadmap at that point put the multiset capability and
bounded consumer-result work next, followed by scheduler witnesses and separate
registration composition work. Ordinary model work does not depend on a search
rewrite. Frontend implementation consistency remains a release dependency;
performance implementation stays parked.

## Method and reproduction

The fresh runs use the checked-in generated proof files unchanged, not newly
translated C. The 126 scheduled direct corpus imports (specifications and side
modules) were rebuilt successfully after the Consumer assembly. The remaining
direct import is the unscheduled multiset specification, tested separately as
described above. Each proof is then run by the existing `consumer-sweep.py`
through `lake env lean -DautoImplicit=false`, with the source's existing
heartbeat/recursion options, an 8 GiB process cap and the script's unchanged
900-second process timeout. Exit zero with an empty proof log is the script's
successful outcome; warnings and errors do not count as success.

The completed run is partitioned over four private worktrees with identical
code and dependency pins, each running one sequential subset. The combined
cap is 32 GiB. An initial sequential run was intentionally stopped to change
scheduling; its partial results are excluded. No process from another agent
was stopped. The partition changes elapsed time, not theorem options or the
comparison population. Reproduction can use one sequential worktree instead.

After the documented [private dependency setup](../../SETUP.md), run from the
repository root at the measured revision `8c5a242`:

```bash
source scripts/env.sh
CAPPED_MEM_MAX=8G scripts/caesium-consumer-lake.sh build +CaesiumConsumer
CAPPED_MEM_MAX=12G python3 - <<'PY'
from pathlib import Path
import re, subprocess
package = Path('CaesiumConsumer')
imports = set()
for proof in (package / 'refinedc_lean').rglob('generated_proof_*.lean'):
    if '/libxml2/' in str(proof):
        continue
    text = proof.read_text()
    if re.search(r'^\s*theorem ', text, re.M):
        imports.update(re.findall(r'^import (refinedc_lean\.[\w.]+)', text, re.M))
imports.remove('refinedc_lean.examples.paper_example_2_2.generated_spec')
subprocess.run(['scripts/caesium-consumer-lake.sh', 'build',
                *['+' + name for name in sorted(imports)]], check=True)
PY
CAPPED_MEM_MAX=8G python3 scripts/consumer-sweep.py --out .tmp/parity-refresh
```

Reproduce the specification failure separately; this command is expected to
fail and must not be presented as a passing check:

```bash
CAPPED_MEM_MAX=8G scripts/caesium-consumer-lake.sh env lean -DautoImplicit=false \
  refinedc_lean/examples/paper_example_2_2/generated_spec.lean
```

Join `harvest.tsv` module paths to the oracle's `generated_proof_*.v` paths
containing `Lemma type_`, replacing `refinedc_lean/` and the extension. Keep the
21 absent counterparts explicit. Identify the five donor-manual routes from
their `Proof. refine` wrappers. Addition-assisted provenance requires inspecting
the source annotations and side proof, not merely counting imported modules.
The three routes still carrying explicit per-function additions are `examples/reverse/reverse`,
`examples/mutable_map/fsm_slot_for_key` and `linux/pkvm/spinlock/hyp_spin_unlock`.
The two tutorial reversals now use shared Lean support and retain no local
addition. This is conservative source/proof provenance: the refresh performs
no ablation to establish whether each retained addition is still necessary.
This categorization does not assert identical Rocq automation.

No fresh Rocq execution, C regeneration, source/specification differential,
libxml2 census, or performance experiment is claimed. The native donor source
was inspected read-only at its exact pin; the older donor execution results
remain historical. The local build launcher initially failed before Lean
started because Codex's sandbox blocked its user-bus access. The approved local
rerun retained the memory cap; no global configuration or cap bypass was used.

An independent reviewer reran the existing Consumer axiom census and fresh
kernel replay in a separate worktree. Both passed: all audited declarations
use only `propext`, `Classical.choice` and `Quot.sound`, and replay of
`CaesiumConsumer.Theorems` exited zero without diagnostics. These checks cover
the existing accepted root and its import closure (including its libxml2 and
helper declarations); their declaration counts are not corpus body counts.
This is focused Consumer trust validation, not a rerun of the complete
repository `scripts/check.sh` gate or of the C frontend.

```bash
CAPPED_MEM_MAX=8G scripts/caesium-consumer-lake.sh env lean \
  ../scripts/check-consumer-axioms.lean
CAPPED_MEM_MAX=8G scripts/caesium-consumer-lake.sh env leanchecker --fresh \
  CaesiumConsumer.Theorems
```

The four discovered proofs were copied unchanged into temporary modules, with
only `#print axioms` appended; all four report exactly the standard trio. Their
combined `FreshRoots` import closure passed `leanchecker --fresh` with no
diagnostics. These are separately validated discoveries, still outside the
accepted build roots. Reproduce without editing the source or Lake targets:

```bash
CAPPED_MEM_MAX=8G python3 - <<'PY'
from pathlib import Path
import subprocess
out = Path('.tmp/parity-refresh/audit')
out.mkdir(parents=True, exist_ok=True)
targets = [('examples/reverse', 'test'), ('examples/tests', 'test1'),
           ('examples/tests', 'test_bits'),
           ('tutorial/VerifyThis/t04_loops', 'reverse_2')]
wrapper = ['scripts/caesium-consumer-lake.sh', 'env']
for i, (directory, function) in enumerate(targets):
    relative = f'refinedc_lean/{directory}/generated_proof_{function}'
    text = Path(f'CaesiumConsumer/{relative}.lean').read_text()
    theorem = relative.replace('/', '.') + f'.type_{function}'
    (out / f'Fresh{i}.lean').write_text(text + f'\n#print axioms {theorem}\n')
    subprocess.run(wrapper + ['lean', '-DautoImplicit=false', '-R', '../' + str(out),
        '-o', f'../{out}/Fresh{i}.olean', f'../{out}/Fresh{i}.lean'], check=True)
(out / 'FreshRoots.lean').write_text(''.join(f'import Fresh{i}\n' for i in range(4)))
subprocess.run(wrapper + ['bash', '-c',
    'export LEAN_PATH="$PWD/../.tmp/parity-refresh/audit:$LEAN_PATH"; '
    'lean -R ../.tmp/parity-refresh/audit '
    '-o ../.tmp/parity-refresh/audit/FreshRoots.olean '
    '../.tmp/parity-refresh/audit/FreshRoots.lean && '
    'leanchecker --fresh FreshRoots'], check=True)
PY
```

Temporary harvests, logs and worktree caches are reproducible outputs. Keep
these conclusions and commands; do not commit the dumps.

## Independent review and disposition

Two independent reviewers examined both charters against the source, pinned
Iris mathematics, annotation generator and trust scripts, with unrestricted
scope. Findings so far:

- **A1 (also identified by B), fixed:** `scheduler_interface` is now described
  as the proposed explicit Lean replacement for donor `axioms.v`, followed by
  ports of the actual six donor libraries.
- **B1, fixed:** the scheduler workload includes 57 tactic attributes across
  its C source and two headers (26 + 18 + 13). The charter no longer presents
  the source-only count as the full annotation workload.
- **B2, fixed:** the starter-work and roadmap descriptions now agree with the
  scheduler charter: test existing named parameter paths first; a new
  include-list/retention interface is conditional on a concrete failure.
- **B3, fixed:** R2 now records the landed membership, pointer and shared
  reversal work. Only the complete list client remains open from that small
  consumer sequence, with performance implementation parked.

Both reviewers then independently reconciled the completed harvests, source
population, manual routes, historical/current roots and failure groups. They
checked the four audit copies and axiom outputs, reviewed the replay evidence
and reproduction commands, and verified the dispositions above. Neither final
review identified a remaining actionable finding. Scheduler parameter-flow
feasibility remains unproved; that is an explicit first implementation witness,
not a conclusion of this planning pass.
