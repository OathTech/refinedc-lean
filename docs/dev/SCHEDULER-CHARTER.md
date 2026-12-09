# Scheduler model and proof results

The baseline is main `258ec92` against RefinedC
`2e89846baeaa7f65cbe17e3ae7297a8ed5b4feca`. It contained 227 of the 296
intended upstream body theorems and none of the scheduler's twenty. The
[parameter-flow checkpoint](../../examples/scheduler-parameters/README.md) checks
explicit classifier arguments and bounds. The [feature
suite](../../tests/features/COVERAGE.md) supplies smaller comparison cases.

The proof results below were obtained before the folded-layout check landed.
For what still works from C, see [checked bodies and current source status](#checked-scheduler-bodies-and-call-chains).

The original [charter and feasibility checkpoints](history/SCHEDULER-DESIGN.md) record the design and approval boundary.

## First scheduler bodies

The [authored translation unit](../../RefinedCExamples/examples/scheduler/src/fdsched.c)
and its headers generate all 22 C bodies. The kernel comparison checks each
printed Lean body against the frontend semantics map. A separate comparison
of the ported input’s Rocq code output with the committed upstream oracle matches
all 22 implementations and layouts, after normalizing source line/column coordinates and
one compiler-generated anonymous struct name. The full generated
specification builds. Both
`type_npfp_enqueue` and `type_receive_one_message` close through the ordinary
generated proof at the default budget. Their callee premises are listed below.

Enqueue uses the byte bound and upstream's indexed FIFO insertion and bitmap
facts. Receive uses upstream's read-index and errno resource rules. Its
[Lean additions](../../RefinedCExamples/examples/scheduler/src/fdsched/scheduler_addition.lean)
normalize the read count and buffer from the sign of the count, implementing
upstream's split on packet availability. The [client](../../RefinedCExamples/SchedulerClient.lean)
applies receive to two explicit models and two schedules. Their generated
classifier contracts return tags 3 and 7, and their read specifications expose
distinct index and errno predicates. An absent packet frees the allocated message,
leaves the scheduler unchanged and returns −1. A present empty packet enqueues a
zero-length message and returns 0.

The upstream Rocq side modules `priority_extra.v` and `fdsched_extra.v` give different meanings to `array_p`. In the generated
specification's import order, Rocq resolves it to the notation in
`fdsched_extra.v`: a prefix of length `k` gets `n - k` uninitialized slots.
This is the array type used for the allocated message and the postcondition of
`read`. The four abstract upstream declarations are explicit model fields, and
the arrival schedule stays an independent parameter. The bodies of the external
classifier, allocator, syscalls and callbacks remain subject to their contracts.

Seven other generated proofs close at the same budget: the three FIFO operations,
`nop_callback`, `priority_search_none_found`, `safe_exit` and `xmalloc`.
The four bitmap bodies now close as well. Initialization clears four words. Set and clear update one Boolean priority.
Lookup returns the first set priority or −1. Lookup retains upstream's function-pointer premise for
`__builtin_ffsll`. The [bitmap lemmas](../../RefinedCExamples/examples/scheduler/src/fdsched/priority_proof.lean)
relate word bits to list indices. The initializer names the empty bitmap and
the cleared prefix. Their definitions are upstream's replicated lists. Keeping
them folded during typing avoids expanding 256 elements at the loop header.

Dequeue now closes at the default proof budget. It returns the head of the
first nonempty FIFO, removes that message, and clears the bit if the tail
is empty. On the empty path it returns null and preserves the scheduler.
The theorem retains five function-pointer premises. The consumer roots contain
the matching bodies for highest-priority lookup, testing for no priority, queue
removal, queue emptiness and bit clearing.
The queue-transition equations expose the affected index and its tail. Keeping
that model folded during C typing avoids repeatedly expanding the dependent
scheduler record. The generated proof applies the list and bitmap lemmas
through Lean's `solve_by_elim`.

## Checked scheduler bodies and call chains

All twenty annotated scheduler bodies appear in the consumer theorem root,
bringing the recorded count to 247 of the 296 intended upstream body theorems.
Main, since the layout fixes reviewed as `4572443`, refuses the folded sizes in the message buffer array bound,
so the stored Lean proofs replay but the C source cannot regenerate them.
[Current source status](../PUBLIC-ALPHA.md#2-match-the-program-presented-to-the-verifier)

Initialization installs `nop_callback` in each of 256 slots. The resulting
ownership exposes each callback at priority zero with the callback contract,
together with 256 empty FIFOs and the empty priority bitmap. Channel and callback configuration preserve the
corresponding array ownership. Adding a channel uses the upstream contract
that `fcntl` returns zero.

`receive_messages` drains one descriptor. A present zero-byte packet counts
as a message, and the final unsuccessful read advances the model's read index.
`check_channels` extends that history by one descriptor per iteration and
records whether any message arrived. On return from `check_channels_until_empty`,
the final round contains zero messages at every descriptor. An arrival
schedule can keep providing messages indefinitely.

The [linked clients](../../RefinedCExamples/SchedulerLink.lean)
use function-table entries for the generated internal bodies. Initialization
links the default callback and bitmap initializer. The outer polling client
links the scan to the receive chain, retaining external contracts for
`malloc`, `free`, `read`, `message_identify_type` and `__builtin_errno`.
Dequeue retains the contract for `__builtin_ffsll`. Each client uses the
same model and arrival schedule wherever they occur in its call chain.

### Proof budgets

Eighteen bodies use Lean's default 200,000 heartbeats. Two declaration-scoped
limits are recorded in [the scheduler recipe](../../RefinedCExamples/examples/scheduler/src/recipe.env).
The table gives package measurements on Lean 4.35.0 at diagnostic revision
`8393ac6`, using the generated theorems as consumer Lake targets.

| Body | Timed out | Passed | Adopted limit |
| --- | ---: | ---: | ---: |
| `check_channels` | 348,000 | 349,000 | 375,000 |
| `fds_init` | 404,000 | 405,000 | 425,000 |

The scan uses upstream's array rule to restore a descriptor after a read.
The initializer reasons symbolically about initialized prefixes. Its
[Lean-specific rules](../../RefinedCExamples/examples/scheduler/src/fdsched/scheduler_addition.lean)
reuse bulk uninitialized-array ownership at an empty prefix and remove the
overwritten first update when two writes target the same FIFO slot.
The model and the loop-side proofs follow upstream's read-history and array
arguments.

The generated tactics had already spent about 343,100 and 402,300 heartbeats
respectively before reaching the authored side tactics. Varying capacity
from 4 to 256 had little effect on scan typing or on an isolated FIFO
initialization loop. The growth of the complete initializer across different
table sizes remains unmeasured. To repeat the bracket tests in a disposable
worktree at the measured revision, edit the two limits in the recipe, regenerate the consumer copies
with `scripts/reports/corpus-drift.sh --refresh examples/scheduler/src/fdsched.c`,
then build the two named targets:

```sh
pkg=RefinedCExamples.examples.scheduler.src.fdsched
lake build "$pkg.generated_proof_check_channels" "$pkg.generated_proof_fds_init"
```

At the original scheduler landing the following commands checked both the C
input and stored proofs. Since the layout fixes reviewed as `4572443` the source commands fail
at the folded sizes. The last two commands still check the stored theorems.
Run each separately from the repository root.

```sh
scripts/reports/corpus-drift.sh examples/scheduler/src/fdsched.c
scripts/upstream/check-frontend-lean.sh -c examples/scheduler/src/fdsched.c
lake build RefinedCExamples
scripts/check.sh
```

To reproduce the separate Rocq code comparison after the corpus command, use
Bash from the same root. The anonymous-tag normalization is the corpus
normalizer's existing rule; the location comparison retains every key and
source file.

```bash
source scripts/env.sh
unit=examples/scheduler/src/fdsched
input=.tmp/w2-lean/RefinedCExamples/$unit
out=.tmp/scheduler-rocq
mkdir -p "$out"
cap frontend/.lake/build/bin/refinedc-frontend --runtime "$CERB_LEAN_RUNTIME" \
  --root "$PWD/corpus" --source "$unit.c" --cpp "$input.i" \
  --coq-root refinedc --out "$out" "$input.json"
normalize_code() {
  python3 -I scripts/upstream/frontend-normalise.py < "$1" |
    sed -E 's/(LocationInfo file_[0-9]+) [0-9]+ [0-9]+ [0-9]+ [0-9]+\./\1./'
}
normalize_code "tests/upstream-reference/$unit/generated_code.v" > "$out/upstream"
normalize_code "$out/generated_code.v" > "$out/port"
diff -u "$out/upstream" "$out/port"
```
