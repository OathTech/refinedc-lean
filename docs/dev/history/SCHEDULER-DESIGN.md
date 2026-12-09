# Scheduler charter and implementation checkpoints

The charter was scoped against `258ec92`. It records the requirements and
staged experiments that led to the twenty scheduler proofs. The [proof results
and current source status](../SCHEDULER-CHARTER.md#checked-scheduler-bodies-and-call-chains)
supersede its implementation queue.

## Outcome and boundary

Make donor-style abstract specifications usable in generated Lean proofs without
project axioms: explicit model values and their proved properties flow through
models, generated types/specifications, call premises and complete body proofs.
First complete `npfp_enqueue` and `receive_one_message`; then close the scheduler's
twenty intended donor body theorems. Keep RefinedC's modular call-rule structure.

This is not yet verification of the scheduler as an operating-system application.
The donor source contributes 22 definitions, but `npfp_dispatch` and `fds_run`
are unannotated. Its `io.c`/`main.c` harness is outside that proof set, and its
syscall, allocator and user classifier/callback contracts remain separate
obligations. At the baseline, main had no Lean scheduler source or side files;
the committed [oracle](../../AilToCaesium/oracle/examples/scheduler/src/fdsched/generated_spec.v)
and historical donor results are the starting evidence, not twenty Lean proofs.

## Preserve the donor's abstractions and contracts

Replace the four declarations in donor `axioms.v` with explicit parameters,
without supplying arbitrary definitions or making a default model available:

| Donor declaration | Proposed Lean interface and obligation |
| --- | --- |
| `packet_ID` | `PacketID` with `fd : Int` and `readIndex : Nat`, preserving identity, equality and projections. |
| `curr_read_index : nat → iProp Σ` | `SchedulerModel GF.currReadIndex : Nat → IProp GF`. |
| `is_errno : Z → iProp Σ` | `SchedulerModel GF.isErrno : Int → IProp GF`. |
| `message_identify_type_coq : packet_ID → nat` | `SchedulerModel GF.identifyType : PacketID → Nat`. |
| `msg_type_bounded` | A proof field giving the donor's exact bound, with the natural/integer coercion made explicit: the classifier result is below `max_int u8 + 1`. A Nat/256 form requires a proved equivalence under the fixed layout policy. |
| `PacketArrivals.packet_arrivals : FD → nat → option (list Z)` | A separate explicit `PacketArrivals` parameter with the same function. Do not smuggle extra arrival/termination assumptions into it. |

The record groups the four formerly axiomatic declarations; it imposes no new
resource laws. Side definitions take only the parameters they actually use.
Keep pure data (`message_data`, fixed-length scheduler queues/callback tables)
separate from abstract Iris predicates. Preserve `get_packet_data` truncation,
default/absent-packet behavior, `max_msg_len`, `EWOULDBLOCK = 80`, FIFO order,
priority selection/bitmap meaning, bounds and ownership transfer.

No premise may merely assume a remaining theorem. Preserve the donor's external
assumptions visibly: `read` updates the abstract read index and error resource;
`__builtin_errno` returns a freshly owned pointer; `fcntl`'s given specification
returns zero; the classifier realizes `identifyType`; allocator and callback
specifications remain conditional. The fresh-owned errno contract is not a claim
about real OS errno. The first two body proofs do not establish liveness, fair
scheduling, realistic IO errors or closed-world callback safety.

## Use the actual annotation/generation paths

There are two existing mechanisms, with different behavior:

- [CommentAnnot](../../AilToCaesium/AilToCaesium/CommentAnnot.lean) stores
  `//@rc::context` payloads as raw strings. [Main](../../AilToCaesium/AilToCaesium/Main.lean)
  emits them as section `variable` declarations. `LeanPp.contextClasses` and
  `sideFileClassNames` heuristically scan class binders and side-file text to
  decide `omit`; ordinary named model binders are not covered by that scan.
- [RcAnnotAst](../../AilToCaesium/AilToCaesium/RcAnnotAst.lean) already has named
  `FunctionAnnot.context` and `instantiations`. [LeanPp](../../AilToCaesium/AilToCaesium/LeanPp.lean)
  emits these as explicit binders on `type_of_f` and `type_f`, applies their names
  to the target spec, and resolves callee binders through `rc::instantiate`.
  Missing mappings already cause a context-instantiation error.

Start by using these named mechanisms: explicit model/arrivals context for
generated recursive types and their unfold/instance declarations; named
function contexts and instantiations wherever arguments cross a call boundary.
Inspect the elaborated declarations, not just source text or a successful build.
The same model must occur in the caller, callee specifications, returned state
and proof premises. Irrelevant parameters should be absent deliberately.

**Scope correction to the earlier roadmap:** a new include-list AST feature is
not yet shown necessary. A bound stored in a model already used by the statement
does not need a second free proof-only parameter. First test the existing paths
on a small generated witness exercising recursive types, an explicit named
property used only in a proof, and a call with model instantiation. If a donor
obligation requires a binder that the existing paths cannot retain, propose
the smallest explicit retention change at the responsible stage. Do not grow
the text-scanning heuristic to infer abstract assumptions. Any new syntax must be
documented as Lean-specific and leave the Coq output contract unchanged.

## Proposed increments and complete witnesses

### First branch — check that one explicit model survives generation

1. **Start from a working call.** Regenerate
   [`context_caller`](../../AilToCaesium/examples-lean/examples/tests.c). Its
   [accepted theorem](../../CaesiumConsumer/refinedc_lean/examples/tests/generated_proof_context_caller.lean)
   requires a function pointer to `type_of_context_noop Int`. Reproduce the
   generated baseline with `scripts/check-consumer-input.sh examples/tests.c`.
   Compare it with `abstract.instantiate_integer` and `abstract.instantiate_natural`, which
   the feature suite records as Lean frontend location refusals. Use the public
   frontend with ordinary multiline source. Keep the original refusal fixtures
   intact. If translation fails, isolate that phase before drawing conclusions
   about model arguments in generated Lean.
2. **Exercise the missing combination in a small consumer.** A proposed
   witness is a nonempty recursive packet list. Each node holds a classifier
   result in a C `uint32_t` field. A function reads the first tag, returns it
   as `uint8_t`, and preserves ownership of the exact list. A caller invokes it
   with the same model. The promised result is the mathematical classifier
   value for the head packet. The wider stored field makes the model's byte
   bound do real work in the narrowing proof. First express the bound through
   the model's proof field. Also try a named function context carrying the
   classifier and its bound separately, with the bound used only in the proof.
   Inspect the types Lean elaborates for the recursive type, unfolding rules,
   function spec, callee premise and body theorem. If the model-field version
   checks, use it for the scheduler. A failure confined to the standalone
   proof binder is a separate authoring limitation.
3. **Check what a client can rely on.** Instantiate the same generated
   declarations with two classifiers returning distinguishable values on the
   same packet (e.g. 3 and 7). Check each exact result. Supply the caller with
   an Iris function-pointer hypothesis for the other classifier and confirm
   the mismatch is rejected at that premise. Try a classifier returning 256 and confirm it cannot supply
   the required byte bound. In the receive milestone repeat the client check
   with two arrival schedules that disagree on whether a packet is present.
   A negative case counts only if it fails for the intended reason.
4. **Decide the first pair's scope.** Deliver the small annotated source,
   its side proofs, the observed elaborated signatures and a reproducible run
   from the authored input. A successful checkpoint establishes the generation
   interface and contributes zero scheduler bodies. On failure retain the
   smallest failing case, identify the first failing phase and show the
   required signature beside the generated one if generation succeeded.
   A local syntax or mathematical proof correction can then be evaluated on
   its own. If a required binder cannot be expressed through existing
   annotations, bring that precise frontend change back for a decision before
   porting the scheduler libraries.

### What the checkpoint settles for the first pair

Use an explicit model and its proof field for the classifier. The generated
recursive type, unfold rules, caller and callee all carry that value. A law
passed separately as a named one-field proposition also works. The equivalent
bare universal hypothesis reaches the generated proof but exhausts recursion
in proof search. The port can proceed with the model field at existing budgets.

Size the next increment in two reviewable parts. First regenerate the scheduler
source with its actual header recipe. The allocated message argument to
`npfp_enqueue` already contains `array_p` indexed by `get_packet_data id`.
Port the separate `PacketArrivals` parameter and that function's truncation
and absent-packet default with message ownership, the indexed FIFO insertion
and priority-bitmap lemmas. Thread the same arrivals argument through enqueue
and every callee contract that uses those bytes, then check the complete body
with all three callee premises. Second, use that same schedule for both paths
through `receive_one_message`, including the read-index and errno resources.
Specialize receive clients at two differing schedules. Header integration,
array and queue reasoning, and the resource transitions remain unmeasured.
Review the first pair before starting the other eighteen.

### From the checkpoint to upstream body proofs

1. **Parameter contract and source foundation.** Create `scheduler_interface`
   as the explicit Lean replacement for donor `axioms.v`, with provenance for
   each abstraction and property. Port `basic_definitions`, `message_extra`,
   `priority_extra`, `scheduler_extra`, `misc_lemmas` and the required part of
   `fdsched_extra` from the donor, retaining statement-by-statement provenance.
   Keep ported donor support separate from
   innovative additions using the existing side-file convention. Use ordinary
   proved lemmas, instances and local tactics. Stage the annotated C/header copies under
   `AilToCaesium/examples-lean/examples/scheduler/`, keeping executable C unchanged;
   translate annotation holes, import paths and contexts. Supply the include
   recipe and regenerate modules. Prove the parameter-flow witness before porting
   the full tactic payloads. If regeneration needs include/definition recipe keys,
   extend the existing Consumer regeneration path narrowly; it currently accepts
   only resource-limit recipe entries, so this integration is not assumed free.
2. **First complete pair.** Prove the regenerated theorems below at unchanged
   contracts and existing/default resource policy. Their side libraries should
   already expose a coherent enqueue/receive model, not isolated proof patches.
   Translate donor annotation tactics into explicit reusable Lean mathematics;
   reproducing Ltac syntax is not an objective.
3. **Close the intended family.** Prove the remaining eighteen intended bodies,
   including message queues, priority bitmap operations, dequeue, initialization,
   callback/channel configuration, `safe_exit`/`xmalloc`, and the receive/check
   loops. Finish the remaining side lemmas and discharge internal call premises
   from these body theorems in a composed client. Report the external premises
   separately. Keep `npfp_dispatch`/`fds_run` and the harness explicitly outside
   the twenty-theorem result; their verification is a further scope decision.

| First theorem | Required complete behavior and deliberate dependency boundary |
| --- | --- |
| `type_npfp_enqueue` | Classify the message, transfer the allocated message into its selected FIFO queue, and update the bitmap while preserving scheduler ownership. Exercise the classifier bound, message data, array indexing and queue/bitmap model lemmas. The donor theorem has function-pointer premises for `message_identify_type`, `message_queue_add` and `priority_level_set`; preserve and report these. |
| `type_receive_one_message` | Both present/absent arrival branches: return zero or minus one as specified, advance the read index exactly once, preserve/update the errno resource, and transform the scheduler by `receive_one_message_func`, including freeing an unused allocation. Preserve the donor premises for `free`, `npfp_enqueue`, `read` and `xmalloc`, with one consistent model/arrivals argument. |

The first pair are complete **conditional body proofs**, not closure of all
internal callees or a claim that only two functions are needed. The next increment
closes those helper obligations. The two witnesses are deliberately different:
enqueue exercises classifier/bound flow; receive exercises both abstract Iris
predicates and the arrival model.

For enqueue, start with the classifier bound and packet bytes, then the queue
insertion and bitmap lemmas named by the upstream header. For receive, add
the arrival case split, length, read-index and errno facts used on its two branches. Keep both
ordinary generated body proofs at their current budgets. The feature suite's
`folded_enqueue` gets stuck on both backends. The upstream helper takes a
malloc-owned node and initializes its link, so measure the actual
`message_queue_add` before attributing its outcome to that smaller case.

After the first pair, work through the remaining 18 in dependency order:

| Deliverable | Upstream bodies |
| --- | --- |
| FIFO operations | `message_queue_empty`, `message_queue_add`, `message_queue_remove` |
| Priority bitmap operations and dequeue | `prio_level_init`, `priority_level_set`, `priority_level_clear`, `highest_pending_priority`, `priority_search_none_found`, `npfp_dequeue` |
| Allocation, initialization and configuration | `safe_exit`, `xmalloc`, `nop_callback`, `fds_init`, `fds_set_callback`, `fds_add_channel` |
| Receive/check loops | `receive_messages`, `check_channels`, `check_channels_until_empty` |

Preserve each invariant, ownership transfer, witness and call contract when
porting the corresponding annotations. For a Rocq tactic, identify the fact
its goal requires and first try the existing RefinedC rule and an ordinary
Lean lemma or local tactic. Put reusable list/bitmap mathematics beside the
model it describes. Document a Lean-specific interface or stronger automation
separately with the concrete example that needs it. Compare the elaborated
contract and assumptions whenever a representation changes.

If the first pair exposes a design decision, the next independent family is
the 17 outstanding tree and tree-set proofs. Start by reproducing
`tutorial/t08_tree/member_rec` on the current base. Its recorded first failure
involves `tree_member` applied to a constructor. Try its model equation through
the existing side-lemma interface and check the entire generated proof. Use
that result to scope membership, insert and remove across both tutorials.
Return to the other 32 upstream identities by family, using the existing
corpus inventory to select the next complete functions.

## Acceptance and trust

- Audit elaborated types of recursive types, unfold lemmas, registered instances,
  function specifications and `type_f` declarations. Confirm universal model
  quantification and the exact external/callee premises. Compare source C and
  generated code against the donor; independently review annotation, model and
  invariant correspondence. A conditional theorem must not be relabeled as an
  unconditional result.
- Instantiate the generated interface with two explicitly supplied models and
  two arrival schedules in one independently named consumer. Choose distinguishable
  classifiers/resources so an accidental default or argument swap is observable.
  Show a concrete bound witness for consistency; this does not validate the OS
  contracts. Missing the bound proof, removing a required named model, or passing
  a function-pointer premise for an incompatible model must fail. Include the proof-only
  parameter witness and regeneration, so generated edits cannot hide a failure.
- Review the checkpoint as a feasibility result. Accept the first scheduler
  body milestone once both complete proofs check. Accept the family once all
  twenty intended roots check and the internal calls compose. Update existing expected outcomes and the consumer
  roots from observed results; do not count unannotated generated modules.
- Use existing capped build/consumer commands and `scripts/check.sh` at landing
  for package builds, axiom audits and fresh kernel replay of the new roots.
  Source/regeneration comparisons and corpus outcome reports are speedbumps.
  Preserve allowed axioms, budgets and warnings policy. No separate coverage gate,
  exhaustive parameter table, or adversarial registry checker is needed.

## Uncertainty, dependencies and approval request

The donor has substantial list/bitmap/loop support, historically about 1,243
lines across six non-axiom side files. Source inspection at the comparison pin
finds 57 `rc::tactics` attributes: 26 in `src/fdsched.c`, 18 in
`include/fdsched/scheduler.h` and 13 in `include/fdsched/priority.h`. Included
header bodies contribute generated proof obligations too; this is an annotation
count, not a count of independent missing capabilities. This is a family port,
not just replacing four declarations. Fresh proof cost, missing Lean
lemmas and the exact minimal parameter-printing change are unmeasured. Use the
first pair to assess the remaining port, and report failures without changing
contracts or silently opening a budget/performance campaign.

No multiset result or registration migration is a prerequisite. Ordinary model
libraries must compose through existing instances/lemmas, without new provider
profiles or mutation of solver hooks. Existing allocator, array, recursive-type
and function-pointer support are dependencies; if they expose a design limitation,
present its complete failing witness before extending the scope.

The proposed immediate implementation scope is the parameter-flow checkpoint.
Use its result to size and review the source/side-library port and first pair.
Ordinary library/proof work uses the existing engine and carriers. If existing annotation paths
are insufficient, seek a **scoped frontend interface exception** for the concrete
named-parameter/retention repair before implementing it; this charter does not
grant that exception or approve new public syntax. Review the first pair before
committing to the remaining eighteen. Stop for discussion on changed source
contracts, OS assumptions, engine/carrier machinery, broad generator redesign or
resource-limit increases. The model mathematics and explicit assumption contract
remain useful through later engine changes.
