# Paired feature coverage

The suite compares small, shared C bodies and meaningful contracts, including
features already demonstrated by upstream tutorials. A case is a particular
source form, contract and proof route. A failed attempt does not establish that
no proof or alternative encoding exists.
The [upstream workflow review](../../docs/dev/history/FEATURE-SUITE-UPSTREAM-REVIEW.md) led to a further 33 minimal
cases covering ownership reconstruction, model-guided inference, custom macros
and symbolic bitfields. These now include both successful routes and isolated
failures. The suite still makes no claim of exhaustive coverage over all programs.

At `805de4a` the [inventory](cases.tsv) contained **287 cases**. Since the
285-case paired assessment, main had gained a [character-literal case](src/expressions/character_literal.c)
and the [folded plain-`char` control](src/semantics/folded_plain_char.c).
The layout fixes reviewed as `4572443` added six layout cases, bringing the
inventory to 293. [Release evidence](../../docs/dev/RELEASE-EVIDENCE.md#layout-controls)
Five cases on integer promotion and conversion bring it to 298, measured
2026-11-27 as proved by both backends: `arithmetic.promote_unsigned_char`,
`arithmetic.convert_long_unsigned`, `bits.shift_promoted`,
`scalars.bool_conversion` and `expressions.chained_comparison`.

The following table is the **285-case assessment of 2026-11-18**. Later
individual measurements are recorded with their witnesses. The table and
theorem counts have not been recomputed for either larger inventory.

Measured 2026-11-26: `libraries.multiset_cancel_supported` and
`libraries.set_membership_supported` moved from "upstream proves; Lean blocked"
to "both prove" with the `multiset_solver` and `set_solver` counterparts
(`tests/features/run.py --case <id> --backend lean --compare`); the table below
still counts them where they were.

Measured 2026-11-28: the semantic probe `semantics.call_order`
(`next(&n) + next(&n)`) is refused by the port's default mode, which refuses
operands in unspecified order that may interfere; its result is the same in
both orders, so this is an over-refusal of that rule. Upstream proves it and
warns at the operator, as upstream documents (`refinedc check --help`,
`--no-extra-analysis`) and as the port's upstream-compatible mode
(`--compat`) does. The table below still counts it as one of the two proved semantic
probes, and the Lean theorem totals as they were.

Measured 2026-11-28: two cases on unary `~` and `-` applied to a `_Bool`
bring the inventory to 300. `semantics.bool_unary` (true contracts) is
proved by the port's default mode with the extension rules of
`RefinedC.LeanSupport.BoolArith`, which are on there, and stops at the operator without them.
Upstream stops: it translates the operator at `BoolOp` without the integer
promotion and has no typing rule for it. `semantics.bool_unary_narrow`
claims the value the operator would have at the operand's own eight-bit
type; both leave it open. The table below does not count either.

Measured 2026-12-01: three cases on GNU attributes bring the inventory to
303. Upstream ignores every attribute outside the `rc` namespace and proves
all three. The port's default mode refuses `frontend.gnu_weak` and
`frontend.gnu_noreturn` by the attribute's name and proves
`frontend.gnu_unused`, whose attribute is on its list of harmless ones
(`frontend/NORMALISATION.md`, "GNU attributes"). The table below does not
count them. A fourth case, `frontend.noreturn_keyword`, defines a `_Noreturn`
function that returns: upstream proves it and the default mode refuses the
definition (304 cases).

Measured 2026-11-28, with the extensions of `RefinedC.LeanSupport` on in the
port's default mode, which is the mode this suite measures: three cases moved
from stuck to proved on the Lean side, and no other outcome changed.
`semantics.negative_shift` (`-4 >> 1` is `-2`) is proved with the shift rule
of `RefinedC.LeanSupport.ArithShift`; upstream's rule asks for a nonnegative
left operand, deliberately: its comment at `lifting.v:564` says that the
result of shifting negative numbers is implementation defined.
`arrays.difference_after_write` and `arrays.one_past_uninit`
(a pointer difference within an uninitialised local array) are proved with
the liveness instance for bytes of `RefinedC.LeanSupport.BytewiseAlive`;
without it the Lean side stops at `alloc_alive_loc`. Upstream's outcomes are
as recorded (stuck on all three). The table below still counts the three
where they were.

| Assessment | Cases |
| --- | ---: |
| Both prove the stated contract | 162 |
| Upstream proves; Lean's attempted route is blocked | 9 |
| Lean proves; upstream's attempted route is blocked | 2 |
| Both attempted routes are blocked | 72 |
| Internal failures requiring separate diagnosis | 4 |
| Semantic probes, reported separately | 11 |
| Unsafe/false-contract or malformed-annotation controls | 12 |
| Deliberately omitted proof support | 8 |
| Trusted, skipped or unannotated bodies without a theorem | 3 |
| Intentional debugging stops and their formatting comparison | 2 |

Two of the internal-failure cases also have upstream proofs, so **eleven** cases
in total have an upstream proof without a Lean proof. Across all categories,
175 upstream cases produce 185 body theorems, and 166 Lean cases produce 174.
Those totals include the two proved semantic probes; they are not parity
percentages or unconditional source-correctness claims.

## Reading the inventory

`cases.tsv` is the single case inventory. The `rocq` and `lean` columns record
reviewed outcomes; `assessment` distinguishes shared proofs, upstream-only
proofs, Lean-only proofs, shared blocked routes, semantic probes, internal
failures, controls and intentional debugging stops. `note` qualifies the
conclusion where needed. These are baseline conclusions; `run.py --compare`
reports where a new measurement differs from them.

- `proved`: every named body theorem compiled and its generated contract was
  reviewed. For Rocq, its assumptions were also inspected and its import
  closure passed `coqchk`. For Lean, its modules built under Lake without an
  error or a warning (so without `sorry`); the runner no longer replays them or
  inspects their axioms, and an added axiom is rejected only by
  `run.py --lake-check` (README.md).
- `frontend-refused`: translation stopped before a usable specification/proof.
- `spec-failure`: generated specifications or authored support did not compile.
- `proof-stuck`: body checking did not complete. The note distinguishes an open
  obligation from an unavailable tactic or another proof-compilation error.
- `internal-failure` and `resource-failure`: a broken measurement path, not a
  successful rejection or a mathematical support judgment.
- `no-theorem`: a skipped, trusted or unannotated body has no accepted body proof.

Proofs are conditional on the stated ownership, model and external-function
premises. Closed Rocq assumptions and standard Lean axioms do not discharge
those theorem parameters. Neither backend's kernel certifies C translation.
Safety and postconditions at return do not establish termination or fairness.

## What works together

The examples establish shared routes for scalar refinements, bounded arithmetic,
signed division/remainder sign combinations, symbolic comparisons and selected
bit operations; ordinary control flow and invariant-bearing loops; owned/shared
and ownership-mode-polymorphic reads; initialization and partial initialization;
byte-region splitting and merging; symbolic array reads and updates; aggregate
field access and aggregate argument/return values; direct, indirect and recursive
calls; and global ownership contracts.

The more demanding examples preserve recursive list contents through an update,
count both subtrees and retain ownership of a tree with the same total node
count at the original pointer slot, initialize a tagged-union
variant with its exact payload, and use a callback's model transformation in the
caller's postcondition. Lock acquisition/release transfers an arbitrary Iris
resource. Separate provider/client examples check both bodies against the same
interface; they do not supply a whole-program linking theorem. The thread case
checks a caller of an external launch contract, not the spawning implementation.
That original tree's size-only model does not specify preservation of shape,
child identities or the original division of nodes between the subtrees.
The new `workflows.shape_tree` separately preserves the complete recursive model
and relates its result to a proved leftmost-lookup specification.

The mathematical examples separate default automation from supplied support.
List reversal length and duplicate multiset counts work with explicit tactics.
Cancellation proves with Mathlib's `Multiset.add_sub_cancel_right` and
`Multiset.sub_singleton`; set membership proves with Lean's simplifier.
Two distinct ordinary simplification rules compose, and removing either leaves
its own predicate open in both systems. Removing the explicit witness tactic
likewise leaves the existential obligation open.
The manual-proof example uses an authored side module importing the generated
specification. The paired `extensions.manual_namespaced` case declares a theorem
of the same short name in another side module; both are proved since the
generated proof names the theorem in the side module's namespace (2026-11-25). Named lemmas have matching
omission examples. A consistently renamed module tests discovery and namespace
use, not import aliases.

## Ownership, models and extension workflows

The added cases exercise the interfaces directly, including contrasts that
locate the first failing obligation:

| Cases (under `workflows`) | Measured result |
| --- | --- |
| `wand_place`, `wand_value`, `reverse_exact`, `append_exact` | Both prove traversal with ownership reconstruction, exact reversal and exact concatenation. `append_order_reversed` gets stuck when the wand precedes the cursor witness. |
| `witness_rule`, `witness_order` | Both prove witness inference through an ordinary `SimplBoth` rule and correctly ordered non-injective constraints. Omitting the rule or reversing the constraint order leaves an obligation open. |
| `locked_read`, `locked_write` | Both use `tylocked_ex` and `rc_unlock`, then close the resource and return the lock token. The held token is an explicit premise; these functions do not acquire a lock. Omitting the unlock stops at the protected read. |
| `fold_head`, `folded_queue` | Both preserve a folded chain and an existential, ownership-constrained queue tail. `folded_enqueue` reaches tail/ownership reconstruction but cannot recover the needed value resource on either attempted route. |
| `shape_tree`, `shape_tree_no_views` | Both prove the shape-preserving recursive lookup with constructor-view rules; without those registrations, the model postcondition remains open. |
| `wrapping_macro`, `wrapping_no_rule` | Both prove modulo addition through the existing custom macro typing rule. Its independent omission case stops at macro typing. The ordinary arithmetic policy is unchanged. |
| `symbolic_field_get`, `symbolic_field_prep` | Both prove extraction/preparation at symbolic positions and widths using the existing upstream/ported lemma and tactic route. The simpler raw cases separately expose mixed-operand or unnormalized-equality boundaries. |
| `descriptor_aligned_update` | Both reconstruct a `BitfieldDesc` after replacing the low byte while preserving the high byte. The keep mask matches the model's byte width and the OR operands match constructor order. |
| `descriptor_update`, `descriptor_masked_update` | The mixed raw/integer variant stops before writing. Explicitly modeled wider-mask operands advance to the final slice/field-order equality, which remains open in both. These failures do not establish that descriptor mutation is unavailable. |
| `tag_roundtrip` | Both prove all four helpers/caller bodies, observing the original pointee and recovered tag together. |
| `debug_stop` | Both print the intentional stopped proof state and location. There is no accepted function theorem; this tests the debugging interface. |

`aggregates.array_field_writes` initializes each array field separately, changes
one entry and observes both as 74. `pointers.interior_owner` recovers an enclosing
object from a field pointer and observes writes through both pointers as 43.
Both prove on both backends. These isolate operations masked in the earlier
aggregate-initializer example.

The compact `locked_write_compact` and `debug_stop_compact` variants expose a
Lean source-location validation failure around annotation macros. Rocq proves
the compact write and reaches the compact debug stop. The multiline versions
above exercise the intended Lean workflows successfully.

Debug locations require qualification: for the stop on authored line 14, Lean
prints line 122 and Rocq line 116 in this measurement, while both name the C
source file. These are preprocessed coordinates carried by `location_info`;
Lean's `AilToCoq.rawLine` explicitly computes that convention. The stopped state
is useful, but this output does not establish accurate navigation to authored
source lines. The permanent `debug_stop` case also exposes this diagnostic limit.

## Upstream proofs and Lean gaps

The exact cases, rather than whole feature families, identify the gaps:

| Cases | Observed Lean limitation |
| --- | --- |
| `witnesses.existential_type` | UTF-8 panic in line-map token boundary handling for a valid existential type annotation. |
| `interactions.array_loop` | Internal unknown-free-variable error while proving a loop over an owned array. Symbolic reads and updates outside that loop prove. |
| `annotations.assert_constraints`, `abstract.instantiate_integer`, `abstract.instantiate_natural` | Strict line-map validation refuses the preprocessed annotation/instantiation form. No lenient-location override was used. |
| `annotations.reduce_macro` | The open-term `evar_safe_vm_compute` route is unavailable. |
| `frontend.inline_asm` | The empty assembly specimen is refused. Upstream accepts this specimen; it does not establish arbitrary assembly support. |
| `workflows.locked_write_compact` | Strict line-map validation refuses the compact annotation-macro body; the same multiline protected write proves. |

The strengthened `control.loop_break` and `control.loop_continue` specimens
prove in Lean while upstream's attempted ordinary route remains stuck. This is
an observed route advantage, not a general comparison of loop automation, and
not a difference in support for `break` or `continue`: upstream's proof stops
in the false branch of the specimens' `>=`, which leaves `(k ?= 0) = Lt` for
its default solver. With the comparison written `0 <= n`, upstream proves
both (measured 2026-12-09 at `2e89846b`). The specimens are not re-spelt, and
`>=` in a negated branch has no case of its own yet.

## Shared boundaries and rough edges

Both frontends refuse local array initializers in these forms; declaring an array
and writing its elements separately proves. The latter also isolates pointer
offsets from initialization. Pointer difference and one-past specimens still
stop at proof obligations. Array slicing/reassembly has its own blocked routes;
byte-region splitting/reassembly succeeds and is not interchangeable with them.

Other shared blocked attempts include nested assignment and value-producing
increment/decrement forms, floating point, native bitfields, variable-length
arrays, generic selection, aggregate copies, reading integers from zeroed storage,
some arithmetic witness inference and nonlinear arithmetic. The inventory
distinguishes frontend refusal from a generated proof that remains open.
These observations are not all bugs. For example, unsigned wraparound and
narrowing C conversions meet deliberate, documented choices of upstream.
Caesium itself wraps unsigned arithmetic; it is RefinedC's default typing
rule for `+`, `-` and `*` that requires the unreduced result in range
(upstream's `README.md` says so, and `examples/wrapping_add.c` is its route
for wrapping). An out-of-range integer cast, to an unsigned type included, is
undefined in Caesium itself. Changing either is outside this suite.
The subsequent `expressions.character_literal` case isolates the ordinary
character constant in `c == '>'`. Both frontends refuse it before generating
a proof. The baseline `globals.string` case likewise stops at the string
literal used to initialize its local pointer.
The paired `wrapping_macro` case proves wrapping addition through the existing
`RC_MACRO`/`typed_macro_expr` extension route. Raw arithmetic failures therefore
do not describe every available proof strategy.
The plain-char probe deliberately requests `-1` from `(char)255`, while the
configured unsigned plain-char translation yields `255`. Negative signed right
shift stops at the typing rule's nonnegative-operand premise, even though Lean's
B1 semantic policy uses arithmetic right shift. These probes distinguish the
configured semantics from the reach of the current typing rules.

Allocator examples distinguish raw allocate/free composition, which proves,
from the attempted typed-value conversion/free path, which gets stuck at its
layout obligation. This is not a claim that RefinedC cannot verify allocators:
the existing corpus and ordered free-list proof use richer specifications.

Atomics require separate source forms and order combinations. Local sequentially
consistent loads/stores prove, and the resource-bearing lock examples prove.
Weak CAS and several other builtin forms are refused. For strong CAS, both
frontends translate the sequentially consistent controls and the attempted
body proofs get stuck: upstream types CAS only through its `atomic_bool` type
(as in `examples/spinlock.c`), and these specimens CAS a plainly typed local,
for which neither system has a rule. The port rejects the relaxed-failure specimens. The port refuses the initialized
`_Atomic int` qualifier-form declaration in this specimen before lowering.
The `atomic_int` load and store controls still prove. Tagged unions
without tail padding prove, while the tail-padded specimen fails in generated
layout evidence in both systems.

## Failures requiring investigation

1. **Pinned RefinedC ignores the failure order of strong CAS.** Its
   `frontend/ail_to_coq.ml` reads both orders from the fourth argument
   (lines 839–840: `memory_order_of_expr e4` twice, an evident slip, `e4` for
   `e5`). It
   translates all three relaxed-failure specimens to the same CAS operation
   as a sequentially consistent call. The port reads the fourth and fifth
   arguments independently and refuses all three. This corrects the frontend
   regardless of whether a particular body theorem closes.
2. **Lean internal failures:** the existential annotation and array-loop cases
   above, plus `arithmetic.unsigned_wrap`, whose proof path aborts with deep
   interpreter recursion. No resource limit was raised to conceal the failure.
3. **The native RefinedC frontend crashes on the variadic call.** For
   `frontend.variadic_call`, the port now refuses the annotated variadic
   prototype explicitly.
4. **Fixed 2026-11-25. Lean manual-proof selection bypassed the named module:**
   the generator emitted `refine _root_.thm`, so the namespaced specimen, with
   the same contract and proof strategy as the root-level case, failed at
   forwarding-name resolution. The generator now names the theorem in the side
   module's namespace and both cases are proved.
5. **Source-level size and constant controls.** Before the Hafnium profile
   was selected, the port proved the false `semantics.folded_plain_char`
   contract. It now leaves that contract open; on the upstream side the
   constant expression is refused by Cerberus, which RefinedC's frontend uses. The following six
   controls exercise the layout corrections. The port refuses `semantics.packed_layout` where
   native RefinedC proves that a five-byte packed struct occupies eight.
   For `semantics.member_alignment`, `semantics.flexible_member_alignment`
   and `semantics.union_tail_padding`, the port refuses the layout. Native
   RefinedC accepts the respective false sizes of eight, one and nine bytes.
   GCC gives 16, eight and 12 bytes on LP64 targets (upstream's Cerberus
   profile is `hafnium_aarch64-none-eabi`; the figures are the same on x86-64). The port also refuses
   `semantics.folded_atomic_alignment` before constant folding. Native
   RefinedC proves the false eight-byte size in `semantics.folded_layout_size`:
   the 8 is Cerberus's folding of `sizeof(long double)`, marked `TODO:hack` in
   its implementation table, and RefinedC receives the constant. "False" in
   this item means false for GCC's LP64 ABI; upstream ignores `packed` and
   member alignment without a diagnostic.
   The port refuses that fold and also loses scheduler source regeneration.
   The
   [release evidence](../../docs/dev/RELEASE-EVIDENCE.md#layout-controls)
   records the commands and affected revisions.

The case inventory records the frontend corrections for atomics and variadics. The other
failures above remain recorded at their measured revisions.

## Rejection controls and limits

The false-result, signed-overflow, division-by-zero, uninitialized-read,
null-read, excessive-shift and exclusive-alias controls reach the relevant false
arithmetic or unavailable ownership/read obligations. They do not produce
theorems. Out-of-bounds and post-free reads have separate controls that avoid
earlier array-initializer and deallocator-layout failures. Rocq prints the false
array bound `2 < 2`; Lean stops earlier in the read/return continuation under its
lookup premises, so it does not directly demonstrate discharge of the bound
check. The post-free read stops at a missing location resource in both systems;
its precondition uses raw storage, so it is not a positive initialized-read
example with only the deallocation removed. Unsequenced increments
are refused by the frontend, so that case does not exercise proof rejection of
unsequenced behavior. Malformed annotations remain diagnostic controls; trusted,
skipped and unannotated bodies remain no-theorem controls.

The suite also deliberately omits proof support in otherwise valid examples.
Those cases measure dependence on a lemma, tactic or registration; they are not
unsafe-C controls. A compiler error or exhausted budget never validates a
negative control merely because its exit code is nonzero.

Known limits include relative `unfold_order` priority behavior (only explicit
priority acceptance is exercised), import aliases, full linking/startup,
verified thread spawning, termination/fairness, and comprehensive volatile or
weak-memory semantics. `frontend.flexible_array` only accesses the fixed prefix.
The volatile and defined unspecified-call-order examples are semantic probes;
a returned-value theorem alone is not a translation-correctness certificate.
There is no percentage claim over all C programs or the upstream example corpus.
The workflow additions now cover the previously missing ownership, witness,
macro, recursive-model and symbolic-bitfield interfaces. A failed default route
is still distinguished from a supported route with ordinary library rules or
explicit tactics. The remaining narrower limits above are not hidden by case
counts or presented as absent implementations.

## Reproduction and trust

Follow [README.md](README.md) and its setup links, then run:

```sh
CAPPED_MEM_MAX=8G python3 tests/features/run.py --jobs 4
```

Measurements use upstream RefinedC
`2e89846baeaa7f65cbe17e3ae7297a8ed5b4feca`, Rocq 9.1.0 with OCaml 4.14.2,
and Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`). The baseline used the Lean frontend and the
Cerberus/Lem revisions pinned at each measurement. The upstream runtime and built theories were private copies from an existing local upstream
installation at that source revision; fresh example compilation and `coqchk`
checked their imported proof objects. The upstream environment is not a complete
opam lock; [UPSTREAM-REPORTS.md](../../docs/UPSTREAM-REPORTS.md) states that setup limit.

The baseline combines a full 248-case measurement at `02695bb` with the changed
and added cases at `a6ccb71`, followed by the complete extension family at
`fbaab8e`, including the permanent manual-namespace failure. The latter run also
checks the correction from filename-prefix staging to actual imported modules.
Later `d118c2c` adds transitive export handling, covered by a permanent cheap
staging regression; the measured proof specimens use the unchanged import form.
Those earlier changed executable specimens were remeasured; intervening
documentation and selector-validation changes did not change their proof inputs.
Together with the 33 workflow additions, these runs cover the 285-case
baseline. The additions were measured at `31597f2`, with
corrected and added cases at `3b4873c` and the field-aligned descriptor at
`53aa826`. The corrected macro omission was also measured alone, independently
of the positive case's generated modules. All changed executable specimens were
remeasured; the array-reference correction changes only a comment. Separate
fresh Rocq generation supplied the complete new contract set for inspection
after subset measurements replaced earlier staged sources. Each run records
source hashes and tool versions in the disposable result file.

In the measurements recorded up to 2026-11-25, successful body theorems passed
fresh `leanchecker` or `coqchk` replay, every Lean body theorem used only the
standard permitted axioms and every successful Rocq body theorem was closed
under the global context. Since then the runner builds the Lean cases with
Lake and replays nothing itself: a Lean `proved` from a later run says that
the modules built without a warning, and `run.py --lake-check` is the run
that checks axioms. Generated contracts were
inspected for the intended value, ownership and model relationships.

Pinned Rocq imports emit inherited notation-prefix warnings. Source diagnostics
also report potential nondeterminism and the deliberately malformed annotations.
These were retained and reviewed, not suppressed. The Lean sources generated
for successful cases emitted no warnings. Raw phase logs, generated modules and
timings are disposable; the inventory and this assessment retain the conclusions.
The runner and all author-written proof support contain no new axioms, admitted
proofs, native proof shortcuts or resource-option increases.
The repository trust gate had passed for the preceding `main` landing at
`79cc084`. The feature-suite landing used the focused body-theorem audits above.
The [review record](../../docs/dev/history/FEATURE-SUITE-REVIEW.md) holds independent review findings and their dispositions.
