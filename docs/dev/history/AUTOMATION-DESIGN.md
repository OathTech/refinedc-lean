# Automation architecture and migration design

This design record preserves the R0–R4 proposals and the decisions already
made when they were written. Its future-tense implementation sequence belongs
to that period. For landed work, pending decisions and the current sequence
use the [parity roadmap](../AUTOMATION-ROADMAP.md) and the [release punch list](../../PUBLIC-ALPHA.md).

## Owner-set direction

**[USER 2026-11-13]** Preserve RefinedC/Caesium semantics, logical interfaces and
practical proof strategies where an idiomatic Lean port permits. Where that is
impractical, develop visibly separate Lean-native support with comparable
strategies and stronger automation. Work toward every upstream example, verified
programs and reusable proof libraries. A later separate `cerberus-compat` mode
should retain RefinedC-style interfaces and automation for Cerberus-core
capabilities with explicit correspondence obligations. These goals do not select
a backend, change the ratified A1/B1 policies or lift the freeze.

Native implementation alone is not innovation: a Lean algorithm can implement a
cloned contract. Review structural correspondence of rules, proof decomposition
and inference order separately from any stronger capability. A sound new rule
or stronger solver is not automatically donor equivalence. Preserve that
distinction in modules, imports and claims without requiring identical Rocq
internals or tactic traces.

## Proposed release outcome

The first supported release should offer a usable Lean RefinedC workflow across
the pinned upstream build examples, with a maintained proof-production
architecture, honest coverage and a documented external-extension route.

Release completion means:

- An independent pinned setup and consumer can translate annotated C, add
  model/rule/side proofs, regenerate safely and check the resulting theorems.
  The authoring documentation explains Lean annotations and multi-file examples;
  users need not edit generated proofs or internal tables.
- Every intended theorem in the selected upstream population has a checked Lean
  counterpart preserving its specification, with manual, extension and justified
  source-assumption requirements visible. An unsupported or deferred intended
  proof obligation remains unfinished, regardless of its recorded status.
- Donor-automatic examples work through the normal generated-proof route with
  their ported annotations and reusable side support. Newly hand-written
  per-function proofs do not substitute for completing that automation. Preserve
  donor manual cases separately and expose any remaining extra author effort.
- Every upstream source and both Coq-only theory groups have substantive
  treatment. Keep the excluded harness/no-proof files visible with reasons.
  Trusted, skipped and inline bodies retain their distinct coverage meaning;
  support for such a source is not a theorem about every body.
- Source-to-code/specification correspondence is established to the stated
  comparison boundary; accepted inputs have consistent implementation semantics.
  Preserve A1/B1 and the current trust checks. A known accepted-input semantic
  mismatch needs correction or an explicit owner decision on the supported
  domain before release.

The proposed comparison pin remains
`2e89846baeaa7f65cbe17e3ae7297a8ed5b4feca`. Its historical inventory has 57
Makefile C inputs among 61 repository C files, 296 theorem files (291 automatic,
five manual), 15 trusted and 37 reported unannotated proof modules, and two
Coq-only groups outside that C run. Reconcile identities and assumptions at the
pin before claiming completion; these are not fresh measurements.
[Donor baseline](../donor-baseline.md)

This release does not promise arbitrary C, automatic proof of every
specification, a verified C frontend, Cerberus-driver execution equivalence,
whole-libxml2 verification, or an implemented `cerberus-compat` mode. Existing
libxml2 results stay visible and must not regress silently, but are not the
upstream RefinedC denominator. A certificate toolchain, custom editor protocol
and identical tactic traces are non-goals for this release.

## Evidence and limits

The [standalone extraction](../EXTRACTION.md) passed independent pinned setup,
trust checks and a false-specification control. [S0](STARTER-BUG-PASS.md) fixed
the three consumer CLI bugs. [S2](../AUTOMATION-FRONTIER.md) isolates normalization,
reification, membership/model and kernel-cost boundaries; no complete failing
function was repaired. [S3](../../../examples/tree-model/README.md) checks three
external-model functions with public instances and side lemmas.

The first implementation increment closes generated tutorial `quicksort` with
the donor's annotation strategy and two reusable Lean transport lemmas. Its
`append` and `partition` controls remain in the normal consumer build; quicksort
joins them in the theorem root. The implementation is independently reviewed and
landed with the first implementation milestone. This establishes that this
example needs no new dispatch or engine machinery. It does not establish the
remaining component contracts or a new corpus score.
[Implementation and reproduction](../../CaesiumConsumer/README.md#quicksort-annotation-port)

The next two increments close unchanged `kvm_pte_table` and `ptrs2` through
narrow corrections to shared reflexivity and let-unfolding proof construction.
All three initial risk witnesses now pass without a new solver or normalizer.
These increments are landed; see the [combined landing record](LANDING-REASONING-SPINE.md).
[Bitfield repair](BITFIELD-REPAIR.md), [pointer repair](PTRS2-REPAIR.md)

The [small consumer](../../examples-consumer/README.md) has 33 of 34 donor-source
functions checked without per-function additions, including its donor-manual
case, plus the separate alignment proof. Shared Lean reversal support replaces
two local additions; the complete list client remains a timeout at its original
budget. At the November 14 [corpus refresh](CORPUS-REFRESH.md), 220 of 296 intended body proofs
elaborated, including all 216 then-accepted roots and four further successes.
That run recorded 55 failed obligations and 21 absent counterparts.
Libxml2's historical 18 + 2 of 25
remains a separate denominator. Source/proof coverage remains unimplemented.

Refusals are capability boundaries unless they violate a supported contract.
Kernel checking establishes neither coverage of omitted bodies nor correct
source/specification selection.

## R0 — Retained architecture and proposed component contracts

Use the existing semantics, Iris logic, typing rules, Lithium proof state and
interpreter as the release's program-typing producer. Keep the ordered search
engine for typing-class inference, including its separate first-result and
enumerating operations. Program/ownership reasoning, witness inference and
phase-across-goals scheduling remain in this spine. Use `CaesiumAutomation`
for justified reusable Lean support and thin adapters to existing facilities.
Do not start a second program-typing producer or custom generic
search/rewrite/arithmetic/unification runtime.

Extend existing rule/normalization interfaces with proved mathematical support;
replace a component only for a demonstrated gap. In particular, port quicksort's
annotation strategy over its already translated lemmas before adding solver
machinery. Legacy implementations and documented refusals remain available for
comparison and accepted scripts. Label genuinely stronger capability separately
from a structurally corresponding Lean proof strategy.

### Why this path

| Candidate | Decisive advantage or cost |
| --- | --- |
| Extend the current interpreter and every carrier in place | Preserves scripts, but `NaiveSolver.lean` explicitly models a small `core` hint fragment and refuses quantified/local implication/permutation cases. Growing its Rocq hint universe and setoid tactic surface is avoidable work, with fragile syntax and ordering dependencies. Reject as the release direction. |
| Retain the spine; compose rules, normalization and mathematical support **(recommended)** | Reuses logical rules, ordering, shelving, source locations, generated blocks and public instances. Extends pure/model reasoning through proved lemmas and isolates deterministic data normalization. S2's independent failure sites and S3's external extension support this division. |
| Replace `Search.lean` alone with ordinary Lean instance synthesis or a general tactic | Does not fix missing multiset/spec parameters, unknown annotation tactics, `W.of_expr`, ground powers or `ptrs2` kernel cost. It also loses the continuation-sensitive behavior consumed by `liFindInContext`. Reject without evidence of an engine obstruction. |
| Build a separately selected native program-typing producer | Could control terms and eliminate interpreter syntax coupling, but must reproduce resource/context manipulation, existentials, calls, loops and hint application across the corpus before replacing working production. Reject: current evidence does not justify that cost or departure from the retained spine. |

The first cycle rechecked two historically important **unchanged complete
modules** on Lean 4.35.0, at the design branch's base `e8f6221`, sequentially
under a 6 GiB cap and existing budgets. Both exited 1; neither hit the cap:

- `linux/casestudies/pgtable/kvm_pte_table` reaches the type-system stop at
  `pgtable.c:342`, extracting a `bf_slice 1 1 …` through
  `normalize_bitfield_eq` under an existential output. This reproduces a
  data-producing nested normalization boundary. It does **not** isolate an
  engine defect or establish that a closed pure solver will repair it.
- `tutorial/quicksort_solution/quicksort` reaches permutation, sorted append
  and sorted-empty obligations, then fails at the untranslated `eapply`
  annotation tactic. The displayed permutation hypotheses already relate
  the two filtered lists to the recursive results. This supports relational
  lemmas and native annotation tactics, not a new program-typing engine.

Reproduce the baseline from a checkout at `e8f6221`, after documented private
dependency setup (both pass with the subsequent feature increments):

```sh
CAPPED_MEM_MAX=6G scripts/caesium-consumer-lake.sh env lean -DautoImplicit=false \
  refinedc_lean/linux/casestudies/pgtable/generated_proof_kvm_pte_table.lean
CAPPED_MEM_MAX=6G scripts/caesium-consumer-lake.sh env lean -DautoImplicit=false \
  refinedc_lean/tutorial/quicksort_solution/generated_proof_quicksort.lean
```

The scheduler source was inspected read-only at the comparison pin. No donor
build, new corpus score, alternate producer or frozen implementation was run.
These failed probes are diagnosis, not trust-gate evidence.

### Retained, changed and retired responsibilities

Paths in this table name current modules; `CaesiumAutomation/*` and the named
model modules are proposed files, not existing capabilities.

| Modules | Release responsibility |
| --- | --- |
| `Caesium` semantic modules, `CaesiumIris` logical rules, `CaesiumTyping` judgments/rules | Retain statements, A1/B1 and trust policy. No semantic redesign. Add only separately approved representation/universe work required by the corpus. |
| `CaesiumLithium/{interpreter,proof_state,definitions,simpl_classes}.lean`; `CaesiumTyping/Automation*.lean` | Retain program-typing control flow and public rule classes. Change provider lookup and proof-term construction at named sites; do not reimplement the interpreter. |
| `CaesiumLithiumEngine/{Search,Hint,Mode,Net,Apply,Extern}.lean` | Retain candidate order, database transparency, modes, shelves and continuation behavior. No search-algorithm exception requested by the first brief. A newly isolated violation requires a separate scoped proposal. |
| `CaesiumLithium/{hooks,carriers}.lean`, engine/carrier `Register.lean`, typing hook registrations | Replace mutable active-provider assignment with the explicit selection below. Preserve callback signatures and failure classes. |
| `CaesiumLithiumCarriers/{Reduction,Rewriting,Solvers,NaiveSolver}.lean` | Retain legacy behavior, including `lia` then `omega`, division facts and negation handling. Retire expansion of partial `eauto`/`naive_solver` as the release strategy; do not delete their accepted uses. |
| Conditional `CaesiumAutomation/Native/Pure.lean`; existing `CaesiumLithium/bitfield.lean` | If needed, a thin closed-pure adapter over existing facilities. Diagnose and repair existing bitfield rule/interface composition first; a separate normalizer/dispatch requires an identified obstruction. `GroundArithmetic`, `Collections` or `Permutation` files need actual reusable obligations, not a mandatory module bundle. Keep existing lemmas in their owning libraries. |
| `CaesiumIris/tactics.lean`; `CaesiumLithium/proof_state.lean` | Repair the stated wrapped-expression round trip; preserve the corrected let-value conversion certificate. The `ptrs2` diagnosis cleared the substitution/code-map bridges. Kernel cost remains an independent obligation. |
| `CaesiumConsumer`, `AilToCaesium/{Main,LeanPp}.lean`, `scripts/refinedc-lean` | Explicit release selection in generated modules, source/proof inventory and stable public results; regenerate all accepted proof sources rather than hand-editing them. |

### Author and producer contracts

Authors keep ordinary Lean model definitions, `TypeMono`/`TypeEquiv` unfolding
lemmas, `SimplBoth`/`SimplAnd` and typing-rule instances, plus `rc::lemmas`,
`rc::import` and Lean `rc::tactics` holes. Instance declarations retain explicit
priorities and existing hint modes. Mixed instance/extern registrations follow
the engine's existing declaration-order discipline; ambiguous ordering remains
an explicit refusal. No user namespace whitelist or internal registration-table
edit is needed.

Libraries compose through these instances, existing `hint_rewrite` sets and
ordinary imported lemmas used by explicit Lean tactics/`rc::lemmas`. Normal
extension authors do not replace `can_solve` or choose a profile per library.
No new lemma-registration framework is proposed. Use selected equations rather
than namespace-wide unfolding. Proved `List.Perm` congruence and `Forall`
transport handle permutation-invariant properties; permutation is neither list
equality nor a way to transport sortedness.

If residual obligations justify `Native/Pure`, it is a thin adapter, not another
partial solver or per-example pattern dispatcher. Reuse existing Lean tactics
with explicit mathematical inputs for demonstrated obligations. `grind only` is an implementation choice
for such an obligation, not the architecture or an automatic final catch-all.
Identify a failure's cause, such as a missing rule/lemma, representation or
correspondence issue, or an implementation/control-flow defect, before extending
support. Normalization has a different contract:
produce a result plus its equality proof through the existing normalization
interfaces; a useful rewrite is not successful pure closure.

Native pure production focuses on one `Prop` goal with no unresolved expression
or universe metavariables in its target or used local context, apart from its
own proof metavariable. It preserves the existing arithmetic order and delegates
to the selected existing proof facilities. An attempt commits only a complete
proof: no residual/shelved goals, no new unsolved metavariables, no assignment
to an incoming metavariable, and no change
to other goals or local declarations. Ordinary inability to prove restores the
complete state and returns no-match. A provider reporting success with an open
proof or forbidden state changes is an implementation error, reported noisily
after rollback; it must not trigger fallback. Unsupported configuration, runtime
errors, interrupts and resource failures propagate likewise. Use a small
transaction wrapper, not an adversarial provider-audit framework.
The compatibility solver follows an ordinary native no-match under the
explicit release composition; a legacy refusal is never caught to try a
different product.

If added, the native stage is used by the selected `can_solve` provider and by a
profile-aware terminal phase of `solve_goal`, so it also reaches premises
created by `rc::lemmas`. Keep `solve_goal`'s existing phase order: each
preparatory phase runs across the whole goal list before the next phase.
Immediately before its final `liAllGoals (refined_solver liLia)`, try native
closed-goal discharge on each remaining goal, retaining no-match goals in order.
Then run the existing terminal phase on those goals. A later premise's
`fast_done` may assign a data metavariable needed by an earlier premise; never
replace this with a whole-solver-per-goal loop.

The printer's `rc::lemmas` expansion remains `liApply L; solve_goal;
liAllGoals done`, with `solve_goal` now using that profile-aware phase.
The generated side-condition tail uses the same entry, not a one-off native pass
that finishes before lemma application. Native-enabled `can_solve` likewise
calls this schedule; an authored custom hook may preprocess first and call
`solve_goal` or `naive_solve` as it does today. Legacy selection makes the new
native phase a declared no-op. Keep ordinary lemma-attempt rollback and failure
classification, including propagation of contract violations. Test a lemma that
creates a closed native-only premise and the dependent `min_array` pattern
where a later lookup premise fixes the earlier bound's metavariable.

This does not replace `li_search_enum`, `liRefine`, existential inference
or the engine's extern runner. The interpreter observes syntax, hypothesis order,
residual-goal order and assignments; all remain part of their contracts.

Bitfield normalization is **data-producing**. The existing
`CaesiumLithium/bitfield.lean` already composes conditional `bf_*` rewrites and
`eq_refl` through two extern adapters. The nested failure was corrected by
restoring protected witness assignment in shared reflexivity. Complete unchanged
`kvm_pte_table` now passes; no replacement normalizer or dispatch was needed.
See [the repair and controls](BITFIELD-REPAIR.md).

A separate thin normalizer and dispatch are conditional on an identified
obstruction that existing composition cannot address appropriately. State that
need before requesting the component scope. Preserve the contract: known input
to normalized result plus equality proof, all conditional premises proved,
and assignment only to the designated output. The adapter constructs
`NormalizeBitfield` or continues the existing `li_tactic`; it preserves shelves
and continuation behavior, without guessing unknown inputs or unrelated holes.
Single-success is justified only by a deterministic normal form. Failed output
unification rolls back; unsupported input is reported. Complete
`kvm_pte_table` remains mandatory whichever repair is justified.

Ordinary search keeps its first-solution/none contract. Enumerating search
retains candidate and subgoal order and a saved state per continuation attempt,
including sealed non-backtracking subtrees. An extern whose further successes
are unmodelled still refuses at D8; do not mark it single-success to suppress
that refusal. If a complete example actually requires multi-success externs,
its continuation must be implemented and reviewed explicitly, or the architecture
revised. A false closed proposition, failed continuation, missing provider and
solver timeout have different outcomes.

### Import, registration and migration semantics

**Dispatch is conditional on genuine selectable component variation.** The
first quicksort annotation/library deliverable does not require it. When needed,
migrate only the varying seams first: `can_solve` and a justified native terminal
phase of `solve_goal`, or bitfield dispatch. Other fixed legacy refs,
including `ProgramJudgements`' judgement-conversion initializer, stay unchanged
while the complete risk proofs test feasibility.
Use fresh Lean processes with standard assemblies for those checks.
This is **partial isolation only**: unmigrated refs remain process-wide.
After these proofs pass, retire the remaining active refs before claiming full
import isolation or release-default adoption. No dependency justifies doing
that broad refactor first.

**Base bindings live in their owning packages.** Lithium declares each role
and its explicit default/error behavior. Migrated implementations declare
environment bindings alongside their definitions, immediately usable in the
declaring module and exported to importers. The declaration mechanism must make
the callback callable there too; metadata waiting for a future `initialize`
is insufficient. Duplicate incompatible bindings error; imports never choose
between them by order. Engine/Carriers provide their base roles when imported;
without them, existing no-engine/no-carrier errors remain.

In the later broad migration, `ProgramJudgements.lean` binds
`generate_i2p_instance_to_tc_hook` after its override definition, before
`Places.lean` elaborates `[instance type_place_id]`.
`Automation.lean`, `AutomationProofState.lean` and `AutomationSolvers.lean`
own the other Typing bindings. These packages never need Consumer or native
imports to bootstrap. Include those files, `hooks.lean`, `carriers.lean`,
their callers and engine/carrier `Register.lean` in that migration.
The first migrated `can_solve` binding follows this rule immediately.

The built-in `legacy` profile is an empty override of the environment's base
bindings, not a complete manifest owned by Consumer. Delivered native components
declare only their justified `release-v1` role overrides. Consumer imports and
validates required capabilities. An explicitly selected missing provider never falls back
to an active ref. Unknown names and cyclic/conflicting inheritance error.
A profile extends one named parent and replaces named roles explicitly.

Where closure storage is needed, callbacks are append-only by fully qualified
declaration name and available only through their current environment binding.
They do not store active selection. Cache by environment/profile; never
temporarily set/restore active refs. Test standalone Typing from private clean
artifacts and a Typing-only importer elaborating judgement-instance notation,
without Consumer, Engine or native dependencies.

**Selection is authored per source.** Use a project default pair
`[lean].profile`/`profile_imports` and an optional pair under
`[lean.sources."<project-relative C path>"]`. Source overrides project as
a unit; absent both means legacy with its normal assembly. Partial pairs,
unknown sources/profiles and missing profile imports error. No implicit
per-function or command-line override is introduced. Imports must be existing
side imports or declared package dependencies; selection does not acquire files.

Print the selected imports and `set_option refinedc.profile "<qualified name>"`
in **both** generated specs and proofs. Options are local to the compiling
module; imported or rebuilt dependencies cannot select their caller's producer.
Regeneration reads the same settings and copies side files unchanged.

Migrate the existing distinct customizations with that first `can_solve`
change: `t01_side_extra` declares a named profile selecting its
`below`-unfolding callback; `mutable_map_extra` declares another selecting
`naive_solve`. Their source entries import/select them, with an explicit
legacy or native parent. Remove both raw `can_solve_hook_ref.set`
initializers. Old sources without ref customization retain the legacy default;
customized sources need explicit settings and regeneration. Direct writes to a
migrated role fail with a migration diagnostic.

Side helper proofs use their own local profile after importing/declaring it,
or explicit native tactics; the C source's option is never injected into them.
A callback invoked later reads its caller's selection. Test both customizations
in one consumer, including generated specs/proofs and side helpers, in both
import orders and one elaboration process. Removing one source entry cannot
activate the other's profile.

Only after broad retirement can full import isolation be claimed. Unmigrated
mutation remains a stated release obligation; trace/profiling refs are separate.
These profile overrides migrate actual source customizations; ordinary
instances, model equations and side lemmas remain the normal author interface.

### Model foundations and generated parameters

**Finite multisets.** Integrate Mathlib's existing `Multiset` and mathematical
library through a small, explicitly imported RefinedC compatibility module.
First test Mathlib `v4.35.0` beside the current proof stack, with narrow imports,
matching toolchain/shared dependency pins and explicit operation correspondence.
Iris's existing `ListPerm` establishes that no new quotient implementation is
needed, but is not the selected default merely because it is already available.
Do not duplicate either library's mathematics or globally replace Iris instances.
Preserve multiplicity: a set or raw list is not the contract of
`paper_example_2_2`. Document the stdpp correspondence by equal element counts,
distinguish additive union from maximum-count union and count inclusion from
Mathlib's membership-only subset relation, and retain `DecidableEq`
where the existing interface requires it. Demonstrated missing automation
belongs above this foundation, not in semantics. Acceptance is the entire generated `free` proof with its
ordered-chunk invariant and duplicate-size cases, plus a multiplicity-changing
false specification. Quotient equality uses only the allowed standard axioms.

**Scheduler.** In the scheduler's side files, replace `axioms.v` with
`scheduler_interface.lean`. Define `PacketID` and an explicit
`SchedulerModel GF` record containing `currReadIndex : Nat → IProp GF`,
`isErrno : Int → IProp GF`, `identifyType : PacketID → Nat`, and a field
proving the donor's exact bound on `identifyType`. Keep `PacketArrivals` as
a separate parameter with its existing function. Definitions in
`basic_definitions.lean`, `message_extra.lean`, `priority_extra.lean`,
`scheduler_extra.lean` and `fdsched_extra.lean` take the relevant model
parameters; projections/lemmas may retain donor-facing names.

Ported headers supply `rc::context` binders for the model and arrivals.
Thread the same arguments through generated recursive types, unfolding lemmas,
instances, function specs, caller premises and `type_f` theorems. Do not make
constants with arbitrary chosen bodies, add a global axiom or use a default
model instance. The generated declarations must be visibly universally
parameterized, including property fields used only by proofs.

The printer currently infers class dependencies by scanning side-file text.
Do not rely on that heuristic to infer new abstract assumptions. First exercise
the existing explicit `rc::context` and `rc::instantiate` paths and inspect
elaborated declaration types. Keeping the classifier bound in an explicit model
may retain it without a new annotation feature. If a proof-only parameter is
lost, identify the exact path and propose the narrow retention change before
implementation; a new include-list mechanism is not presumed necessary. Unused
parameters are omitted deliberately, with no warning suppression. Test two
distinct models in one consumer, a missing bound proof and a callee with a
mismatched model. The [scheduler charter](../SCHEDULER-CHARTER.md) defines the scope.

The twenty scheduler theorem obligations remain conditional on exactly those
source abstractions and external function specs. `read`, `__builtin_errno`,
`fcntl` and the user callback have separate specification obligations.
In particular, the donor errno spec's fresh-owned-pointer assumption must remain
visible; these theorems do not verify a real OS integration. A concrete model
witness demonstrates consistency, not applicability to that OS. No additional
premise may merely hide a failing scheduler proof.

### Source/specification comparison and frontend contract

The comparison boundary is each pinned source definition, its emitted Caesium
code, its contract (parameters, ownership, pre/postconditions), invariants,
manually ported Lean annotation holes, imported model definitions, and external
assumptions, under A1/B1 and the separately ratified frontend policies. It is
not a verified C frontend or a general Cerberus equivalence theorem.

For each family, the implementer supplies the donor source/annotation and Lean
counterparts; an independent reviewer checks them before claiming completion.
Use the existing code/regeneration comparisons for code, and direct term review
for annotations and assumptions. When representations differ, prove the
necessary Lean correspondence property against a mathematical specification of
the donor operation and review that specification against the pinned donor.
Do not describe a Lean theorem as a cross-kernel Coq equivalence proof.

| Family owner | Required counterpart work with its complete proofs |
| --- | --- |
| Pointer/call and arithmetic slice | Review mixed argument order, layout/bounds, casts, signs, division and A1/B1 premises; reuse expression/substitution equality lemmas and bitfield equality certificates. |
| Lists, trees, maps and sorting | Review constructor equations and invariants; prove membership/relation meaning (as S3's `leftmost_iff`), permutation/filter and invariant-transport facts, sorted concatenation and changed index conventions. Sortedness is not permutation-invariant. |
| Multiset allocator | Count interpretation of the carrier, union multiplicities and ordered-tail invariant; compare all ownership constraints in `free`. |
| Scheduler and external resources | Pair each abstract field/property with its donor declaration, and audit parameter propagation and imported syscall/allocator/callback specs; retain conditional applicability. |
| Page allocator and Coq-only groups | Classify each admitted/axiomatic item; prove it or expose the exact justified source premise. Port substantive statements and proofs, including the Lithium toy-language assumptions, without project axioms. |
| Each remaining corpus family | Review its annotation holes, manual proof provenance, model/spec terms and assumptions with its implementation; no family inherits correspondence from a green build alone. |

Retain a short conclusion and reproduction command with each family, not giant
trace/term inventories or another gate. Unresolved correspondence is an open
release obligation even if Lean checks.

The public frontend continues the RefinedC annotation grammar with Lean terms,
Lean tactics/lemma names and explicit side imports. Document contexts,
refinements, abstract parameters, loop/block/assert hints, manual/trusted/skip/
inline outcomes, namespaces and multi-file dependencies. Unsupported options
and annotations fail explicitly; `rc::require` remains documented as
non-operative for Lake dependencies, and the working recipe lists imports.
Qualified manual-proof names should be supported by a scoped parser/printer
change to remove the current root-name collision in multi-file consumers.

Implement the two missing donor analyses in
`AilToCaesium/Analysis.lean`, invoked on typed Ail before lowering: possible
block-local-address escape and evaluation-order non-determinism. Match the
pinned analysis's supported warnings with location/counterpart fixtures; these
are conservative warnings, not soundness proofs or new semantic refusals.
Enable them by default and implement `--no-extra-analysis` honestly.
Keep `--no-locs`/`--no-mem-cast` explicit unsupported options unless separately
selected. Neither a green corpus nor warnings repair the character mismatch.

## R1 — Correctness, reference setup and durable workflow

These workstreams can proceed alongside the first architecture implementation;
none needs an alternate backend:

1. Keep the S0 fixes and S3 example. Implement source inventory at frontend
   traversal and a structured CLI result reconciled with required theorem names.
   Every definition gets a source outcome: normal/manual/trusted,
   skipped-or-unannotated, or inline. Report checked/stuck/error and unknown
   manual/addition provenance separately. Inline is never a standalone theorem.
   **Proposed separate owner decision:** default `check` exits nonzero on an
   intended theorem failure, generation/
   dependency/trust failure, or zero checked theorems; an explicit
   `--allow-no-theorems` permits successful source-only checks and reports zero.
   Named required theorems still fail if missing, duplicate or inline.
   `--no-build` reports generated/unchecked, never verified. The zero-theorem
   exit-policy change is separate from any component-freeze exception.
2. Resolve the character mismatch via upstream consistent `HafniumImpl`
   selection and reviewed repin, as
   [NORMALISATION](../../AilToCaesium/NORMALISATION.md) requires. Check case-label
   and array-bound values end to end. A blocked upstream dependency goes to
   the owner for an explicit supported-domain decision; this design does not
   authorize a new refusal policy or silently narrow release.
3. Reconstruct a checkout-local pinned Rocq reference, reconcile identities and
   source assumptions, and measure one fresh baseline.
   [DONOR-REPORTS](../DONOR-REPORTS.md) gives historical versions, not a validated
   lock. Network provisioning is an external prerequisite, not a consumer/runtime
   dependency or new trust gate.
4. Implement the public analysis/annotation changes and source/spec review above.
   Cover absence of warnings where appropriate as well as warning/refusal cases.
   Build the spinlock-plus-allocator multi-file recipe with qualified manual
   proof names and explicit dependencies.

The CLI result belongs to source/theorem identities, not tactic names or timing
traces. Thus coverage, actionable locations, regeneration safety and required
theorem checks survive a future architecture change. A stale successful result
must be invalidated when generation fails.

## R2 — Deliver the selected architecture and migrate accepted proofs

The [first executable brief](AUTOMATION-STARTER-WORK.md#first-implementation-deliverable)
separates the first code deliverable from the whole R2 milestone. The first
increment closes `quicksort`, `append` and `partition` through ported annotations
and reusable support using existing interfaces. It needed no new pure dispatch,
profiles or native-only premise. A genuine residual
obligation must justify any new component; selectable variation then triggers
the narrow migration contract above. The second increment closes unchanged
`kvm_pte_table` through a narrow shared-reflexivity correction. The third closes
unchanged `ptrs2` by keeping let-unfolding conversion proofs local to the changed
value, with pointer/list/model controls. These initial risks now pass.
Retiring the other active refs remains the next architectural scope and needs
its own approval under the freeze. The subsequent pointer/list corrections and
shared reversal support landed independently of that migration. Full import
isolation still requires completing the registration migration.
All three complete risk witnesses belong to R2's
first milestone, not after broad migration.

`member` and `ptr_id_test` now pass; shared Lean support replaces the two
tutorial reversal additions. The manual spinlock classification is preserved.
The remaining complete list client `test` still exceeds its original budget;
performance implementation remains parked and is not a prerequisite for the
next model-family increments. It remains an open parity obligation. Preserve
all accepted roots, their original specifications and assumptions, standard
axioms and fresh replay. S3 must still work as an external package with
renaming/regeneration and its negative controls. Preserve libxml2's accepted
results separately.

Migration changes annotation tactic holes and shared side support, then
regenerates with `scripts/check-consumer-input.sh --refresh <sources>`.
No hand-written per-function replacement for a donor-automatic generated
proof. Old theorem names and statements remain stable; route metadata records
legacy/native/manual/extension/assumption provenance. For scheduler parameters
and universe repairs, compare the changed Lean type explicitly with the donor's
quantification rather than calling it byte-identical.

`ptrs2` now passes whole-theorem kernel checking at its existing limit.
Preserve the let-unfolding controls in [the repair record](PTRS2-REPAIR.md);
faster tactic execution or a larger limit is not acceptance.

When introduced, the new package joins the **existing** `scripts/check.sh` gate
in that same commit: add `CaesiumAutomation` to `PACKAGES` in dependency order,
which also includes its sources in the trust scan; build its default root with
all delivered public native modules imported. Extend
`scripts/check-consumer-axioms.lean` to import that root and include defining
modules prefixed `CaesiumAutomation`, auditing every theorem and
definition/opaque declaration and rejecting declared/nonstandard axioms.
Run `leanchecker --fresh CaesiumAutomation` within the same gate as well as
the existing consumer theorem roots; import reachability alone is not an axiom
census. Update the existing package/dependency setup enumeration and consumer
manifests where required. As new native modules land, add them to that root.
This extends build/scan/census/replay coverage, not the number of gates.

There is no standalone alternate-producer experiment requested now. Current
evidence justifies this component path but **does not prove its end-to-end
feasibility**. Nested bitfield output and the pointer kernel-cost witness now
pass with the preserved reasoning spine. If either regresses during migration,
stop that acceptance item and identify its cause, including genuine
implementation/control-flow defects as well as missing rules/lemmas or
representation/correspondence issues. Any needed experiment must name the
component, complete failing theorem and control,
unchanged statement/budget, and how its result changes the proposed repair.
No automatic solver arm, wider freeze exception, budget ladder or alternative
program producer follows from a failure.

## R3 — Complete foundations, corpus and authoring

R2's three initial principal-risk proofs are complete. The Mathlib
`paper_example_2_2/free` proof and the reviewed correction to its
[composition finding](MULTISET-COMPOSITION-REVIEW.md) are
[landed on local main](LANDING-MULTISET.md) under the [multiset charter](MULTISET-CHARTER.md).
In parallel where independent, establish scheduler
parameter flow and its first `npfp_enqueue`/`receive_one_message` proofs (the
classifier call/bound and both abstract Iris predicates), then all twenty
intended proofs. Neither the multiset library nor scheduler assumptions wait for a
full-corpus solver sweep.

Use the fresh inventory to finish arithmetic/bounds, recursive structures,
sorting/quantified propositions and remaining typing/resource cases through
representative complete generated proofs, then their dependents. Start
arithmetic with complete `tag_of` and `BIT`, signed-bound/independent-exponent
controls and false goals. Add reusable equations and proved lemmas before adding
another search mechanism. A moved first failure is still an open theorem.

Include the universe-polymorphism repair required by `examples/tests/test_fn_params`
as a separately reviewed interface exception in `FunctionTyping.lean` and its
dependent rules, with unchanged logical quantification and adequacy obligations.
No stronger pure solver fixes a specification that cannot inhabit the current
universe. Investigate resource-cost cases through whole terms and sharing, not
increased limits.

Treat the page allocator's eight admitted items, scheduler's four axioms and
Lithium tutorial's fourteen toy-language axioms as explicit historical source
obligations. Prove counterparts or expose justified matching premises; arbitrary
new premises, weakening or project axioms do not complete an intended theorem.
Include both Coq-only groups substantively, excluded/no-proof files with reasons,
and the family correspondence reviews. The target remains every intended
obligation in the reconciled upstream population.

Finish the annotation reference and external extension/multi-file tutorials
against the implementation. Optional dependency discovery, editor integration
and installer bundling follow release blockers; small producer-independent QoL
may proceed when it does not displace them. No proof-state editor protocol or
large diagnostic framework is required.

## R4 — Validate and release; then extend

Independently review the candidate with unrestricted scope and disposition every
finding. Run `scripts/check.sh` (builds, allowed axioms, fresh kernel replay)
and relevant existing reports, a fresh full selected-corpus run, and an
independent pinned consumer against the release revision. Publish the coverage
conclusion, code/spec/model comparison boundary, assumptions, limitations and
reproduction commands. Open intended proofs, trust findings and mismatches in
the claimed domain block completion. Local landing and publication each need
explicit owner approval; no new gate or dashboard is proposed.

The later `cerberus-compat` track needs separate semantic selection, imports
and correspondence/adequacy obligations. A1/B1 and the alignment example remain
groundwork. Select one additional capability with a local policy, explicit
frontend selection and a separately tested experimental package in this
repository. The downstream `cerberus-caesium` project consumes this machine
for its driver refinement and certificate work. Proof-production profiles must
never silently select different semantics.
