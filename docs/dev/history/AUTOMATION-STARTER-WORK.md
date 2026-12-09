# First release implementation brief

**Quicksort, nested bitfield and pointer kernel-cost increments implemented and
independently reviewed.**
The owner accepts preserving RefinedC's architecture with composable extensions.
The implementations landed on local main from reviewed candidate `529eb36`;
see the [combined landing record](LANDING-REASONING-SPINE.md).
Conditional component work and later scopes remain separate decisions.
The approved next increment is the reviewed
[small-consumer coverage and parity scope](SMALL-CONSUMER-SCOPE.md).
[The roadmap](AUTOMATION-DESIGN.md#r0--retained-architecture-and-proposed-component-contracts)
retains the release dependencies and component contracts.

## Evidence already available

S0's consumer CLI fixes are landed. S2 separates ground arithmetic, membership,
pointer reification, model equations and kernel checking. S3 checks three
external tree functions using ordinary instances and explicit side lemmas.
Do not repeat them as prerequisites:
[bug pass](STARTER-BUG-PASS.md), [frontier](../AUTOMATION-FRONTIER.md),
[external model](../../../examples/tree-model/README.md).

Two unchanged whole-module probes in the architecture cycle informed the risk
selection: `kvm_pte_table` still stops under an existential bitfield
normalization result; tutorial `quicksort` reached permutation/sortedness
obligations and an untranslated tactic. Both failed under existing budgets and
6 GiB caps. The roadmap records their scope and reproduction commands.
Those are baseline results. The first increment now closes the complete generated
quicksort proof through source annotations and two reusable transport lemmas;
see [the consumer documentation](../../CaesiumConsumer/README.md#quicksort-annotation-port).
The second increment closes unchanged `kvm_pte_table` by correcting protected
witness assignment in shared reflexivity; see [the repair](BITFIELD-REPAIR.md).
The third closes unchanged `ptrs2` by correcting the shared let-unfolding proof
certificate; see [the repair](PTRS2-REPAIR.md). No new normalizer or dispatch was
needed. No donor execution or fresh full-corpus score is claimed.

## First implementation deliverable

**Close the complete generated tutorial `quicksort` proof by porting its
annotation strategy and composing existing mathematical support.**
Deliver complete generated `append` and `partition` controls; preserve existing
pointer/list/S3 model outcomes. New pure dispatch, profiles and an invented
native-only premise are not prerequisites if the existing interfaces suffice.

This is narrower than R2. Complete `kvm_pte_table` nested bitfield production now
passes, as does the `ptrs2` kernel-cost witness, with validation tracked
in [the repair record](PTRS2-REPAIR.md). Component variation justifies narrow
dispatch when needed; broad registration retirement follows the
principal-risk proofs. Program/ownership reasoning, witness inference and
phase-across-goals scheduling stay in the existing spine.

<a id="s4--pilot-arithmetic-preprocessing-at-the-existing-solver-seam"></a>

The former S4 arithmetic-preprocessing proposal was superseded by the sequence
below. This anchor is retained for old links, not as an implementation scope.

### First code step: files and behavior

1. Port the tactic annotation in
   `AilToCaesium/examples-lean/tutorial/quicksort_solution.c`.
   Its three mathematical support lemmas already exist in
   `AilToCaesium/examples-lean/tutorial/list_proofs.lean`; retain their statements
   and the donor's proof decomposition:

   - apply `sorted_append_middle_el` to the concatenation, using recursive
     sortedness hypotheses directly for the two sorted sublists;
   - transport permutation-invariant properties such as `Forall` bounds
     along the recursive `List.Perm` hypotheses, using proved congruence/
     transport facts in place of the donor's `list_perm_subst`/setoid tactic;
   - use `filter_permutation`, `Forall_filter` and existing `lia` support
     for the remaining mathematical conditions, with existing empty-list facts.

   Permutation does not preserve sortedness and is not list equality.
   Add only missing reusable transport facts or small compositions of existing
   Lean tactics; no generic setoid runtime or quicksort-shaped solver dispatcher.
   Keep the strategy in the source annotation and reusable side support, then
   regenerate the committed consumer copies. No handwritten function proof.

2. Compose through ordinary imported lemmas, `rc::lemmas`/Lean tactic holes,
   existing `hint_rewrite` sets and rule/simplification instances. A library
   does not replace `can_solve` or require its own profile. Do not mandate
   `GroundArithmetic`, `Collections` or `Permutation` modules, new lemma
   attributes, or a general `grind only` fallback to fill an anticipated plan.
   If a residual obligation remains, identify its cause, such as a missing
   rule/lemma, representation/correspondence issue or implementation/control-flow
   defect, before proposing more machinery.

3. Require complete generated `quicksort`, `append` and `partition`, unchanged
   specifications/assumptions and preserved existing regression outcomes.
   Add `refinedc_lean.tutorial.quicksort_solution.generated_proof_quicksort`
   to both `CaesiumConsumer/lakefile.toml` and
   `CaesiumConsumer/CaesiumConsumer/Theorems.lean`, alongside the existing
   `append`/`partition` roots, so the normal build and existing census/replay
   include the new headline theorem.
   Run the existing axiom/replay gate on accepted roots and regeneration
   comparisons. The known untranslated annotation is the first repair target;
   this is not evidence that it is the last one.

**Authorized first scope:** the quicksort source annotation, necessary reusable
side support in `list_proofs.lean`, regenerated consumer copies,
`CaesiumConsumer/lakefile.toml`, `CaesiumConsumer/CaesiumConsumer/Theorems.lean`
and focused documentation/fixtures. No frozen engine/carrier or dispatch change
is currently justified for this first step. If the complete proof exposes such a dependency,
report the exact additional scope before implementing it. No resource increase,
semantic change, new premise or default-policy change is included.

### Conditional component work and its contracts

A demonstrated missing component can justify the following work, with its own
scoped approval. These are retained designs, not first-deliverable prerequisites.

1. **Thin pure adapter, only if needed.** `CaesiumAutomation/Native/Pure.lean`
   delegates to existing Lean/RefinedC facilities with explicit mathematical
   inputs and pinned existing dependencies. It is not a second generic
   search/rewrite/arithmetic/unification
   runtime or a per-example pattern matcher. Additional arithmetic/collection/
   permutation modules contain only reusable pieces required by actual
   obligations. `grind only` may solve a demonstrated obligation; it is not
   an architecture or automatic catch-all. Keep `lia` then `omega`, including
   existing negation/division behavior. Ground-power support belongs with
   demonstrated `tag_of`/`BIT` needs, not an assumed quicksort prerequisite.

   Pure closure accepts a `Prop` with no unresolved incoming expression or
   universe metavariables in its target or used context except its proof hole.
   It commits only a complete proof, assigning only that hole; no residual/
   shelved goals or forbidden context changes. Ordinary inability rolls back
   and no-matches. Claimed success violating the contract rolls back and errors,
   without fallback. Other errors/resource failures propagate. Normalization
   instead returns a result and equality proof through its existing interface;
   partial rewriting is not successful closure.

   If a native phase is added, keep `solve_goal` preprocessing in its current
   **phase-across-all-goals** order. Add it after the last `case_match` phase,
   immediately before `liAllGoals (refined_solver liLia)`, preserving no-match
   goals in order. Legacy selects a no-op. Both the generated tail and
   `rc::lemmas` use this entry; retain `liApply L; solve_goal; liAllGoals done`
   and ordinary-failure rollback. Test a newly created closed premise requiring
   the delivered capability, plus the dependent `min_array` lookup/bound case:
   a later premise must still assign the hole needed by the earlier bound.
   A native pass only before `liApply` is insufficient.

2. **Narrow selection when components actually vary.** Migrate only the varying
   `can_solve`/pure roles in `CaesiumLithium/{hooks,solvers}.lean` and
   `CaesiumTyping/Automation.lean`, or the bitfield role when that varies.
   Lower packages own immediately usable environment base bindings; `legacy`
   has empty overrides and needs no Consumer. Missing chosen providers error.
   All other active refs, including `ProgramJudgements` and Engine/Carriers
   initializers, remain until the later migration: this is partial isolation.
   No search-order, enumeration, shelving or callback-signature change.

   When component selection is introduced, implement the roadmap's project
   profile/import pair and atomic source override under
   `[lean.sources."<project-relative C path>"]` in `scripts/refinedc-lean`
   and `AilToCaesium/{Main,LeanPp}.lean`. Source wins, then project, then legacy;
   partial/unknown/unavailable entries error. Emit local selection and imports
   in generated **specs and proofs**. Dependency imports cannot select callers;
   authored side helpers use their own local selection or explicit tactics.
   Regeneration preserves side-file bytes.

   When `can_solve` migrates, replace the raw setters in
   `CaesiumConsumer/examples/tutorial/t01_side_extra.lean` and
   `AilToCaesium/examples-lean/examples/mutable_map_extra.lean` with distinct
   named profiles for their existing `below`-unfolding and `naive_solve`
   callbacks, add source settings and regenerate. Profiles are declarations,
   not import side effects; direct writes to migrated refs diagnose migration.
   These are actual source customizations, not the normal library interface.

   Acceptance includes both customizations in one consumer, both import orders,
   generated specs/proofs and side helpers, with a fixture distinguishing the
   callbacks. Cover source/project/legacy precedence and invalid entries.
   Build standalone Typing including `Places.type_place_id_inst`, plus a
   Typing-only importer of judgement-instance notation. Keep false-goal,
   transaction/contract-error and existing enumeration/extern controls.

3. **Integrate a new package into the existing trust gate when introduced.**
   Add `CaesiumAutomation` to `scripts/check.sh`'s `PACKAGES` in dependency
   order for build/source scan; its root imports every delivered public module.
   Extend `scripts/check-consumer-axioms.lean` with the root import and
   defining-module filter, auditing all theorem/definition/opaque declarations.
   Add fresh `leanchecker` replay of that root alongside consumer roots.
   Update manifests and setup/build enumeration. Import reachability alone is
   not an axiom census. This extends the existing gate, not the number of gates.

## Remaining R2 milestone and dependencies

These are subsequent scopes within the existing roadmap, not prerequisites for
the first code deliverable. Design and extension need their named approval;
narrow corrections follow the standing rule in [AGENTS.md](../../../AGENTS.md).
The pointer/list parity repairs below do not depend on registration retirement
and may proceed first or independently within their authorized scopes. Broad
retirement is required before claiming full import isolation.

1. **Preserve the completed nested data production and kernel-cost witnesses.**
   Nested bitfield production is complete through the existing
   `CaesiumLithium/bitfield.lean` composition of conditional `bf_*` rewrites,
   `eq_refl` and its two extern adapters. The shared reflexivity correction
   restores protected witness assignment; no separate `Native/Bitfield.lean`
   or dispatch is justified by this witness. Keep the focused controls below
   when changing shared support.

   For known-input calls, preserve normalization to a result plus equality proof,
   all conditional premises, assignment only to the designated result, shelves
   and continuation behavior. Existing cloned primitives retain RefinedC's
   unification behavior, including inference on either side of an equality;
   the strict no-input-guessing contract applies to a separately introduced
   normalizer, not a new restriction on every legacy call. Retain deterministic
   single-success semantics and
   rollback on failed output unification; no engine-algorithm or extern
   enumeration change is implied. Acceptance remains complete `kvm_pte_table`,
   with `kvm_pte_valid` and output/shelf/continuation controls. Its callee specs
   stay explicit; completing `BIT` and other callees is still corpus work.

   The `ptrs2` diagnosis cleared the substitution/code-map bridges and isolated
   a whole-let conversion in the existing shared `liUnfoldInLet` primitive.
   Its narrow correction uses Lean's existing `let_val_congr` theorem, keeping
   the continuation body a parameter during kernel checking. It falls under
   the standing corrective-fix exception and adds no solver machinery.
   Preserve this complete unchanged theorem at its existing limit, with the
   generic let-unfolding controls recorded in [PTRS2-REPAIR](PTRS2-REPAIR.md).
   Whole-theorem kernel acceptance remains required; faster elaboration alone
   is not success. No statement, code-map representation or limit changes.

2. **After those principal proofs, retire the remaining active refs.**
   Convert `hooks.lean`, `carriers.lean` and direct callers,
   Engine/Carriers `Register.lean`, and Typing's
   `ProgramJudgements.lean`, `Automation.lean`,
   `AutomationProofState.lean` and `AutomationSolvers.lean` to package-owned
   environment base bindings. Scope is dispatch/registration, not callback or
   search behavior. Include all active setter sites found in the source;
   trace/profiling storage is separate.

   `ProgramJudgements` must install its judgement-conversion binding
   immediately after its definition, before `Places` consumes it. Lithium's
   explicit defaults plus imported lower-package bindings work without a
   complete Consumer profile. Consumer assemblies only import/validate their
   required roles. Duplicate incompatible bindings error; missing explicitly
   chosen providers error; no global fallback. Repeat standalone Typing and
   Typing-only importer acceptance from private clean artifacts.
   Then test full legacy/native mixed import order and different selections
   in one process. Full import isolation is a claim only after this stage.

3. **Finish pointer/list parity and accepted-proof migration; independent parity repairs need not wait for step 2.**
   Approve the `W.of_expr` wrapper-list round trip in
   `CaesiumIris/tactics.lean` using `to_expr_list_eq_map` and expression
   equality. Preserve mixed address/arithmetic argument order and evaluation
   structure in `ptr_id_test`; unsupported structure still refuses.
   Complete list `member`/`test`, both reversals and reusable support,
   then all 33 donor consumer functions and the separate alignment proof.
   Keep manual spinlock, native/addition provenance and accepted libxml2
   roots distinct. Do not relabel additions as parity without comparison.

   Preserve all S3 functions, renamed modules, source editing/regeneration and
   both negative controls in an independent consumer. Only after R2 acceptance
   and a separate default-policy approval may new projects select
   `release-v1` by default. Direct ref-write migration remains explicit.

For every accepted root, compare statements and source/spec/model counterparts,
run axiom checks and fresh replay under `scripts/check.sh`.
Regenerate with `scripts/check-consumer-input.sh --refresh <sources>`, inspect
diffs, then run the non-refresh comparison. Add each new native module to the
audited/replayed package root. Retain conclusions and reproduction commands,
delete traces/term dumps and coordinate capped jobs. Full-corpus runs belong at
milestones, not every edit.

If `ptrs2` or nested bitfield production regresses during migration,
identify the cause, including implementation/control-flow defects as well as
missing rules/lemmas or representation/correspondence issues, before broad
retirement. Any needed experiment must name the complete proof/control,
unchanged statement/budget and how its result changes the proposed repair.
Failure does not authorize another solver arm, producer or silent exception.

## Independent release dependencies

R1 coverage, pinned reference reconstruction, character correction under the
upstream-switch/repin policy, frontend analyses and multi-file authoring can
proceed within their own authorizations. The recommended zero-theorem
nonzero exit policy with `--allow-no-theorems` is a **separate owner decision**,
not any component-freeze exception. Source inventory must cover mixed/zero/
trusted/skipped/inline/false-specification outcomes, required/duplicate names,
generation failures and unknown provenance without stale success.

R3 integrates Mathlib's multiset carrier with donor-facing support and completes
`paper_example_2_2/free`, and scheduler parameter flow through
`npfp_enqueue`/`receive_one_message` then all twenty intended proofs.
The [multiset](MULTISET-CHARTER.md) and [scheduler](../SCHEDULER-CHARTER.md)
charters specify those increments. The Mathlib multiset increment is authorized;
scheduler implementation still requires separate approval. Test the existing named
context/instantiation paths before proposing a printer interface change;
proof-only retention metadata is conditional on a demonstrated gap. Complete
`tag_of`/`BIT`, the universe repair for
`test_fn_params`, remaining family proofs and both Coq-only groups with
source/model/assumption review. A stronger solver does not replace foundations.

R4 remains independent review, the existing trust gate, complete selected
population and an independent pinned consumer. Intended open proofs, promised
frontend gaps, character inconsistency and source/spec/model mismatches block
release. Main landing and publication each require explicit owner approval.
