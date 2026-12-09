# Proposed workstreams for a useful RefinedC tool

Proposal against main `8c5a242`. This is source and plan inspection, using the
recorded validation below; no new proof build, corpus run or upstream fetch was
performed. It does not authorize implementation, freeze exceptions, changed
semantics or budgets, landing, or publication.

The subsequent [upstream-parity planning checkpoint](CORPUS-REFRESH.md) supplies
fresh Lean outcomes and the next multiset/scheduler charters. Use the updated
[roadmap](../AUTOMATION-ROADMAP.md#next-delivery-sequence) for delivery order; this
document retains the wider workstream and full-libxml2 comparison.

## Recommendation

Organize delivery around **a dependable external verification project**, then
**composable model libraries and complete capability families**. Make the
industrial workload a deliberate product choice rather than a sequence of
isolated proof wins.

The first implementation scope should be **source coverage and a reliable
consumer result contract**, using the existing verifier. Coordinate the known
frontend implementation-selection problem immediately alongside it. The next
architecture increment should be **module-local automation registration**, with
an external composition witness. Replacing search or the program-typing
producer has no demonstrated prerequisite role in these outcomes.

For libxml2, recover selected model/contract material and establish a maintained
public RefinedC consumer before expanding the library campaign. A whole-library
ambition is meaningful, but requires an explicit choice of what 100% means and
would reorganize the project around library-wide proof obligations. The section
below gives that alternative a concrete path; it is not achieved by merging the
archive or by getting all its extracted C files through the frontend.

This changes the previous assumption that the next implementation must be broad
engine-related refactoring. Registration remains needed for the specified
release, but source coverage produces a durable user capability now. Ordinary
model-family work can also proceed without waiting for all registration changes.
The accepted goal of covering all upstream RefinedC examples remains; preview
milestones do not silently redefine full-release completion.

## What we have

| Asset | Evidence and limit |
| --- | --- |
| Semantics, Iris, refinement typing, generated proofs and adequacy | Core packages and the existing build/axiom/fresh-replay gate. Adequacy has explicit premises; this is not a verified C frontend or a Cerberus-driver refinement theorem. |
| Independent consumer path | `init` pins an exact Git revision; `check` translates, builds, audits and replays successful proofs. Setup and an external model consumer have been validated. Multi-file use still depends on explicit source/side-file imports and command ordering. |
| Small consumer | Latest landing: 32 of 33 donor-source functions, plus the separate alignment proof; `sl_init` retains the donor manual route. Reversals use shared Lean support. `test` remains an expected timeout outside accepted roots. |
| Nontrivial existing automation | Quicksort, nested page-table bitfield production and the pointer kernel-cost witness now pass through the existing spine. No new generic solver was needed for those witnesses. |
| External models | Three tree functions use ordinary model instances and explicit lemmas. Independent renaming, regeneration, missing-support and false-postcondition controls passed. This establishes an extension route, not effortless support for arbitrary models. |
| Larger corpus | 206/296 donor-route closures plus five additions are historical. Do not add recent small-consumer gains to that numerator without reconciling identities and provenance. |
| Active libxml2 Lean work | Models, annotations, accepted proofs and owned clients are already on main. Historical surface result: 18 donor-route + two addition-assisted + five stopped, out of 25 targets; 14 had substantive behavior contracts. Accepted libxml2 roots were covered by the latest landing gate, not a fresh 25-target census. |
| Product gaps | `check` may exit zero after checking zero theorems; no complete source-definition inventory is reconciled against proof results. Different side files mutate the same process-wide hook. Frontend implementation consistency and substantial model/corpus obligations remain open. |

Evidence: [latest landing](LANDING-SMALL-CONSUMER.md),
[reasoning-spine landing](LANDING-REASONING-SPINE.md),
[external tree consumer](../../../examples/tree-model/README.md),
[CLI](../../../scripts/refinedc-lean), [donor baseline](../donor-baseline.md), and
[active libxml2 account](../../AilToCaesium/examples-lean/libxml2/surface/README.md).
The roadmap now uses the latest small-consumer landing and corpus refresh.

## Compare the investments

Scale describes engineering shape, not a calendar promise: **bounded** means an
existing interface and focused witnesses; **cross-cutting** spans packages or
the source-to-result path; **program** means several capability increments with
unresolved proof work.

| Workstream | User/release payoff | Dependencies, durability and uncertainty | Decision |
| --- | --- | --- | --- |
| Source inventory, required theorems and reliable results | CI can require actual theorems and distinguish verified, trusted, omitted, inline and failed bodies. | Cross-cutting frontend/CLI feature with a concrete observable contract. Survives backend changes. | First implementation scope. |
| Consistent frontend implementation selection | Removes a known accepted-input correspondence problem for character-sensitive constants. | Upstream/pin integration plus focused end-to-end witnesses. Durable correctness work; requires coordination. | Immediate parallel dependency track; resolve before claiming the affected domain. |
| Registration/import isolation | Independent extensions coexist without one source changing another source's implementation. | Cross-cutting migration preserving callback contracts and search order. Durable even if the implementation behind a role changes. Requires scoped freeze approval. | Next architecture increment with a composition witness. |
| Search/interpreter/proof-state redesign | Could address a demonstrated inference or representation obstruction. | Large compatibility and inference-order burden. Current principal witnesses pass; the measured list-client hotspot is outside core search. | Do not select a rewrite without a named capability obstruction and comparative evidence. |
| Model foundations and upstream families | Enables classes of programs and advances the all-examples goal. | Existing multiset support offers a bounded start; scheduler parameter flow is cross-cutting; remaining families form a program. Mathematical support survives engine changes. | Start complete family increments; independent work need not wait for all registration changes. |
| Selected libxml2 recovery | Demonstrates meaningful API ownership and call composition on substantial library code. | Active Lean work exists. Archive recovery needs contract, assumption and source review. Whole-library completion is a separate program. | Choose a public consumer slice, not an archive merge. |
| Authoring documentation, multi-file support and source diagnostics | Users can annotate C, extend models and understand failures without internal knowledge. | Ship with the workflows they explain. Qualified manual proofs and the missing frontend analyses have real functionality; editor protocols do not unblock current goals. | Integrate into milestones, not a freestanding polish campaign. |
| `cerberus-compat` and broader C/driver coverage | Longer-term capabilities beyond upstream RefinedC. | Separate semantic/import/correspondence and repository-ownership decisions. A1/B1 are groundwork, not that mode. | Later explicit track unless an industrial target justifies advancing a particular capability. |

The implementation mismatch is recorded in
[NORMALISATION](../../AilToCaesium/NORMALISATION.md),
[HafniumImpl](../../AilToCaesium/AilToCaesium/HafniumImpl.lean), and
[the upstream request](../upstream-tray/02-cerberus-lean-implementation-switch.md).
The relevant witnesses are `a12_char_case` and `a13_char_array`. Read-only local
inspection finds signed `Char0` in the pinned producer and unsigned `char` in
this helper; the locally available newer upstream checkout still has that line.
This is not a claim about un-fetched upstream development. An unavailable fix
requires an explicit supported-domain decision, not a silently added refusal
or an unreviewed A1/B1 change.

## What the engine work should mean

Separate implementation ownership from inference behavior and new capability.
`t01_side_extra.lean` and `mutable_map_extra.lean` install different values in
`can_solve_hook_ref`. Fresh per-source processes reduce some exposure; they do
not establish composition of independently authored support in one environment.
Registration isolation addresses this directly. Replacing `Search.lean` does not.

Its acceptance outcome should be an external consumer with two distinct
customizations and ordinary model libraries: both import orders work; each
source uses its declared selection; dependencies cannot select their caller's
implementation. Standalone Typing still elaborates without Consumer/native
imports. Missing/conflicting bindings fail explicitly. Preserve search order,
mode handling, assignments, shelves, continuation behavior and theorem statements.

Use the package-owned bindings and module-local selection in the
[existing migration contract](AUTOMATION-DESIGN.md#import-registration-and-migration-semantics),
with a reviewed mechanism before migrating all setters. Ordinary model libraries
continue to compose through instances, rewrites and explicit lemmas; they do not
all need profiles. New solver or normalizer machinery is not a prerequisite.

## What restoring libxml2 actually entails

The earlier Coq verification of libxml2 was kept on a ref of its own (not part
of this repository), one archive-preservation commit beyond the extraction baseline, not merged into
main. The original nested composite checkout has that same tip; no newer
libxml2 branch was identified there. The old `libxml2-lean-port` work was
incorporated before extraction. The unproved tree sketch is also present now.

The separate branch preserves `RefinedCLibxml2` and donor runner/census tools:
339 C and 1,898 Coq files. These are historical project artifacts, not unique
native libxml2 function counts. Its surface account has 25 completed artifacts,
14 with substantive behavior specifications, and 44 other outcomes: 41 failure
witnesses and three timed non-results. Some bodies are guarded modifications;
some Coq proofs use UIP; allocator, libc, global/TLS and helper premises remain.
The archive migration rebuilt none of these proofs. See
[remediation](REMEDIATION.md) and `RefinedCLibxml2/README.md` at that ref.

The active Lean buffer/dictionary work should remain a first-class regression
input. The owned `buffer_shrink_again` and mixed `dict_and_append` clients are
promising demonstrations. Their README also carries sibling-only driver and
certificate claims and old commands absent here. Recover a **standalone RefinedC
proof workflow**, separating those claims. Review the native body, functional
postcondition, callee premises, ownership model, additions and existing resource
recipe; do not present a guarded copy as unchanged upstream C.

The first useful industrial deliverable is an independent consumer that
regenerates and checks one selected two-call buffer/dictionary client, includes
its reachable library typing proofs or names its external contracts, and fails
on a deliberate false contract. Select the exact client after a short
source/recipe reconciliation; do not promise currently blocked allocation APIs
inside that recovery. This first client is workflow recovery, not closure of an
API lifecycle. The stronger capability milestone is a complete selected API
family: creation, use/mutation, failure cleanup and destruction compose, with
ownership preserved and its internal helper obligations discharged. Use the
Coq archive selectively for provenance and donor comparison. A wholesale archive
merge would mainly restore maintenance and audit obligations, not establish
another Lean capability.

## What 100% libxml2 could mean

Use native libxml2 **v2.15.4, commit
`96498992efa48d52b0e8b83058bd88dbdaf153c1`** as an initial explicit comparison
pin, unless the owner chooses another. Define the product as the library and
its public headers; tools such as xmllint/xmlcatalog, tests and generators need
separate inclusion decisions. Generated tables/code, inline header bodies,
platform variants and initialization behavior still belong when the chosen
library build uses them.

A denominator must include a build configuration and platform/ABI/implementation
policy. The pin's CMake/Meson options vary threads/TLS, iconv/ICU, dynamic modules,
output, push/reader/writer, HTML, DTD/schema/RelaxNG, XPath/XPointer and more.
**One fixed configuration** and **every supported configuration** are different
projects. The latter needs proofs covering feature interactions and platform
branches, preferably shared through conditional models, not an indiscriminate
Cartesian test matrix. Neither should be advertised as the other.

| Coverage claim | What 100% would require | What it does not establish |
| --- | --- | --- |
| Source accounting | Every native definition in the chosen version/configuration has a source identity and disposition. Included/extracted duplicates map back to that identity; declarations are distinct from bodies. | Translation or proof of any body. |
| Frontend support | Every selected translation unit/body is accepted with a reviewed faithful lowering under one consistent implementation policy. Unsupported constructs remain failures. | Memory safety, correct contracts, or a verified frontend. |
| Body-level safety | Every reachable library body, including failure paths and helpers, has a checked safety/ownership theorem under admissible preconditions. Caller proofs discharge internal helper premises. | Correct XML, HTML, schema or XPath behavior. An inconsistent/impossible or unjustifiably restrictive precondition cannot stand for the supported API domain; a valid `True` precondition is allowed. |
| API functional correctness | Every selected public operation has a reviewed behavioral contract covering normal/error/OOM cases, ownership changes, relevant callbacks and its documented input domain, with checked proofs and justified external premises. | Closed-world behavior of unproved external libraries, or arbitrary client misuse. |
| Composed library correctness | Internal calls, globals, initialization/cleanup, ownership, callbacks and concurrency protocols compose; exported API theorems do not hide unproved internal helpers. Higher-level parser/query properties follow from the chosen specifications. | Compiler/OS/libc correctness, termination/resource bounds, or all configurations unless those are also within the stated claim. |

**Recommended operational target:** report two separate measures, native-body
safety coverage and reviewed public-API functional-contract coverage. Reserve
"completely verified libxml2" for 100% of both, plus closure of internal calls,
globals, initialization/cleanup, ownership, callbacks and enabled
concurrency/lifecycle protocols, under the named native version/configuration
and explicit external assumptions. The API contracts must cover their admitted input domains and
substantive advertised behavior; a safety-only parser contract does not complete
its functional specification. Inventory and frontend acceptance are intermediate
milestones, never substitutes for either proof measure. The version,
configuration, API domain and external boundary remain owner decisions; this
recommendation does not turn a one-configuration result into an all-platform or
closed-world claim, or add unproved termination/resource guarantees.

For proof coverage, count unique native definitions and public operations, not
extraction files or successful commands. Trusted, skipped, unannotated and
unproved bodies contribute **zero proved bodies**. C's `inline` syntax is not a
proof outcome. Separately, this frontend's `rc::inlined` annotation selects an
inlining proof route and omits a standalone generated proof module. A proved
caller establishes a particular expansion/use under that caller's preconditions;
it does not establish the inlined function's general contract. Coverage of all
reachable uses requires the relevant admitted call closure, and an exported
inline API still needs its full admitted API contract covered. Record these
routes and their scope explicitly rather than awarding general body/API coverage
from one caller example.

A modified source counts for its modified variant only. An open native bug or
a false intended contract remains open; changing the specification merely to
reach 100% is not completion. A clearly justified correction of an erroneous
contract is a separately reviewed result.

External dependencies can remain an explicit boundary: allocator/libc/IO,
iconv/ICU, synchronization, dynamic loading and user callbacks require precise
contracts. Proving the library conditional on such contracts is useful and
normal, but those premises must be tracked and internally discharged wherever
the callee actually belongs to libxml2. Custom allocator/error/IO callbacks need
ownership, failure and permitted reentrancy behavior; assuming away behavior
allowed by the API narrows the claim. If closed-world correctness is wanted,
those dependency implementations become additional verification targets.

### What is known to be missing, and what is still unmeasured

The current work does not contain a reconciled full-native-library function or
API denominator, a fresh whole-library frontend run, or full API contracts. It
therefore supports no numeric forecast of how close the project is to 100%.
The 25 surface targets, 44 remaining archived outcomes and 339 extracted C files
must not be substituted for such a measurement.

Known gaps already force substantial work: archived native-body/contract
mismatches and guarded copies; incomplete ownership/borrowing/lifecycle models;
external allocation/global/TLS premises; five unaccepted targets in the
recorded 25-target Lean surface; and source-implementation consistency. Source
inspection also shows the broader problem families the campaign must address:

- Graph-shaped document/tree ownership, aliasing, cross-links and mutation,
  rather than only a simple owned-tree example.
- Resizing/copying buffers, initialized-byte and string bounds, allocation failure,
  overlapping memory operations and cleanup on partial construction.
- Encoding and character classification, parser state, streams, entity/DTD
  processing, and error/resource-limit behavior.
- XPath, schemas, regular-expression/validation and other algorithmic domains
  whose mathematical meaning needs models and lemmas, not merely a stronger
  tactic dispatcher.
- Global initialization, thread-local state, locks and callbacks; configuration
  and platform-dependent interfaces.

These are candidate capability obligations derived from the source domains, not
claims that each has been proved impossible for the current engine. A fresh
inventory plus representative complete proofs must distinguish missing model,
unsupported source, legitimate native defect, inference limitation and cost.
Functional conformance to selected XML/HTML/schema/query specifications is a
further specification program. Safety alone does not establish conformance,
termination or resistance to resource-exhaustion attacks.

### Credible route to the full-library ambition

1. **Fix the claim and baseline.** Choose one version/configuration/platform and
   the desired safety/functional/composition claim. Reconcile native definitions,
   exported APIs, generated bodies, assumptions and exclusions; reproduce the
   existing Lean slice and only the archived reference material being used.
   This yields the denominator and initial dependency map, not a new proof score.
2. **Close foundational API families.** Start with allocation/buffer/string and
   document-node primitives selected from the call graph. Cover failure paths,
   ownership transfer and reachable internal helper contracts. Close the selected
   family's lifecycle from creation through use and destruction, including failed
   partial construction and cleanup, then complete an external client using that
   whole family before multiplying slices. This is stronger than recovering a
   two-call proof that still assumes other internal API operations.
3. **Build shared semantic models.** Develop graph ownership, byte/string and
   encoding lemmas, parser/stream states and callback/global protocols from the
   selected native contracts. Integrate through ordinary RefinedC rules and
   explicit Lean libraries wherever possible.
4. **Scale by subsystem and dependency closure.** Advance parser/tree/IO,
   validation/schema, queries and other enabled components in reviewable
   families. Count both body proofs and API-contract strength. A leaf helper
   proof is progress, but does not complete a public API whose call closure is
   still assumed.
5. **Establish composition, then expand configurations.** Discharge internal
   assumptions, establish lifecycle and enabled concurrency protocols, and
   validate whole supported workflows. Extend the configuration set explicitly;
   do not count disabled features as verified. Publish the precise residual
   external trust boundary and rerunnable proof/correspondence conclusions.

This is a major verification program, not a branch-restoration task or a
plausible short fixed-price optimization. A calendar estimate before the
inventory, selected contracts and first closed API family would be invented.
The planning checkpoint should size actual remaining families and identify
native bugs or unsupported semantics before committing to a completion date.

## Product milestones and sequencing

| Milestone | Observable outcome | Dependencies |
| --- | --- | --- |
| **1. Dependable verification results** | An independent multi-file consumer sees every body classified, requires headline theorems, preserves support on regeneration and receives actionable source/function failures. | Existing verifier suffices; implement the first scope below. Coordinate implementation consistency in parallel. |
| **2. Composable automation and reusable models** | Independently authored extensions coexist under explicit selection; ordinary model libraries work without internal edits. | Reviewed registration mechanism/migration, multi-file/manual-proof support and focused authoring guidance. Preserve accepted roots and principal risk witnesses. |
| **3. Complete capability families and an industrial consumer** | Multiset allocator `free`, explicit scheduler parameter flow and its proofs, plus a maintained libxml2 workflow each establish reusable capabilities. | Existing mathematical support and complete family proofs; independent pieces can run beside registration. Library proofs keep a separate denominator. |
| **4. Qualified release** | Every intended theorem in the reconciled upstream population has a justified counterpart; source/spec comparisons and assumptions are visible; a fresh external consumer works against the release revision. | Reference provisioning, remaining family/model/universe work, frontend correctness, existing trust gate and independent release review. |

Start ordinary model work with the existing finite-multiset carrier and
`paper_example_2_2/free`, preserving multiplicity and its ordered-chunk invariant.
Scheduler work must thread its classifier bound and abstract Iris predicates
explicitly through generated types/specifications; prove representative parameter
patterns before expanding to the twenty intended obligations. Arithmetic,
recursive structures and function-parameter universes follow the reconciled
failures. Both Coq-only groups and the donor's admitted/axiomatic source
obligations remain in full-release scope.

**Strategic choice:** the default recommendation is upstream-parity-first with
one maintained libxml2 consumer exercising reusable capabilities. Choosing
full-library libxml2 verification instead makes its call graph, models and API
contracts the primary capability backlog; upstream parity remains a goal but
loses scheduling priority. Under either strategy, source accounting, semantic
consistency, model libraries and composable extension ownership are useful.
Neither strategy establishes a need for a search rewrite in advance. Let a
complete hard slice demonstrate any new engine requirement and preserve the
RefinedC reasoning spine unless a separately reviewed decision changes it.

## Proposed first implementation scope

Deliver the source/result contract without changing engine or carrier behavior:

- Emit a small definition inventory from frontend traversal before omission or
  inlining. Carry source/module/function identity, ordinary/manual/trusted/
  omitted/`rc::inlined` proof route and theorem identity where applicable.
  Distinguish bodies, declarations and included duplicates; do not infer coverage by grepping the
  generated proof files that happen to exist.
- Reconcile generation, build, axiom and replay outcomes into one structured
  result beside the human report. Generated-only is unchecked; generation or
  trust failure cannot leave stale verified status. Keep unknown provenance
  explicit.
- Add a documented way to require named theorems. Missing, duplicate, trusted
  or `rc::inlined` entries do not satisfy that requirement. Recommend making
  zero-theorem success explicit through `--allow-no-theorems`; the default-exit
  change is an owner decision, not an implementation assumption.
- Exercise an independent two-source project with imported model support, an
  included function, and deliberate trusted/omitted/`rc::inlined` cases. Require
  actual headline theorems, preserve existing rename/source-edit/false-postcondition
  controls, and document the commands and coverage. No new project manager,
  editor protocol or generic build orchestrator is needed.

Likely surface: `AilToCaesium` frontend selection/printer, `scripts/refinedc-lean`,
focused CLI fixtures and the external recipe. Preserve theorem statements and
annotations. Account for unsupported bodies without silently creating proof
claims. Generation-only use must remain a documented supported workflow.

Acceptance is the whole workflow: all selected bodies accounted for; required
results correspond to checked theorems; omission and a false specification cannot
satisfy requirements; source locations and authored support survive failure and
regeneration. Use existing trust checks and drift reports; add no new repository
coverage/performance gate or large status dashboard.

Before coding, review the exact inventory/result schema, required-theorem syntax
and zero-theorem policy. Keep only fields needed by the consumer workflow and
corpus/libxml2 accounting. This is a bounded cross-layer feature; a calendar
estimate needs that concrete implementation brief.

## Decisions and work to leave parked

First-scope decisions are the result contract and zero-theorem/source-only
policy. Registration needs its own scoped freeze approval. Frontend correction
requires an upstream/pin or explicit supported-domain decision. Industrial work
needs either one selected API boundary or the larger version/configuration/
correctness commitment described above.

Keep list-client performance implementation parked; do not silently adopt its
budget exception. Do not rewrite search for its implementation language, grow
partial Rocq-tactic emulation indefinitely, merge the Coq archive into default
trust claims, or prioritize editor/trace/gate infrastructure over these outcomes.
The earlier roadmap remains the detailed component-contract reference; this
proposal changes the product milestones organizing delivery. Main and
publication remain unchanged until separately approved.

## Independent review and disposition

Two independent reviewers examined proposal `bb04052` with unrestricted scope.
Their findings are addressed individually in this revision:

- **A1, low, fixed:** the original text conflated caller-based inline coverage
  with general body/API verification. It now distinguishes C `inline` syntax
  from the frontend's `rc::inlined` proof route, limits a caller proof to its
  expansion/use and preconditions, and requires the admitted call closure and
  full exported API contract for stronger coverage claims. The annotation
  spelling is confirmed by `RcAnnot.lean` and `include/refinedc.h`.
- **B1, low, fixed:** the original text incorrectly rejected trivial
  preconditions. It now allows a valid `True` precondition and rejects
  inconsistent/impossible or unjustifiably restrictive assumptions that omit
  admitted API inputs.
- **Parent review clarification, addressed:** the proposal now recommends an
  operational complete-verification claim combining separately reported body
  safety and reviewed API functionality with internal/lifecycle closure. It
  also distinguishes initial two-call workflow recovery from the stronger
  complete API-family lifecycle milestone. Configuration, strategy and external
  assumptions remain explicit owner choices.

This revision is documentation only. Local document references and whitespace
were checked; no proof, frontend or corpus run is claimed by the revisions.
