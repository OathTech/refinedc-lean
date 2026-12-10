# RefinedC feature examples

This suite exposes the supported surface and rough edges of
the pinned RefinedC and of this port through small annotated C
programs. It complements the upstream examples: a large example passing does not
make the behavior of each feature obvious, and a large example failing does
not identify which feature is responsible.

Start with the [measured coverage assessment](COVERAGE.md), then use
[cases.tsv](cases.tsv) to find the precise source, contract and paired outcome.
The [upstream review](../../docs/dev/history/FEATURE-SUITE-UPSTREAM-REVIEW.md) motivated the ownership, model and
extension examples in `src/workflows`. The assessment distinguishes their
successful routes, omission comparisons and remaining failures.

Each feature has its own example, even where an upstream tutorial already
demonstrates it. The results distinguish shared support, upstream-only support
and shared gaps.

## Meaning of coverage

The comparison is against RefinedC
`2e89846baeaa7f65cbe17e3ae7297a8ed5b4feca` and the checkout under test.
An entry describes a particular program, contract and proof route. It does not
claim completeness for every program using that feature. Feature families come
from the upstream annotation language, typing libraries, tutorials and C
frontend; selected interactions test composition.

The Lean side measures what this port does by default: the runner calls the
translator without `--compat`, so the sources are translated in the default
mode and proved with the extensions of `RefinedC.LeanSupport` on. Where a Lean
result rests on an extension, the notes column of `cases.tsv` says so.
`rc-project.toml` here is the project file of both runs, in upstream
RefinedC's format; the runner removes its `define` key for upstream, whose
reader does not accept it. The Lean run takes its macros from it.

Keep these questions separate:

- Does the frontend accept and translate the C construct?
- Does the specification elaborate with the intended meaning?
- Does ordinary automation prove the complete function body?
- Does reusable library support or upstream's manual route complete it?
- What external contracts, model parameters or extra assumptions are required?

The summary must distinguish both proved, upstream proved/Lean blocked, and
both blocked. It must also retain Lean-only results, semantic differences and
unmeasured/tool failures. A single tactic failure establishes a limitation of
that attempted route, not an impossibility result. Deliberately unsafe programs
and false specifications are negative controls, not missing capabilities.
Trusted or unannotated bodies and vacuous/contradictory preconditions do not
count as verified examples.

Inspect the generated contract and named body theorem for every positive case:
the intended input, return value, heap and model relationship must survive
translation. Upstream can warn and ignore malformed annotations, so a successful
compiler exit alone is insufficient. Keep malformed annotations separate from
false contracts. Loop and recursion witnesses concern safety and the postcondition
at return; they do not establish termination.

A `negative` proof control needs an open proof obligation. A
`source-negative` control tests a false claim about the C source. Either a
frontend refusal or an open proof obligation can account for it. Inspect
the diagnostic in both cases. A checked theorem is a finding, as is a
missing theorem after translation.

## Case shape

Each named feature gets a small source file with a meaningful contract, even
when its tutorial counterpart passes. Where useful, a nearby variation isolates
the rough edge. A case should change one relevant aspect at a time. Interaction
cases name the features they combine rather than multiplying every combination.

Use a shared C body for both backends. `REFINEDC_LEAN` selects only the necessary
annotation spelling or side-file import; it must not select different executable
C behavior. Keep backend-specific mathematical support explicit. Generated
proofs are never edited. Each case records the upstream source or interface that
motivates it, the property exercised, and any source-level validity or semantic
qualification needed to interpret the result.

Raw generated modules, logs and timings are ephemeral. Retain the case sources,
human-readable conclusions and reproduction commands. The suite is an explicit
diagnostic report, not a new repository-wide gate. A Lean case recorded as
`proved` was built, not replayed: a theorem claim still needs a sandboxed
`lake check` of a package that holds the proof. Missing tools, warnings,
compiler errors and exhausted resources remain visible; they are not support
judgments or successful negative controls.

## Run the suite

Listing cases requires only Python. To measure Lean outcomes, provision the
[Lean libraries and frontend](../../docs/SETUP.md). `--backend lean` reads nothing
of upstream. For Rocq or paired runs also provision the pinned Git source at
`deps/refinedc` with upstream's local `coqc`, `coqchk`, frontend, runtime and
compiled theories. See the [upstream setup](../../docs/UPSTREAM-REPORTS.md).

Use the provisioned checkout's shell environment when running a measurement
(`source scripts/env.sh` in Bash). The Lean runner creates a scratch Lake
project. On its first build, Lake can invoke Mathlib's cache download hook. If
your dependencies are already built and the machine is offline, set
`MATHLIB_NO_CACHE_ON_UPDATE=1` for the run. Inside a sandbox without network
access the variable is required: without it the download hook waits on the
network and the run hangs.

From the repository root:

```sh
python3 tests/features/run.py --list
python3 tests/features/run.py --case ownership
python3 tests/features/run.py --backend lean --case models.list_update
CAPPED_MEM_MAX=8G python3 tests/features/run.py --jobs 4
CAPPED_MEM_MAX=8G python3 tests/features/run.py --backend lean --jobs 4 --compare
CAPPED_MEM_MAX=8G python3 tests/features/run.py --backend lean --case extensions --lake-check
```

`--compare` checks each measured outcome against the `rocq` or `lean` column of
`cases.tsv`, prints a `DRIFT` line for each that differs and exits 1 if any
does. It compares the backends that were run, so `--backend lean --compare`
needs no upstream build. A heartbeat or recursion limit is measured as
`resource-failure` and a crash as `internal-failure`; neither is read as
`proof-stuck`.


The default is sequential. When `capped` is available, each child inherits
`CAPPED_MEM_MAX`. Sourcing `env.sh` sets it to 40 GiB unless already set. The
four-worker example selects 8 GiB per child. Allow for all workers and other
jobs on the machine. The 600-second process timeout is a wall
limit, not a change to Lean's proof resource settings. Timeout cleanup kills
only the process group created for that attempt.

The runner copies authored inputs into `.tmp/feature-coverage`, generates fresh
modules through each public frontend and compiles them with the ordinary
prover. Generated modules are never edited. The Lean modules of a case are
built by Lake with warnings as errors (`lake build --wfail`), in a scratch
package that requires the library. Rocq proofs are audited with
`Print Assumptions` and `coqchk`.

What `proved` means in the `lean` column: every module of the case, its side
files included, built without an error or a warning. A `sorry` is a warning,
so a case that contains one is not `proved` (it is measured as
`warning-failure`). An added `axiom` is neither an error nor a warning: a case
that declares one and uses it still builds and is still `proved`. The runner
replays nothing and inspects no axioms itself. Only `--lake-check` rejects an
added axiom: it runs one `lake check` over every proof module that built. The
scratch package reaches the library outside its own directory, so that check
runs without Lake's sandbox and is not a claimed result.

`results.json` contains raw phase outcomes, named theorems, assumptions, visible
warnings, timings and input/tool provenance. It is replaced with an explicitly
incomplete report after the runner validates the case selection and reads the
repository revisions. If setup fails before this point an old report can still
be present. Check its revision, invocation and completion status. A subset run
reports only that subset. Logs and
generated modules remain beside it for diagnosis and are disposable.

Without `--compare`, exit zero means the measurement and audits completed, not
that every case verified. `REPORTED FAILURES` and `FINDING` lines remain explicit, including
crashes, missing required theorems and unexpectedly proved controls. An unsafe
case refused before proof checking is marked as a control that was not exercised
at the proof layer. No outcome is automatically promoted to a feature-support
claim: inspect the generated contracts and semantics before recording conclusions.

Use `cases.tsv` as the case inventory. Every row identifies the intended
property and its motivating upstream interface. Mathematical and manual-support
variants are separate cases; absence of an automatic proof in the simpler case
does not establish that the library lacks the feature. External allocator,
callback and thread-launch contracts remain assumptions of their callers.
The thread example does not supply a verified spawning implementation.

For a new case, add one shared C source and an inventory row naming every body
theorem required for its claim. Lean side modules live beside that source and
declare their documented module namespace. Corresponding Rocq side modules use
the same filename stem; the runner places them in upstream's ordinary generated
proof directory. The runner orders local imports before compilation, including
manual proofs that depend on the generated specification.
A manual proof's theorem is declared in its side module's namespace, and the
generated Lean proof names it there. `extensions.manual` and
`extensions.manual_namespaced` use the same short theorem name in two modules.

## Feature taxonomy

| Family | Distinctions to exercise in separate minimal cases |
| --- | --- |
| Scalar refinements | Constants, exact and abstract values, preconditions, return refinements, pure postconditions, Booleans and optional results |
| Integer arithmetic | Signed/unsigned bounds, add/subtract/multiply, division/remainder signs, modular arithmetic, narrowing/widening casts, comparisons |
| Bits and tagged values | Bitwise operations, shifts, masks, field extraction/preparation, Boolean tests, symbolic raw/descriptor bitfields, tagged-pointer round trips |
| C expressions | Short-circuit operators, conditional/comma expressions, assignment expressions, pre/post increments, casts, `sizeof`, alignment |
| Control flow | Branches, early returns, while/for/do loops, invariants, break/continue, switch/fallthrough, goto and nested scopes |
| Witness inference | Return witnesses, argument instantiation, existential postconditions, underdetermined witnesses, branch/loop witnesses, explicit support, constrained/existential types and dependent optional views |
| Pointer ownership | Owned/shared reads and writes, `&frac` ownership-mode polymorphism, original location and mode returned after use, disjoint arguments, null cases, aliasing restrictions, pointer arithmetic and casts |
| Initialization/type states | Uninitialized storage, initialization and partial initialization, weakening to uninitialized storage, zeroed regions, byte-region split/reassembly |
| Aggregate layout | Struct fields, updates, nested structs, array fields, unions, tagged unions, padding, aggregate copies, pass/return by value and omitted initializer fields |
| Arrays | Constant/symbolic indices, update preservation, bounds, slices, traversal, pointer/array conversions and zero-length boundaries |
| Allocation/lifetime | Stack objects, allocator contracts, allocation failure, free, allocation/free composition and lifetime violations |
| Functions | Calls, forward declarations, multiple arguments/results, recursion, function pointers, callbacks and external contracts |
| Globals/constants | Global reads/writes, initialized arrays, strings, enums, typedefs, static storage and address constants |
| Recursive models | Empty/nonempty views, constructor equations, folding/unfolding, recursive records, lists, trees, constructor-view rules and exact model relations |
| Mathematical libraries | Lists, finite maps, sets, multisets with duplicates, arithmetic facts, decidable propositions and model invariants |
| Extension interfaces | Side lemmas, ordinary rules/instances, explicit tactics, manual proofs, module renaming, independent-support composition, witness-guiding rules, custom typed macros and logical Iris pre/postconditions |
| Annotation controls | Structure parameters/existential fields, `immovable`, `unfold_order`, `annot_args`, `rc::size`, comment-defined types, annotation macros and malformed-annotation diagnostics |
| Abstract parameters | Explicit model values, proof-only assumptions, generated recursive types, calls with model instantiation and distinct consumers |
| Synchronization | Atomic load/store and address forms, strong/weak compare-exchange and both outcomes, independent success/failure memory orders, exchange/fetch operations, lock ownership, protected-field unlock/closure and thread-call contracts |
| Frontend boundaries | Native C bitfields, floating point/complex values, variadic calls, VLAs, flexible arrays, generic selection, array/struct/union compound literals in value/address contexts, inline assembly |
| Evaluation/semantics | Character signedness, signed shifts, alignment, implementation-defined conversions, sequencing and nondeterministic expressions |
| Authoring workflow | Includes, multiple sources, side-file discovery, named imports, generated proofs, trusted/skipped/no-theorem outputs and actionable stops |
| Selected interactions | Arrays in loops, ownership across calls, models across callbacks, dependent witnesses in branches, two independent proof extensions, wand-based traversal and ownership-constrained folded containers |

This taxonomy organizes concrete cases; it is not an exhaustive coverage claim.
The assessment names the remaining unmeasured distinctions. A gap found here
is a finding to record; it does not by itself call for new solver or frontend
machinery ([working practices](../../AGENTS.md)).

RefinedC's `&frac` parameter is an `own_state` (`Own` or `Shr`), despite the
name: upstream's `ANNOTATIONS.md` calls it a fractional pointer. It is not a rational heap permission.
The suite's polymorphic read preserves that actual interface.
