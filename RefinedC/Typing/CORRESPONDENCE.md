# RefinedC.Typing: correspondence with upstream RefinedC

The inventory compares declarations with upstream RefinedC at `2e89846b`.
For the census prerequisites, see [upstream reports](../../docs/UPSTREAM-REPORTS.md).
Scripts parse the tables, so their rows are kept as written and keep the
vocabulary of the development that produced them. Run, checkpoint and review
numbers, dated notes under `docs/`, the obligations register, probe and gate
scripts and modules named `CaesiumReadout.*` belong to the
[original development](../../docs/dev/EXTRACTION.md) and are not in this
repository. Tests cited as `Tests/<Module>.lean` are under `RefinedCTest/`.

Policy A1 (signed remainder), ratified on 2026-11-01, strengthens remainder
with quotient representability. The affected rows below record the upstream bug
fix; [the policy](../Caesium/CORRESPONDENCE.md#alignment-policy-a1-signed-remainder)
and [the record of the departure](../../docs/dev/upstream-tray/04-refinedc-signed-remainder-definedness.md)
name the witness and source-proof cost.

Policy B1 preserves `type_arithop_int_int` and `type_shr_int_int_inst`,
including upstream's nonnegative-left premise, as sound special cases.
The widened rule and registration are the extension `RefinedC.LeanSupport.ArithShift`
(`type_shr_aligned`, registered one step ahead of `type_shr_int_int_inst`), outside `RefinedC.Typing`: on under
`import RefinedC`, absent under `import RefinedC.Compat` (`[USER 2026-11-28]`);
[B1's ratified policy](../Caesium/CORRESPONDENCE.md#alignment-policy-b1-arithmetic-signed-right-shift)
names the witness (ratified `[USER 2026-11-01]`). No typing declaration is reclassified
as changed merely because its semantic dependency widens.

Upstream has no rule for a unary operator on a `boolean`-typed integer; its binary rules read such an operand as
`bool_to_Z b` (`type_binop_boolean_int`, `int.v:342`). The corresponding rule for `NegOp` and `NotIntOp`,
`RefinedC.LeanSupport.BoolArith.type_unop_boolean` with its two registrations, is an extension outside
`RefinedC.Typing` and has no row below (`[USER 2026-11-28]`: the case is to be closed; the extensions are on under
`import RefinedC` and absent under `import RefinedC.Compat`). No typing declaration is reclassified.

## Full-cycle per-item inventory

Source: RefinedC `2e89846b`, top-level `theories/typing/*.v`.
`open` records work not yet classified; it is not a transcription claim.
Program obligations are included in their parent declaration; record fields and
constructors have separate rows. Syntax-only notations/hints and imports are not
named declarations. Configuration subfiles remain in the port ledger.

The earlier slice tables describe existing work; the rows below track full-file
coverage. An open row can therefore have a partial implementation already.

## W7 restart (2026-10-21): the five statuses

[AGENT 2026-10-21] Every row carries one of the charter's five statuses: `identical` (interfaces and design hold),
`Lean-forced` (a divergence Lean makes unavoidable, the one specific reason), `upstream-bug-fixed` (the user's
ratification; A1 for signed remainder), `not-mirrored` (`[USER 2026-10-21]`, W7 run 9: a row the not-mirrored rule closes — printing-only
sugar here — with the use named; closed, not unfinished), `open` (the reason). The W5 `deferred` and `omitted` rows became `open` in one batch with
their reasons kept; the 422 rows that wait on Lithium's `definitions.v`/`syntax.v` (the registrations through
`iProp_to_Prop`, `SimplifyHyp`/`SimplifyGoal`/`Subsume`, `find_in_context`, the trace payloads) name those two files
as the item, for the run that ports them into `RefinedC.Lithium`. The `adapted` rows are audited by hand, file by file,
in upstream's order (`base`, `type`, `programs`, then `typing.v`'s export order, `adequacy.v` last); a file's audit
restores upstream's design or marks `Lean-forced`. A file's syntax-only commands the search consults (notations,
hints, hint modes, coercions, `Typeclasses Opaque`) get supplementary rows of those kinds; `Arguments … simpl never`
is a note on the row it decorates, except where the Lithium `simpl` counterpart registers it (`ty_own`, `ty_own_val`,
`RefinedC/Typing/TypeBase.lean`; the Ltac worker's checkpoint 14, below). stdpp's `TCExists` (a class premise of `struct_alloc_alive` and `array.v`'s alike) has no Lean
counterpart; since run 4's checkpoint 22 it is a counterpart for the upstream dependency (`RefinedC/Lithium/base.lean`, the Lithium
ledger's dictionary), and such rows are upstream's instances with the
class premise (W5's dictionary entry for explicit witnesses stays withdrawn). Every instance's priority is upstream's own hint cost (`Print HintDb
typeclass_instances`) as `(priority := 1001 - cost)`, the base upstream's maximum cost (1001 today;
re-derived when a later file exceeds it), cost 0 written `1001 - 0`, the cost on the row (run 3, checkpoint 12; the
base and Lean's tie-break since run 4's checkpoint 22; the Lithium ledger's header states the rule and its limits). The module layout (about 70 topic modules for 40 upstream files: 34 in `theories/typing` and 6 under `automation/`, one section each below) is a known miss,
audited where the rows are, not re-laid out. Audited files so far: `axioms.v`, `base.v`, `type.v`, `programs.v`, `boolean.v`,
`int.v`, `intptr.v`, `function.v`, `bytes.v`, `own.v`, `struct.v`, `optional.v`, `singleton.v`, `fixpoint.v`, `padded.v`, `exist.v`, `immovable.v`, `constrained.v`, `union.v`, `array.v`, `wand.v`, `globals.v`, `tyfold.v`, `atomic_bool.v`, `locked.v`, `tagged_ptr.v`, `bitfield.v` — every file but `automation.v` (item 3) and `adequacy.v`, which that audit left out; its rows are in its section below, and `Adequacy.lean` is its port.
`function.v`'s items W5 placed in `RefinedC.Iris` (`introduce_typed_stmt`, the two records, `fn_ret_prop`, `typed_function`) sit in
`RefinedC/Typing/FunctionTyping.lean` since run 4's checkpoint 21 (upstream's package, Lithium's modality in scope). The scalar
slice that depended on them is not in this repository: it is part of the downstream `cerberus-caesium` repository, which is not published. Upstream's literal `‖={E}=‖` occurs
in the typing theories at `fn_ret_prop`, `type_call_fnptr` and one proof-mode instance (programs.v:1065, open with the
automation); the first two carry it since that checkpoint.

[AGENT 2026-10-21] The refinement spelling, found at `boolean.v`: W5 states the type files' rules and instances on the
inner type definitions (`generic_boolean_type stn it b`, `int_inner_type it n`, …) where upstream states them on the
refinement form (`b @ generic_boolean stn it`, `n @ int it`); the two are definitionally equal, but `with_refinement`
is opaque to instance search (as upstream's `Typeclasses Opaque` makes it), so instance heads and rule conclusions
in the inner spelling do not match goals written upstream's way, and the `@` spelling appears nowhere in the package.
The package-wide restatement pass ran at run 2's checkpoint 7: every rule and instance of `RefinedC.Typing` and the
frozen readout states its refinements as `x @@ r` (the token is Lean-forced: Lean's `@` is the explicit-argument
keyword; the rows keep upstream's `x @ r`), `RType`, `with_refinement` and `int` moved to `RefinedC.Iris` beside
`int_inner_type` so the Iris-side int rules are stated the same way, and the proofs unfold a refinement with the
proof-side equation `with_refinement_mk` (`x @@ ⟨f⟩ = f x`): iris-lean's `iapply`/`iframe` match syntactically where
Coq's `iApply` unifies up to conversion, so a proof may unfold only the refinement it reasons about.

## W7 correction: simplify_goal modality scope

Coq `Set Printing All. Print simplify_goal.` at the committed RefinedC pin
prints `li_modal M (bi_sep P T)`. W5 had transcribed `M P ∗ T`; that was a
source-correspondence failure, not a counterpart policy or a permitted redesign.
The definition now is `M (P ∗ T)`. All 36 dependent simplification lemmas in
19 typing modules were reproved with the continuation under the modality.
The source `simplify_hyp` and `subsume` were checked by the same printing
command and already agree. The `lvar.v` port exposed the error because its
modal premise cannot provide the old definition's unmodalized continuation.
The item rows below refer to the corrected statements. Earlier green Lean
checks established only the old Lean statements, not their equality to Coq.

Reproduce the source check in a scratch `.v` file importing
`lithium.definitions`, with `Set Printing All` and the three `Print` commands;
compile with RefinedC's pinned switch and `-Q` its built lithium directory.
No dependency source, consumer interface or source rule was changed.

## Classification and design changes after the full-cycle review

Dictionary-only statements are `identical (counterpart dictionary)`: length-indexed
lists for vectors, pointwise Proper laws, Coq Set as Lean Type, explicit
TCExists/CanSolve witnesses, and expansion of logical registration wrappers.
Each implemented row starts with its fully qualified Lean declaration name;
the inventory checks it in the imported environment. The former module-qualified
shorthand and all 81 dangling type-former citations have been removed. The
substantive former-specific explanations remain in the named policy sections.

The retained redesigns, with individual reasons in their rows, are:

| Design | Rows and reason |
|---|---|
| Pre-membership and names | adequacy.v TypePreG and its fields, typeGF and subG_typePreG: follow the HeapPreG split and candidate invariant/later-credit membership. |
| Adequacy conclusion | refinedc_adequacy: candidate thread adequacy is projected through notStuck_iff to port Stuck negation. |
| Global type table | global_type, globalG and its initialized-type-map field: use universe-polymorphic Std.ExtTreeMap because the port's gmap alias accepts Type, not Type 1. |
| Place decomposition | the class, the judgment, the rules and the producer (`find_place_ctx`, `find_place_ctx_correct`, `solve_into_place_ctx` over `caesium/tactics.v`'s `W` syntax in `RefinedC/Iris/tactics.lean`) are upstream's (W7); upstream's `Hint Extern` is Lean-forced (instance resolution runs no tactics), so a derivation invokes `solve_into_place_ctx` by hand. |
| Syntax interpretation | `type_call_syn` and `type_struct_init_syn` are in upstream's syntax, `type_call` and `type_struct_init` their `[type_from_syntax]` forms (W7, checkpoints 6 and 16); the W5 folds `typed_call_args` and `typed_struct_fields` are proof-local. |
| Equality transport | eq_rect_eq: prove the source assumption using Lean proof irrelevance instead of importing an axiom. |

Modality expansion is recorded separately from these redesigns: source
`‖={E}=‖ P` is exactly `(lm_fupd E).li_modal P`, and `lm_fupd_eq` proves its
equality to the candidate fancy update. Generic modalities retain LiModal and
all its fields; they are not specialized. Thus rows differing only by this
expansion are identical. The logical definitions were the W5 slice `LogicalModality.lean`, since moved to
`RefinedC/Lithium/definitions.lean` (W7 run 2);
Lithium's syntax and proof-mode registrations remain separate deferred rows.
The source empty-mask read/write updates are ordinary fancy updates already,
not a Lithium-modality change. The map-conversion redesigns and their three
extensional equality bridges are recorded in RefinedC/Iris/CORRESPONDENCE.md.


The new `InstalledFunction.typed_installed_wp` assembly uses the source
`typed_function` body and the full call rule's return cleanup, for CallS's exact
argument/local frame. It is an internal WP theorem, not a new Coq inventory item
or a physical-entry adequacy claim.

The new `DirectAccess` helpers compose `typed_read`, `typed_addr_of`,
`typed_write`, `type_use` and the source read/write endings for value addresses
and owned pointers. They are derived helpers, not replacements for general
`typed_place`, `type_read` or `type_write`. Those general rules are now supplied
by `Places`, with pointer/aggregate specializations in the corresponding modules.

The applications described from here to the end of the errno section (the `Corpus.*` derivations, their termination
certificates, `Corpus.LoopCounter` and the quoted literals `Generated.*Source`) are not in this repository: they are
modules of the downstream `cerberus-caesium` repository (not published), which applies these typing rules to particular C functions.
The paragraphs record which typing rules those applications exercise; the reproduction commands in them run only
there.

The `Corpus.InitInt` derivation applies the source typing rules to RefinedC's
`tutorial/t01_basic.c:563–568`. Its specification retains the owned pointer
argument to uninitialized i32 and returns ownership of integer 1 at that same
location. `init_int_source_agrees` checks the complete function record against
the unchanged quotation tool's selected port literal. These are new corpus
applications, not extra source-theory rows. Reproduce the literal with
`bash -c 'source scripts/env.sh && python3 scripts/probes/w5-corpus-quotation.py'`
and compare `.tmp/w5-corpus-quotation/InitIntSource.lean` with
`CaesiumReadout/CaesiumReadout/Generated/InitIntSource.lean`.
The quote/producer connection remains a computed provenance check, not a kernel
proof. `Corpus.InitIntTermination` uses typing-supplied progress and a finite
control-phase measure, without executing the port.

The `Corpus.GetBlue` derivation applies the full struct place rule to
`tutorial/t06_struct.c:45–51`. It consumes a by-value struct argument, returns
its blue component and leaves its slot uninitialized for cleanup. Its physical
application initializes all three fields from arbitrary decoding byte values,
then proves the matching return and snapshot readout. The private forgetting
helper follows the type record; it does not classify full subsumption rules.

`Corpus.ArrayStore` applies the pointer/array place rules to W4-M4's fixture
(copied from c30894c into scripts/probes/w5-corpus/). Its typed function handles
two arguments, symbolic list length and signed bounded index. The physical
application initializes both slots and arbitrary decoding array bytes, then
reads every element of the updated integer list plus the snapshot at return.
The physical integer predicate is the scout's PhysicalInt, matching W4's i32
interface; no consumer definition is changed.

`Corpus.Red` applies full struct initialization to `tutorial/t06_struct.c:22–28`.
One integer argument and one local struct are handled by the source function
rules. Both slots are freed; structural erasure reads the returned components
`(n, 0, 0)` and snapshot. The complete regenerated port literal is checked by
`red_source_agrees`. This is a new application, not another source-theory row.

`CallWP.typed_call_wp` is a derived composition of the full function-pointer
call rule, with value arguments before slot allocation. `CallEntry` carries
adequacy across an actual port installation step; `Corpus.RedCallEntry`
initializes only the prior physical state, snapshot and function-table resource,
then obtains both argument/local resources through the source `wp_call` path.
The successful installation premise is explicit; allocation-failure self-loops
are not given a termination claim. These are new adapters/application theorems.

`CallSyntax` preserves function-expression and argument-expression evaluation
order, accumulating both values and their logical types. `DirectAccess` also
composes address evaluation with the complete read-ending judgment.
`Corpus.ArrayStoreCallEntry` now applies the full call rule from physical array
ownership before argument-slot allocation. Its selected installation step and
later matching return refer to the same frame.

## Corpus application: looping_add

`Corpus.LoopingAdd` follows RefinedC `tutorial/t01_basic.c:326–341`, using the
transcribed integer, control-flow, ownership and function rules. The full
function agrees with `Generated.LoopingAddSource`, regenerated by
`scripts/probes/w5-corpus-quotation.py looping_add`. `LoopCounter` and
`LoopingAddTermination` are new relational termination arguments, not source
transcriptions: step inversion decreases a rank; typed adequacy supplies
progress. `CaesiumReadout.Corpus.LoopingAdd` initializes arbitrary admissible
argument slots and reads the sum and snapshot at the selected matching return.
No additional Coq ledger row is discharged by this application.

## Corpus application: errno

`Corpus.Errno` types the function `f` of a small errno fixture,
against its regenerated full port literal. The ordinary accessor body follows
`RefinedC.Adequacy.External.errnoBody` at e74464c and is independently typed for every
pointee type. Both accessor expressions use `CallSyntax.type_call_syn` and the
full source function-pointer rule. The caller transfers ownership through the
accessor's precondition and returned pointer, writes 13 and reads it back.
`CaesiumReadout.Corpus.Errno` initializes arbitrary physical decoding bytes,
snapshot and the actual accessor-table fragment; its public result is physical.

[AGENT 2026-10-20] Return existence selects successful internal accessor calls:
port `CallFailS` permits failure even for zero argument/local slots, and
`AllocFailed` self-loops. `ErrnoTermination` proves the ordinary accessor's three
control transitions relationally (following the current repository's
External.lean proof), then uses typed adequacy for store/load progress. Safety
still covers every prefix, including failure paths. No heap transition is
constructed by executing the port, and no consumer interface is changed.
This is a new existence argument, not a claim that every execution terminates.

## Logical dependencies used by the typing ports

[AGENT 2026-10-20, history] W5 transcribed a slice of `lithium/definitions.v` (`LiModal`, `lm_id`, `lm_fupd`,
`simplify_hyp`, `simplify_goal`, `subsume`) as a module of the typing layer; it moved to `RefinedC.Lithium`'s
`definitions.lean`, the one module for the one file, at W7 run 2's checkpoint 5 (the Lithium ledger's rows).

[AGENT 2026-10-20] The initialized-global type table is spelled `Std.ExtTreeMap String (GlobalType GF)` with `[name]?`
because `GlobalType` inhabits `Type 1` and the port's `gmap`/`!!` counterparts are `Type`-valued; since run 5's globals
checkpoint this is a logged Caesium discrepancy (the backlog's `gmap` universe row) and two rows are open on it.

`ContextLogic` (W7 run 2: moved to `RefinedC.Lithium`'s `definitions.lean`; history) added only the logical certificates/descriptors needed by these
files from `lithium/definitions.v:146–168,172,185–189,193–195`:
`IPropToProp`, `FindInContextInfo`, `find_in_context`, `FindDirect`, `RelatedTo`
and `IntroPersistent`, with their fields.

[AGENT 2026-10-20, history] W5's singleton rules took the generated premise packages as explicit assertions and left
the `FindLoc`/`FindVal` registrations deferred; since W7 run 3's checkpoint 18 they carry upstream's `SimplifyHyp`/`TCDone`
class premises and the file's registrations (the `singleton.v` rows).

**The registration order (the Ltac stream's checkpoint 39).** The port's registrations — every `attribute [instance …]`
and `instance` whose name is an upstream `Instance`/`Existing Instance` of a file under `theories/typing`, `theories/lithium`
or `theories/caesium` (Lithium's and Caesium's since the checkpoint-39 re-check's F1: their files load interleaved
with the typing's — `simpl_instances … all` after `fixpoint.v`, `builtins_specs`/`bitfield` after `tagged_ptr.v` — so a
key by package was a third order, 8 + 4 hint-db pairs the other way round), and every `@[li_hint_extern …]`/
`@[li_hint_resolve …]` whose docstring cites its upstream `Hint` line — carry their upstream positions in the generated module
`RefinedC/Typing/UpstreamOrder.lean` (`scripts/reports/registration-shapes.py --write-upstream-order`; one
`upstream_registration <the upstream file's index in Coq's load order> <upstream line> <the module standing for the file, or
the registration's own> <name>` each, `RefinedC/Lithium/base.lean`'s table; `Program Instance`s matched since the
checkpoint-39 review's F1 — 24 of them, `constrained.v`'s among them; the three `#[export] Instance`s after every
`Global` one), which the engine's key reads first, so that the order the search observes is upstream's within a file
and across files and zones whatever the port's linearisation (the placement inversions the audit records are the
declarations' places only; the audit's `--upstream-order` checks the generated text for drift, the effective order
within each file, and the order across files against the hint-db print per head, the print's qualified names resolved
to the upstream file they name — 0 inversions, an upstream registration present in the port without a position red). A
port registration without an upstream counterpart carries no position (the 22 the audit lists), and its equal-cost tie
with a positioned hint on one goal refuses as unsupported (the re-check's F2, ruled; until then the engine's convention
placed it before its standing module's file); a docstring citing no `Hint` line and no dependency's fails the
generator loudly.

## Source: adequacy.v

| Coq item | kind | line | status / Lean counterpart |
|---|---|---|---|
| `typePreG` | Class | 10 | adapted: `RefinedC.Typing.TypePreG`; extends HeapPreG and candidate InvGpreS, including the candidate later-credit pre-membership needed by adequacy |
| `typePreG.type_invG` | field | 10 | adapted: `RefinedC.Typing.TypePreG.toInvGpreS`; candidate InvGpreS bundles invariant and later-credit pre-memberships; the Coq field provides invariant membership alone |
| `typePreG.type_heap_heap_inG` | field | 10 | adapted: `RefinedC.Iris.HeapPreG.toByteHeapG`; the byte authority pre-membership is reached through TypePreG.toHeapPreG; this follows the heap bundle split, before names are allocated |
| `typePreG.type_heap_alloc_meta_map_inG` | field | 10 | adapted: `RefinedC.Iris.HeapPreG.metaG`; the metadata map pre-membership is reached through TypePreG.toHeapPreG; this follows the heap bundle split, before names are allocated |
| `typePreG.type_heap_alloc_alive_map_inG` | field | 10 | adapted: `RefinedC.Iris.HeapPreG.aliveG`; the liveness map pre-membership is reached through TypePreG.toHeapPreG; this follows the heap bundle split, before names are allocated |
| `typePreG.type_heap_fntbl_inG` | field | 10 | adapted: `RefinedC.Iris.HeapPreG.fntblG`; the function table pre-membership is reached through TypePreG.toHeapPreG; this follows the heap bundle split, before names are allocated |
| `type` | Definition | 18 | adapted: `RefinedC.Typing.typeGF`; reuses refinedcGF, including the candidate invariant and later-credit functors in addition to the four heap authorities |
| `subG_typePreG` | Instance | 24 | adapted: `RefinedC.Typing.subG_typePreG`; Coq subG inference is replaced by explicit HeapPreG and InvGpreS instances; their construction retains each required membership |
| `initial_prog` | Definition | 27 | identical: `RefinedC.Typing.initial_prog` (counterpart dictionary) |
| `initial_heap_state` | Definition | 30 | identical: `RefinedC.Typing.initial_heap_state` (counterpart dictionary) |
| `initial_state` | Definition | 33 | identical: `RefinedC.Typing.initial_state` (counterpart dictionary) |
| `main_type` | Definition | 36 | identical: `RefinedC.Typing.main_type` (counterpart dictionary) |
| `refinedc_adequacy` | Lemma | 40 | adapted: `RefinedC.Typing.refinedc_adequacy`; the thread-list adequacy conclusion is stated as port Stuck negation using notStuck_iff; candidate adequacy also exposes the finite step count and observations |
| `fn_lists_to_fns` | Definition | 89 | identical: `RefinedC.Typing.fn_lists_to_fns` (counterpart dictionary) |
| `fn_lists_to_fns_cons` | Lemma | 92 | identical: `RefinedC.Typing.fn_lists_to_fns_cons` (counterpart dictionary) |
| `adequacy_intro_parameter` | Ltac | 105 | refused: the adequacy proofs' tactics (`iApply typed_function_equiv` with `adequacy_intro_parameter`'s `case`s, `adequacy_solve_equiv`'s `first [eassumption | fast_reflexivity | unfold_type_equiv | adequacy_unfold_equiv | f_contractive | f_equiv' | reflexivity | progress unfold_tac]` — Coq's setoid machinery, `f_contractive`/`f_equiv`/`Proper` resolution, which the host has no counterpart for); no generated proof of the corpus calls them (`tests/upstream-reference`: none), the port's adequacy results are hand-built (`CaesiumReadout`); unsupported capability, named here — the closure condition: an adequacy proof in the examples' generated form that calls them, and the setoid counterparts (checkpoint 35, the fidelity review's F7) |
| `adequacy_unfold_equiv` | Ltac | 112 | refused: the adequacy proofs' tactics (`iApply typed_function_equiv` with `adequacy_intro_parameter`'s `case`s, `adequacy_solve_equiv`'s `first [eassumption | fast_reflexivity | unfold_type_equiv | adequacy_unfold_equiv | f_contractive | f_equiv' | reflexivity | progress unfold_tac]` — Coq's setoid machinery, `f_contractive`/`f_equiv`/`Proper` resolution, which the host has no counterpart for); no generated proof of the corpus calls them (`tests/upstream-reference`: none), the port's adequacy results are hand-built (`CaesiumReadout`); unsupported capability, named here — the closure condition: an adequacy proof in the examples' generated form that calls them, and the setoid counterparts (checkpoint 35, the fidelity review's F7) |
| `adequacy_solve_equiv` | Ltac | 119 | refused: the adequacy proofs' tactics (`iApply typed_function_equiv` with `adequacy_intro_parameter`'s `case`s, `adequacy_solve_equiv`'s `first [eassumption | fast_reflexivity | unfold_type_equiv | adequacy_unfold_equiv | f_contractive | f_equiv' | reflexivity | progress unfold_tac]` — Coq's setoid machinery, `f_contractive`/`f_equiv`/`Proper` resolution, which the host has no counterpart for); no generated proof of the corpus calls them (`tests/upstream-reference`: none), the port's adequacy results are hand-built (`CaesiumReadout`); unsupported capability, named here — the closure condition: an adequacy proof in the examples' generated form that calls them, and the setoid counterparts (checkpoint 35, the fidelity review's F7) |
| `adequacy_solve_typed_function` | Ltac | 122 | refused: the adequacy proofs' tactics (`iApply typed_function_equiv` with `adequacy_intro_parameter`'s `case`s, `adequacy_solve_equiv`'s `first [eassumption | fast_reflexivity | unfold_type_equiv | adequacy_unfold_equiv | f_contractive | f_equiv' | reflexivity | progress unfold_tac]` — Coq's setoid machinery, `f_contractive`/`f_equiv`/`Proper` resolution, which the host has no counterpart for); no generated proof of the corpus calls them (`tests/upstream-reference`: none), the port's adequacy results are hand-built (`CaesiumReadout`); unsupported capability, named here — the closure condition: an adequacy proof in the examples' generated form that calls them, and the setoid counterparts (checkpoint 35, the fidelity review's F7) |

## Source: annotations.v

| Coq item | kind | line | status / Lean counterpart |
|---|---|---|---|
| `to_uninit_annot` | Inductive | 3 | identical: `RefinedC.Typing.to_uninit_annot` (counterpart dictionary) |
| `to_uninit_annot.ToUninit` | constructor | 3 | identical: `RefinedC.Typing.to_uninit_annot.ToUninit` (counterpart dictionary) |
| `stop_annot` | Inductive | 6 | identical: `RefinedC.Typing.stop_annot` (counterpart dictionary) |
| `stop_annot.StopAnnot` | constructor | 6 | identical: `RefinedC.Typing.stop_annot.StopAnnot` (counterpart dictionary) |
| `share_annot` | Inductive | 9 | identical: `RefinedC.Typing.share_annot` (counterpart dictionary) |
| `share_annot.ShareAnnot` | constructor | 9 | identical: `RefinedC.Typing.share_annot.ShareAnnot` (counterpart dictionary) |
| `unfold_once_annot` | Inductive | 12 | identical: `RefinedC.Typing.unfold_once_annot` (counterpart dictionary) |
| `unfold_once_annot.UnfoldOnceAnnot` | constructor | 12 | identical: `RefinedC.Typing.unfold_once_annot.UnfoldOnceAnnot` (counterpart dictionary) |
| `learn_annot` | Inductive | 15 | identical: `RefinedC.Typing.learn_annot` (counterpart dictionary) |
| `learn_annot.LearnAnnot` | constructor | 15 | identical: `RefinedC.Typing.learn_annot.LearnAnnot` (counterpart dictionary) |
| `learn_alignment_annot` | Inductive | 18 | identical: `RefinedC.Typing.learn_alignment_annot` (counterpart dictionary) |
| `learn_alignment_annot.LearnAlignmentAnnot` | constructor | 18 | identical: `RefinedC.Typing.learn_alignment_annot.LearnAlignmentAnnot` (counterpart dictionary) |
| `LockAnnot` | Inductive | 21 | identical: `RefinedC.Typing.LockAnnot` (counterpart dictionary) |
| `LockAnnot.UnlockA` | constructor | 21 | identical: `RefinedC.Typing.LockAnnot.UnlockA` (counterpart dictionary) |
| `reduce_annot` | Inductive | 23 | identical: `RefinedC.Typing.reduce_annot` (counterpart dictionary) |
| `reduce_annot.ReduceAnnot` | constructor | 23 | identical: `RefinedC.Typing.reduce_annot.ReduceAnnot` (counterpart dictionary) |
| `assert_annot` | Inductive | 26 | identical: `RefinedC.Typing.assert_annot` (counterpart dictionary) |
| `assert_annot.AssertAnnot` | constructor | 26 | identical: `RefinedC.Typing.assert_annot.AssertAnnot` (counterpart dictionary) |

## Source: array.v

| Coq item | kind | line | status / Lean counterpart |
|---|---|---|---|
| `array` | Definition | 9 | identical: `RefinedC.Typing.array` (counterpart dictionary) |
| `array_le` | Instance | 64 | identical: `RefinedC.Typing.array_le` (counterpart dictionary; registered `@[li_proper array]` for `f_equiv'`'s instance search, checkpoint 39) |
| `array_proper` | Instance | 76 | identical: `RefinedC.Typing.array_proper` (counterpart dictionary; registered `@[li_proper array]` for `f_equiv'`'s instance search, checkpoint 39) |
| `array_loc_in_bounds` | Instance | 79 | identical: `RefinedC.Typing.array_loc_in_bounds` (counterpart dictionary); cost 0 (`priority := 1001 - 0`) |
| `array_get_type` | Lemma | 82 | identical: `RefinedC.Typing.array_get_type` (counterpart dictionary) |
| `array_put_type` | Lemma | 98 | identical: `RefinedC.Typing.array_put_type` (counterpart dictionary) |
| `array_alloc_alive` | Instance | 116 | identical: `RefinedC.Typing.array_alloc_alive`, since run 4's checkpoint 28 an instance with upstream's class premise `TCExists (fun ty => AllocAlive ty β P) tys` (the counterpart in `RefinedC/Lithium/base.lean`; W5's explicit witness retired); cost 1 (`priority := 1001 - 1`); `synthInstance.checkSynthOrder` off on this declaration as on `struct_alloc_alive` (listed in `AGENTS.md`) |
| `subsume_array_alloc_alive` | Lemma | 127 | identical: `RefinedC.Typing.subsume_array_alloc_alive` (counterpart dictionary) |
| `subsume_array_alloc_alive_inst` | Definition | 135 | identical: `RefinedC.Typing.subsume_array_alloc_alive_inst`; cost 10 (`priority := 1001 - 10`; `| 10`) |
| `array_ptr` | Definition | 138 | identical: `RefinedC.Typing.array_ptr` (counterpart dictionary) |
| `array_ptr_loc_in_bounds` | Instance | 151 | identical: `RefinedC.Typing.array_ptr_loc_in_bounds` (counterpart dictionary); cost 0 (`priority := 1001 - 0`) |
| `sized_array` | Definition | 158 | identical: `RefinedC.Typing.sized_array` (counterpart dictionary) |
| `array_replicate_uninit_equiv` | Lemma | 224 | identical: `RefinedC.Typing.array_replicate_uninit_equiv` (counterpart dictionary) |
| `simplify_hyp_uninit_array` | Lemma | 266 | identical: `RefinedC.Typing.simplify_hyp_uninit_array` (counterpart dictionary) |
| `simplify_hyp_uninit_array_inst` | Definition | 270 | identical: `RefinedC.Typing.simplify_hyp_uninit_array_inst`; cost 0 (`priority := 1001 - 0`; `with 50%N` as `(some 50)`) |
| `simplify_goal_uninit_array` | Lemma | 273 | identical: `RefinedC.Typing.simplify_goal_uninit_array` (counterpart dictionary) |
| `simplify_goal_uninit_array_inst` | Definition | 277 | identical: `RefinedC.Typing.simplify_goal_uninit_array_inst`; cost 0 (`priority := 1001 - 0`; `with 50%N` as `(some 50)`) |
| `subsume_array_array_ptr` | Lemma | 280 | identical: `RefinedC.Typing.subsume_array_array_ptr` (counterpart dictionary); since run 4's checkpoint 28 in upstream's `:-` form (W5 had expanded the syntax) |
| `subsume_array_array_ptr_inst` | Definition | 293 | identical: `RefinedC.Typing.subsume_array_array_ptr_inst`; cost 10 (`priority := 1001 - 10`; `| 10`) |
| `subsume_uninit_array_replicate` | Lemma | 297 | identical: `RefinedC.Typing.subsume_uninit_array_replicate` (counterpart dictionary) |
| `subsume_uninit_array_replicate_inst` | Definition | 301 | identical: `RefinedC.Typing.subsume_uninit_array_replicate_inst`; cost 0 (`priority := 1001 - 0`) |
| `subsume_array_uninit` | Lemma | 304 | identical: `RefinedC.Typing.subsume_array_uninit` (counterpart dictionary) |
| `subsume_array_uninit_inst` | Definition | 313 | identical: `RefinedC.Typing.subsume_array_uninit_inst`; cost 0 (`priority := 1001 - 0`) |
| `subsume_array` | Lemma | 316 | identical: `RefinedC.Typing.subsume_array` (counterpart dictionary); since run 4's checkpoint 28 with upstream's `sep_list id type [] tys1 (λ i ty, …)` over `∀ id` (W5's helper `array_sep_list` deleted; a private equation unfolds the empty ignore list in the proofs) |
| `subsume_array_inst` | Definition | 326 | identical: `RefinedC.Typing.subsume_array_inst`; cost 0 (`priority := 1001 - 0`) |
| `type_place_array` | Lemma | 329 | identical: `RefinedC.Typing.type_place_array` (counterpart dictionary); since run 4's checkpoint 28 in upstream's `:-` form (W5 had expanded the syntax) |
| `type_place_array_inst` | Definition | 357 | identical: `RefinedC.Typing.type_place_array_inst`; cost 0 (`priority := 1001 - 0`) |
| `type_bin_op_offset_array` | Lemma | 360 | identical: `RefinedC.Typing.type_bin_op_offset_array` (counterpart dictionary) |
| `type_bin_op_offset_array_inst` | Definition | 374 | identical: `RefinedC.Typing.type_bin_op_offset_array_inst`; cost 0 (`priority := 1001 - 0`) |
| `type_bin_op_offset_array_ptr` | Lemma | 377 | identical: `RefinedC.Typing.type_bin_op_offset_array_ptr` (counterpart dictionary) |
| `type_bin_op_offset_array_ptr_inst` | Definition | 391 | identical: `RefinedC.Typing.type_bin_op_offset_array_ptr_inst`; cost 0 (`priority := 1001 - 0`) |
| `type_bin_op_neg_offset_array_ptr` | Lemma | 394 | identical: `RefinedC.Typing.type_bin_op_neg_offset_array_ptr` (counterpart dictionary) |
| `type_bin_op_neg_offset_array_ptr_inst` | Definition | 408 | identical: `RefinedC.Typing.type_bin_op_neg_offset_array_ptr_inst`; cost 0 (`priority := 1001 - 0`) |
| `type_write_array_ptr` | Lemma | 411 | identical: `RefinedC.Typing.type_write_array_ptr` (counterpart dictionary); since run 4's checkpoint 28 in upstream's `:-` form (W5 had expanded the syntax) |
| `type_write_array_ptr_inst` | Definition | 436 | identical: `RefinedC.Typing.type_write_array_ptr_inst`; cost 10 (`priority := 1001 - 10`; `| 10`) |
| `type_read_array_ptr` | Lemma | 439 | identical: `RefinedC.Typing.type_read_array_ptr` (counterpart dictionary); since run 4's checkpoint 28 in upstream's `:-` form (W5 had expanded the syntax) |
| `type_read_array_ptr_inst` | Definition | 465 | identical: `RefinedC.Typing.type_read_array_ptr_inst`; cost 10 (`priority := 1001 - 10`; `| 10`) |
| `type_bin_op_diff_array_ptr_array` | Lemma | 468 | identical: `RefinedC.Typing.type_bin_op_diff_array_ptr_array` (counterpart dictionary) |
| `type_bin_op_diff_array_ptr_array_inst` | Definition | 498 | identical: `RefinedC.Typing.type_bin_op_diff_array_ptr_array_inst`; cost 0 (`priority := 1001 - 0`) |
| `subsume_array_ptr_alloc_alive` | Lemma | 501 | identical: `RefinedC.Typing.subsume_array_ptr_alloc_alive` (counterpart dictionary) |
| `subsume_array_ptr_alloc_alive_inst` | Definition | 508 | identical: `RefinedC.Typing.subsume_array_ptr_alloc_alive_inst`; cost 10 (`priority := 1001 - 10`; `| 10`) |
| `simpl_goal_array_ptr` | Lemma | 511 | identical: `RefinedC.Typing.simpl_goal_array_ptr` (counterpart dictionary); since run 4's checkpoint 28 in upstream's `:-` form (W5 had expanded the syntax) |
| `simpl_goal_array_ptr_inst` | Definition | 519 | identical: `RefinedC.Typing.simpl_goal_array_ptr_inst`; cost 0 (`priority := 1001 - 0`; `with 50%N` as `(some 50)`) |
| `subsume_array_ptr` | Lemma | 522 | identical: `RefinedC.Typing.subsume_array_ptr` (counterpart dictionary) |
| `subsume_array_ptr_inst` | Definition | 527 | identical: `RefinedC.Typing.subsume_array_ptr_inst`; cost 0 (`priority := 1001 - 0`) |
| `simplify_hyp_array_ptr` | Lemma | 541 | identical: `RefinedC.Typing.simplify_hyp_array_ptr` (counterpart dictionary); since run 4's checkpoint 28 in upstream's `:-` form (W5 had expanded the syntax) |
| `simplify_hyp_array_ptr_inst` | Definition | 562 | identical: `RefinedC.Typing.simplify_hyp_array_ptr_inst`; cost 50 (`priority := 1001 - 50`; `with 50%N` as `(some 50)`, `| 50`) |
| `sized_array_replicate_uninit_equiv` | Lemma | 566 | identical: `RefinedC.Typing.sized_array_replicate_uninit_equiv` (counterpart dictionary) |
| `subsume_sized_array_array_ptr` | Lemma | 629 | identical: `RefinedC.Typing.subsume_sized_array_array_ptr` (counterpart dictionary) |
| `subsume_sized_array_array_ptr_inst` | Definition | 640 | identical: `RefinedC.Typing.subsume_sized_array_array_ptr_inst`; cost 10 (`priority := 1001 - 10`; `| 10`) |
| `subsume_uninit_sized_array_replicate` | Lemma | 644 | identical: `RefinedC.Typing.subsume_uninit_sized_array_replicate` (counterpart dictionary) |
| `subsume_uninit_sized_array_replicate_inst` | Definition | 648 | identical: `RefinedC.Typing.subsume_uninit_sized_array_replicate_inst`; cost 0 (`priority := 1001 - 0`) |
| `subsume_sized_array_uninit` | Lemma | 651 | identical: `RefinedC.Typing.subsume_sized_array_uninit` (counterpart dictionary) |
| `subsume_sized_array_uninit_inst` | Definition | 663 | identical: `RefinedC.Typing.subsume_sized_array_uninit_inst`; cost 0 (`priority := 1001 - 0`) |
| `type_place_sized_array` | Lemma | 666 | identical: `RefinedC.Typing.type_place_sized_array` (counterpart dictionary); since run 4's checkpoint 28 in upstream's `:-` form (W5 had expanded the syntax) |
| `type_place_sized_array_inst` | Definition | 694 | identical: `RefinedC.Typing.type_place_sized_array_inst`; cost 0 (`priority := 1001 - 0`) |
| `type_bin_op_offset_sized_array` | Lemma | 697 | identical: `RefinedC.Typing.type_bin_op_offset_sized_array` (counterpart dictionary) |
| `type_bin_op_offset_sized_array_inst` | Definition | 712 | identical: `RefinedC.Typing.type_bin_op_offset_sized_array_inst`; cost 0 (`priority := 1001 - 0`) |
| `type_bin_op_diff_array_ptr_sized_array` | Lemma | 716 | identical: `RefinedC.Typing.type_bin_op_diff_array_ptr_sized_array` (counterpart dictionary) |
| `type_bin_op_diff_array_ptr_sized_array_inst` | Definition | 744 | identical: `RefinedC.Typing.type_bin_op_diff_array_ptr_sized_array_inst`; cost 0 (`priority := 1001 - 0`) |
| `split_array` | Lemma | 747 | identical: `RefinedC.Typing.split_array` (counterpart dictionary) |
| `split_sized_array` | Lemma | 766 | identical: `RefinedC.Typing.split_sized_array` (counterpart dictionary) |
| `merge_sized_array_concat` | Lemma | 794 | identical: `RefinedC.Typing.merge_sized_array_concat` (counterpart dictionary) |
| `merge_sized_array` | Lemma | 815 | identical: `RefinedC.Typing.merge_sized_array` (counterpart dictionary) |
| `subsume_sized_array_split` | Lemma | 826 | identical: `RefinedC.Typing.subsume_sized_array_split` (counterpart dictionary); since run 4's checkpoint 28 in upstream's `:-` form (W5 had expanded the syntax) with its `where` class premise `CanSolve (len2 < len1)` (W5 took the inequality as an explicit hypothesis) |
| `subsume_sized_array_split_inst` | Definition | 852 | identical: `RefinedC.Typing.subsume_sized_array_split_inst`; cost 10 (`priority := 1001 - 10`; `| 10`; the `CanSolve (len2 < len1)` premise) |
| `subsume_array_ptr_sized_array` | Lemma | 855 | identical: `RefinedC.Typing.subsume_array_ptr_sized_array` (counterpart dictionary); since run 4's checkpoint 28 in upstream's `:-` form (W5 had expanded the syntax) |
| `subsume_array_ptr_sized_array_inst` | Definition | 892 | identical: `RefinedC.Typing.subsume_array_ptr_sized_array_inst`; cost 10 (`priority := 1001 - 10`; `| 10`) |
| `subsume_sized_array` | Lemma | 896 | identical: `RefinedC.Typing.subsume_sized_array` (counterpart dictionary); since run 4's checkpoint 28 in upstream's `:-` form (W5 had expanded the syntax) with its `where` class premise `CanSolve (len1 = len2)` (W5 took the equation as an explicit hypothesis) and upstream's `sep_list id type [] …` over `∀ id` (W5's helper `array_sep_list` deleted; a private equation unfolds the empty ignore list in the proofs) |
| `subsume_sized_array_inst` | Definition | 918 | identical: `RefinedC.Typing.subsume_sized_array_inst`; cost 8 (`priority := 1001 - 8`; `| 8`; the `CanSolve (len1 = len2)` premise) |
| `subsume_sized_array_merge` | Lemma | 922 | identical: `RefinedC.Typing.subsume_sized_array_merge` (counterpart dictionary); since run 4's checkpoint 28 in upstream's `:-` form (W5 had expanded the syntax) with its `where` class premise `CanSolve (len1 ≤ len2)` (W5 took the inequality as an explicit hypothesis) |
| `subsume_sized_array_merge_inst` | Definition | 941 | identical: `RefinedC.Typing.subsume_sized_array_merge_inst`; cost 10 (`priority := 1001 - 10`; `| 10`; the `CanSolve (len1 ≤ len2)` premise) |
| `type_write_sized_array` | Lemma | 945 | identical: `RefinedC.Typing.type_write_sized_array` (counterpart dictionary); since run 4's checkpoint 28 in upstream's `:-` form (W5 had expanded the syntax); upstream's `Z.to_nat 0` written `0`, its value |
| `type_write_sized_array_inst` | Definition | 970 | identical: `RefinedC.Typing.type_write_sized_array_inst`; cost 10 (`priority := 1001 - 10`; `| 10`) |
| `type_read_sized_array` | Lemma | 974 | identical: `RefinedC.Typing.type_read_sized_array` (counterpart dictionary); since run 4's checkpoint 28 in upstream's `:-` form (W5 had expanded the syntax); upstream's `Z.to_nat 0` written `0`, its value |
| `type_read_sized_array_inst` | Definition | 1001 | identical: `RefinedC.Typing.type_read_sized_array_inst`; cost 10 (`priority := 1001 - 10`; `| 10`) |
| `sized_array< ty , tys , len >` | notation | 1006 | not-mirrored: `only printing` sugar (`printing_sugar`), the search does not consult it |
| `array< ty , tys >` | notation | 1008 | not-mirrored: `only printing` sugar (`printing_sugar`), the search does not consult it |
| `Typeclasses Opaque array` | opaque | 1010 | identical: `RefinedC.Typing.array`; a `def`; in the `typeclass_instances` database's opaque set (`RefinedC/Typing/Opacity.lean`, the generated table of upstream's set, W7-ltac checkpoint 11) |
| `Typeclasses Opaque array_ptr` | opaque | 1011 | identical: `RefinedC.Typing.array_ptr`; a `def`; in the `typeclass_instances` database's opaque set (`RefinedC/Typing/Opacity.lean`, the generated table of upstream's set, W7-ltac checkpoint 11) |
| `Typeclasses Opaque sized_array` | opaque | 1012 | identical: `RefinedC.Typing.sized_array`; a `def`; in the `typeclass_instances` database's opaque set (`RefinedC/Typing/Opacity.lean`, the generated table of upstream's set, W7-ltac checkpoint 11) |

## Source: atomic_bool.v

| Coq item | kind | line | status / Lean counterpart |
|---|---|---|---|
| `atomic_boolN` | Definition | 5 | identical: `RefinedC.Typing.atomic_boolN` (counterpart dictionary) |
| `atomic_bool` | Definition | 9 | identical: `RefinedC.Typing.atomic_bool` (counterpart dictionary) |
| `alloc_alive_atomic_bool` | Instance | 42 | identical: `RefinedC.Typing.alloc_alive_atomic_bool` (counterpart dictionary); cost 0 (`priority := 1001 - 0`) |
| `subsume_atomic_bool_own_int` | Lemma | 63 | identical: `RefinedC.Typing.subsume_atomic_bool_own_int` (counterpart dictionary) |
| `subsume_atomic_bool_own_int_inst` | Definition | 69 | identical: `RefinedC.Typing.subsume_atomic_bool_own_int_inst`; cost 0 (`priority := 1001 - 0`) |
| `subsume_atomic_bool_own_bool` | Lemma | 72 | identical: `RefinedC.Typing.subsume_atomic_bool_own_bool` (counterpart dictionary) |
| `subsume_atomic_bool_own_bool_inst` | Definition | 76 | identical: `RefinedC.Typing.subsume_atomic_bool_own_bool_inst`; cost 0 (`priority := 1001 - 0`) |
| `type_read_atomic_bool` | Lemma | 79 | identical: `RefinedC.Typing.type_read_atomic_bool` (counterpart dictionary); since checkpoint 34 in upstream's `:-` syntax with `b0, _ ← destruct b` (`case_destruct`; W5 had unfolded it to `∃ _ : Bool, …`) |
| `type_read_atomic_bool_inst` | Definition | 109 | identical: `RefinedC.Typing.type_read_atomic_bool_inst`; cost 10 (`priority := 1001 - 10`) (`| 10`; probed at checkpoint 34: `TypedReadEnd true ⊤ l β (atomic_bool it PT PF) ot mc` resolves to it, the generic read-end registrations carrying `TCDone`/`CopyAs` premises) |
| `type_write_atomic_bool` | Lemma | 112 | identical: `RefinedC.Typing.type_write_atomic_bool` (counterpart dictionary); since checkpoint 34 in upstream's `:-` syntax |
| `type_write_atomic_bool_inst` | Definition | 140 | identical: `RefinedC.Typing.type_write_atomic_bool_inst`; cost 10 (`priority := 1001 - 10`) (`| 10`) |
| `type_cas_atomic_bool` | Lemma | 143 | identical: `RefinedC.Typing.type_cas_atomic_bool` (counterpart dictionary) |
| `type_cas_atomic_bool_inst` | Definition | 193 | identical: `RefinedC.Typing.type_cas_atomic_bool_inst`; cost 0 (`priority := 1001 - 0`) |
| `atomic_bool< it , PT , PF >` | notation | 57 | not-mirrored: `only printing` sugar (`printing_sugar`), the search does not consult it |
| `Typeclasses Opaque atomic_bool` | opaque | 198 | identical: `RefinedC.Typing.atomic_bool`; a `def`; in the `typeclass_instances` database's opaque set (`RefinedC/Typing/Opacity.lean`, the generated table of upstream's set, W7-ltac checkpoint 11) |


## Source: automation.v

| Coq item | kind | line | status / Lean counterpart |
|---|---|---|---|
| `sidecond_hook` | Ltac | 13 | identical: `RefinedC.Typing.sidecond_hook` with its front (`idtac`; checkpoint 31). `generated_proof_script` (`GeneratedScript.lean`) calls the front on every side condition before the solver; a development redefines it with `macro_rules`/`elab_rules` on the front, the counterpart of upstream's `::=` (tested in `RefinedCTest/Guide/HandWritten.lean`) |
| `unsolved_sidecond_hook` | Ltac | 14 | identical: `RefinedC.Typing.unsolved_sidecond_hook` with its front (`idtac`; checkpoint 31); called by `generated_proof_script` on every side condition the solver leaves, and redefined as `sidecond_hook` is |
| `normalize_hook` | Ltac | 18 | identical: `RefinedC.Typing.normalize_hook_override` registered on `normalize_hook_ref` by `initialize` (`Automation.lean`, upstream's `::=`): `normalize_autorewrite` (`RefinedC/Lithium/normalize.lean`, `autorewrite with lithium_rewrite` over the registered simp set, without ζ — the review of 30–31's finding 8) — the override upstream's (checkpoint 28; the body a stub until checkpoint 31 — [AGENT 2026-10-22] the row's text corrected by the records consolidation) |
| `solve_protected_eq_hook` | Ltac | 25 | identical: `RefinedC.Typing.solve_protected_eq_hook_override` registered on `solve_protected_eq_hook_ref` (checkpoint 28): the `lazymatch` — on an equation at a function type into `FnParams` whose right side is a lambda and whose left side is not, the left side's head constant unfolded in the goal (`Meta.unfold`, `change_no_check`'s counterpart) then `liSimpl`; nothing otherwise ("don't fail if nothing matches"); tested on `main_type P = fun u => …` |
| `Global Hint Transparent ly_size : solve_protected_eq_db` | hint | 23 | identical: `RefinedC.Caesium.layout.ly_size` registered transparent in the database by `hint_transparent RefinedC.Caesium.layout.ly_size : solve_protected_eq_db` (`Automation.lean`; checkpoint 28) |
| `liUnfoldLetGoal_hook` | Ltac | 42 | identical: `RefinedC.Typing.liUnfoldLetGoal_hook_override` registered on `liUnfoldLetGoal_hook_ref` (checkpoint 28, the engine's run-14 stop on `RETURN_MARKER (fn_ret_prop …) VOID void`): `unfold RETURN_MARKER in H` ↦ `liUnfoldInLet H RETURN_MARKER`, the re-introduced binding handed back (the hook's type, Lean-forced on hooks.v:51's row); tested on a let-bound `R := RETURN_MARKER (fn_ret_prop fr)` |
| `can_solve_hook` | Ltac | 45 | identical: `RefinedC.Typing.can_solve_hook_override` registered on `can_solve_hook_ref` (checkpoint 28): `solve_goal` (`RefinedC/Lithium/solvers.lean`, ported with every arm at checkpoint 31; its row) — the override upstream's (the body a stub until checkpoint 31 — [AGENT 2026-10-22] the row's text corrected by the records consolidation) |
| `liTrace_hook` | Ltac | 47 | identical: `RefinedC.Typing.liTrace_hook_override` registered on `liTrace_hook_ref` (checkpoint 28): `add_case_distinction_info info` (`AutomationProofState.lean`); tested: `HCASE : CASE_DISTINCTION_INFO info []` with no current location |
| `liExtensible_to_i2p_hook` | Ltac | 49 | identical: `RefinedC.Typing.liExtensible_to_i2p_hook_override`, registered on `liExtensible_to_i2p_hook_ref` by `initialize` (upstream's `::=`; the hooks' contract: it holds in every importer of `Automation.lean`): the sixteen judgements in upstream's order, each arm on the judgement fully applied (`isAppOfArity`, as the `lazymatch` patterns name every argument — the run-7 review's finding 5, checkpoint 25), each `cont` the class's projection at a hole instance applied to the judgement's trailing arguments (`typed_if` two, `typed_switch` seven, `typed_assert` five, the rest one), no `bind`, no arm the `lazymatch`'s failure; tested: `liExtensible` on `typed_value v T` asks `TypedValue` once (the engine's run-9 finding 1; checkpoint 23) |
| `liToSyntax_hook` | Ltac | 88 | identical: `RefinedC.Typing.liToSyntax_hook_override` registered on `liToSyntax_hook_ref` (checkpoint 28): `unfold pop_location_info, LocInfoE` ↦ `Meta.unfold` of both in the goal (the port's `LocInfoE` an abbrev), then the sixteen `change` arms each a pass over the goal wrapping every occurrence of the judgement at the pattern's arity — the judgement applied to all its arguments but the continuations — in the named `li.bindN` (definitionally equal, `change_no_check`'s counterpart); the two arms the upstream wrote ill-typed — `typed_value ?x1 ?x2` over-applied (its replacement `li.bind1 (typed_value v T)`; probed under the switch: upstream's hook errors on a goal with `typed_value`) and `typed_annot_expr ?x1 … ?x4` replaced by `li.bind0 (typed_cas x1 … x4)` — fail closed here naming upstream's line, as upstream does; two rows of `docs/dev/UPSTREAM-TRAY.md`, not fixed (`liToSyntax` is a printing aid); tested on `typed_bin_op … T` (wrapped in `li.bind2`) and on `typed_value v T` (the recorded failure) |
| `tac_simpl_subst` | Lemma | 113 | identical: `RefinedC.Typing.tac_simpl_subst` (`Automation.lean`, the Ltac worker's checkpoint 19; `W.to_stmt_subst`) |
| `tac_typed_single_block_rec` | Lemma | 118 | identical: `RefinedC.Typing.tac_typed_single_block_rec` (`Automation.lean`; the proof by `iloeb`, the Ltac worker's checkpoint 21) |
| `liRIntroduceLetInGoal` | Ltac | 130 | identical: `RefinedC.Typing.liRIntroduceLetInGoal` (the four judgement shapes by arity, `li_let_bind T` with the goal rebuilt on the binding; tested on `typed_val_expr` and the refusal) (checkpoint 21) |
| `liRStmt` | Ltac | 145 | identical: `RefinedC.Typing.liRStmt` with the front `liRStmt` (the two `lazymatch`es: `LocInfo info s2` ↦ `update_loc_info (Some info)` and `change_no_check`, else `update_loc_info None`; `subst_stmt xs s` ↦ `change` to `W.to_stmt (W.of_stmt s)`, `refine (tac_li_apply (tac_simpl_subst …) _)`, `simpl`, `unfold W.to_stmt, W.to_expr` (`liUnfoldW`, the mutual blocks' members together — checkpoint 33, with `simpl_subst`'s row in `RefinedC/Iris/CORRESPONDENCE.md`); else `W.of_stmt s`'s constructor selecting the typing lemma through `notypeclasses refine (tac_li_apply (lemma _ … _) _)` — the dictionary's `liLemmaApp` with the lemma's holes goals before the premise — the `Goto` chain's three arms (`type_goto_precond` with `progress liFindHyp FICSyntactic`; the `IPROP_HINT (BLOCK_PRECOND bid) (λ _, ?P)` hypothesis, newest first, with `tac_typed_single_block_rec P` and the lookup computed on its first goal; `type_goto` with the lookup computed), the `AssertAnnot id` arm's `IPROP_HINT (ASSERT_COND id) ?P` hypothesis, `do_stmt: unknown stmt` otherwise; `IPROP_HINT`'s arguments are `GF`, `A`, `B`, `a`, `P` — the section's `TypeG` instance is not among them; tested on `init_int`'s four steps, a `LocInfo (Goto …)` goal and the block hint) (checkpoint 21) |
| `liRIntroduceTypedStmt` | Ltac | 191 | Lean-forced: `RefinedC.Typing.liRIntroduceTypedStmt` — upstream's `iEval (rewrite /introduce_typed_stmt !fmap_insert fmap_empty; simpl_subst)` pushes the substitution into an insert-chain code map and computes each `subst_stmt` through the `W` reification; since the tactics extraction's late-fix step of ruling 19 the `iEval` is Iris's `tac_eval` discipline (`RefinedC.Lithium.liIEval` over the shim `tac_eval`, `proof_state.lean`) with the rewrites inside it by the `rewrite` counterpart — `rewrite /introduce_typed_stmt` with the function constant named in the goal (Coq's `rewrite` sees through it by conversion; the port unfolds it), the quotation's `Std.ExtTreeMap.ofList` literal to its insert chain by the map-literal counterpart (the dictionary's step), `!fmap_insert` as `?gmap_fmap_mapinsert` on the printed `<[k := v]>` chain and `?gmap_fmap_insert` on the quotation's fold (the code map's spine under `<$>` alone, as upstream's: `[AGENT 2026-10-29]`, the breadth survey's review F1 — until then a goal-wide `?mapinsert_eq_insert` respelled every `<[k := v]>` of the function to the host's `insert`, a `Switch`'s case map included, which the interpreter's `liAnd` does not read; the witness `CaesiumReadout/AutomationTests.lean` §`switch_case_map`), `gmap_fmap_empty` — and `simpl_subst` inside it (before: one `simp only` with the host's simproc set over the `introduce_typed_stmt` application, the run-6 review's finding 5, checkpoint 22); then `pose HQ := CODE_MARKER Q`, `pose HR := RETURN_MARKER R`, `change_no_check`, `iEval (simpl)` ↦ `liSimplTac` as upstream's — unobservable, recorded: the map's shape is Lean's normal form and is read only by `compute_map_lookup`'s evaluation, never matched syntactically (`liRStmt`'s `subst_stmt` arm, the next checkpoint's, sees no `subst_stmt` left as upstream's `simpl_subst` leaves none); tested on `init_int` (checkpoint 19); checkpoint 31 (the run-18 finding (c)): the `!fmap_insert fmap_empty` as the port's `gmap_fmap_insert`/`gmap_fmap_empty` (stdpp's `fin_maps.v` lemmas on the port's `gmap` functor, dependency counterparts in `Automation.lean`, with `mapinsert_eq_insert` for the host's `insert` spelling and the quotation's `ofList` literal as its computed fold), then `simpl_subst` (caesium `tactics.v:681`, its counterpart `RefinedC.Typing.simpl_subst`/`simplSubstExpr`) on the result as upstream's — the substitution computed per block, not unfolded by `simp` as until 30, so each block of the code map is a constructor and `compute_map_lookup`'s walk finds it; checkpoint 32 (the engine's run 19: `(kernel) application type mismatch` on every replay reaching upstream's end — checkpoint 31 put the rewritten goal in place by `replaceTargetDefEq`, which the elaborator accepts and the kernel refuses, `fmap_insert` being propositional): the `simp only`'s result applied by its proof (`congrArg` on the `introduce_typed_stmt` application, `replaceTargetEq`; a checked conversion where `simp` produced no proof), `simpl_subst` by `W.to_stmt_subst` (its row in `RefinedC/Iris/CORRESPONDENCE.md`), the markers' `change_no_check` a checked conversion; the witness `kernel_witness_init_int` (`AutomationTests.lean`: `init_int`'s typing through `start_function`, `prepare_parameters`, `split_blocks`, `liRStep` and the corpus's body theorem — a `theorem` the kernel accepts, replayed by `leanchecker --fresh` in the checkpoint's chain) `[AGENT 2026-10-26]` A macro without a `MacroWfSubst` instance: `simpl_subst`'s reification of `MacroE` raises class 3 (`counterpart simpl_subst: failed to synthesize MacroWfSubst …`) at `split_blocks`, where upstream's type system gets stuck with `subst_stmt …` unreduced — the ruled behaviour under the fail-closed rule (milestone 4's extension-rules review, F8, its variant V3) |
| `liRPopLocationInfo` | Ltac | 206 | identical: `RefinedC.Typing.liRPopLocationInfo` with the front `liRPopLocationInfo` (`pop_location_info info T a1 a2`, upstream's two arguments hard-coded, `update_loc_info [info; info]`, `change_no_check` to `T a1 a2`; tested) (checkpoint 21) |
| `liRExpr` | Ltac | 214 | identical: `RefinedC.Typing.liRExpr` with the front `liRExpr` (the two `lazymatch`es: `LocInfo info e2` — the port's `LocInfoE`, upstream's notation for `LocInfo (B := expr)`, accepted alike — ↦ `update_loc_info [info]` and `change_no_check` to `typed_val_expr e2 (pop_location_info info T)`; then `W.of_expr e`'s constructor selecting the typing lemma through `tac_li_apply` (seventeen arms, `W.Val` and `W.Loc` both `type_val`), `do_expr: unknown expr` otherwise; tested on `init_int`'s `Val` and a `LocInfoE` goal) (checkpoint 21) |
| `liRJudgement` | Ltac | 249 | identical: `RefinedC.Typing.liRJudgement` with the front `liRJudgement` (`typed_write`/`typed_read`/`typed_addr_of` by arity ↦ `type_write`/`type_read`/`type_addr_of_place` through `tac_li_apply`, the `IntoPlaceCtx` hole the first goal, `solve [typeclasses eauto]` on it through the search hook; tested in the port on the refusal and on the search failing without the engine (`IntoPlaceCtx` asked once — its instances are `programs.v`'s hint externs, the engine package's)) (checkpoint 21) |
| `liRStep` | Ltac | 257 | identical: `RefinedC.Typing.liRStep` with the front `liRStep` (`liEnsureInvariant; try liRIntroduceLetInGoal; first [liRPopLocationInfo | liRStmt | liRIntroduceTypedStmt | liRExpr | liRJudgement | liStep]; liSimpl`, the `liSimpl` on every goal the `first` leaves as Ltac's `;` does; tested on `init_int`: four steps from the goal `split_blocks` leaves to `typed_value` with the continuation let-bound, no search on the way) (checkpoint 21); checkpoint 31 (the engine's run-18 finding (c)) saw `repeat liRStep` cycle on a `subst_stmt xs s` with `s` no statement constructor — `liRStmt`'s `W.of_stmt` embeds it as `W.Stmt s`, `tac_simpl_subst` brings the goal back to itself — and made a step without progress fail; checkpoint 32 (the review of 30–31's finding 1) removes that: the cycle was the port's own (checkpoint 19's lookup by `simp` left a stuck lookup as the block's statement, which upstream's computing lookup never does, fixed at 31 by `compute_map_lookup`'s walk and `simpl_subst`), and Coq's `repeat t` is `tclREPEAT0 (tclPROGRESS t)`, so `liRepeat` carries the progress check itself (the dictionary's `repeat` entry) and `liRStep` is upstream's again — on a goal a step leaves as it was, `repeat liRStep` stops with the goal open, as upstream's would; tested (the cycle's shape: two `liRStep`s leave the goal identical, `liRepeat liRStep` stops) |
| `liRStepUntil@269` | Tactic Notation | 269 | identical: `RefinedC.Typing.liRStepUntil` `(id : Expr)` with the front `liRStepUntil id` (`repeat` of the `lazymatch` — the goal's main term `id` applied to up to sixteen arguments, the pattern's holes matching anything as Ltac's evars in a bound term do, without assignment (`withoutModifyingState`, reducible transparency), a match the `fail` ending the repeat, else `liRStep` — then `try unify P id` (assigning) and `liShow`; the pattern (`open_constr(id)`: every hole an evar) elaborated by `Tactic.elabTerm` with natural holes against the type of the goal's right-hand side where the goal is a proof-mode one, so that the host's `TypeG` instance hole is determined — unobservable, recorded: upstream's instance evar is determined by the same `unify`; the match and the unify in the goal's context since checkpoint 35; tested on `init_int` to `typed_value _ _`) (checkpoint 21). The final step's `try` swallows the non-proof-mode case as upstream's does (the `lazymatch goal with |- envs_entails _ (‖_‖ ?P)` fails there and `try unify` catches it); unobservable in the generated proofs (the review of 35's L7) |
| `tac_split_big_sepM` | Lemma | 302 | identical: `RefinedC.Typing.tac_split_big_sepM` (`gmap K A` ↦ `Std.ExtTreeMap K A compare`; `<[i := x]>m` the port's `MapInsert.insert` — the printer's spelling, the one the goals carry — and `m !! i` ↦ iris-lean's `get? m i`; stated on iris-lean's `insert` at checkpoint 19, which no goal matched: the run-6 review's finding 1, corrected at 22 through the bridge `insert_eq_mapinsert`, the `primitive` row below) |
| `start_function@316` | Tactic Notation | 316 | identical: `RefinedC.Typing.start_function` with the front `start_function "fnname" (x) => names*` (the names `(ppSpace colGt ident)+`, core's spelling, so that the next line's tactic is not swallowed — the engine's run-8 finding 2, checkpoint 20); `x` upstream's `simple_intropattern` as the generated proofs write it — an identifier, `[]`, `[p₁ … pₙ]` (`li_simple_intropattern`, checkpoint 30, the engine's run-16 finding 5) — to iris-lean's pure intro pattern `%x`, `%⟨⟩`, `%⟨p₁, …, pₙ⟩` (the host's `rcases` pattern Coq's `intros [p xs]` is; `liSimpleIntropattern`); since checkpoint 38 a pair pattern's left spine is read as the parameter list and becomes the one flat tuple pattern — the frontend writes the parameter tuple's pattern left-nested as Coq's product is (`[[r g] b]` for `((r, g), b)`, Coq's `(r, g, b)`), while the printer's parameter tuple is Lean's right-nested `Nat × Nat × Nat`, so `[[r g] b]` ↦ `⟨r, g, b⟩`, `[[[c g] srs] lrs]` ↦ `⟨c, g, srs, lrs⟩`, a pair pattern on the right (`[a [b c]]`) staying nested, which on the right-nested product is the same pattern (the witness, the M3 checkpoint-2 review's F2: `getblue`, `rgb` and `xmlCharInRange` failed with `start_function: two goals expected after isplit` because `⟨⟨r, g⟩, b⟩` cased the first `Nat` into two goals, and `set_blue`'s `[[p c] b]` bound `p` and `c` to the location's two fields in silence; checkpoint 30's reading had the pattern nested as the Coq tuple is, and its fixture `nestedSpec` the left-nested `(loc × Nat) × Nat`, a shape the printer never writes — moved to the printer's `loc × Nat × Nat`), tested per shape on a unit and a parameter-tuple specification and on the five pattern shapes of the corpus (`AutomationTests`) (`intros` ↦ `liIntros`; `iris-lean`'s `istart` starts the proof mode where Iris's `iIntros` starts it; `repeat iIntros "#?"` ↦ `liRepeat (iintro #_)`; `rewrite /typed_function` ↦ `Meta.unfold`; `iIntros (x)`, `iSplit`, `iPureIntro`, `iIntros "!#" (lsa lsv)` ↦ iris-lean's tactics of those names; `simpl; by [repeat constructor] || fail …` ↦ `liSimplTac` then `liRepeat liConstructor; done` under `liSolve` (ssreflect's `by t` is `t; done`; Coq's `constructor` by `apply` without evars; the run-6 review's finding 4a, checkpoint 22), upstream's message otherwise; `inv_vec` ↦ `liInvVec` (the `primitive` rows below); the trailing `=> names` of the generated proofs introduces the argument locations; tested on `init_int`) (checkpoint 19); the layout check's `by [repeat constructor] || fail …` through `liOrElse` (`||`, the `fail`'s message reported; checkpoint 31, the run-18 finding (a)), its `constructor` reaching the inductive through `ty_of_rty`'s `∀ x, …` (the Lithium `liConstructor`); tested on `ty_of_rty (int i32)` arguments and on a mismatch |
| `prepare_parameters@325` | Tactic Notation | 325 | identical: `RefinedC.Typing.prepare_parameters` with the front `prepare_parameters (ids+)` (`revert i; repeat liForall`; `liForall`'s dependent binder asks the `SimplForall` search, which finds nothing and introduces — tested with the stub engine on `init_int`) (checkpoint 19) |
| `liRSplitBlocksIntro` | Ltac | 328 | identical: `RefinedC.Typing.liRSplitBlocksIntro` (upstream's `repeat (liEnsureInvariant; first […]; liSimpl); li_unfold_lets_in_context` over the interpreter's bodies; `liImpl` the solvers' `normalize_and_simpl_impl false` since checkpoint 20 — its stub escalated here at 19, the finding for the order; on `init_int` the loop introduces the argument's ownership (`liWand` asking `SimplifyHyp` and `IntroPersistent`), drops the `emp` the reduced empty big-op leaves (`tac_wand_emp`) and the `True →` premise (`assert_is_trivial`), and unfolds the let to `introduce_typed_stmt`, as upstream's) (checkpoints 19–20) |
| `split_blocks` | Ltac | 342 | identical: `RefinedC.Typing.split_blocks` with the front `split_blocks Pfull Ps` (`cbn -[union] in * |-` ↦ the `simpl` counterpart on each hypothesis's type — `cbn`'s δ on a non-recursive definition is not the counterpart's, recorded; `-[union]` is the counterpart's own leaving of `union`, a non-recursive map operation (the run-6 review's finding 8); `pose_Ps` ↦ `assert` of `True.intro` at each `P`; `pose (Hfull := Pfull)` ↦ `define`; `liRSplitBlocksIntro; liRIntroduceTypedStmt`; `iApply (typed_block_rec Hfull); unfold Hfull; clear Hfull` ↦ iris-lean's `iapply` then `zetaDeltaTarget`/`clear` on both goals; the big-conjunction premise's `repeat (iApply big_sepM_insert; [reflexivity|]; iSplitL)` with `bigSepM_mapinsert`, the lemma at the goal's `<[k := v]> m` spelling, its lookup side condition closed through the `reflexivity` counterpart (checkpoint 39's O4.5c: a `by rfl` until then, stuck on a two-block map's key comparison), the blocks' goals in order and the empty rest last (iris-lean's `isplitl` adds the left goal first); `last by [iApply big_sepM_empty]` on the last goal ↦ `iapply BigSepM.bigSepM_empty.2` then `iempintro` (iris-lean's `iapply` leaves the premise `emp` where Iris's `iApply` closes it through its `iFrame` finish); each block's `iExists _; (iSplitR; [iPureIntro; unfold_code_marker_and_compute_map_lookup|]); iModIntro` (the witness of `iExists _` an evar the upstream shelves — iris-lean's `iexists _` lists it as a goal, dropped as a natural metavariable after each of its tactics and instantiated by the lookup's `rfl`); then on every goal — the continuation first (`last first`), then the blocks — `repeat (… iApply tac_split_big_sepM; [reflexivity|]; iIntros "?")` (`iintro _`, an anonymous hypothesis) and `iIntros "_"` (`iintro -`, iris-lean's clearing pattern); the three defects of the run-6 review's finding 1 (the lemmas' spelling, the empty-map step on the main goal, the tail on the continuation only) corrected at checkpoint 22; run to its end on `init_int` with `∅ []` and with the printer's `<["#0" := True]> ∅` (one block), upstream's goal shapes asserted) (checkpoints 19–20, 22) |
| `inv_vec v` (stdpp `vector.v:91`) | primitive | — | Lean-forced: `RefinedC.Typing.liInvVec` — the vector reverted and the inversion lemma applied, length 0 to the empty vector, `n + 1` to a head and a tail with the tail inverted recursively and the head reverted again, so that the elements are left as binders the caller introduces (`start_function … => names`); the length by weak-head normalisation (`liWhnfNat`, Coq's `eval hnf`) — unobservable, recorded: the same goal shape (checkpoint 19) |
| `vec_0_inv`, `vec_S_inv` (stdpp `vector.v`) | primitive | — | Lean-forced: `RefinedC.Typing.LocVec.inv0`, `RefinedC.Typing.LocVec.invS` — the inversion lemmas on the port's `LocVec n` (`{ ls : List loc // ls.length = n }`, the typing worker's counterpart of `vec loc n`) — unobservable, recorded: the same statements over the subtype (checkpoint 19) |
| `<[i := x]> m` against iris-lean's `insert m i x` | primitive | — | Lean-forced: `RefinedC.Lithium.insert_eq_mapinsert` (the bridge, since checkpoint 25 the Lithium package's — `liAnd` needs it too; the run-7 review's finding 2) with `RefinedC.Typing.bigSepM_mapinsert` — the port's map-insert counterpart (`RefinedC.Caesium.MapInsert.insert`, `Std.ExtTreeMap.insert` underneath, the printer's spelling) and iris-lean's finite-map interface's `insert` (`Iris.Std.PartialMap.insert`, `Std.ExtTreeMap.alter` underneath) are equal by extensionality, not by `rfl`, so iris-lean's big-op lemmas, stated on its `insert`, reach the port's goals through the equation: the smallest shim (the run-6 review's finding 1, checkpoint 22) — unobservable, recorded: the same goals |

## Source: automation/proof_state.v

The automation's markers and the Ltac over them (`RefinedC/Typing/AutomationProofState.lean`, the Ltac worker's; the
file inventoried by the census under `automation/` since checkpoint 19, ledgered as its sections appear, as the
Lithium files are).

| Coq item | kind | line | status / Lean counterpart |
|---|---|---|---|
| `CURRENT_LOCATION` | Definition | 6 | identical: `RefinedC.Typing.CURRENT_LOCATION` (`Set` ↦ `Type`; `Arguments … : simpl never` (line 7) decorates this row: a `def` the `simpl` counterpart never unfolds) |
| `CASE_DISTINCTION_INFO` | Definition | 8 | identical: `RefinedC.Typing.CASE_DISTINCTION_INFO` (as above; `simpl never` line 9) |
| `pop_location_info` | Definition | 11 | identical: `RefinedC.Typing.pop_location_info` (`simpl never` line 12 decorates this row; `Typeclasses Opaque` line 13: a `def`, which instance search does not unfold) |
| `BLOCK_PRECOND_HINT` | Inductive | 15 | identical: `RefinedC.Typing.BLOCK_PRECOND_HINT` |
| `BLOCK_PRECOND_HINT.BLOCK_PRECOND` | constructor | 15 | identical: `RefinedC.Typing.BLOCK_PRECOND_HINT.BLOCK_PRECOND` |
| `ASSERT_COND_HINT` | Inductive | 16 | identical: `RefinedC.Typing.ASSERT_COND_HINT` |
| `ASSERT_COND_HINT.ASSERT_COND` | constructor | 16 | identical: `RefinedC.Typing.ASSERT_COND_HINT.ASSERT_COND` |
| `IPROP_HINT` | Definition | 19 | identical: `RefinedC.Typing.IPROP_HINT` (`simpl never` line 20 decorates this row; the two `only printing` notations of lines 22–23 are printing-only sugar, not-mirrored by the typing ledger's rule). Upstream's `{!typeG Σ}` argument fixes a hint's `Σ` at elaboration through the section's instance; the port's definition carries no instance argument (Lean's instance resolution assigns no metavariable of its goal), so a printed hint names `GF` (`IPROP_HINT (GF := GF) …`, the printer's — milestone 4's O4.5b: an unnamed `GF` left `?GF`, which iris-lean's `iapply` then listed as the stray goal `⊢ BundledGFunctors`) |
| `CODE_MARKER` | Definition | 25 | identical: `RefinedC.Typing.CODE_MARKER` (`simpl never` line 27 decorates this row; the `HIDDEN` printing notation of line 26 is printing-only sugar) |
| `unfold_code_marker_and_compute_map_lookup` | Ltac | 28 | Lean-forced: `RefinedC.Typing.unfold_code_marker_and_compute_map_lookup` — a let-binding's value cannot be rewritten in place, so where upstream unfolds `CODE_MARKER` in the let-bound `Q` first and `compute_map_lookup` then unfolds `Q`, here the goal's let-bound map is unfolded first, then the marker in the goal and the hypotheses' types, then `compute_map_lookup` — unobservable, recorded: the same goal; tested on `init_int`'s block (checkpoint 19); checkpoint 34 (the engine's run 21 diagnosing run 20's finding (f), `looping_add`'s step 67): the hypotheses' unfold compared the unfolded type with the uninstantiated one and folded over the context captured beforehand, so `acc : Int` and `H_7 : acc > 0` — their declared types carrying an assigned metavariable after the case distinction — counted as changed, the first change re-created `H_7` (a dependent) and the fold handed its stale variable to the second (`unknown free variable`); now `liChangeHypsWhere` (the dictionary's `in *`): the instantiated type compared, the context re-read after each change — the same discipline at every `in *` counterpart (`liSimpAll`, `liDsimpAll`, `liSimplAll`, `liLia`'s fold, `trigger_foralls`' β, `reduce_closed`, `liRewriteWhere`, `split_blocks`' `cbn in *\|-`); tested on the engine's shape (a hypothesis whose type is an assigned metavariable, a dependent after it) |
| `RETURN_MARKER` | Definition | 31 | identical: `RefinedC.Typing.RETURN_MARKER` (the `HIDDEN` printing notation of line 32 is printing-only sugar) |
| `get_loc_info` | Ltac | 36 | identical: `RefinedC.Typing.get_loc_info` `(cont : Expr → TacticM Unit)` (`first [lazymatch reverse goal with H : CURRENT_LOCATION ?icur _ |- _ => cont icur end | cont []]`, `cont` upstream's Ltac closure a Lean function; the hypothesis found by `liCurrentLocation`; tested) (checkpoint 21) |
| `update_loc_info` | Ltac | 42 | identical: `RefinedC.Typing.update_loc_info` `(i : Expr)` (upstream's two `first` arms over the shape of `i` — `Some i2`, `[i2]`, `[i2; _]` with the three shapes of `icur`, `None` — `change (CURRENT_LOCATION _ _) with … in H` ↦ `changeLocalDecl` (the marker's type `Unit` whatever its indices), `have Hcur := (() : CURRENT_LOCATION [i2] true)` ↦ `assert` of `()` under a fresh `HCURLOC`, a pop with no hypothesis failing as the second `lazymatch` has no arm for it; tested on each arm) (checkpoint 21) |
| `add_case_distinction_info` | Ltac | 80 | identical: `RefinedC.Typing.add_case_distinction_info` (`get_loc_info` with the continuation asserting `HCASE : CASE_DISTINCTION_INFO info icur` with the value `()`, `icur` the current location or `[]`; checkpoint 28) |
| `clear_unused_vars` | Ltac | 86 | identical: `RefinedC.Typing.clear_unused_vars` (checkpoint 31) — `repeat match goal with H : ?T |- _ => …` over the hypotheses, the most recent first: the `CURRENT_LOCATION` and `CASE_DISTINCTION_INFO` ones kept (the `lazymatch`'s `fail`), every other one whose type is a `Type` (`type of T` a sort above `Prop`) cleared where nothing depends on it (Coq's `clear` fails otherwise, the `match` taking the next); tested |
| `prepare_sideconditions` | Ltac | 99 | identical: `RefinedC.Typing.prepare_sideconditions` with its front (checkpoint 31) — `li_unfold_lets_in_context`, the `IPROP_HINT` hypotheses cleared, the `H := CODE_MARKER _` and `H := RETURN_MARKER _` bindings cleared, `clear_unused_vars`; tested |
| `solve_goal_prepare_hook` | Ltac | 107 | identical: `RefinedC.Typing.solve_goal_prepare_hook_override` registered on `solve_goal_prepare_hook_ref` by `initialize` (upstream's `::=`; checkpoint 31) — `prepare_sideconditions`, then the `CASE_DISTINCTION_INFO` hypotheses cleared |
| `print_current_location` | Ltac | 113 | identical: `RefinedC.Typing.print_current_location` with its front (checkpoint 35) — `try lazymatch reverse goal with H : CURRENT_LOCATION l up |- _ => print_loc_info l; clear H end`: each `loc_N` of the list unfolded (`eval unfold i in i` ↦ `Meta.delta?`) to `LocationInfo f ls cs le ce`, the file constant unfolded, printed `Location: f [ ls : cs - le : ce ]` then `up to date: up` (`idtac` ↦ `logInfo`, the dictionary), the marker cleared; another shape fails the `lazymatch`, the `try` swallowing it; tested |
| `print_case_distinction_info` | Ltac | 131 | identical: `RefinedC.Typing.print_case_distinction_info` with its front (checkpoint 35) — `repeat lazymatch reverse goal with H : CASE_DISTINCTION_INFO i l |- _ => …; clear H end`: `Case distinction a -> b` for a pair, `Case distinction i` otherwise, `at f [ … ]` for the list's first location, each marker cleared, the oldest first; tested |
| `print_coq_hyps` | Ltac | 150 | identical: `RefinedC.Typing.print_coq_hyps` with its front (checkpoint 35) — every hypothesis `H : X`, oldest first (`match reverse goal`, the `fail` after each print moving on), but the `IPROP_HINT`s and the `gFunctors`/`typeG`/`globalG` instances (`BundledGFunctors`, `TypeG`, `GlobalG`); the names printed without the host's hygiene marks (`eraseMacroScopes`: the port's let-bound markers `Q`, `R` are introduced under fresh names, upstream prints `Q`; the review of 35's L4); never fails; tested |
| `print_goal` | Ltac | 162 | identical: `RefinedC.Typing.print_goal` with its front (checkpoint 35) — the location, the case distinctions, `Goal:`, the hypotheses, the rule, the goal, two blank lines; each printer writes through its `say` (`logInfo` by default, upstream's `idtac`), so that the `_goal` tactics below can collect the lines (checkpoint 36); tested |
| `print_typesystem_goal` | Ltac | 174 | identical: `RefinedC.Typing.print_typesystem_goal` with its front `print_typesystem_goal "fn" "block"` (checkpoint 35; the device of 36, the review of 35's L2) — `Type system got stuck in function fn in block block !`, `print_goal`, then upstream's `admit`: Coq gives the goal up and the proof fails at `Qed` ("Attempt to save a proof with given up goals"); the host has the same device (`sorry`) and the project's trust rules forbid it, so the lines are collected and thrown as one uncatchable error carrying the printout (`liPrintThenAdmit`, class 2 — giving a goal up is the capability the gate withholds): the printout survives any state restore on the way out (a backtrack reverts `logInfo`'s log) and an `all:` over several stuck goals reports every one, each goal's own error, as upstream prints every one before `Qed` fails; tested. The class-2 tag stretches the class's meaning (the review of 36's L4, noted at checkpoint 37): class 2 names a capability the port lacks, where this one is ported in full and withheld by a project rule; the tag is kept for its uncatchability — no combinator takes an alternative from a stuck goal, as upstream's `admit` is final. Each collected piece carries the goal's context (`addMessageContextFull` at the `say`, the printers running under `withMainContext`), so the thrown printout names the variables as upstream prints them (`H : n + 1 ≤ max_int i32`, the goal `min_int i32 ≤ n + 1`) where the bare pieces rendered `_fvar.N` (the M3 checkpoint-1 findings' F4, checkpoint 38; tested: the thrown text carries `h : 0 < x` and `0 < x + 1`, no `_fvar`) |
| `print_sidecondition_goal` | Ltac | 198 | identical: `RefinedC.Typing.print_sidecondition_goal` with its front (checkpoint 35, the device of 36) — `Cannot solve side condition in function fn !`, `print_goal`, the `admit` as `print_typesystem_goal`'s (`liPrintThenAdmit`); tested |
| `print_remaining_shelved_goal` | Ltac | 202 | identical: `RefinedC.Typing.print_remaining_shelved_goal` with its front (checkpoint 35, the device of 36) — `Shelved goal remaining in fn !`, `print_goal`, the `admit` as `print_typesystem_goal`'s (`liPrintThenAdmit`) |

## Source: automation/simplification.v

The simplification instances specific to RefinedC (`RefinedC/Typing/AutomationSimplification.lean`, the Ltac worker's
checkpoint 30, the engine's run-16 finding 2): direct instances as upstream's `Global Instance`s at `priority :=
1001 - cost`, the `_sym` definitions as instances at their `Existing Instance` priority, over the port's `int_type`,
`layout`, `aligned_to`, `GetMemberLoc`, `NULL` and `val_of_loc`; upstream's coercions written out (`Z.of_nat n` as
`(n : Int)`, `l : val` as `val_of_loc l`).

| Coq item | kind | line | status / Lean counterpart |
|---|---|---|---|
| `simpl_it_elem_of` | Instance | 6 | identical: `RefinedC.Typing.simpl_it_elem_of` (cost 0; the port's `∈` on `int_type` is `int_elem_of_it`, the statement by `Iff.rfl`) — upstream's choice at `add1`'s search 32 |
| `simpl_layout_eq` | Instance | 11 | identical: `RefinedC.Typing.simpl_layout_eq` (cost 0) |
| `simpl_layout_leq` | Instance | 15 | identical: `RefinedC.Typing.simpl_layout_leq` (cost 0) |
| `ly_size_ly_offset_eq` | Instance | 19 | identical: `RefinedC.Typing.ly_size_ly_offset_eq` (cost 1 — upstream's `| 1`, `priority := 1001 - 1`; the review of 30–31's finding 5, checkpoint 32: registered at cost 0 until then, the costs oracle now comparing every port instance's priority with upstream's cost; the `CanSolve` premise instance-implicit as upstream's `` `{!CanSolve …}``) |
| `ly_size_ly_offset_eq_sym` | Definition | 22 | identical: `RefinedC.Typing.ly_size_ly_offset_eq_sym` (`simpl_both_sym (=) (ly_size_ly_offset_eq ly n m)`, an `Existing Instance` at `\| 5`: `priority := 1001 - 5`) |
| `simpl_is_power_of_two_align` | Instance | 26 | identical: `RefinedC.Typing.simpl_is_power_of_two_align` (cost 0) |
| `simpl_aligned_to_add1` | Instance | 31 | identical: `RefinedC.Typing.simpl_aligned_to_add1` (cost 0; upstream's `l +ₗ n` with `n : nat` under stdpp's `Z.of_nat` coercion, here `l +ₗ (n : Int)`) |
| `simpl_aligned_to_add` | Instance | 34 | identical: `RefinedC.Typing.simpl_aligned_to_add` (cost 0) |
| `simpl_learn_aligned_to_mult` | Instance | 38 | identical: `RefinedC.Typing.simpl_learn_aligned_to_mult` (`\| 100`: `priority := 1001 - 100`; the premises `CaesiumConfigEnforceAlignment`, `CanSolve (l aligned_to n2)`, `CanSolve (0 ≤ o)` instance-implicit in upstream's order; the existential's `o' * n2` at `Int`, upstream's `Z.of_nat o' * n2`) |
| `simpl_offset_inj` | Instance | 48 | identical: `RefinedC.Typing.simpl_offset_inj` (cost 0) |
| `simpl_shift_loc_eq` | Instance | 52 | identical: `RefinedC.Typing.simpl_shift_loc_eq` (cost 0) |
| `simpl_shift_loc_eq_sym` | Definition | 55 | identical: `RefinedC.Typing.simpl_shift_loc_eq_sym` (`simpl_both_sym (=) (simpl_shift_loc_eq l n)`, an `Existing Instance` at `\| 5`: `priority := 1001 - 5`) |
| `simpl_to_NULL_val_of_loc` | Instance | 61 | identical: `RefinedC.Typing.simpl_to_NULL_val_of_loc` (cost 0; upstream's `NULL = l` under its `val_of_loc` coercion, here `NULL = val_of_loc l`) |
| `simpl_to_NULL_val_of_loc_sym` | Definition | 64 | identical: `RefinedC.Typing.simpl_to_NULL_val_of_loc_sym` (`simpl_and_impl_sym (=) (simpl_to_NULL_val_of_loc l)`, an `Existing Instance` at `\| 5`: `priority := 1001 - 5`) |
| `simpl_and_eq_val_of_loc` | Instance | 69 | identical: `RefinedC.Typing.simpl_and_eq_val_of_loc` (cost 0) |

## Source: automation/normalize.v

The typing's five entries of the normalisation's rewrite set (`RefinedC/Typing/Automation.lean`, two `hint_rewrite` commands;
registered at the tactics extraction's fix commit after step 12 — unregistered from step 0 until then, a transcription
miss found by the step-12 review's F8). `normalize.v:11` is a comment (`Hint Rewrite ly_size_of_mk_layout` commented out
in upstream), not an item.

| Coq item | kind | line | status / Lean counterpart |
|---|---|---|---|
| `Hint Rewrite ly_align_ly_with_align ly_align_ly_offset ly_align_ly_set_size : lithium_rewrite` | hint | 4 | identical: `RefinedC.Lithium.hintRewriteCmd` (`hint_rewrite … : lithium_rewrite`, the set's command with the entries in order) carries `RefinedC.Caesium.ly_align_ly_with_align`, `RefinedC.Caesium.ly_align_ly_offset`, `RefinedC.Caesium.ly_align_ly_set_size` |
| `Hint Rewrite ly_size_ly_set_size ly_size_ly_with_align : lithium_rewrite` | hint | 5 | identical: `RefinedC.Lithium.hintRewriteCmd` (`hint_rewrite … : lithium_rewrite`) carries `RefinedC.Caesium.ly_size_ly_set_size`, `RefinedC.Caesium.ly_size_ly_with_align` |

## Source: automation/solvers.v

The typing automation's solver preparation (`RefinedC/Typing/AutomationSolvers.lean`, the Ltac worker's checkpoint 31,
the engine's run-18 finding (d)).

| Coq item | kind | line | status / Lean counterpart |
|---|---|---|---|
| `unfold_aligned_to` | Ltac | 4 | identical: `RefinedC.Typing.unfold_aligned_to` with its front — `unfold aligned_to in *` (`liUnfoldInAll`, Coq's `unfold … in *` as the host's `dsimp` with the constant as its unfold set), `try rewrite ->caesium_config.enforce_alignment_value in *` (`liRewriteWhere`: the `rewrite` counterpart's `leibnizInAll` form through `liRewrite` since the tactics extraction's step 12, the left side read from the equation — every occurrence of the sealed configuration's field), `cbv [selected_config.enforce_alignment] in *` (the unfolding) |
| `unfold_common_defs` | Ltac | 9 | identical: `RefinedC.Typing.unfold_common_defs` with its front — the seventeen constants at the port's names (`Z.divide` the host's `Dvd.dvd` with its `Int` instance, unfolded to the existential as Coq's; `ly_size`/`ly_align_log` the structure's projections, reduced on a constructor and left on a variable as Coq's `unfold` of a field exposes its `match`) |
| `solve_goal_normalized_prepare_hook` | Ltac | 26 | identical: `RefinedC.Typing.solve_goal_normalized_prepare_hook_override` registered on `solve_goal_normalized_prepare_hook_ref` by `initialize` (upstream's `::=`) — `unfold_common_defs`, the `try rewrite … in *`, `simpl in *` (the `simpl` counterpart on the goal and every hypothesis), `rewrite /ly_size/ly_align_log //=` (the two unfolded in the goal — the `rewrite` counterpart's `unfoldSlash` form through `liRewrite` since the tactics extraction's step 12, R6's unfolding on the goal, the record's name `unfold` as before —, `simpl`, `try done`); tested on `min_int i32 ≤ n + 1` |

## Source: automation/loc_eq.v

The semantic location-equality solver and the `FICLocSemantic` route of `find_in_context` (`automation.v:5` exports the
file). Ledgered open at checkpoint 37 (the project review of 2026-10-25) and ported at
the Ltac stream's checkpoint 39 as `RefinedC/Typing/AutomationLocEq.lean` (imported by the `automation` forwarder in the
upstream's export order, after `proof_state`): the rewrite set at its core counterparts, the two Ltac items as transcribed
control flow over the counterparts — `f_equal` (the primitive counterpart S20, new with this port: `li_f_equal_ref`, the
realisation `RefinedC/Tactics/Structural.lean`'s `fEqualTactic`), `unify`, `rewrite ?/c`, `notypeclasses refine`,
`reflexivity`, `simpl`, `unfold … in *`, `autorewrite with` (its entries' `using lia` through the counterparts' discharger,
the third `using` tactic of `hint_rewrite`), `lia` — the key type, the four re-registrations at costs 20 and 30, the two
lemmas and the two externs at cost 10. The route in upstream: the four `[instance … with FICLocSemantic]`
registrations re-register the `_id` lemmas of `programs.v` under the semantic key at costs 20/30, tried on backtracking
after the syntactic ones; `liFindHyp` then matches hypotheses through the two `FindHypEqual FICLocSemantic` externs,
each `solve_loc_eq` (`reflexivity`, else `prepare_loc_eq; lia`). On the ten tutorial functions no upstream search tries a
semantic instance (the differential traces hold no `loc_semantic`; checkpoint 39's traces and records byte-identical
to the base's), so the route is unobserved there. The file's `Section test` (lines 80–123, twelve `Goal … solve_loc_eq.
Qed.` fixtures) is the test module `RefinedCTest/Regressions/AutomationTests.lean`'s: eleven close through `solve_loc_eq`; the
eleventh fixture, `(l +ₗ (n1 + (i + j)%nat) * n2) = (l +ₗ (n1 + i + j) * n2)`, is the witness of the `lia` counterpart's
recorded fragment difference (`RefinedC/Lithium/CORRESPONDENCE.md`, the `lia` row: Coq's `lia` normalises the products
of sums to one polynomial before its linear reasoning, the ruled counterpart reads them as two atoms) and is asserted to
fail there.

| Coq item | kind | line | status / Lean counterpart |
|---|---|---|---|
| `Create HintDb refinedc_loc_eq_rewrite discriminated` | hint | 11 | Lean-forced: `RefinedC.Typing.Parser.Attr.refinedc_loc_eq_rewrite` (the attribute `register_simp_attr refinedc_loc_eq_rewrite` declares, as `lithium_rewrite`'s in `RefinedC/Lithium/base.lean`), the simp set registered in `RefinedC/Typing/Base.lean`: the host's attribute registration is inert in its declaring module, so the set is registered a module before its entries |
| `Hint Rewrite Nat2Z.inj_mul : refinedc_loc_eq_rewrite` | hint | 14 | identical: `RefinedC.Lithium.hintRewriteCmd` (`hint_rewrite Int.natCast_mul : refinedc_loc_eq_rewrite`, the set's command) carries `Int.natCast_mul` (`↑(n * m) = ↑n * ↑m`) |
| `Hint Rewrite Nat2Z.inj_add : refinedc_loc_eq_rewrite` | hint | 15 | identical: `RefinedC.Lithium.hintRewriteCmd` (`hint_rewrite Int.natCast_add : refinedc_loc_eq_rewrite`) carries `Int.natCast_add` |
| `Hint Rewrite Nat2Z.inj_sub using lia : refinedc_loc_eq_rewrite` | hint | 16 | identical: `RefinedC.Lithium.hintRewriteCmd` (`hint_rewrite using lia Int.natCast_sub : refinedc_loc_eq_rewrite`) carries `Int.natCast_sub` (`n ≤ m → ↑(m - n) = ↑m - ↑n`, upstream's hypothesis, discharged by the `lia` counterpart through the counterparts' `liRewriteUsing` — `lia` the third `using` tactic the command admits since checkpoint 39) |
| `Hint Rewrite Z2Nat.id using lia : refinedc_loc_eq_rewrite` | hint | 17 | identical: `RefinedC.Lithium.hintRewriteCmd` (`hint_rewrite using lia Int.toNat_of_nonneg : refinedc_loc_eq_rewrite`) carries `Int.toNat_of_nonneg` (`0 ≤ a → ↑a.toNat = a`) |
| `Hint Rewrite Z.shiftl_mul_pow2 using lia : refinedc_loc_eq_rewrite` | hint | 20 | identical: `RefinedC.Lithium.hintRewriteCmd` (`hint_rewrite using lia RefinedC.Caesium.Z.shiftl_eq_mul_pow : refinedc_loc_eq_rewrite`) carries `RefinedC.Caesium.Z.shiftl_eq_mul_pow` (`0 ≤ n → a ≪ n = a * 2 ^ n.toNat`: the port's spelling of `Z.pow` on a nonnegative exponent, `2 ^ n.toNat` for upstream's `2 ^ n` — recorded; the `lia` counterpart computes the closed power, probed on the ninth fixture) |
| `eq_loc` | Lemma | 24 | identical: `RefinedC.Typing.eq_loc` (`Prod.ext`) |
| `prepare_loc_eq` | Ltac | 30 | identical: `RefinedC.Typing.prepare_loc_eq` with its front — the `lazymatch goal` arms in order (`@eq val (val_of_loc _) (val_of_loc _)` ↦ `liFEqual`; `@eq ?A _ _` ↦ `unify A loc`, the dictionary's `isDefEq` at the default transparency; upstream's third arm, `fail "[simpl_loc_eq]: goal not an equality between locations"`, is dead text — the second arm's pattern matches every equality and a `lazymatch` commits to it — so a non-location equality fails with the unification's message, as upstream's does; `_` ↦ `fail "[simpl_loc_eq]: goal not an equality"`), `rewrite ?/offset_loc ?shift_loc_assoc; rewrite ?/shift_loc` (each `?` a `try` around the rewrite counterpart's unfold or setoid form), `notypeclasses refine (eq_loc _ _ _ _); [reflexivity \| simpl]`, `unfold addr in *` (the unfold counterpart on the goal and every hypothesis; `addr` an abbreviation of `Int`), `autorewrite with refinedc_loc_eq_rewrite`; tested on the twelve fixtures and the two failures |
| `solve_loc_eq` | Ltac | 46 | identical: `RefinedC.Typing.solve_loc_eq` with its front (`first [reflexivity \| prepare_loc_eq; lia]`; `lia` on every goal `prepare_loc_eq` leaves, Ltac's `;`); tested |
| `FICLocSemantic` | Inductive | 50 | identical: `RefinedC.Typing.FICLocSemantic` (an empty `Type`, as `FICSyntactic`) |
| `find_in_context_type_loc_semantic_inst` | Definition | 51 | identical: `RefinedC.Typing.find_in_context_type_loc_semantic_inst` (`[instance find_in_context_type_loc_id with FICLocSemantic]`, `attribute [instance 1001 - 20]`, line 53) |
| `find_in_context_type_val_P_loc_semantic_inst` | Definition | 54 | identical: `RefinedC.Typing.find_in_context_type_val_P_loc_semantic_inst` (`[instance find_in_context_type_val_P_loc_id with FICLocSemantic]`, `1001 - 20`, line 56) |
| `find_in_context_loc_in_bounds_semantic_inst` | Definition | 57 | identical: `RefinedC.Typing.find_in_context_loc_in_bounds_semantic_inst` (`[instance find_in_context_loc_in_bounds with FICLocSemantic]`, `1001 - 20`, line 59) |
| `find_in_context_loc_in_bounds_type_semantic_inst` | Definition | 60 | identical: `RefinedC.Typing.find_in_context_loc_in_bounds_type_semantic_inst` (`[instance find_in_context_loc_in_bounds_loc with FICLocSemantic]`, `1001 - 30`, line 62) |
| `tac_solve_loc_eq` | Lemma | 64 | identical: `RefinedC.Typing.tac_solve_loc_eq` |
| `Hint Extern 10 (FindHypEqual FICLocSemantic (_ ◁ₗ{_} _) (_ ◁ₗ{_} _) _)` | hint | 69 | identical: `RefinedC.Typing.solve_loc_eq_hint`, `@[li_hint_extern 10 (FindHypEqual FICLocSemantic (RefinedType.ty_own _ _ _) (RefinedType.ty_own _ _ _) _) : typeclass_instances]` — `notypeclasses refine (tac_solve_loc_eq _ _ _ _ _ _ _); solve_loc_eq` (the refinement's one goal `l1 = l2` to the solver); tested on `(l +ₗ 0) ◁ₗ ty` against `l ◁ₗ{Shr} ty'` |
| `tac_loc_in_bounds_solve_loc_eq` | Lemma | 72 | identical: `RefinedC.Typing.tac_loc_in_bounds_solve_loc_eq` |
| `Hint Extern 10 (FindHypEqual FICLocSemantic (loc_in_bounds _ _) (loc_in_bounds _ _) _)` | hint | 77 | identical: `RefinedC.Typing.loc_in_bounds_solve_loc_eq_hint`, likewise with `tac_loc_in_bounds_solve_loc_eq`; tested |

## Source: automation/enable_debug.v

Upstream's debug-printing overrides (`sidecond_hook`, `unfold_instantiated_evar_hook` and `liExtensible_hook`
redefined with `::=` to print `SIDECOND`/`EVAR`/`EXTENSIBLE` lines): a file no theory, generated proof or frontend
path requires (`typing.v` and `automation.v` do not export it; the oracle's import line is `typing adequacy malloc
annotations`), loaded by hand for tracing. Ledgered at checkpoint 37 (the project review's F4 reconciliation; the Ltac
stream's item 3 covers the directory): not-mirrored by use — nothing in the port reads them.

| Coq item | kind | line | status / Lean counterpart |
|---|---|---|---|
| `sidecond_hook` | Ltac | 4 | not-mirrored: dead by use (the file is loaded by nothing; the differential's own injection prints `SIDECOND`) (upstream redefines the hook with `::=`) |
| `unsolved_sidecond_hook` | Ltac | 5 | not-mirrored: likewise |
| `unfold_instantiated_evar_hook` | Ltac | 6 | not-mirrored: likewise (upstream redefines the hook with `::=`) |
| `select_smaller_option` | Ltac | 8 | not-mirrored: likewise (a helper of the `liExtensible_hook` override) |
| `liExtensible_hook` | Ltac | 24 | not-mirrored: likewise (prints the applied instance's head as `EXTENSIBLE`) (upstream redefines the hook with `::=`) |

## Source: axioms.v

| Coq item | kind | line | status / Lean counterpart |
|---|---|---|---|
| `eq_rect_eq` | Axiom | 5 | Lean-forced: `RefinedC.Typing.eq_rect_eq`; the upstream postulates it (an `Axiom` in `Module Ax : EqdepElimination`, exported through `EqdepTheory`); Lean's definitional proof irrelevance proves the same statement by `rfl` and the trust rules admit no `axiom`; the `EqdepTheory` consequences are Lean core's (`eq_of_heq`, `Eq.rec` reduction) |

## Source: base.v

| Coq item | kind | line | status / Lean counterpart |
|---|---|---|---|
| `CoPsetFact` | Class | 4 | identical: `RefinedC.Typing.CoPsetFact` (counterpart dictionary) |
| `CoPsetFact.copset_fact` | field | 4 | identical: `RefinedC.Typing.CoPsetFact.copset_fact` (counterpart dictionary) |
| `coPset_disjoint_empty_r` | Definition | 6 | identical: `RefinedC.Typing.coPset_disjoint_empty_r` (counterpart dictionary) |
| `coPset_disjoint_empty_l` | Definition | 7 | identical: `RefinedC.Typing.coPset_disjoint_empty_l` (counterpart dictionary) |
| `Hint Extern 1 (CoPsetFact ?P)` | hint-extern | 8 | refused: `RefinedC.Typing.coPsetFact_hint` (`Base.lean`; checkpoint 35), the hint registered at its cost on `CoPsetFact _` with a body raising unsupported capability: upstream's `change P; clear; eauto using coPset_disjoint_empty_r with solve_ndisj` needs Coq's `eauto` (a parked counterpart, the `refined_solver@62` row) and Iris's `solve_ndisj` (no counterpart in iris-lean); no theory poses a `CoPsetFact` goal (`typing/base.v` is its only mention), so no replay of the corpus reaches it; the closure condition: a rule posing `CoPsetFact P`, and the two counterparts; tested |

## Source: bitfield.v

| Coq item | kind | line | status / Lean counterpart |
|---|---|---|---|
| `bitfield_raw_type` | Definition | 10 | identical: `RefinedC.Typing.bitfield_raw_type` (counterpart dictionary); upstream's record over `bv @ int it` since checkpoint 37 (W5 a `def` alias, the run-4 review's finding 2) |
| `bitfield_raw` | Definition | 34 | identical: `RefinedC.Typing.bitfield_raw` (counterpart dictionary) |
| `bitfield_raw_copyable` | Instance | 37 | identical: `RefinedC.Typing.bitfield_raw_copyable` (counterpart dictionary); cost 0 (`priority := 1001 - 0`) |
| `BitfieldDesc` | Class | 48 | identical: `RefinedC.Typing.BitfieldDesc` (counterpart dictionary) |
| `BitfieldDesc.bitfield_it` | field | 48 | identical: `RefinedC.Typing.BitfieldDesc.bitfield_it` (counterpart dictionary) |
| `BitfieldDesc.bitfield_repr` | field | 48 | identical: `RefinedC.Typing.BitfieldDesc.bitfield_repr` (counterpart dictionary) |
| `BitfieldDesc.bitfield_wf` | field | 48 | identical: `RefinedC.Typing.BitfieldDesc.bitfield_wf` (counterpart dictionary) |
| `bitfield_type` | Definition | 56 | identical: `RefinedC.Typing.bitfield_type` (counterpart dictionary); upstream's record since checkpoint 37, its place ownership over `bitfield_repr bv @ bitfield_raw bitfield_it` and its value ownership over `bitfield_repr bv @ int bitfield_it` as upstream states them (W5 a `def` alias of the integer refinement) |
| `bitfield` | Definition | 80 | identical: `RefinedC.Typing.bitfield` (counterpart dictionary) |
| `bitfield_copyable` | Instance | 83 | identical: `RefinedC.Typing.bitfield_copyable` (counterpart dictionary); cost 0 (`priority := 1001 - 0`) |
| `subsume_val_int_bitfield_raw` | Lemma | 99 | identical: `RefinedC.Typing.subsume_val_int_bitfield_raw` (counterpart dictionary) |
| `subsume_val_int_bitfield_raw_inst` | Definition | 102 | identical: `RefinedC.Typing.subsume_val_int_bitfield_raw_inst`; cost 0 (`priority := 1001 - 0`) |
| `subsume_val_bitfield_raw_int` | Lemma | 105 | identical: `RefinedC.Typing.subsume_val_bitfield_raw_int` (counterpart dictionary) |
| `subsume_val_bitfield_raw_int_inst` | Definition | 108 | identical: `RefinedC.Typing.subsume_val_bitfield_raw_int_inst`; cost 0 (`priority := 1001 - 0`) |
| `type_arithop_bitfield_raw` | Lemma | 113 | identical: `RefinedC.Typing.type_arithop_bitfield_raw` (counterpart dictionary); since checkpoint 37 its continuation through `li_tactic (normalize_bitfield bv) (λ norm, …)` as upstream's — `normalize_bitfield` is `caesium/bitfield.v:289`, the Caesium audit's recorded Lithium split, ported as `RefinedC.Lithium.normalize_bitfield` (`RefinedC/Lithium/bitfield.lean`; W5 had expanded the identity) |
| `type_and_bitfield_raw_inst` | Definition | 127 | identical: `RefinedC.Typing.type_and_bitfield_raw_inst`; cost 0 (`priority := 1001 - 0`) (the operator and its result as upstream's `[instance … bv1 bv2 <op> (<result>)]`, the result hypothesis `rfl`) |
| `type_or_bitfield_raw_inst` | Definition | 130 | identical: `RefinedC.Typing.type_or_bitfield_raw_inst`; cost 0 (`priority := 1001 - 0`) (the operator and its result as upstream's `[instance … bv1 bv2 <op> (<result>)]`, the result hypothesis `rfl`) |
| `type_xor_bitfield_raw_inst` | Definition | 133 | identical: `RefinedC.Typing.type_xor_bitfield_raw_inst`; cost 0 (`priority := 1001 - 0`) (the operator and its result as upstream's `[instance … bv1 bv2 <op> (<result>)]`, the result hypothesis `rfl`) |
| `type_shl_bitfield_raw_inst` | Definition | 136 | identical: `RefinedC.Typing.type_shl_bitfield_raw_inst`; cost 0 (`priority := 1001 - 0`) (the operator and its result as upstream's `[instance … bv1 bv2 <op> (<result>)]`, the result hypothesis `rfl`) |
| `type_shr_bitfield_raw_inst` | Definition | 139 | identical: `RefinedC.Typing.type_shr_bitfield_raw_inst`; cost 0 (`priority := 1001 - 0`) (the operator and its result as upstream's `[instance … bv1 bv2 <op> (<result>)]`, the result hypothesis `rfl`) |
| `type_not_bitfield_raw` | Lemma | 143 | identical: `RefinedC.Typing.type_not_bitfield_raw` (counterpart dictionary) |
| `type_not_bitfield_raw_inst` | Definition | 156 | identical: `RefinedC.Typing.type_not_bitfield_raw_inst`; cost 0 (`priority := 1001 - 0`) |
| `type_relop_bitfield_raw` | Lemma | 159 | identical: `RefinedC.Typing.type_relop_bitfield_raw` (counterpart dictionary); since checkpoint 9 upstream's inline `match` hypothesis |
| `type_eq_bitfield_raw_inst` | Definition | 180 | identical: `RefinedC.Typing.type_eq_bitfield_raw_inst`; cost 0 (`priority := 1001 - 0`) (`bool_decide (bv1 = bv2)` as `decide (bv1 = bv2)`) |
| `type_ne_bitfield_raw_inst` | Definition | 183 | identical: `RefinedC.Typing.type_ne_bitfield_raw_inst`; cost 0 (`priority := 1001 - 0`) (`bool_decide (bv1 ≠ bv2)` as `decide (bv1 ≠ bv2)`) |
| `type_arithop_bitfield_raw_int` | Lemma | 189 | identical: `RefinedC.Typing.type_arithop_bitfield_raw_int` (counterpart dictionary); since checkpoint 37 through `li_tactic (normalize_bitfield bv')` as `type_arithop_bitfield_raw` |
| `type_shl_bitfield_raw_int_inst` | Definition | 204 | identical: `RefinedC.Typing.type_shl_bitfield_raw_int_inst`; cost 0 (`priority := 1001 - 0`) |
| `type_shr_bitfield_raw_int_inst` | Definition | 207 | identical: `RefinedC.Typing.type_shr_bitfield_raw_int_inst`; cost 0 (`priority := 1001 - 0`) |
| `type_arithop_int_bitfield_raw` | Lemma | 211 | identical: `RefinedC.Typing.type_arithop_int_bitfield_raw` (counterpart dictionary); since checkpoint 37 through `li_tactic (normalize_bitfield bv')` as `type_arithop_bitfield_raw` |
| `type_and_int_bitfield_raw_inst` | Definition | 226 | identical: `RefinedC.Typing.type_and_int_bitfield_raw_inst`; cost 0 (`priority := 1001 - 0`) |
| `type_bitfield_raw_is_false` | Lemma | 230 | identical: `RefinedC.Typing.type_bitfield_raw_is_false` (counterpart dictionary) |
| `type_bitfield_raw_is_false_inst` | Definition | 246 | identical: `RefinedC.Typing.type_bitfield_raw_is_false_inst`; cost 0 (`priority := 1001 - 0`) |
| `type_bitfield_raw_is_true` | Lemma | 249 | identical: `RefinedC.Typing.type_bitfield_raw_is_true` (counterpart dictionary) |
| `type_bitfield_raw_is_true_inst` | Definition | 265 | identical: `RefinedC.Typing.type_bitfield_raw_is_true_inst`; cost 0 (`priority := 1001 - 0`) |
| `type_if_bitfield_raw` | Lemma | 268 | identical: `RefinedC.Typing.type_if_bitfield_raw` (counterpart dictionary); since checkpoint 9 in upstream's `case_if`/`li_trace` form |
| `type_if_bitfield_raw_inst` | Definition | 274 | identical: `RefinedC.Typing.type_if_bitfield_raw_inst`; cost 0 (`priority := 1001 - 0`) |
| `simplify_hyp_place_bitfield` | Lemma | 279 | identical: `RefinedC.Typing.simplify_hyp_place_bitfield` (counterpart dictionary) |
| `simplify_hyp_place_bitfield_inst` | Definition | 283 | identical: `RefinedC.Typing.simplify_hyp_place_bitfield_inst`; cost 0 (`priority := 1001 - 0`) (`with 0%N` as `(some 0)`) |
| `simplify_goal_place_bitfield` | Lemma | 286 | identical: `RefinedC.Typing.simplify_goal_place_bitfield` (counterpart dictionary) |
| `simplify_goal_place_bitfield_inst` | Definition | 290 | identical: `RefinedC.Typing.simplify_goal_place_bitfield_inst`; cost 0 (`priority := 1001 - 0`) (`with 0%N` as `(some 0)`) |
| `simplify_hyp_val_bitfield` | Lemma | 293 | identical: `RefinedC.Typing.simplify_hyp_val_bitfield` (counterpart dictionary) |
| `simplify_hyp_val_bitfield_inst` | Definition | 297 | identical: `RefinedC.Typing.simplify_hyp_val_bitfield_inst`; cost 0 (`priority := 1001 - 0`) (`with 0%N` as `(some 0)`) |
| `simplify_goal_val_bitfield` | Lemma | 300 | identical: `RefinedC.Typing.simplify_goal_val_bitfield` (counterpart dictionary) |
| `simplify_goal_val_bitfield_inst` | Definition | 304 | identical: `RefinedC.Typing.simplify_goal_val_bitfield_inst`; cost 0 (`priority := 1001 - 0`) (`with 0%N` as `(some 0)`) |
| `bitfield_raw< it >` / `bitfield< R >` | notation | 44, 89 | not-mirrored: `only printing` sugar (`printing_sugar`), the search does not consult it |
| `Typeclasses Opaque bitfield_raw_type bitfield_raw` | opaque | 91 | identical: `RefinedC.Typing.bitfield_raw_type`, `RefinedC.Typing.bitfield_raw`; `def`s; in the `typeclass_instances` database's opaque set (`RefinedC/Typing/Opacity.lean`, the generated table of upstream's set, W7-ltac checkpoint 11) — both registered since the Ltac stream's checkpoint 39 (engine run 32's finding: `scripts/reports/opaque-set.map` had sent upstream's `bitfield_raw` to `bitfield_raw_type`'s Lean constant, registering it twice and leaving the port's wrapper `RefinedC.Typing.bitfield_raw` transparent to instance search where upstream declares both opaque; the map corrected, `opaque-set.py` red on a wrapper mapped to its `_type` alone) |
| `Typeclasses Opaque bitfield_type bitfield` | opaque | 92 | identical: `RefinedC.Typing.bitfield_type`, `RefinedC.Typing.bitfield`; `def`s; in the `typeclass_instances` database's opaque set (`RefinedC/Typing/Opacity.lean`, the generated table of upstream's set, W7-ltac checkpoint 11) — both registered since the Ltac stream's checkpoint 39 (engine run 32's finding: `scripts/reports/opaque-set.map` had sent upstream's `bitfield` to `bitfield_type`'s Lean constant, registering it twice and leaving the port's wrapper `RefinedC.Typing.bitfield` transparent to instance search where upstream declares both opaque; the map corrected, `opaque-set.py` red on a wrapper mapped to its `_type` alone) |

## Source: boolean.v

Modules: `Boolean`, `BooleanExtras` (the layout miss). The refinement-spelling finding (header) was made here.

| Coq item | kind | line | status / Lean counterpart |
|---|---|---|---|
| `bool_strictness` | Inductive | 7 | identical: `RefinedC.Typing.BoolStrictness` (counterpart dictionary) |
| `bool_strictness.StrictBool` | constructor | 7 | identical: `RefinedC.Typing.BoolStrictness.StrictBool` (counterpart dictionary) |
| `bool_strictness.RelaxedBool` | constructor | 7 | identical: `RefinedC.Typing.BoolStrictness.RelaxedBool` (counterpart dictionary) |
| `represents_boolean` | Definition | 9 | identical: `RefinedC.Typing.represents_boolean` (counterpart dictionary) |
| `is_bool_ot` | Definition | 15 | identical: `RefinedC.Typing.is_bool_ot` (counterpart dictionary) |
| `represents_boolean_eq` | Lemma | 26 | identical: `RefinedC.Typing.represents_boolean_eq` (counterpart dictionary) |
| `is_bool_ot_layout` | Lemma | 32 | identical: `RefinedC.Typing.is_bool_ot_layout` (counterpart dictionary) |
| `mem_cast_compat_bool` | Lemma | 36 | identical: `RefinedC.Typing.mem_cast_compat_bool` (counterpart dictionary) |
| `generic_boolean_type` | Definition | 52 | identical: `RefinedC.Typing.generic_boolean_type` (counterpart dictionary) |
| `generic_boolean` | Definition | 81 | identical: `RefinedC.Typing.generic_boolean` (counterpart dictionary) |
| `generic_boolean_copyable` | Instance | 84 | identical: `RefinedC.Typing.generic_boolean_copyable`; stated on `b @ generic_boolean stn it` (checkpoint 7); cost 0 (`priority := 1001 - 0`) |
| `alloc_alive_generic_boolean` | Instance | 91 | identical: `RefinedC.Typing.alloc_alive_generic_boolean`; stated on `b @ generic_boolean stn it` (checkpoint 7); cost 0 (`priority := 1001 - 0`) |
| `generic_boolean_timeless` | Instance | 98 | identical: `RefinedC.Typing.generic_boolean_timeless`; stated on `b @ generic_boolean stn it` (checkpoint 7); cost 0 (`priority := 1001 - 0`) |
| `boolean` | notation-abbrev | 106 | identical: `RefinedC.Typing.boolean` (counterpart dictionary) |
| `builtin_boolean` | notation-abbrev | 111 | identical: `RefinedC.Typing.builtin_boolean` (counterpart dictionary) |
| `trace_if_bool` | Inductive | 116 | identical: `RefinedC.Typing.trace_if_bool`; the payload of `type_if_generic_boolean`'s `li_trace` (the wrapper itself is `syntax.v`'s identity, expanded) |
| `trace_if_bool.TraceIfBool` | constructor | 116 | identical: `RefinedC.Typing.trace_if_bool.TraceIfBool` |
| `type_if_generic_boolean` | Lemma | 119 | identical: `RefinedC.Typing.type_if_generic_boolean`; stated on `b @ generic_boolean stn it` (checkpoint 7) with `case_destruct`/`li_trace` in the premise as the upstream |
| `type_if_generic_boolean_inst` | Definition | 130 | identical: `RefinedC.Typing.type_if_generic_boolean_inst`; `[instance type_if_generic_boolean]` through the port's `[instance …]` elaborator (its statement evaluated and its premises ordered as upstream's attribute does; the hand-written expansion `⟨fun T => i2p (… T)⟩` until checkpoint 26); cost 0 (`priority := 1001 - 0`) |
| `type_assert_generic_boolean` | Lemma | 133 | identical: `RefinedC.Typing.type_assert_generic_boolean`; stated on `b @ generic_boolean stn it` (checkpoint 7) with the pure premises inside the entailment as the upstream |
| `type_assert_generic_boolean_inst` | Definition | 144 | identical: `RefinedC.Typing.type_assert_generic_boolean_inst`; `[instance type_assert_generic_boolean]` through the port's `[instance …]` elaborator (its statement evaluated and its premises ordered as upstream's attribute does; the hand-written expansion `⟨fun T => i2p (… T)⟩` until checkpoint 26); cost 0 (`priority := 1001 - 0`) |
| `type_relop_boolean` | Lemma | 151 | identical: `RefinedC.Typing.type_relop_boolean`; stated on `b @ generic_boolean stn it` (checkpoint 7) |
| `type_eq_boolean_inst` | Definition | 170 | identical: `RefinedC.Typing.type_eq_boolean_inst`; `[instance type_relop_boolean b1 b2 (EqOp i32) (eqb b1 b2)]` as its expansion, the `Hop` side condition by `rfl`; cost 0 (`priority := 1001 - 0`) |
| `type_ne_boolean_inst` | Definition | 173 | identical: `RefinedC.Typing.type_ne_boolean_inst`; `[instance type_relop_boolean b1 b2 (NeOp i32) (negb (eqb b1 b2))]` as its expansion, the `Hop` side condition by `rfl`; cost 0 (`priority := 1001 - 0`) |
| `wp_cas_suc_boolean` | Lemma | 178 | identical: `RefinedC.Typing.wp_cas_suc_boolean`; stated on `b @ generic_boolean stn it` (checkpoint 7) |
| `wp_cas_fail_boolean` | Lemma | 202 | identical: `RefinedC.Typing.wp_cas_fail_boolean`; stated on `b @ generic_boolean stn it` (checkpoint 7) |
| `type_cast_boolean` | Lemma | 224 | identical: `RefinedC.Typing.type_cast_boolean`; stated on `b @ generic_boolean stn it` (checkpoint 7) |
| `type_cast_boolean_inst` | Definition | 233 | identical: `RefinedC.Typing.type_cast_boolean_inst`; `[instance type_cast_boolean]` through the port's `[instance …]` elaborator (its statement evaluated and its premises ordered as upstream's attribute does; the hand-written expansion `⟨fun T => i2p (… T)⟩` until checkpoint 26); cost 0 (`priority := 1001 - 0`) |
| `type_val_builtin_boolean` | Lemma | 243 | identical: `RefinedC.Typing.type_val_builtin_boolean`; stated on `b @ generic_boolean stn it` (checkpoint 7) |
| `type_val_builtin_boolean_inst` | Definition | 248 | identical: `RefinedC.Typing.type_val_builtin_boolean_inst`; `[instance type_val_builtin_boolean]` through the port's `[instance …]` elaborator (its statement evaluated and its premises ordered as upstream's attribute does; the hand-written expansion `⟨fun T => i2p (… T)⟩` until checkpoint 26); cost 0 (`priority := 1001 - 0`) |
| `type_cast_boolean_builtin_boolean` | Lemma | 251 | identical: `RefinedC.Typing.type_cast_boolean_builtin_boolean`; stated on `b @ generic_boolean stn it` (checkpoint 7) |
| `type_cast_boolean_builtin_boolean_inst` | Definition | 259 | identical: `RefinedC.Typing.type_cast_boolean_builtin_boolean_inst`; `[instance type_cast_boolean_builtin_boolean]` through the port's `[instance …]` elaborator (its statement evaluated and its premises ordered as upstream's attribute does; the hand-written expansion `⟨fun T => i2p (… T)⟩` until checkpoint 26); cost 0 (`priority := 1001 - 0`) |
| `type_cast_builtin_boolean_boolean` | Lemma | 262 | identical: `RefinedC.Typing.type_cast_builtin_boolean_boolean`; stated on `b @ generic_boolean stn it` (checkpoint 7) |
| `type_cast_builtin_boolean_boolean_inst` | Definition | 272 | identical: `RefinedC.Typing.type_cast_builtin_boolean_boolean_inst`; `[instance type_cast_builtin_boolean_boolean]` through the port's `[instance …]` elaborator (its statement evaluated and its premises ordered as upstream's attribute does; the hand-written expansion `⟨fun T => i2p (… T)⟩` until checkpoint 26); cost 0 (`priority := 1001 - 0`) |
| `generic_boolean< stn , it >` / `boolean< it >` | notation | 103 | not-mirrored: `only printing` sugar in the opt-in `printing_sugar` scope; nothing consults it; not ported (no value) |
| `'if' p` | notation | 238 | not-mirrored: `only printing` for the trace payload; not ported (no value) |
| `Typeclasses Opaque generic_boolean_type generic_boolean` | opaque | 276 | identical: `RefinedC.Typing.generic_boolean_type`, `RefinedC.Typing.generic_boolean`; both are `def`s (`boolean`/`builtin_boolean` are `abbrev`s, as upstream's notations are transparent); in the `typeclass_instances` database's opaque set (`RefinedC/Typing/Opacity.lean`, the generated table of upstream's set, W7-ltac checkpoint 11) — both registered since the Ltac stream's checkpoint 39 (engine run 32's finding: `scripts/reports/opaque-set.map` had sent upstream's `generic_boolean` to `generic_boolean_type`'s Lean constant, registering it twice and leaving the port's wrapper `RefinedC.Typing.generic_boolean` transparent to instance search where upstream declares both opaque; the map corrected, `opaque-set.py` red on a wrapper mapped to its `_type` alone) |

[AGENT 2026-10-20, history] W5 erased `bytes.v`'s `ContainsEx` marker and deferred `optional.v`'s trace payloads; the
`ContainsEx` class premise is upstream's since W7 run 3's checkpoint 14 and the `trace_optional`/`trace_optionalO`
payloads with the `case_destruct`/`li_trace` form since checkpoint 17 (the files' rows).

## Source: bytes.v

| Coq item | kind | line | status / Lean counterpart |
|---|---|---|---|
| `bytewise` | Definition | 12 | identical: `RefinedC.Iris.bytewise` (counterpart dictionary) |
| `bytewise_weaken` | Lemma | 32 | identical: `RefinedC.Typing.bytewise_weaken` (counterpart dictionary) |
| `split_bytewise` | Lemma | 40 | identical: `RefinedC.Typing.split_bytewise` (counterpart dictionary) |
| `merge_bytewise` | Lemma | 57 | identical: `RefinedC.Typing.merge_bytewise` (counterpart dictionary) |
| `bytewise_loc_in_bounds` | Lemma | 75 | identical: `RefinedC.Typing.bytewise_loc_in_bounds` (counterpart dictionary) |
| `loc_in_bounds_bytewise` | Instance | 82 | identical: `RefinedC.Typing.loc_in_bounds_bytewise` (counterpart dictionary); cost 0 (`priority := 1001 - 0`) |
| `subsume_bytewise_ex` | Lemma | 86 | identical: `RefinedC.Typing.subsume_bytewise_ex` (counterpart dictionary); since checkpoint 14 in upstream's `:-` form with the class premise `∀ x, ContainsEx (ly2 x)` (upstream's `where` clause, bound before the colon: the same term; `syntax.lean` provides `:-` alone) |
| `subsume_bytewise_ex_inst` | Definition | 94 | identical: `RefinedC.Typing.subsume_bytewise_ex_inst`; cost 50 (`priority := 1001 - 50`) |
| `subsume_bytewise_eq` | Lemma | 97 | identical: `RefinedC.Typing.subsume_bytewise_eq` (counterpart dictionary); since checkpoint 14 with upstream's `CanSolve` class premise (`pure_definitions.v:64`, on demand) |
| `subsume_bytewise_eq_inst` | Definition | 108 | identical: `RefinedC.Typing.subsume_bytewise_eq_inst`; cost 5 (`priority := 1001 - 5`) |
| `subsume_bytewise_merge` | Lemma | 111 | identical: `RefinedC.Typing.subsume_bytewise_merge` (counterpart dictionary); since checkpoint 14 with upstream's `CanSolve` class premise |
| `subsume_bytewise_merge_inst` | Definition | 123 | identical: `RefinedC.Typing.subsume_bytewise_merge_inst`; cost 10 (`priority := 1001 - 10`) |
| `subsume_bytewise_split` | Lemma | 126 | identical: `RefinedC.Typing.subsume_bytewise_split` (counterpart dictionary); since checkpoint 14 with upstream's `CanSolve` class premise |
| `subsume_bytewise_split_inst` | Definition | 142 | identical: `RefinedC.Typing.subsume_bytewise_split_inst`; cost 10 (`priority := 1001 - 10`) |
| `type_add_bytewise` | Lemma | 145 | identical: `RefinedC.Typing.type_add_bytewise` (counterpart dictionary) |
| `type_add_bytewise_inst` | Definition | 166 | identical: `RefinedC.Typing.type_add_bytewise_inst`; cost 0 (`priority := 1001 - 0`) |
| `uninit` | notation-abbrev | 175 | identical: `RefinedC.Iris.uninit` (counterpart dictionary); since checkpoint 14 an `abbrev` (reducible), so the search unfolds it to `bytewise (fun _ => True)` as upstream's notation is that body (a `def` before: opaque to instance search) |
| `uninit_own_spec` | Lemma | 180 | identical: `RefinedC.Iris.uninit_own_spec` (counterpart dictionary) |
| `uninit_mono` | Lemma | 189 | identical: `RefinedC.Typing.uninit_mono` (counterpart dictionary); since checkpoint 14 with upstream's `TCDone` class premise |
| `uninit_mono_inst` | Definition | 204 | identical: `RefinedC.Typing.uninit_mono_inst`; a `@[reducible] def` as upstream's `Definition` without `Existing Instance` (applied by the hint extern, open below) |
| `type_return` | Lemma | 207 | identical: `RefinedC.Typing.type_return` (counterpart dictionary) |
| `type_read_move_copy` | Lemma | 226 | identical: `RefinedC.Typing.type_read_move_copy` (counterpart dictionary); since checkpoint 14 with upstream's `TCDone` class premise (`GetBlue` and `DirectAccess` give it `⟨rfl⟩`/`⟨hot⟩`) |
| `type_read_move_copy_inst` | Definition | 240 | identical: `RefinedC.Typing.type_read_move_copy_inst`; cost 70 (`priority := 1001 - 70`) |
| `void` | Definition | 258 | identical: `RefinedC.Typing.void` (counterpart dictionary) |
| `type_void` | Lemma | 260 | identical: `RefinedC.Typing.type_void` (counterpart dictionary) |
| `type_void_inst` | Definition | 263 | identical: `RefinedC.Typing.type_void_inst`; cost 0 (`priority := 1001 - 0`) |
| `zeroed` | notation-abbrev | 267 | identical: `RefinedC.Typing.zeroed` (counterpart dictionary); an `abbrev`, as `uninit` |
| `subsume_uninit_zeroed` | Lemma | 272 | identical: `RefinedC.Typing.subsume_uninit_zeroed` (counterpart dictionary) |
| `subsume_uninit_zeroed_inst` | Definition | 284 | identical: `RefinedC.Typing.subsume_uninit_zeroed_inst`; cost 3 (`priority := 1001 - 3`) |
| `bytewise< P , ly >` | notation | 170 | not-mirrored: `only printing` sugar in the opt-in `printing_sugar` scope; nothing consults it; not ported (no value) |
| `Typeclasses Opaque bytewise` | opaque | 173 | identical: `RefinedC.Iris.bytewise`; a `def`; in the `typeclass_instances` database's opaque set (`RefinedC/Typing/Opacity.lean`, the generated table of upstream's set, W7-ltac checkpoint 11) |
| `uninit< ly >` | notation | 244 | not-mirrored: `only printing` sugar; not ported (no value) |
| `Hint Extern 5 (Subsume (_ ◁ₗ ?ty) _ (λ _, _ ◁ₗ (uninit _))) => … uninit_mono_inst` | hint-extern | 248 | identical: `RefinedC.Typing.uninit_mono_hint`, `@[li_hint_extern 5 (Subsume (ty_own _ .Own _) _ (fun _ => ty_own (uninit _) .Own _)) : typeclass_instances, li_extern_single_success]` (`Bytes.lean`; `_ ◁ₗ ty` is `ty_own ty Own _`, type.v:438, so `Own` on both sides of the pattern and of the body's guard — the run-7 review's finding 5, checkpoint 25): the `lazymatch` guard on the source type not being `uninit _`, then `unshelve notypeclasses refine (uninit_mono_inst _ _ _ _ _ _)` — the lemma's holes through `liLemmaApp`, the `TCDone` premise unshelved as a goal of the search; tested on the guard and the refinement (checkpoint 23) |
| `zeroed< ly >` | notation | 287 | not-mirrored: `only printing` sugar; not ported (no value) |


## Source: constrained.v

| Coq item | kind | line | status / Lean counterpart |
|---|---|---|---|
| `OwnConstraint` | Class | 5 | identical: `RefinedC.Typing.OwnConstraint` (counterpart dictionary) |
| `OwnConstraint.own_constraint_persistent` | field | 5 | identical: `RefinedC.Typing.OwnConstraint.own_constraint_persistent` (counterpart dictionary); cost 2 (`priority := 1001 - 2`) |
| `own_constrained` | Definition | 14 | identical: `RefinedC.Typing.own_constrained` (counterpart dictionary) |
| `own_constrained_rty_le` | Instance | 30 | identical: `RefinedC.Typing.own_constrained_rty_le` (counterpart dictionary; registered `@[li_proper own_constrained]` for `f_equiv'`'s instance search, checkpoint 39) |
| `own_constrained_rty_proper` | Instance | 32 | identical: `RefinedC.Typing.own_constrained_rty_proper` (counterpart dictionary; registered `@[li_proper own_constrained]` for `f_equiv'`'s instance search, checkpoint 39) |
| `own_constrained_loc_in_bounds` | Instance | 35 | identical: `RefinedC.Typing.own_constrained_loc_in_bounds` (counterpart dictionary); cost 1 (`priority := 1001 - 1`) |
| `copy_as_own_constrained` | Lemma | 41 | identical: `RefinedC.Typing.copy_as_own_constrained` (counterpart dictionary); since checkpoint 26 with upstream's `CopyAs` class premise applied in the statement (`(HC T).(i2p_P)` ↦ `(HC.copy_as_proof T).i2p_P`, the `singleton.v` form), where W5 took an explicit assertion with its entailment certificate |
| `copy_as_own_constrained_inst` | Definition | 46 | identical: `RefinedC.Typing.copy_as_own_constrained_inst`; cost 1 (`priority := 1001 - 1`) (the `CopyAs` premise) |
| `simplify_hyp_place_own_constrained` | Lemma | 49 | identical: `RefinedC.Typing.simplify_hyp_place_own_constrained` (counterpart dictionary) |
| `simplify_hyp_place_own_constrained_inst` | Definition | 52 | identical: `RefinedC.Typing.simplify_hyp_place_own_constrained_inst`; cost 0 (`priority := 1001 - 0`; `with 0%N` as `(some 0)`) |
| `simplify_goal_place_own_constrained` | Lemma | 56 | identical: `RefinedC.Typing.simplify_goal_place_own_constrained` (counterpart dictionary) |
| `simplify_goal_place_own_constrained_inst` | Definition | 59 | identical: `RefinedC.Typing.simplify_goal_place_own_constrained_inst`; cost 0 (`priority := 1001 - 0`; `with 0%N` as `(some 0)`) |
| `simplify_hyp_val_own_constrained` | Lemma | 63 | identical: `RefinedC.Typing.simplify_hyp_val_own_constrained` (counterpart dictionary) |
| `simplify_hyp_val_own_constrained_inst` | Definition | 66 | identical: `RefinedC.Typing.simplify_hyp_val_own_constrained_inst`; cost 0 (`priority := 1001 - 0`; `with 0%N` as `(some 0)`) |
| `simplify_goal_val_own_constrained` | Lemma | 70 | identical: `RefinedC.Typing.simplify_goal_val_own_constrained` (counterpart dictionary) |
| `simplify_goal_val_own_constrained_inst` | Definition | 73 | identical: `RefinedC.Typing.simplify_goal_val_own_constrained_inst`; cost 0 (`priority := 1001 - 0`; `with 0%N` as `(some 0)`) |
| `own_constrained_optional` | Instance | 77 | identical: `RefinedC.Typing.own_constrained_optional` (counterpart dictionary); cost 1 (`priority := 1001 - 1`) |
| `optionable_agree_own_constrained` | Instance | 86 | identical: `RefinedC.Typing.optionable_agree_own_constrained` (counterpart dictionary); cost 1 (`priority := 1001 - 1`) |
| `tyown_constraint` | Definition | 90 | identical: `RefinedC.Typing.tyown_constraint` (counterpart dictionary) |
| `tyown_constraint_own_constraint` | Instance | 92 | identical: `RefinedC.Typing.tyown_constraint_own_constraint` (counterpart dictionary); cost 0 (`priority := 1001 - 0`) |
| `simplify_hyp_place_tyown_constrained` | Lemma | 95 | identical: `RefinedC.Typing.simplify_hyp_place_tyown_constrained` (counterpart dictionary) |
| `simplify_hyp_place_tyown_constrained_inst` | Definition | 98 | identical: `RefinedC.Typing.simplify_hyp_place_tyown_constrained_inst`; cost 0 (`priority := 1001 - 0`; `with 0%N` as `(some 0)`) |
| `simplify_goal_place_tyown_constrained` | Lemma | 102 | identical: `RefinedC.Typing.simplify_goal_place_tyown_constrained` (counterpart dictionary) |
| `simplify_goal_place_tyown_constrained_inst` | Definition | 105 | identical: `RefinedC.Typing.simplify_goal_place_tyown_constrained_inst`; cost 0 (`priority := 1001 - 0`; `with 0%N` as `(some 0)`) |
| `persistent_own_constraint` | Definition | 118 | identical: `RefinedC.Typing.persistent_own_constraint` (counterpart dictionary) |
| `persistent_own_constraint_inst` | Instance | 120 | identical: `RefinedC.Typing.persistent_own_constraint_inst` (counterpart dictionary); cost 0 (`priority := 1001 - 0`) |
| `simplify_hyp_place_persistent_constrained` | Lemma | 123 | identical: `RefinedC.Typing.simplify_hyp_place_persistent_constrained` (counterpart dictionary) |
| `simplify_hyp_place_persistent_constrained_inst` | Definition | 126 | identical: `RefinedC.Typing.simplify_hyp_place_persistent_constrained_inst`; cost 0 (`priority := 1001 - 0`; `with 0%N` as `(some 0)`) |
| `simplify_goal_place_persistent_constrained` | Lemma | 130 | identical: `RefinedC.Typing.simplify_goal_place_persistent_constrained` (counterpart dictionary) |
| `simplify_goal_place_persistent_constrained_inst` | Definition | 133 | identical: `RefinedC.Typing.simplify_goal_place_persistent_constrained_inst`; cost 1 (`priority := 1001 - 1`; `with 0%N` as `(some 0)`) (the `Persistent` premise) |
| `nonshr_constraint` | Definition | 149 | identical: `RefinedC.Typing.nonshr_constraint` (counterpart dictionary) |
| `nonshr_constraint_own_constraint` | Instance | 152 | identical: `RefinedC.Typing.nonshr_constraint_own_constraint` (counterpart dictionary); cost 0 (`priority := 1001 - 0`) |
| `simplify_hyp_place_nonshr_constrained` | Lemma | 155 | identical: `RefinedC.Typing.simplify_hyp_place_nonshr_constrained` (counterpart dictionary) |
| `simplify_hyp_place_nonshr_constrained_inst` | Definition | 158 | identical: `RefinedC.Typing.simplify_hyp_place_nonshr_constrained_inst`; cost 0 (`priority := 1001 - 0`; `with 0%N` as `(some 0)`) |
| `simplify_goal_place_nonshr_constrained` | Lemma | 162 | identical: `RefinedC.Typing.simplify_goal_place_nonshr_constrained` (counterpart dictionary) |
| `simplify_goal_place_nonshr_constrained_inst` | Definition | 165 | identical: `RefinedC.Typing.simplify_goal_place_nonshr_constrained_inst`; cost 0 (`priority := 1001 - 0`; `with 0%N` as `(some 0)`) |
| `Existing Instance own_constraint_persistent` | existing-instance | 9 | identical: `RefinedC.Typing.OwnConstraint.own_constraint_persistent`; `attribute [instance 1001 - 2]` (cost 2, on the field's row) |
| `own_constrained< P , ty >` | notation | 109 | not-mirrored: `only printing` sugar (`printing_sugar`), the search does not consult it |
| `Typeclasses Opaque own_constrained tyown_constraint` | opaque | 112 | identical: `RefinedC.Typing.own_constrained`; both `def`s; `Arguments tyown_constraint : simpl never` (line 113) noted here; in the `typeclass_instances` database's opaque set (`RefinedC/Typing/Opacity.lean`, the generated table of upstream's set, W7-ltac checkpoint 11) |
| `Typeclasses Opaque persistent_own_constraint` | opaque | 138 | identical: `RefinedC.Typing.persistent_own_constraint`; a `def`; its `Arguments … : simpl never` (line 139) noted here; in the `typeclass_instances` database's opaque set (`RefinedC/Typing/Opacity.lean`, the generated table of upstream's set, W7-ltac checkpoint 11) |
| `constrained< ty , P >` | notation | 143 | not-mirrored: `only printing` sugar (`printing_sugar`), the search does not consult it |
| `nonshr_constraint< P , β >` | notation | 170 | not-mirrored: `only printing` sugar (`printing_sugar`), the search does not consult it |
| `Typeclasses Opaque nonshr_constraint` | opaque | 173 | identical: `RefinedC.Typing.nonshr_constraint`; a `def`; its `Arguments … : simpl never` (line 174) noted here; in the `typeclass_instances` database's opaque set (`RefinedC/Typing/Opacity.lean`, the generated table of upstream's set, W7-ltac checkpoint 11) |
| `constrained` | notation-abbrev | 141 | identical: `RefinedC.Typing.constrained` (counterpart dictionary) |
| `OwnConstraint.own_constraint_share` | field | 5 | identical: `RefinedC.Typing.OwnConstraint.own_constraint_share` (counterpart dictionary) |


## Source: exist.v

| Coq item | kind | line | status / Lean counterpart |
|---|---|---|---|
| `ty_exists_rty_def` | Definition | 5 | identical: `RefinedC.Typing.ty_exists_rty_def` (counterpart dictionary) |
| `ty_exists_rty_aux` | Definition | 6 | identical: `RefinedC.Typing.ty_exists_rty` carries the seal as `@[irreducible]` (unification does not unfold it, as upstream's `seal` keeps `ty_exists_rty_aux.(unseal)` from unfolding — "unification goes crazy otherwise", exist.v:14), `ty_exists_rty_eq` its `seal_eq` (checkpoint 24; transparent before, with the W5 reason that the seal controls automation only) |
| `ty_exists_rty` | Definition | 7 | identical: `RefinedC.Typing.ty_exists_rty` (counterpart dictionary); upstream's `Arguments ty_exists_rty {_ _ _} _ _` (line 9) is implicit-argument plumbing, not mirrored |
| `ty_exists_rty_eq` | Definition | 8 | identical: `RefinedC.Typing.ty_exists_rty_eq` (counterpart dictionary) |
| `tyexists_type` | Definition | 18 | identical: `RefinedC.Typing.tyexists_type` (counterpart dictionary); since checkpoint 24 upstream's record — the ownership predicates through the seal, `ty_has_op_type` the unsealed type's (exist.v:15–17) — where W5 had an alias of `ty_exists_rty` |
| `tyexists` | Definition | 30 | identical: `RefinedC.Typing.tyexists` (counterpart dictionary) |
| `tyexists_le_l` | Lemma | 32 | identical: `RefinedC.Typing.tyexists_le_l` (counterpart dictionary) |
| `tyexists_le_r` | Lemma | 35 | identical: `RefinedC.Typing.tyexists_le_r` (counterpart dictionary) |
| `tyexists_eq` | Lemma | 38 | identical: `RefinedC.Typing.tyexists_eq` (counterpart dictionary) |
| `ty_exists_rty_le` | Instance | 42 | identical: `RefinedC.Typing.ty_exists_rty_le` (counterpart dictionary; registered `@[li_proper tyexists_type]` for `f_equiv'`'s instance search, checkpoint 39) — `[AGENT 2026-10-28]` (R5's fourth feature) the conclusion restated over the head the instance names (upstream's `Proper … tyexists_type`): the `@@` spelling, the same term up to δ, met no goal under `f_equiv'`'s `apply` once `unfold_type_equiv`'s `@@` arm had reduced it (`btree`'s recursive typedef) |
| `ty_exists_rty_proper` | Instance | 44 | identical: `RefinedC.Typing.ty_exists_rty_proper` (counterpart dictionary; registered `@[li_proper tyexists_type]` for `f_equiv'`'s instance search, checkpoint 39) — `[AGENT 2026-10-28]` (R5's fourth feature) the conclusion restated over the head the instance names (upstream's `Proper … tyexists_type`): the `@@` spelling, the same term up to δ, met no goal under `f_equiv'`'s `apply` once `unfold_type_equiv`'s `@@` arm had reduced it (`btree`'s recursive typedef) |
| `tyexists_loc_in_bounds` | Instance | 47 | identical: `RefinedC.Typing.tyexists_loc_in_bounds` (counterpart dictionary); cost 1 (`priority := 1001 - 1`) |
| `simplify_hyp_place_tyexists` | Lemma | 63 | identical: `RefinedC.Typing.simplify_hyp_place_tyexists` (counterpart dictionary) |
| `simplify_hyp_place_tyexists_inst` | Definition | 66 | identical: `RefinedC.Typing.simplify_hyp_place_tyexists_inst`; cost 0 (`priority := 1001 - 0`; `with 0%N` as `(some 0)`) |
| `simplify_goal_place_tyexists` | Lemma | 70 | identical: `RefinedC.Typing.simplify_goal_place_tyexists` (counterpart dictionary) |
| `simplify_goal_place_tyexists_inst` | Definition | 73 | identical: `RefinedC.Typing.simplify_goal_place_tyexists_inst`; cost 0 (`priority := 1001 - 0`; `with 0%N` as `(some 0)`) |
| `simplify_hyp_val_tyexists` | Lemma | 76 | identical: `RefinedC.Typing.simplify_hyp_val_tyexists` (counterpart dictionary) |
| `simplify_hyp_val_tyexists_inst` | Definition | 79 | identical: `RefinedC.Typing.simplify_hyp_val_tyexists_inst`; cost 0 (`priority := 1001 - 0`; `with 0%N` as `(some 0)`) |
| `simplify_goal_val_tyexists` | Lemma | 82 | identical: `RefinedC.Typing.simplify_goal_val_tyexists` (counterpart dictionary) |
| `simplify_goal_val_tyexists_inst` | Definition | 85 | identical: `RefinedC.Typing.simplify_goal_val_tyexists_inst`; cost 0 (`priority := 1001 - 0`; `with 0%N` as `(some 0)`) |
| `simple_subsume_place_tyexists_l` | Instance | 88 | identical: `RefinedC.Typing.simple_subsume_place_tyexists_l` (counterpart dictionary); cost 1 (`priority := 1001 - 1`) |
| `simple_subsume_place_tyexists_r` | Instance | 93 | identical: `RefinedC.Typing.simple_subsume_place_tyexists_r` (counterpart dictionary); cost 1 (`priority := 1001 - 1`) |
| `tyexist_optional` | Instance | 98 | identical: `RefinedC.Typing.tyexist_optional` (counterpart dictionary); cost 1 (`priority := 1001 - 1`); since checkpoint 24 with upstream's `opt_pre v1 v2 := opt_pre (ty x) v1 v2` over the seal |
| `optionable_agree_tyexists` | Instance | 106 | identical: `RefinedC.Typing.optionable_agree_tyexists` (counterpart dictionary); cost 1 (`priority := 1001 - 1`) |
| `'∃ₜ' x .. y , p` | notation | 55 | identical: `RefinedC.Typing.tyexists_notation` (`syntax` + `macro_rules` over `explicitBinders`, as core's `∃`, every level `ty_of_rty (tyexists (fun x => …))` as upstream writes it; the `format` is not mirrored). `[AGENT 2026-10-29]` (the breadth survey's batch 1, `docs/2026-10-29_breadth-survey-batch-1.md`): until then the macro wrapped the outermost level alone and left the inner levels to the `CoeOut` coercion, which the elaborator does not insert at a nested `tyexists` whose `GF` is still a metavariable — a transcription error, observable: the printed `∃ₜ (y : Int) (ys : List Int), …` of `examples/talk_demo3.c`'s `list_t_rec` (and `tutorial/VerifyThis/t03_ownership_and_refinements.c`'s, `t04_loops.c`'s, `examples/lock.c`'s inner struct) stopped at `Type mismatch … has type RType ?m (List Int) but is expected to have type RefinedType GF`; the witness `CaesiumReadout/AutomationTests.lean`, section `tyexists_notation` (the three binder forms, the expansion's shape by `rfl`) |
| `Typeclasses Opaque tyexists_type tyexists` | opaque | 111 | identical: `RefinedC.Typing.tyexists_type`, `RefinedC.Typing.tyexists`; both `def`s; in the `typeclass_instances` database's opaque set (`RefinedC/Typing/Opacity.lean`, the generated table of upstream's set, W7-ltac checkpoint 11) — both registered since the Ltac stream's checkpoint 39 (engine run 32's finding: `scripts/reports/opaque-set.map` had sent upstream's `tyexists` to `tyexists_type`'s Lean constant, registering it twice and leaving the port's wrapper `RefinedC.Typing.tyexists` transparent to instance search where upstream declares both opaque; the map corrected, `opaque-set.py` red on a wrapper mapped to its `_type` alone) |

## Source: fixpoint.v

| Coq item | kind | line | status / Lean counterpart |
|---|---|---|---|
| `type_fixpoint_def` | Definition | 6 | identical: `RefinedC.Typing.type_fixpoint_def` (counterpart dictionary) |
| `type_fixpoint_aux` | Definition | 8 | identical: `RefinedC.Typing.type_fixpoint` carries the seal as `@[irreducible]` (unification does not unfold it, as upstream's `seal` keeps `type_fixpoint_aux.(unseal)` from unfolding), `type_fixpoint_unseal` its `seal_eq` (checkpoint 19; transparent before) |
| `type_fixpoint` | Definition | 9 | identical: `RefinedC.Typing.type_fixpoint` (counterpart dictionary); `@[irreducible]` since checkpoint 19 (the seal) |
| `type_fixpoint_unseal` | Lemma | 11 | identical: `RefinedC.Typing.type_fixpoint_unseal` (counterpart dictionary) |
| `type_fixpoint_own_eq` | Lemma | 18 | identical: `RefinedC.Typing.type_fixpoint_own_eq` (counterpart dictionary) |
| `type_fixpoint_own_val_eq` | Lemma | 26 | identical: `RefinedC.Typing.type_fixpoint_own_val_eq` (counterpart dictionary) |
| `type_fixpoint_greatest` | Lemma | 34 | identical: `RefinedC.Typing.type_fixpoint_greatest` (counterpart dictionary) |
| `type_fixpoint_unfold_1` | Lemma | 43 | identical: `RefinedC.Typing.type_fixpoint_unfold_1` (counterpart dictionary); its `TypeMono` premise instance-implicit since checkpoint 22 (the run-3 review's finding 9) |
| `type_fixpoint_unfold_2` | Lemma | 57 | identical: `RefinedC.Typing.type_fixpoint_unfold_2` (counterpart dictionary); its `TypeMono` premise instance-implicit since checkpoint 22 (the run-3 review's finding 9) |
| `type_fixpoint_unfold` | Lemma | 67 | identical: `RefinedC.Typing.type_fixpoint_unfold` (counterpart dictionary); its `TypeMono` premise instance-implicit since checkpoint 22 (the run-3 review's finding 9) |
| `type_fixpoint_unfold2` | Lemma | 71 | identical: `RefinedC.Typing.type_fixpoint_unfold2` (counterpart dictionary); its `TypeMono` premise instance-implicit since checkpoint 22 (the run-3 review's finding 9) |
| `type_fixpoint_proper` | Lemma | 82 | identical: `RefinedC.Typing.type_fixpoint_proper` (counterpart dictionary) |
| `fixpoint_test_rec` | Definition | 101 | identical: `RefinedC.Typing.fixpoint_test_rec` (counterpart dictionary) |
| `Arguments fixpoint_test_rec /` | simpl-arguments | 102 | not-mirrored: the directive is given inside `Section test` and does not survive the section's end (`About fixpoint_test_rec` under the switch shows `Arguments fixpoint_test_rec {Σ typeG0} (own_ptr _)` with no slash), so upstream's `simpl` has no such rule to mirror; nothing registered (checkpoint 29) |
| `fixpoint_test_rec_ne` | Instance | 103 | Lean-forced: `RefinedC.Typing.fixpoint_test_rec_ne` is a theorem, not an instance: upstream's premise is `Section test`'s `` `{!Proper ((⊑) ==> (⊑)) own_ptr} ``, a class in Coq and the dictionary's pointwise law here (an explicit hypothesis), which Lean cannot take instance-implicitly; `TypeMono` itself is a class since checkpoint 22. Cost 1 in the upstream (identical before checkpoint 22, which undercounted the divergence) |
| `fixpoint_test` | Definition | 106 | identical: `RefinedC.Typing.fixpoint_test` (counterpart dictionary) |

## Source: function.v

| Coq item | kind | line | status / Lean counterpart |
|---|---|---|---|
| `introduce_typed_stmt` | Definition | 5 | identical: `RefinedC.Typing.introduce_typed_stmt` (counterpart dictionary) |
| `introduce_typed_stmt_wand` | Lemma | 15 | identical: `RefinedC.Typing.introduce_typed_stmt_wand` (counterpart dictionary) |
| `fn_ret` | Record | 29 | identical: `RefinedC.Typing.FnRet` (counterpart dictionary) |
| `fn_ret.FR` | constructor | 29 | identical: `RefinedC.Typing.FnRet.mk` (counterpart dictionary) |
| `fn_ret.fr_rty` | field | 29 | identical: `RefinedC.Typing.FnRet.fr_rty` (counterpart dictionary) |
| `fn_ret.fr_R` | field | 29 | identical: `RefinedC.Typing.FnRet.fr_R` (counterpart dictionary) |
| `mk_FR` | Definition | 35 | identical: `RefinedC.Typing.mk_FR` (counterpart dictionary) |
| `fn_params` | Record | 42 | identical: `RefinedC.Typing.FnParams` (counterpart dictionary) |
| `fn_params.FP` | constructor | 42 | identical: `RefinedC.Typing.FnParams.mk` (counterpart dictionary) |
| `fn_params.fp_atys` | field | 42 | identical: `RefinedC.Typing.FnParams.fp_atys` (counterpart dictionary) |
| `fn_params.fp_Pa` | field | 42 | identical: `RefinedC.Typing.FnParams.fp_Pa` (counterpart dictionary) |
| `fn_params.fp_rtype` | field | 42 | identical: `RefinedC.Typing.FnParams.fp_rtype` (counterpart dictionary) |
| `fn_params.fp_fr` | field | 42 | identical: `RefinedC.Typing.FnParams.fp_fr` (counterpart dictionary) |
| `fn_ret_prop` | Definition | 53 | identical: `RefinedC.Typing.fn_ret_prop` (counterpart dictionary), with upstream's `‖={⊤}=‖` (`(lm_fupd ⊤).li_modal`) since run 4's checkpoint 21: the item sits in the typing package, where upstream's file sits and Lithium's modality is in scope (W5 had placed it in `RefinedC.Iris`, below `RefinedC.Lithium`, and spelt the modality as its expansion `|={⊤}=>`, observable to the interpreter's `li_modal` normalisation, interpreter.v:61). Upstream's `Arguments fn_ret_prop _ _ _ /` (line 206) is a `simpl` unfolding directive, noted here |
| `Arguments fn_ret_prop _ _ _ /` | simpl-arguments | 206 | identical: `RefinedC.Typing.fn_ret_prop` registered by `simpl_arguments fn_ret_prop _ _ _ /` (`FunctionTyping.lean`; `About fn_ret_prop`: "unfold fn_ret_prop when applied to 3 arguments" — `{Σ typeG0} {B}`, here `GF`, the `TypeG` instance and `B`): applied to three arguments and more it unfolds under the `simpl` counterpart, to two it stays (tested; checkpoint 29, the engine's run-15 stop on `fn_ret_prop (fun x => mk_FR void …) VOID void`) |
| `FP_wf` | Definition | 56 | identical: `RefinedC.Typing.FP_wf` (counterpart dictionary) |
| `typed_function` | Definition | 59 | identical: `RefinedC.Typing.typed_function` (counterpart dictionary) |
| `typed_function_persistent` | Instance | 67 | identical: `RefinedC.Typing.typed_function_persistent` (counterpart dictionary); cost 0 (`priority := 1001 - 0`) |
| `typed_function_equiv` | Lemma | 70 | identical: `RefinedC.Typing.typed_function_equiv` (counterpart dictionary) |
| `function_ptr_type` | Definition | 106 | identical: `RefinedC.Typing.function_ptr_type` (counterpart dictionary) |
| `function_ptr` | Definition | 121 | identical: `RefinedC.Typing.function_ptr` (counterpart dictionary) |
| `copyable_function_ptr` | Instance | 124 | identical: `RefinedC.Typing.copyable_function_ptr` (counterpart dictionary); cost 0 (`priority := 1001 - 0`) |
| `type_call_fnptr` | Lemma | 131 | identical: `RefinedC.Typing.type_call_fnptr` (counterpart dictionary); since checkpoint 21 with upstream's `‖={⊤}=‖` (function.v:132; W5 spelt its expansion `|={⊤}=>`, the run-3 review's finding 4) |
| `type_call_fnptr_inst` | Definition | 188 | identical: `RefinedC.Typing.type_call_fnptr_inst`; cost 0 (`priority := 1001 - 0`) |
| `subsume_fnptr_val_ex` | Lemma | 191 | identical: `RefinedC.Typing.subsume_fnptr_val_ex` (counterpart dictionary); since checkpoint 11 with upstream's class premise `∀ x, ContainsEx (fnty2 x)` (`pure_definitions.v:54`, ported on demand into `RefinedC/Lithium/pure_definitions.lean`) |
| `subsume_fnptr_val_ex_inst` | Definition | 195 | identical: `RefinedC.Typing.subsume_fnptr_val_ex_inst`; cost 5 (`priority := 1001 - 5`) |
| `subsume_fnptr_loc` | Lemma | 199 | identical: `RefinedC.Typing.subsume_fnptr_loc` (counterpart dictionary) |
| `subsume_fnptr_loc_inst` | Definition | 203 | identical: `RefinedC.Typing.subsume_fnptr_loc_inst`; cost 5 (`priority := 1001 - 5`) |
| `subsume_fnptr_no_ex` | Lemma | 212 | identical: `RefinedC.Typing.subsume_fnptr_no_ex` (counterpart dictionary); since checkpoint 11 in upstream's `:-` form with its `and:`, `drop_spatial` and two `iterate:` loops (`inhabitant` ↦ `default`), proved through `iterate_elim1`/`iterate_elim0` as upstream proves it; the W5 folds `introduce_owned_slots`/`exhale_owned_slots` (helpers upstream lacks, in the statement) are deleted |
| `subsume_fnptr_no_ex_inst` | Definition | 291 | identical: `RefinedC.Typing.subsume_fnptr_no_ex_inst`; cost 10 (`priority := 1001 - 10`) |
| `inline_function_ptr_type` | Definition | 313 | identical: `RefinedC.Typing.inline_function_ptr_type` (counterpart dictionary) |
| `inline_function_ptr` | Definition | 328 | identical: `RefinedC.Typing.inline_function_ptr` (counterpart dictionary) |
| `copyable_inline_function_ptr` | Instance | 331 | identical: `RefinedC.Typing.copyable_inline_function_ptr` (counterpart dictionary); cost 0 (`priority := 1001 - 0`) |
| `type_call_inline_fnptr` | Lemma | 339 | identical: `RefinedC.Typing.type_call_inline_fnptr` (counterpart dictionary) |
| `type_call_inline_fnptr_inst` | Definition | 404 | identical: `RefinedC.Typing.type_call_inline_fnptr_inst`; cost 0 (`priority := 1001 - 0`) |
| `test_fn` | Definition | 414 | identical: `_private.RefinedC.Typing.FunctionExtras.0.RefinedC.Typing.test_fn` (a `Local Definition` ↦ `private def`, cited by its mangled name for the census), stated with the `fn(∀ …)` notation as upstream writes it |
| `test_fn2` | Definition | 415 | identical: `_private.RefinedC.Typing.FunctionExtras.0.RefinedC.Typing.test_fn2` (as `test_fn`) |
| `test_fn3` | Definition | 416 | identical: `_private.RefinedC.Typing.FunctionExtras.0.RefinedC.Typing.test_fn3` (as `test_fn`; the unused pattern names carry Lean's `_` prefix) |
| `Typeclasses Opaque introduce_typed_stmt` | opaque | 9 | identical: `RefinedC.Typing.introduce_typed_stmt`; a `def`; its `Arguments … : simpl never` (line 10) noted here; in the `typeclass_instances` database's opaque set (`RefinedC/Typing/Opacity.lean`, the generated table of upstream's set, W7-ltac checkpoint 11) |
| `fn(∀ x : A; T1, .., TN; Pa) → ∃ y : B, rty; Pr` | notation | 296 | identical: `RefinedC.Typing.fn_spec` (`syntax` + `macro_rules`; the token is `fn(∀`, Coq level 99 ↦ `lead`; `x` and `y` are `fun` patterns, the argument types `term,+`, `Pa` and `Pr` wrapped in `iprop(…)` for upstream's `%I`), with one Lean-forced rule: the existential binder `()` — upstream's unit pattern `∃ () : (), …`, Coq's `λ '(), FR rty Pr`, a `match` on the binder that stays in the term — is realised by a rule declared after the general one (so tried first) as `fun (u : B) => PUnit.casesOn u (mk_FR rty Pr)`, `u` hygienic (upstream's `λ '(), …` binds no name a postcondition could capture; the review's F2), since the host's elaborator erases a unit `match` whose body ignores the discriminant (`isMatchUnit?`) and the general rule's `fun (() : B) => …` would be the plain lambda of a genuinely unused binder, the typing rules' `∃ _ : (), …` shape; observable in `liExist`'s route at every function's return — `SimplExist ()` as upstream's on the pattern, `Inhabited ()` as upstream's on a rule's unused binder. Where the `casesOn` is stuck: under the counterparts' passes and the port's evaluator (`etaStruct := .none`, the tactics spec's 3.4) as Coq's `match x` is, ι-reduced on `()` as Coq's `match ()` is; the host's `isDefEq`/`whnf`/`dsimp` see through it by structure eta (`toCtorWhenStructure`; the two lambdas are one term for the kernel by the same eta), the engine's `applyHint` unification included — a departure from Coq, which has no eta for a `match`, established unobservable on the ten tutorial functions by the differential, not by the construction (the engine specification's D10; the review's F1) (`docs/2026-10-22_carriers-spec.md` 3.5; ruled `[AGENT 2026-10-25]`, the 2026-10-25 addenda of `docs/dispatches/2026-10-23_carriers-rulings.md`) |
| `fn(∀ x : A; Pa) → ∃ y : B, rty; Pr` | notation | 301 | identical: `RefinedC.Typing.fn_spec_noargs` (as above, with `[]`; the `()` binder's rule likewise) |
| `Typeclasses Opaque typed_function` | opaque | 307 | identical: `RefinedC.Typing.typed_function`; a `def`; in the `typeclass_instances` database's opaque set (`RefinedC/Typing/Opacity.lean`, the generated table of upstream's set, W7-ltac checkpoint 11) |
| `Typeclasses Opaque function_ptr_type function_ptr` | opaque | 308 | identical: `RefinedC.Typing.function_ptr_type`, `RefinedC.Typing.function_ptr`; both `def`s; in the `typeclass_instances` database's opaque set (`RefinedC/Typing/Opacity.lean`, the generated table of upstream's set, W7-ltac checkpoint 11) — both registered since the Ltac stream's checkpoint 39 (engine run 32's finding: `scripts/reports/opaque-set.map` had sent upstream's `function_ptr` to `function_ptr_type`'s Lean constant, registering it twice and leaving the port's wrapper `RefinedC.Typing.function_ptr` transparent to instance search where upstream declares both opaque; the map corrected, `opaque-set.py` red on a wrapper mapped to its `_type` alone) |
| `Typeclasses Opaque inline_function_ptr_type inline_function_ptr` | opaque | 408 | identical: `RefinedC.Typing.inline_function_ptr_type`, `RefinedC.Typing.inline_function_ptr`; both `def`s; in the `typeclass_instances` database's opaque set (`RefinedC/Typing/Opacity.lean`, the generated table of upstream's set, W7-ltac checkpoint 11) — both registered since the Ltac stream's checkpoint 39 (engine run 32's finding: `scripts/reports/opaque-set.map` had sent upstream's `inline_function_ptr` to `inline_function_ptr_type`'s Lean constant, registering it twice and leaving the port's wrapper `RefinedC.Typing.inline_function_ptr` transparent to instance search where upstream declares both opaque; the map corrected, `opaque-set.py` red on a wrapper mapped to its `_type` alone) |

## Source: globals.v

| Coq item | kind | line | status / Lean counterpart |
|---|---|---|---|
| `global_type` | Record | 7 | identical: `RefinedC.Typing.GlobalType` (counterpart dictionary); the record inhabits `Type 1` (its `gt_A : Type`), which is why its table cannot use the port's `gmap` — the Caesium backlog's `gmap` universe row (`docs/2026-10-21_caesium-structure-backlog.md`, logged at run 5's globals checkpoint) |
| `global_type.GT` | constructor | 7 | identical: `RefinedC.Typing.GlobalType.mk` (counterpart dictionary) |
| `global_type.gt_A` | field | 7 | identical: `RefinedC.Typing.GlobalType.gt_A` (counterpart dictionary) |
| `global_type.gt_type` | field | 7 | identical: `RefinedC.Typing.GlobalType.gt_type` (counterpart dictionary) |
| `globalG` | Class | 13 | Lean-forced: `RefinedC.Typing.GlobalG`; its `global_initialized_types` field is spelled `Std.ExtTreeMap String (GlobalType GF)` where upstream's is `gmap string global_type`, because the port's `gmap` counterpart is `Type`-valued and `GlobalType` is in `Type 1` (the representation constraint); the observation: the field's type and its lookup spelling (`[name]?` for `!!`), in the globals rules and the typing of a program's globals — the same lookups, the same facts (the Caesium backlog's `gmap` universe row, `docs/2026-10-21_caesium-structure-backlog.md`); the closure condition: the `gmap` counterpart universe-polymorphic, the field the dictionary's `gmap` (checkpoint 35) |
| `globalG.global_locs` | field | 13 | identical: `RefinedC.Typing.GlobalG.global_locs` (counterpart dictionary) |
| `globalG.global_initialized_types` | field | 13 | Lean-forced: `RefinedC.Typing.GlobalG.global_initialized_types`, as the class row: `Std.ExtTreeMap String (GlobalType GF)` and `[name]?` for upstream's `gmap string global_type` and `!!`; the closure condition the class row's (checkpoint 35) |
| `global_with_type` | Definition | 23 | identical: `RefinedC.Typing.global_with_type` (counterpart dictionary) |
| `initialized_raw` | Definition | 30 | identical: `RefinedC.Typing.initialized_raw` (counterpart dictionary; upstream's `rew [λ x, x] Heq in x` is `cast Heq x`) |
| `initialized` | Definition | 34 | identical: `RefinedC.Typing.initialized` (counterpart dictionary) |
| `initialized_persistent` | Instance | 37 | identical: `RefinedC.Typing.initialized_persistent` (counterpart dictionary); cost 0 (`priority := 1001 - 0`) |
| `initialized_intro_persistent` | Instance | 40 | identical: `RefinedC.Typing.initialized_intro_persistent` (counterpart dictionary); cost 0 (`priority := 1001 - 0`) |
| `simplify_global_with_type_hyp` | Lemma | 43 | identical: `RefinedC.Typing.simplify_global_with_type_hyp` (counterpart dictionary) |
| `simplify_global_with_type_hyp_inst` | Definition | 47 | identical: `RefinedC.Typing.simplify_global_with_type_hyp_inst`; cost 0 (`priority := 1001 - 0`) (`with 0%N` as `(some 0)`) |
| `simplify_global_with_type_goal` | Lemma | 51 | identical: `RefinedC.Typing.simplify_global_with_type_goal` (counterpart dictionary); since checkpoint 32 with upstream's class premise `TCFastDone (global_locs !! name = Some l)` (the counterpart; W5 took the equation as an explicit hypothesis) |
| `simplify_global_with_type_goal_inst` | Definition | 55 | identical: `RefinedC.Typing.simplify_global_with_type_goal_inst`; cost 2 (`priority := 1001 - 2`) (`with 0%N` as `(some 0)`; `l` is determined through the `TCFastDone` premise, whose argument is a `semiOutParam`) |
| `simplify_initialized_hyp` | Lemma | 58 | identical: `RefinedC.Typing.simplify_initialized_hyp` (counterpart dictionary); since checkpoint 32 with upstream's two `TCFastDone` class premises (W5 explicit hypotheses); upstream's `UIP_refl` step is `Subsingleton.elim` on the equality proof |
| `simplify_initialized_hyp_inst` | Definition | 68 | identical: `RefinedC.Typing.simplify_initialized_hyp_inst`; cost 4 (`priority := 1001 - 4`) (`with 0%N` as `(some 0)`; `l` and `ty` determined through the two `TCFastDone` premises, as above) |
| `initialized_intro` | Lemma | 71 | identical: `RefinedC.Typing.initialized_intro` (counterpart dictionary) |
| `simplify_initialized_goal` | Lemma | 78 | identical: `RefinedC.Typing.simplify_initialized_goal` (counterpart dictionary); since checkpoint 32 with upstream's two `TCFastDone` class premises |
| `simplify_initialized_goal_inst` | Definition | 87 | identical: `RefinedC.Typing.simplify_initialized_goal_inst`; cost 4 (`priority := 1001 - 4`) (`with 0%N` as `(some 0)`; the premises as above) |
| `FindInitialized` | Definition | 92 | identical: `RefinedC.Typing.FindInitialized` (counterpart dictionary) |
| `related_to_initialized` | Instance | 94 | identical: `RefinedC.Typing.related_to_initialized` (counterpart dictionary); cost 0 (`priority := 1001 - 0`) |
| `find_in_context_initialized` | Lemma | 98 | identical: `RefinedC.Typing.find_in_context_initialized` (counterpart dictionary) |
| `find_in_context_initialized_inst` | Definition | 102 | identical: `RefinedC.Typing.find_in_context_initialized_inst`; cost 1 (`priority := 1001 - 1`) (`with FICSyntactic`, `| 1`) |
| `subsume_initialized` | Lemma | 106 | identical: `RefinedC.Typing.subsume_initialized` (counterpart dictionary) |
| `subsume_initialized_inst` | Definition | 110 | identical: `RefinedC.Typing.subsume_initialized_inst`; cost 0 (`priority := 1001 - 0`) |
| `Typeclasses Opaque FindInitialized` | opaque | 115 | identical: `RefinedC.Typing.FindInitialized`; a `def`; in the `typeclass_instances` database's opaque set (`RefinedC/Typing/Opacity.lean`, the generated table of upstream's set, W7-ltac checkpoint 11) |
| `Typeclasses Opaque initialized global_with_type` | opaque | 116 | identical: `RefinedC.Typing.initialized`, `RefinedC.Typing.global_with_type`; `def`s; in the `typeclass_instances` database's opaque set (`RefinedC/Typing/Opacity.lean`, the generated table of upstream's set, W7-ltac checkpoint 11) |

## Source: immovable.v

| Coq item | kind | line | status / Lean counterpart |
|---|---|---|---|
| `immovable` | Definition | 8 | identical: `RefinedC.Typing.immovable` (counterpart dictionary) |
| `immovable_le` | Instance | 16 | identical: `RefinedC.Typing.immovable_le` (counterpart dictionary; registered `@[li_proper immovable]` for `f_equiv'`'s instance search, checkpoint 39) |
| `immovable_proper` | Instance | 18 | identical: `RefinedC.Typing.immovable_proper` (counterpart dictionary; registered `@[li_proper immovable]` for `f_equiv'`'s instance search, checkpoint 39) |
| `simplify_hyp_place_immovable` | Lemma | 21 | identical: `RefinedC.Typing.simplify_hyp_place_immovable` (counterpart dictionary) |
| `simplify_hyp_place_immovable_inst` | Definition | 24 | identical: `RefinedC.Typing.simplify_hyp_place_immovable_inst`; cost 0 (`priority := 1001 - 0`; `with 0%N` as `(some 0)`) |
| `simplify_goal_place_immovable` | Lemma | 27 | identical: `RefinedC.Typing.simplify_goal_place_immovable` (counterpart dictionary) |
| `simplify_goal_place_immovable_inst` | Definition | 30 | identical: `RefinedC.Typing.simplify_goal_place_immovable_inst`; cost 0 (`priority := 1001 - 0`; `with 0%N` as `(some 0)`) |
| `Typeclasses Opaque immovable` | opaque | 34 | identical: `RefinedC.Typing.immovable`; a `def`; in the `typeclass_instances` database's opaque set (`RefinedC/Typing/Opacity.lean`, the generated table of upstream's set, W7-ltac checkpoint 11) |

## Source: int.v

| Coq item | kind | line | status / Lean counterpart |
|---|---|---|---|
| `int_inner_type` | Definition | 10 | identical: `RefinedC.Iris.int_inner_type` (counterpart dictionary) |
| `int` | Definition | 25 | identical: `RefinedC.Iris.int` (counterpart dictionary); in `RefinedC/Iris/IntType.lean` beside `int_inner_type` since checkpoint 7 |
| `int_loc_in_bounds` | Lemma | 27 | identical: `RefinedC.Typing.int_loc_in_bounds` (counterpart dictionary) |
| `loc_in_bounds_int` | Instance | 34 | identical: `RefinedC.Typing.loc_in_bounds_int` (counterpart dictionary); cost 0 (`priority := 1001 - 0`) |
| `alloc_alive_int` | Instance | 41 | identical: `RefinedC.Typing.alloc_alive_int` (counterpart dictionary); cost 0 (`priority := 1001 - 0`) |
| `learn_align_int` | Instance | 48 | identical: `RefinedC.Typing.learn_align_int` (counterpart dictionary); cost 0 (`priority := 1001 - 0`) |
| `ty_own_int_in_range` | Lemma | 52 | identical: `RefinedC.Typing.ty_own_int_in_range` (counterpart dictionary) |
| `int_copyable` | Instance | 63 | identical: `RefinedC.Typing.int_copyable` (counterpart dictionary); cost 0 (`priority := 1001 - 0`) |
| `int_timeless` | Instance | 70 | identical: `RefinedC.Typing.int_timeless` (counterpart dictionary); cost 0 (`priority := 1001 - 0`) |
| `type_val_int` | Lemma | 81 | identical: `RefinedC.Iris.type_val_int` (counterpart dictionary); upstream's `:-` form (`exhale P; return Q` ↦ `P ∗ Q`) unfolds to this statement, which sits in RefinedC.Iris below the syntax's package (`RefinedC.Lithium`) |
| `type_val_int_inst` | Definition | 92 | identical: `RefinedC.Typing.type_val_int_inst`; cost 0 (`priority := 1001 - 0`) |
| `type_relop_int_int` | Lemma | 98 | identical: `RefinedC.Typing.type_relop_int_int` (counterpart dictionary); since checkpoint 9 upstream's inline `match` hypothesis (the run-1 helper `int_rel_result` deleted) |
| `type_eq_int_int_inst` | Definition | 122 | identical: `RefinedC.Typing.type_eq_int_int_inst`; upstream's `Hop` side condition by `rfl`; cost 0 (`priority := 1001 - 0`) |
| `type_ne_int_int_inst` | Definition | 125 | identical: `RefinedC.Typing.type_ne_int_int_inst`; upstream's `Hop` side condition by `rfl`; cost 0 (`priority := 1001 - 0`) |
| `type_lt_int_int_inst` | Definition | 128 | identical: `RefinedC.Typing.type_lt_int_int_inst`; upstream's `Hop` side condition by `rfl`; cost 0 (`priority := 1001 - 0`) |
| `type_gt_int_int_inst` | Definition | 131 | identical: `RefinedC.Typing.type_gt_int_int_inst`; upstream's `Hop` side condition by `rfl`; cost 0 (`priority := 1001 - 0`) |
| `type_le_int_int_inst` | Definition | 134 | identical: `RefinedC.Typing.type_le_int_int_inst`; upstream's `Hop` side condition by `rfl`; cost 0 (`priority := 1001 - 0`) |
| `type_ge_int_int_inst` | Definition | 137 | identical: `RefinedC.Typing.type_ge_int_int_inst`; upstream's `Hop` side condition by `rfl`; cost 0 (`priority := 1001 - 0`) |
| `type_arithop_int_int` | Lemma | 141 | upstream-bug-fixed: `RefinedC.Typing.type_arithop_int_int`; different: policy A1 (signed remainder), quotient representability; witness `tests/suite/undefined/08-overflow_mod.undef.c`, tray 2026-11-01 / draft 04 |
| `type_add_int_int_inst` | Definition | 153 | identical: `RefinedC.Typing.type_add_int_int_inst`; upstream's `Hop` side condition by `rfl`; cost 0 (`priority := 1001 - 0`) |
| `type_sub_int_int_inst` | Definition | 155 | identical: `RefinedC.Typing.type_sub_int_int_inst`; upstream's `Hop` side condition by `rfl`; cost 0 (`priority := 1001 - 0`) |
| `type_mul_int_int_inst` | Definition | 157 | identical: `RefinedC.Typing.type_mul_int_int_inst`; upstream's `Hop` side condition by `rfl`; cost 0 (`priority := 1001 - 0`) |
| `type_div_int_int_inst` | Definition | 159 | identical: `RefinedC.Typing.type_div_int_int_inst`; upstream's `Hop` side condition by `rfl`; cost 0 (`priority := 1001 - 0`) |
| `type_mod_int_int_inst` | Definition | 161 | upstream-bug-fixed: `RefinedC.Typing.type_mod_int_int_inst`; different: policy A1 (signed remainder), quotient representability; witness `tests/suite/undefined/08-overflow_mod.undef.c`, tray 2026-11-01 / draft 04 |
| `type_and_int_int_inst` | Definition | 163 | identical: `RefinedC.Typing.type_and_int_int_inst`; upstream's `Hop` side condition by `rfl`; cost 0 (`priority := 1001 - 0`) |
| `type_or_int_int_inst` | Definition | 165 | identical: `RefinedC.Typing.type_or_int_int_inst`; upstream's `Hop` side condition by `rfl`; cost 0 (`priority := 1001 - 0`) |
| `type_xor_int_int_inst` | Definition | 167 | identical: `RefinedC.Typing.type_xor_int_int_inst`; upstream's `Hop` side condition by `rfl`; cost 0 (`priority := 1001 - 0`) |
| `type_shl_int_int_inst` | Definition | 169 | identical: `RefinedC.Typing.type_shl_int_int_inst`; upstream's `Hop` side condition by `rfl`; cost 0 (`priority := 1001 - 0`) |
| `type_shr_int_int_inst` | Definition | 171 | identical: `RefinedC.Typing.type_shr_int_int_inst`; upstream's `Hop` side condition by `rfl`; cost 0 (`priority := 1001 - 0`) |
| `trace_if_int` | Inductive | 174 | identical: `RefinedC.Typing.trace_if_int` |
| `trace_if_int.TraceIfInt` | constructor | 174 | identical: `RefinedC.Typing.trace_if_int.TraceIfInt` |
| `type_if_int` | Lemma | 177 | identical: `RefinedC.Typing.type_if_int` (counterpart dictionary); since checkpoint 9 in upstream's `case_if`/`li_trace` form (the W5 `if` form before) |
| `type_if_int_inst` | Definition | 189 | identical: `RefinedC.Typing.type_if_int_inst`; cost 0 (`priority := 1001 - 0`) |
| `type_assert_int` | Lemma | 192 | identical: `RefinedC.Typing.type_assert_int` (counterpart dictionary) |
| `type_assert_int_inst` | Definition | 196 | identical: `RefinedC.Typing.type_assert_int_inst`; cost 0 (`priority := 1001 - 0`) |
| `trace_switch_int` | Inductive | 199 | identical: `RefinedC.Typing.trace_switch_int` |
| `trace_switch_int.TraceSwitchIntCase` | constructor | 199 | identical: `RefinedC.Typing.trace_switch_int.TraceSwitchIntCase` |
| `trace_switch_int.TraceSwitchIntDefault` | constructor | 199 | identical: `RefinedC.Typing.trace_switch_int.TraceSwitchIntDefault` |
| `type_switch_int` | Lemma | 203 | identical: `RefinedC.Typing.type_switch_int` (counterpart dictionary); since checkpoint 9 with upstream's `li_trace` wrappers |
| `type_switch_int_inst` | Definition | 220 | identical: `RefinedC.Typing.type_switch_int_inst`; cost 0 (`priority := 1001 - 0`) |
| `type_neg_int` | Lemma | 223 | identical: `RefinedC.Typing.type_neg_int` (counterpart dictionary) |
| `type_neg_int_inst` | Definition | 237 | identical: `RefinedC.Typing.type_neg_int_inst`; cost 0 (`priority := 1001 - 0`) |
| `type_cast_int` | Lemma | 240 | identical: `RefinedC.Typing.type_cast_int` (counterpart dictionary) |
| `type_cast_int_inst` | Definition | 250 | identical: `RefinedC.Typing.type_cast_int_inst`; cost 0 (`priority := 1001 - 0`) |
| `type_not_int` | Lemma | 253 | identical: `RefinedC.Typing.type_not_int` (counterpart dictionary) |
| `type_not_int_inst` | Definition | 278 | identical: `RefinedC.Typing.type_not_int_inst`; cost 0 (`priority := 1001 - 0`) |
| `wp_cas_suc_int` | Lemma | 282 | identical: `RefinedC.Typing.wp_cas_suc_int` (counterpart dictionary) |
| `wp_cas_fail_int` | Lemma | 297 | identical: `RefinedC.Typing.wp_cas_fail_int` (counterpart dictionary) |
| `subsume_int_boolean_place` | Lemma | 313 | identical: `RefinedC.Typing.subsume_int_boolean_place` (counterpart dictionary) |
| `subsume_int_boolean_place_inst` | Definition | 320 | identical: `RefinedC.Typing.subsume_int_boolean_place_inst`; cost 0 (`priority := 1001 - 0`) |
| `subsume_int_boolean_val` | Lemma | 323 | identical: `RefinedC.Typing.subsume_int_boolean_val` (counterpart dictionary) |
| `subsume_int_boolean_val_inst` | Definition | 329 | identical: `RefinedC.Typing.subsume_int_boolean_val_inst`; cost 0 (`priority := 1001 - 0`) |
| `subsume_strict_bool_int_val` | Lemma | 332 | identical: `RefinedC.Typing.subsume_strict_bool_int_val` (counterpart dictionary) |
| `subsume_strict_bool_int_val_inst` | Definition | 339 | identical: `RefinedC.Typing.subsume_strict_bool_int_val_inst`; cost 0 (`priority := 1001 - 0`) |
| `type_binop_boolean_int` | Lemma | 342 | identical: `RefinedC.Typing.type_binop_boolean_int` (counterpart dictionary) |
| `type_binop_boolean_int_inst` | Definition | 350 | identical: `RefinedC.Typing.type_binop_boolean_int_inst`; cost 0 (`priority := 1001 - 0`) |
| `type_binop_int_boolean` | Lemma | 353 | identical: `RefinedC.Typing.type_binop_int_boolean` (counterpart dictionary) |
| `type_binop_int_boolean_inst` | Definition | 361 | identical: `RefinedC.Typing.type_binop_int_boolean_inst`; cost 0 (`priority := 1001 - 0`) |
| `type_binop_boolean_boolean` | Lemma | 364 | identical: `RefinedC.Typing.type_binop_boolean_boolean` (counterpart dictionary) |
| `type_binop_boolean_boolean_sub_inst` | Definition | 372 | identical: `RefinedC.Typing.type_binop_boolean_boolean_sub_inst`; cost 0 (`priority := 1001 - 0`) |
| `type_cast_int_builtin_boolean` | Lemma | 375 | identical: `RefinedC.Typing.type_cast_int_builtin_boolean` (counterpart dictionary) |
| `type_cast_int_builtin_boolean_inst` | Definition | 382 | identical: `RefinedC.Typing.type_cast_int_builtin_boolean_inst`; cost 0 (`priority := 1001 - 0`) |
| `annot_reduce_int` | Lemma | 385 | identical: `RefinedC.Typing.annot_reduce_int` (counterpart dictionary); since checkpoint 9 in upstream's `li_tactic (li_vm_compute some n)` form (its unfolding before) |
| `annot_reduce_int_inst` | Definition | 393 | identical: `RefinedC.Typing.annot_reduce_int_inst`; cost 0 (`priority := 1001 - 0`) |
| `offsetof` | Definition | 407 | identical: `RefinedC.Typing.offsetof` (counterpart dictionary) |
| `offsetof_copyable` | Instance | 431 | identical: `RefinedC.Typing.offsetof_copyable` (counterpart dictionary); cost 0 (`priority := 1001 - 0`) |
| `type_offset_of` | Lemma | 438 | identical: `RefinedC.Typing.type_offset_of` (counterpart dictionary) |
| `int< it >` | notation | 75 | not-mirrored: `only printing` sugar in the opt-in `printing_sugar` scope; nothing consults it; not ported (no value) |
| `Typeclasses Opaque int_inner_type int` | opaque | 397 | identical: `RefinedC.Iris.int_inner_type`, `RefinedC.Iris.int`; both are `def`s; in the `typeclass_instances` database's opaque set (`RefinedC/Typing/Opacity.lean`, the generated table of upstream's set, W7-ltac checkpoint 11) — both registered since the Ltac stream's checkpoint 39 (engine run 32's finding: `scripts/reports/opaque-set.map` had sent upstream's `int` to `int_inner_type`'s Lean constant, registering it twice and leaving the port's wrapper `RefinedC.Iris.int` transparent to instance search where upstream declares both opaque; the map corrected, `opaque-set.py` red on a wrapper mapped to its `_type` alone) |
| `'if' p ≠ 0` / `'case' n` / `'default'` | notation | 399 | not-mirrored: `only printing` for the trace payloads; not ported (no value) |
| `Typeclasses Opaque offsetof` | opaque | 448 | identical: `RefinedC.Typing.offsetof`; a `def`; in the `typeclass_instances` database's opaque set (`RefinedC/Typing/Opacity.lean`, the generated table of upstream's set, W7-ltac checkpoint 11) |

## Source: intptr.v

| Coq item | kind | line | status / Lean counterpart |
|---|---|---|---|
| `intptr_type` | Definition | 8 | identical: `RefinedC.Typing.intptr_type` (counterpart dictionary) |
| `intptr` | Definition | 29 | identical: `RefinedC.Typing.intptr` (counterpart dictionary) |
| `intptr_loc_in_bounds` | Lemma | 31 | identical: `RefinedC.Typing.intptr_loc_in_bounds` (counterpart dictionary) |
| `loc_in_bounds_intptr` | Instance | 38 | identical: `RefinedC.Typing.loc_in_bounds_intptr` (counterpart dictionary); cost 0 (`priority := 1001 - 0`) |
| `ty_own_intptr_in_range` | Lemma | 45 | identical: `RefinedC.Typing.ty_own_intptr_in_range` (counterpart dictionary) |
| `intptr_copyable` | Instance | 56 | identical: `RefinedC.Typing.intptr_copyable` (counterpart dictionary); cost 0 (`priority := 1001 - 0`) |
| `intptr_timeless` | Instance | 63 | identical: `RefinedC.Typing.intptr_timeless` (counterpart dictionary); cost 0 (`priority := 1001 - 0`) |
| `type_cast_ptr_intptr` | Lemma | 73 | identical: `RefinedC.Typing.type_cast_ptr_intptr` (counterpart dictionary) |
| `type_cast_ptr_intptr_inst` | Definition | 97 | identical: `RefinedC.Typing.type_cast_ptr_intptr_inst`; cost 2 (`priority := 1001 - 2`) |
| `type_cast_ptr_intptr_val` | Lemma | 100 | identical: `RefinedC.Typing.type_cast_ptr_intptr_val` (counterpart dictionary) |
| `type_cast_ptr_intptr_val_inst` | Definition | 121 | identical: `RefinedC.Typing.type_cast_ptr_intptr_val_inst`; cost 0 (`priority := 1001 - 0`) |
| `type_cast_intptr_ptr` | Lemma | 124 | identical: `RefinedC.Typing.type_cast_intptr_ptr` (counterpart dictionary) |
| `type_cast_intptr_ptr_inst` | Definition | 134 | identical: `RefinedC.Typing.type_cast_intptr_ptr_inst`; cost 0 (`priority := 1001 - 0`) |
| `intptr_wand_int` | Lemma | 137 | identical: `RefinedC.Typing.intptr_wand_int` (counterpart dictionary) |
| `subsume_intptr_int_val` | Lemma | 141 | identical: `RefinedC.Typing.subsume_intptr_int_val` (counterpart dictionary) |
| `subsume_intptr_int_val_inst` | Definition | 147 | identical: `RefinedC.Typing.subsume_intptr_int_val_inst`; cost 0 (`priority := 1001 - 0`) |
| `subsume_intptr_int_place` | Lemma | 150 | identical: `RefinedC.Typing.subsume_intptr_int_place` (counterpart dictionary) |
| `subsume_intptr_int_place_inst` | Definition | 157 | identical: `RefinedC.Typing.subsume_intptr_int_place_inst`; cost 0 (`priority := 1001 - 0`) |
| `typed_un_op_intptr` | Lemma | 160 | identical: `RefinedC.Typing.typed_un_op_intptr` (counterpart dictionary) |
| `typed_un_op_intptr_inst` | Definition | 166 | identical: `RefinedC.Typing.typed_un_op_intptr_inst`; cost 50 (`priority := 1001 - 50`) |
| `typed_bin_op_intptr_l` | Lemma | 169 | identical: `RefinedC.Typing.typed_bin_op_intptr_l` (counterpart dictionary) |
| `typed_bin_op_intptr_l_inst` | Definition | 176 | identical: `RefinedC.Typing.typed_bin_op_intptr_l_inst`; cost 50 (`priority := 1001 - 50`) |
| `typed_bin_op_intptr_r` | Lemma | 179 | identical: `RefinedC.Typing.typed_bin_op_intptr_r` (counterpart dictionary) |
| `typed_bin_op_intptr_r_inst` | Definition | 186 | identical: `RefinedC.Typing.typed_bin_op_intptr_r_inst`; cost 50 (`priority := 1001 - 50`) |
| `intptr< it >` | notation | 68 | not-mirrored: `only printing` sugar in the opt-in `printing_sugar` scope; nothing consults it; not ported (no value) |
| `Typeclasses Opaque intptr_type intptr` | opaque | 190 | identical: `RefinedC.Typing.intptr_type`, `RefinedC.Typing.intptr`; both are `def`s; in the `typeclass_instances` database's opaque set (`RefinedC/Typing/Opacity.lean`, the generated table of upstream's set, W7-ltac checkpoint 11) — both registered since the Ltac stream's checkpoint 39 (engine run 32's finding: `scripts/reports/opaque-set.map` had sent upstream's `intptr` to `intptr_type`'s Lean constant, registering it twice and leaving the port's wrapper `RefinedC.Typing.intptr` transparent to instance search where upstream declares both opaque; the map corrected, `opaque-set.py` red on a wrapper mapped to its `_type` alone) |

[AGENT 2026-10-20, history] W5's `type_subsume_lock_token` expanded upstream's `iterate:` loop and its `find_in_context
(FindDirect …)` query into the `close_lock_tokens` fold, the query's descriptor being a `Type 1`; since run 5's checkpoint
35 the statement is upstream's over the universe-parametric descriptor (the row). `subG` is `ElemG` membership by the
dictionary.

## Source: locked.v

| Coq item | kind | line | status / Lean counterpart |
|---|---|---|---|
| `lockN` | Definition | 6 | identical: `RefinedC.Typing.lockN` (counterpart dictionary) |
| `lock_id` | Definition | 7 | identical: `RefinedC.Typing.lock_id` (counterpart dictionary) |
| `lockG` | Class | 10 | identical: `RefinedC.Typing.LockG` (counterpart dictionary) |
| `lockG.lock_inG` | field | 10 | identical: `RefinedC.Typing.LockG.lock_inG` (counterpart dictionary) |
| `lockG.lock_excl_inG` | field | 10 | identical: `RefinedC.Typing.LockG.lock_excl_inG` (counterpart dictionary) |
| `lock` | Definition | 14 | identical: `RefinedC.Typing.lockGF` (counterpart dictionary) |
| `subG_lockG` | Instance | 17 | identical: `RefinedC.Typing.subG_lockG` (counterpart dictionary) |
| `lock_token` | Definition | 23 | identical: `RefinedC.Typing.lock_token` (counterpart dictionary) |
| `lock_token_timeless` | Instance | 26 | identical: `RefinedC.Typing.lock_token_timeless` (counterpart dictionary); cost 0 (`priority := 1001 - 0`) |
| `lock_token_exclusive` | Theorem | 29 | identical: `RefinedC.Typing.lock_token_exclusive` (counterpart dictionary) |
| `alloc_lock_token` | Theorem | 40 | identical: `RefinedC.Typing.alloc_lock_token` (counterpart dictionary) |
| `related_to_lock_token` | Instance | 47 | identical: `RefinedC.Typing.related_to_lock_token` (counterpart dictionary); cost 0 (`priority := 1001 - 0`) |
| `tylocked_ex` | Definition | 52 | identical: `RefinedC.Typing.tylocked_ex` (counterpart dictionary) |
| `tylocked_simplify_hyp_place` | Lemma | 71 | identical: `RefinedC.Typing.tylocked_simplify_hyp_place` (counterpart dictionary) |
| `tylocked_simplify_hyp_place_inst` | Definition | 75 | identical: `RefinedC.Typing.tylocked_simplify_hyp_place_inst`; cost 0 (`priority := 1001 - 0`) (`with 0%N` as `(some 0)`) |
| `tylocked_simplify_goal_place` | Lemma | 78 | identical: `RefinedC.Typing.tylocked_simplify_goal_place` (counterpart dictionary) |
| `tylocked_simplify_goal_place_inst` | Definition | 82 | identical: `RefinedC.Typing.tylocked_simplify_goal_place_inst`; cost 0 (`priority := 1001 - 0`) (`with 0%N` as `(some 0)`) |
| `tylocked_subsume` | Lemma | 85 | identical: `RefinedC.Typing.tylocked_subsume` (counterpart dictionary) |
| `tylocked_subsume_inst` | Definition | 89 | identical: `RefinedC.Typing.tylocked_subsume_inst`; cost 10 (`priority := 1001 - 10`) (`| 10`) |
| `tylocked_ex_token` | Definition | 92 | identical: `RefinedC.Typing.tylocked_ex_token` (counterpart dictionary) |
| `locked_open` | Lemma | 95 | identical: `RefinedC.Typing.locked_open` (counterpart dictionary) |
| `locked_close` | Lemma | 129 | identical: `RefinedC.Typing.locked_close` (counterpart dictionary) |
| `annot_unlock` | Lemma | 149 | identical: `RefinedC.Typing.annot_unlock` (counterpart dictionary) |
| `annot_unlock_inst` | Definition | 161 | identical: `RefinedC.Typing.annot_unlock_inst`; cost 0 (`priority := 1001 - 0`) |
| `WithLockId` | Class | 165 | identical: `RefinedC.Typing.WithLockId` (counterpart dictionary) |
| `WithLockId.with_lock_id` | field | 165 | identical: `RefinedC.Typing.WithLockId.with_lock_id` (counterpart dictionary) |
| `type_subsume_lock_token` | Lemma | 167 | identical: `RefinedC.Typing.type_subsume_lock_token` (counterpart dictionary: `(={⊤}=)` is `lm_fupd ⊤`, Coq's `{A : Type & loc * own_state * (A → type)}` the sigma `(B : Type) × loc × OwnState × (B → RefinedType GF)`); since checkpoint 35 upstream's `:-` statement with its `iterate:` loop and the `find_in_context (FindDirect (λ '(existT A (l2, β, ty)), …))` query — the descriptor is a `Type 1`, carried by the universe parameter on `FindInContextInfo` and `li.bind1` (Lean-forced on the Lithium rows); W5's `close_lock_tokens` fold is deleted |
| `type_subsume_lock_token_inst` | Definition | 185 | identical: `RefinedC.Typing.type_subsume_lock_token_inst`; cost 0 (`priority := 1001 - 0`) |
| `Typeclasses Opaque tylocked_ex lock_token tylocked_ex_token` | opaque | 190 | identical: `RefinedC.Typing.tylocked_ex`, `RefinedC.Typing.lock_token`, `RefinedC.Typing.tylocked_ex_token`; `def`s; in the `typeclass_instances` database's opaque set (`RefinedC/Typing/Opacity.lean`, the generated table of upstream's set, W7-ltac checkpoint 11) |
| `tylocked` | notation-abbrev | 191 | identical: `RefinedC.Typing.tylocked` (counterpart dictionary) |
| `tylocked_token` | notation-abbrev | 192 | identical: `RefinedC.Typing.tylocked_token` (counterpart dictionary) |


## Source: malloc.v

| Coq item | kind | line | status / Lean counterpart |
|---|---|---|---|
| `mallocG` | Class | 6 | identical: `RefinedC.Typing.MallocG` (counterpart dictionary) |
| `mallocG.malloc_block` | field | 6 | identical: `RefinedC.Typing.MallocG.malloc_block` (counterpart dictionary) |
| `FindMallocBlock` | Definition | 14 | identical: `RefinedC.Typing.FindMallocBlock` (counterpart dictionary) |
| `related_to_malloc_block` | Instance | 16 | identical: `RefinedC.Typing.related_to_malloc_block` (counterpart dictionary); cost 0 (`priority := 1001 - 0`) |
| `find_in_context_malloc_block` | Lemma | 20 | identical: `RefinedC.Typing.find_in_context_malloc_block` (counterpart dictionary) |
| `find_in_context_malloc_block_inst` | Definition | 24 | identical: `RefinedC.Typing.find_in_context_malloc_block_inst` — `[instance find_in_context_malloc_block with FICSyntactic]` at `| 1` (`priority := 1001 - 1`; `Malloc.lean`, checkpoint 35: the lemmas were carried without their registrations) |
| `subsume_malloc_block` | Lemma | 28 | identical: `RefinedC.Typing.subsume_malloc_block` (counterpart dictionary) |
| `subsume_malloc_block_inst` | Definition | 32 | identical: `RefinedC.Typing.subsume_malloc_block_inst` — `[instance subsume_malloc_block]`, cost 0 (checkpoint 35) |
| `malloced_gen` | Definition | 41 | identical: `RefinedC.Typing.malloced_gen` (counterpart dictionary) |
| `simplify_hyp_malloced_gen` | Lemma | 49 | identical: `RefinedC.Typing.simplify_hyp_malloced_gen` (counterpart dictionary) |
| `simplify_hyp_malloced_gen_inst` | Definition | 52 | identical: `RefinedC.Typing.simplify_hyp_malloced_gen_inst` — `[instance simplify_hyp_malloced_gen with 0%N]`, cost 0 (checkpoint 35) |
| `simplify_goal_malloced_early` | Lemma | 56 | identical: `RefinedC.Typing.simplify_goal_malloced_early` (counterpart dictionary) |
| `simplify_goal_malloced_early_inst` | Definition | 59 | identical: `RefinedC.Typing.simplify_goal_malloced_early_inst` — `[instance simplify_goal_malloced_early with 0%N]`, cost 0 (checkpoint 35) |
| `simplify_goal_malloced_late` | Lemma | 63 | identical: `RefinedC.Typing.simplify_goal_malloced_late` (counterpart dictionary) |
| `simplify_goal_malloced_late_inst` | Definition | 66 | identical: `RefinedC.Typing.simplify_goal_malloced_late_inst` — `[instance simplify_goal_malloced_late with 0%N]`, cost 0 (checkpoint 35) |
| `malloced` | notation-abbrev | 72 | identical: `RefinedC.Typing.malloced` (counterpart dictionary) |
| `malloced_early` | notation-abbrev | 73 | identical: `RefinedC.Typing.malloced_early` (counterpart dictionary) |

## Source: naive_simpl.v

| Coq item | kind | line | status / Lean counterpart |
|---|---|---|---|
| `tac_eq_replace` | Lemma | 9 | identical: `RefinedC.Typing.tac_eq_replace` (`RefinedC/Typing/NaiveSimpl.lean`; `[AGENT 2026-10-28]`, remediation plan R5's second feature: the file ported, the Lithium package's transcription discipline, the primitives through the existing counterparts, no new counterpart; the module imported by the typing root after `malloc.v`'s — upstream's `mutable_map_extra.v` imports it for its `can_solve_hook ::= naive_solve`, which the Lean side file registers on `can_solve_hook_ref`) |
| `tac_f_equal_fn` | Lemma | 13 | identical: `RefinedC.Typing.tac_f_equal_fn` (`NaiveSimpl.lean`; the universes Lean's) |
| `tac_f_equal_fn2` | Lemma | 16 | identical: `RefinedC.Typing.tac_f_equal_fn2` (`NaiveSimpl.lean`) |
| `normalize2` | Ltac | 36 | open: the file's own experiment — `normalize2`/`normalize3`/`normalize4` and `normalize_goal2`/`3`/`4` over the `Normalize` class (`constr_eq_strict`, `assert_fails`, `eval unfold`, `change_no_check`, `eq_ind_r`), run by the file's aborted `Goal`s and by nothing else in the theories, the examples' side files or the oracle (`grep -rw` over `deps/refinedc`, 2026-10-28; `naive_simpl_go` does not call them) — not transcribed (`[AGENT 2026-10-28]`, R5's second feature: what would take long for no value is not ported; a use appearing reopens the row) |
| `normalize3` | Ltac | 83 | open: the file's own experiment — `normalize2`/`normalize3`/`normalize4` and `normalize_goal2`/`3`/`4` over the `Normalize` class (`constr_eq_strict`, `assert_fails`, `eval unfold`, `change_no_check`, `eq_ind_r`), run by the file's aborted `Goal`s and by nothing else in the theories, the examples' side files or the oracle (`grep -rw` over `deps/refinedc`, 2026-10-28; `naive_simpl_go` does not call them) — not transcribed (`[AGENT 2026-10-28]`, R5's second feature: what would take long for no value is not ported; a use appearing reopens the row) |
| `normalize_goal2` | Ltac | 102 | open: the file's own experiment — `normalize2`/`normalize3`/`normalize4` and `normalize_goal2`/`3`/`4` over the `Normalize` class (`constr_eq_strict`, `assert_fails`, `eval unfold`, `change_no_check`, `eq_ind_r`), run by the file's aborted `Goal`s and by nothing else in the theories, the examples' side files or the oracle (`grep -rw` over `deps/refinedc`, 2026-10-28; `naive_simpl_go` does not call them) — not transcribed (`[AGENT 2026-10-28]`, R5's second feature: what would take long for no value is not ported; a use appearing reopens the row) |
| `normalize_goal3` | Ltac | 109 | open: the file's own experiment — `normalize2`/`normalize3`/`normalize4` and `normalize_goal2`/`3`/`4` over the `Normalize` class (`constr_eq_strict`, `assert_fails`, `eval unfold`, `change_no_check`, `eq_ind_r`), run by the file's aborted `Goal`s and by nothing else in the theories, the examples' side files or the oracle (`grep -rw` over `deps/refinedc`, 2026-10-28; `naive_simpl_go` does not call them) — not transcribed (`[AGENT 2026-10-28]`, R5's second feature: what would take long for no value is not ported; a use appearing reopens the row) |
| `normalize4` | Ltac | 115 | open: the file's own experiment — `normalize2`/`normalize3`/`normalize4` and `normalize_goal2`/`3`/`4` over the `Normalize` class (`constr_eq_strict`, `assert_fails`, `eval unfold`, `change_no_check`, `eq_ind_r`), run by the file's aborted `Goal`s and by nothing else in the theories, the examples' side files or the oracle (`grep -rw` over `deps/refinedc`, 2026-10-28; `naive_simpl_go` does not call them) — not transcribed (`[AGENT 2026-10-28]`, R5's second feature: what would take long for no value is not ported; a use appearing reopens the row) |
| `normalize_goal4` | Ltac | 155 | open: the file's own experiment — `normalize2`/`normalize3`/`normalize4` and `normalize_goal2`/`3`/`4` over the `Normalize` class (`constr_eq_strict`, `assert_fails`, `eval unfold`, `change_no_check`, `eq_ind_r`), run by the file's aborted `Goal`s and by nothing else in the theories, the examples' side files or the oracle (`grep -rw` over `deps/refinedc`, 2026-10-28; `naive_simpl_go` does not call them) — not transcribed (`[AGENT 2026-10-28]`, R5's second feature: what would take long for no value is not ported; a use appearing reopens the row) |
| `shelve_marker` | Definition | 290 | identical: `RefinedC.Typing.shelve_marker` (`NaiveSimpl.lean`) |
| `naive_simpl_go` | Ltac | 292 | identical: `RefinedC.Typing.naive_simpl_go` with its front (`NaiveSimpl.lean`) — the `lazymatch goal`'s arms in order: a product by `normalize_and_simpl_impl true` when non-dependent, else `case` on a pair or `unit` and `intro` otherwise; a conjunction by `first [progress normalize_goal_and | notypeclasses refine (simpl_and_unsafe_and _ P _ Q _); [solve [typeclasses eauto] |]; simpl | match P with _ ∧ _ => tac_and_assoc | ∃ _, _ => tac_exist_assoc | _ → _ => split | _ => split; [fast_done || change (shelve_marker P); shelve | ] end]`; an existential by `first [exists tt on unit | change (shelve_marker _); shelve]`; `True` by `exact: I`; else `refine (intro_and_True _ _)` — every primitive the existing counterpart (`liSplit`, `liCaseGoal`, `liIntroFresh`, `liExistsTerm`, `liShelve`, `liChange`, `liExact`, `liRefine`, `liNotypeclassesRefine`, `fast_done`, the search hook). Known limit of the frozen counterparts, recorded (`RefinedC/Tactics/STATUS.md`): on `∃ x : unit, P` with `x` not occurring in `P` the `eexists` counterpart lists the witness as a goal (its 3.14 reading of `clenv_dependent` after instantiation), so `exists tt` finds no witness (class 1) and the `first` takes the shelve arm where upstream closes the existential — the witness `CaesiumReadout/AutomationTests.lean`'s naive_simpl section. Tested there (the conjunction, the existential's shelve and re-entry, the `(∃ x, P x) ∧ R` re-association, the implication, `True`) |
| `naive_simpl` | Ltac | 331 | identical: `RefinedC.Typing.naive_simpl` with its front (`NaiveSimpl.lean`): `unshelve (repeat naive_simpl_go)`, then on every goal the marker's `change` or `shelve` (`liUnshelve`, `liRepeat`, `liAllGoals` over `liMatch`) |
| `naive_solve` | Ltac | 338 | identical: `RefinedC.Typing.naive_solve` with its front (`NaiveSimpl.lean`): `naive_simpl; solve_goal`; the override `mutable_map_extra.lean` registers on `can_solve_hook_ref` (the side file's `Ltac can_solve_hook ::= naive_solve`, `mutable_map_extra.v:5`) |
| `test_db` | hint | 177 | open: `#[export] Hint Rewrite @length_insert @length_app : test_db` — the rewrite set of the file's own experiments (`autorewrite with test_db` in its aborted `Goal`s and nowhere else in the theories, the examples' side files or the oracle); not registered (`[AGENT 2026-10-28]`, with the `normalize*` rows: a use appearing reopens the row) |

## Source: optional.v

| Coq item | kind | line | status / Lean counterpart |
|---|---|---|---|
| `Optionable` | Class | 9 | identical: `RefinedC.Typing.Optionable` (counterpart dictionary) |
| `Optionable.opt_pre` | field | 9 | identical: `RefinedC.Typing.Optionable.opt_pre` (counterpart dictionary) |
| `Optionable.opt_bin_op` | field | 9 | identical: `RefinedC.Typing.Optionable.opt_bin_op` (counterpart dictionary) |
| `OptionableAgree` | Class | 17 | identical: `RefinedC.Typing.OptionableAgree` (counterpart dictionary) |
| `OptionableAgree.optionable_dist` | field | 17 | identical: `RefinedC.Typing.OptionableAgree.optionable_dist` (counterpart dictionary) |
| `optionable_ty_of_rty` | Instance | 23 | identical: `RefinedC.Typing.optionable_ty_of_rty` (counterpart dictionary); cost 2 (`priority := 1001 - 2`) |
| `optionable_agree_wr1` | Instance | 36 | identical: `RefinedC.Typing.optionable_agree_wr1` (counterpart dictionary); cost 1 (`priority := 1001 - 1`) |
| `optionable_agree_wr2` | Instance | 38 | identical: `RefinedC.Typing.optionable_agree_wr2` (counterpart dictionary); cost 1 (`priority := 1001 - 1`) |
| `optionable_agree_id` | Instance | 40 | identical: `RefinedC.Typing.optionable_agree_id` (counterpart dictionary); cost 0 (`priority := 1001 - 0`) |
| `optional_type` | Definition | 44 | identical: `RefinedC.Typing.optional_type` (counterpart dictionary) |
| `optional_type_le` | Instance | 75 | identical: `RefinedC.Typing.optional_type_le` (counterpart dictionary; registered `@[li_proper optional_type]` for `f_equiv'`'s instance search, checkpoint 39) — `[AGENT 2026-10-28]` (R5's fourth feature) the conclusion restated over the head the instance names (upstream's `Proper … optional_type`): the `@@` spelling, the same term up to δ, met no goal under `f_equiv'`'s `apply` once `unfold_type_equiv`'s `@@` arm had reduced it (`btree`'s recursive typedef); upstream's `(=) ==>` premise on `b` folded into a shared binder (the `=` discharged by `apply`'s unification with the goal), a pre-existing fold (the R5 review's F6) |
| `optional_type_proper` | Instance | 77 | identical: `RefinedC.Typing.optional_type_proper` (counterpart dictionary; registered `@[li_proper optional_type]` for `f_equiv'`'s instance search, checkpoint 39) — `[AGENT 2026-10-28]` (R5's fourth feature) the conclusion restated over the head the instance names (upstream's `Proper … optional_type`): the `@@` spelling, the same term up to δ, met no goal under `f_equiv'`'s `apply` once `unfold_type_equiv`'s `@@` arm had reduced it (`btree`'s recursive typedef); the `(=)` premise on `b` folded into a shared binder, as `optional_type_le`'s (the R5 review's F6) |
| `optional` | Definition | 83 | identical: `RefinedC.Typing.optional` (counterpart dictionary) |
| `optional_loc_in_bounds` | Instance | 85 | identical: `RefinedC.Typing.optional_loc_in_bounds` (counterpart dictionary); cost 2 (`priority := 1001 - 2`) |
| `simple_subsume_place_optional` | Instance | 102 | identical: `RefinedC.Typing.simple_subsume_place_optional` (counterpart dictionary); cost 1 (`priority := 1001 - 1`) |
| `simple_subsume_val_optional` | Instance | 110 | identical: `RefinedC.Typing.simple_subsume_val_optional` (counterpart dictionary); cost 1 (`priority := 1001 - 1`) |
| `subsume_optional_optty_ref` | Lemma | 119 | identical: `RefinedC.Typing.subsume_optional_optty_ref` (counterpart dictionary) |
| `subsume_optional_optty_ref_inst` | Definition | 122 | identical: `RefinedC.Typing.subsume_optional_optty_ref_inst`; cost 0 (`priority := 1001 - 0`) |
| `subsume_optional_ty_ref` | Lemma | 125 | identical: `RefinedC.Typing.subsume_optional_ty_ref` (counterpart dictionary) |
| `subsume_optional_ty_ref_inst` | Definition | 133 | identical: `RefinedC.Typing.subsume_optional_ty_ref_inst`; cost 1 (`priority := 1001 - 1`) |
| `subsume_optional_val_optty_ref` | Lemma | 136 | identical: `RefinedC.Typing.subsume_optional_val_optty_ref` (counterpart dictionary) |
| `subsume_optional_val_optty_ref_inst` | Definition | 139 | identical: `RefinedC.Typing.subsume_optional_val_optty_ref_inst`; cost 0 (`priority := 1001 - 0`) |
| `subsume_optional_val_ty_ref` | Lemma | 142 | identical: `RefinedC.Typing.subsume_optional_val_ty_ref` (counterpart dictionary) |
| `subsume_optional_val_ty_ref_inst` | Definition | 149 | identical: `RefinedC.Typing.subsume_optional_val_ty_ref_inst`; cost 1 (`priority := 1001 - 1`) |
| `trace_optional` | Inductive | 152 | identical: `RefinedC.Typing.trace_optional` |
| `trace_optional.TraceOptionalEq` | constructor | 152 | identical: `RefinedC.Typing.trace_optional.TraceOptionalEq` |
| `trace_optional.TraceOptionalNe` | constructor | 152 | identical: `RefinedC.Typing.trace_optional.TraceOptionalNe` |
| `type_eq_optional_refined` | Lemma | 156 | identical: `RefinedC.Typing.type_eq_optional_refined` (counterpart dictionary); since checkpoint 17 in upstream's `case_if`/`li_trace` form with its trace payload (the W5 unfolding before) |
| `type_eq_optional_refined_inst` | Definition | 190 | identical: `RefinedC.Typing.type_eq_optional_refined_inst`; cost 1 (`priority := 1001 - 1`) |
| `type_eq_optional_neq` | Lemma | 193 | identical: `RefinedC.Typing.type_eq_optional_neq` (counterpart dictionary) |
| `type_eq_optional_neq_inst` | Definition | 209 | identical: `RefinedC.Typing.type_eq_optional_neq_inst`; cost 1 (`priority := 1001 - 1`) |
| `type_neq_optional` | Lemma | 212 | identical: `RefinedC.Typing.type_neq_optional` (counterpart dictionary); since checkpoint 17 in upstream's `case_if`/`li_trace` form with its trace payload (the W5 unfolding before) |
| `type_neq_optional_inst` | Definition | 246 | identical: `RefinedC.Typing.type_neq_optional_inst`; cost 1 (`priority := 1001 - 1`) |
| `optional_copyable` | Instance | 249 | identical: `RefinedC.Typing.optional_copyable` (counterpart dictionary); cost 2 (`priority := 1001 - 2`) |
| `optionalO_type` | Definition | 269 | identical: `RefinedC.Typing.optionalO_type` (counterpart dictionary) |
| `optionalO_type_le` | Instance | 294 | identical: `RefinedC.Typing.optionalO_type_le` (counterpart dictionary; registered `@[li_proper optionalO_type]` for `f_equiv'`'s instance search, checkpoint 39) — `[AGENT 2026-10-28]` (R5's fourth feature) the conclusion restated over the head the instance names (upstream's `Proper … optionalO_type`): the `@@` spelling, the same term up to δ, met no goal under `f_equiv'`'s `apply` once `unfold_type_equiv`'s `@@` arm had reduced it (`btree`'s recursive typedef) |
| `optionalO_type_proper` | Instance | 296 | identical: `RefinedC.Typing.optionalO_type_proper` (counterpart dictionary; registered `@[li_proper optionalO_type]` for `f_equiv'`'s instance search, checkpoint 39) — `[AGENT 2026-10-28]` (R5's fourth feature) the conclusion restated over the head the instance names (upstream's `Proper … optionalO_type`): the `@@` spelling, the same term up to δ, met no goal under `f_equiv'`'s `apply` once `unfold_type_equiv`'s `@@` arm had reduced it (`btree`'s recursive typedef) |
| `optionalO` | Definition | 299 | identical: `RefinedC.Typing.optionalO` (counterpart dictionary) |
| `optionalO_loc_in_bounds` | Instance | 301 | identical: `RefinedC.Typing.optionalO_loc_in_bounds` (counterpart dictionary); cost 2 (`priority := 1001 - 2`) |
| `simple_subsume_place_optionalO` | Instance | 309 | identical: `RefinedC.Typing.simple_subsume_place_optionalO` (counterpart dictionary); cost 1 (`priority := 1001 - 1`) |
| `simpl_hyp_optionalO_Some` | Lemma | 318 | identical: `RefinedC.Typing.simpl_hyp_optionalO_Some` (counterpart dictionary) |
| `simpl_hyp_optionalO_Some_inst` | Definition | 321 | identical: `RefinedC.Typing.simpl_hyp_optionalO_Some_inst`; `with 0%N` ↦ `(some 0)`; cost 0 (`priority := 1001 - 0`) |
| `simpl_hyp_optionalO_None` | Lemma | 323 | identical: `RefinedC.Typing.simpl_hyp_optionalO_None` (counterpart dictionary) |
| `simpl_hyp_optionalO_None_inst` | Definition | 326 | identical: `RefinedC.Typing.simpl_hyp_optionalO_None_inst`; `with 0%N` ↦ `(some 0)`; cost 0 (`priority := 1001 - 0`) |
| `simpl_hyp_optionalO_Some_val` | Lemma | 328 | identical: `RefinedC.Typing.simpl_hyp_optionalO_Some_val` (counterpart dictionary) |
| `simpl_hyp_optionalO_Some_val_inst` | Definition | 331 | identical: `RefinedC.Typing.simpl_hyp_optionalO_Some_val_inst`; `with 0%N` ↦ `(some 0)`; cost 0 (`priority := 1001 - 0`) |
| `simpl_hyp_optionalO_None_val` | Lemma | 333 | identical: `RefinedC.Typing.simpl_hyp_optionalO_None_val` (counterpart dictionary) |
| `simpl_hyp_optionalO_None_val_inst` | Definition | 336 | identical: `RefinedC.Typing.simpl_hyp_optionalO_None_val_inst`; `with 0%N` ↦ `(some 0)`; cost 0 (`priority := 1001 - 0`) |
| `subsume_optionalO_optty` | Lemma | 339 | identical: `RefinedC.Typing.subsume_optionalO_optty` (counterpart dictionary) |
| `subsume_optionalO_optty_inst` | Definition | 343 | identical: `RefinedC.Typing.subsume_optionalO_optty_inst`; cost 0 (`priority := 1001 - 0`) |
| `subsume_optionalO_ty` | Lemma | 346 | identical: `RefinedC.Typing.subsume_optionalO_ty` (counterpart dictionary) |
| `subsume_optionalO_ty_inst` | Definition | 354 | identical: `RefinedC.Typing.subsume_optionalO_ty_inst`; cost 1 (`priority := 1001 - 1`) |
| `subsume_optionalO_optty_val` | Lemma | 357 | identical: `RefinedC.Typing.subsume_optionalO_optty_val` (counterpart dictionary) |
| `subsume_optionalO_optty_val_inst` | Definition | 360 | identical: `RefinedC.Typing.subsume_optionalO_optty_val_inst`; cost 0 (`priority := 1001 - 0`) |
| `subsume_optionalO_ty_val` | Lemma | 363 | identical: `RefinedC.Typing.subsume_optionalO_ty_val` (counterpart dictionary) |
| `subsume_optionalO_ty_val_inst` | Definition | 371 | identical: `RefinedC.Typing.subsume_optionalO_ty_val_inst`; cost 1 (`priority := 1001 - 1`) |
| `subsume_optional_optionalO_val` | Lemma | 374 | identical: `RefinedC.Typing.subsume_optional_optionalO_val` (counterpart dictionary) |
| `subsume_optional_optionalO_val_inst` | Definition | 381 | identical: `RefinedC.Typing.subsume_optional_optionalO_val_inst`; cost 0 (`priority := 1001 - 0`) |
| `trace_optionalO` | Inductive | 384 | identical: `RefinedC.Typing.trace_optionalO` |
| `trace_optionalO.TraceOptionalO` | constructor | 384 | identical: `RefinedC.Typing.trace_optionalO.TraceOptionalO` |
| `type_eq_optionalO` | Lemma | 387 | identical: `RefinedC.Typing.type_eq_optionalO` (counterpart dictionary; its binders in upstream's order since checkpoint 26, `Inhabited A` after `b`, so that the registration's premises come `Optionable` then `Inhabited` as upstream's); since checkpoint 17 in upstream's `case_destruct`/`li_trace` form with its trace payload (the W5 unfolding before) |
| `type_eq_optionalO_inst` | Definition | 419 | identical: `RefinedC.Typing.type_eq_optionalO_inst`; cost 2 (`priority := 1001 - 2`) |
| `type_neq_optionalO` | Lemma | 422 | identical: `RefinedC.Typing.type_neq_optionalO` (counterpart dictionary; its binders in upstream's order since checkpoint 26, `Inhabited A` after `b`, so that the registration's premises come `Optionable` then `Inhabited` as upstream's); since checkpoint 17 in upstream's `case_destruct`/`li_trace` form with its trace payload (the W5 unfolding before) |
| `type_neq_optionalO_inst` | Definition | 453 | identical: `RefinedC.Typing.type_neq_optionalO_inst`; cost 2 (`priority := 1001 - 2`) |
| `read_optionalO_case` | Lemma | 456 | identical: `RefinedC.Typing.read_optionalO_case` (counterpart dictionary); since checkpoint 17 in upstream's `case_destruct`/`li_trace` form with its trace payload (the W5 unfolding before) |
| `read_optionalO_case_inst` | Definition | 462 | identical: `RefinedC.Typing.read_optionalO_case_inst`; cost 1001 (`priority := 1001 - 1001`: the scale's base is upstream's maximum cost, so upstream's `| 1001` sits below the cost-1000 `typed_read_end_simpl_inst`, as `#synth` on `(some x) @ optionalO ty optty` confirms at checkpoint 22; run 3's floor at `(priority := 0)` tied the two and Lean's tie-break picked the case split — the run-3 review's finding 2) |
| `optionalO_copyable` | Instance | 465 | identical: `RefinedC.Typing.optionalO_copyable` (counterpart dictionary); cost 2 (`priority := 1001 - 2`) |
| `Typeclasses Opaque optional_type optional` | opaque | 259 | identical: `RefinedC.Typing.optional_type`, `RefinedC.Typing.optional`; both `def`s; in the `typeclass_instances` database's opaque set (`RefinedC/Typing/Opacity.lean`, the generated table of upstream's set, W7-ltac checkpoint 11) — both registered since the Ltac stream's checkpoint 39 (engine run 32's finding: `scripts/reports/opaque-set.map` had sent upstream's `optional` to `optional_type`'s Lean constant, registering it twice and leaving the port's wrapper `RefinedC.Typing.optional` transparent to instance search where upstream declares both opaque; the map corrected, `opaque-set.py` red on a wrapper mapped to its `_type` alone) |
| `optional< ty , optty >` | notation | 260 | not-mirrored: `only printing` sugar in the opt-in `printing_sugar` scope; nothing consults it; not ported (no value) |
| `'optional' == ... : P` / `'optional' != ... : P` | notation | 263 | not-mirrored: `only printing` for the trace payloads; not ported (no value) |
| `Typeclasses Opaque optionalO_type optionalO` | opaque | 474 | identical: `RefinedC.Typing.optionalO_type`, `RefinedC.Typing.optionalO`; both `def`s; in the `typeclass_instances` database's opaque set (`RefinedC/Typing/Opacity.lean`, the generated table of upstream's set, W7-ltac checkpoint 11) — both registered since the Ltac stream's checkpoint 39 (engine run 32's finding: `scripts/reports/opaque-set.map` had sent upstream's `optionalO` to `optionalO_type`'s Lean constant, registering it twice and leaving the port's wrapper `RefinedC.Typing.optionalO` transparent to instance search where upstream declares both opaque; the map corrected, `opaque-set.py` red on a wrapper mapped to its `_type` alone) |
| `optionalO< ty , optty >` | notation | 475 | not-mirrored: `only printing` sugar; not ported (no value) |


## Source: own.v

| Coq item | kind | line | status / Lean counterpart |
|---|---|---|---|
| `frac_ptr_type` | Definition | 11 | identical: `RefinedC.Typing.frac_ptr_type` (counterpart dictionary) |
| `frac_ptr_type_le` | Instance | 29 | identical: `RefinedC.Typing.frac_ptr_type_le` (counterpart dictionary; registered `@[li_proper frac_ptr_type]` for `f_equiv'`'s instance search, checkpoint 39) — `[AGENT 2026-10-28]` (R5's fourth feature) the conclusion restated over the head the instance names (upstream's `Proper … frac_ptr_type`): the `@@` spelling, the same term up to δ, met no goal under `f_equiv'`'s `apply` once `unfold_type_equiv`'s `@@` arm had reduced it (`btree`'s recursive typedef); upstream's `(=) ==>` premises on `β` and `p` folded into shared binders (`β`, `p` once each, the `=` discharged by `apply`'s unification with the goal), a pre-existing fold (the R5 review's F6) |
| `frac_ptr_type_proper` | Instance | 31 | identical: `RefinedC.Typing.frac_ptr_type_proper` (counterpart dictionary; registered `@[li_proper frac_ptr_type]` for `f_equiv'`'s instance search, checkpoint 39) — `[AGENT 2026-10-28]` (R5's fourth feature) the conclusion restated over the head the instance names (upstream's `Proper … frac_ptr_type`): the `@@` spelling, the same term up to δ, met no goal under `f_equiv'`'s `apply` once `unfold_type_equiv`'s `@@` arm had reduced it (`btree`'s recursive typedef); the `(=)` premises on `β` and `p` folded into shared binders, as `frac_ptr_type_le`'s (the R5 review's F6) |
| `frac_ptr` | Definition | 34 | identical: `RefinedC.Typing.frac_ptr` (counterpart dictionary) |
| `frac_ptr_loc_in_bounds` | Instance | 36 | identical: `RefinedC.Typing.frac_ptr_loc_in_bounds` (counterpart dictionary); cost 0 (`priority := 1001 - 0`) |
| `frac_ptr_mono` | Lemma | 43 | identical: `RefinedC.Typing.frac_ptr_mono` (counterpart dictionary) |
| `frac_ptr_mono_inst` | Definition | 50 | identical: `RefinedC.Typing.frac_ptr_mono_inst`; cost 0 (`priority := 1001 - 0`) |
| `frac_ptr_simple_mono` | Instance | 53 | identical: `RefinedC.Typing.frac_ptr_simple_mono` (counterpart dictionary); cost 1 (`priority := 1001 - 1`) |
| `type_place_frac` | Lemma | 57 | identical: `RefinedC.Typing.type_place_frac` (counterpart dictionary) |
| `type_place_frac_inst` | Definition | 70 | identical: `RefinedC.Typing.type_place_frac_inst`; cost 0 (`priority := 1001 - 0`) |
| `type_addr_of` | Lemma | 73 | identical: `RefinedC.Typing.type_addr_of` (counterpart dictionary) |
| `simplify_frac_ptr` | Lemma | 83 | identical: `RefinedC.Typing.simplify_frac_ptr` (counterpart dictionary) |
| `simplify_frac_ptr_inst` | Definition | 87 | identical: `RefinedC.Typing.simplify_frac_ptr_inst`; `with 0%N` ↦ `(some 0)`; cost 0 (`priority := 1001 - 0`) |
| `simplify_goal_frac_ptr_val` | Lemma | 90 | identical: `RefinedC.Typing.simplify_goal_frac_ptr_val` (counterpart dictionary) |
| `simplify_goal_frac_ptr_val_inst` | Definition | 94 | identical: `RefinedC.Typing.simplify_goal_frac_ptr_val_inst`; `with 0%N` ↦ `(some 0)`; cost 0 (`priority := 1001 - 0`) |
| `simplify_goal_frac_ptr_val_unrefined` | Lemma | 97 | identical: `RefinedC.Typing.simplify_goal_frac_ptr_val_unrefined` (counterpart dictionary) |
| `simplify_goal_frac_ptr_val_unrefined_inst` | Definition | 101 | identical: `RefinedC.Typing.simplify_goal_frac_ptr_val_unrefined_inst`; `with 0%N` ↦ `(some 0)`; cost 0 (`priority := 1001 - 0`) |
| `simplify_frac_ptr_place_shr_to_own` | Lemma | 105 | identical: `RefinedC.Typing.simplify_frac_ptr_place_shr_to_own` (counterpart dictionary) |
| `simplify_frac_ptr_place_shr_to_own_inst` | Definition | 109 | identical: `RefinedC.Typing.simplify_frac_ptr_place_shr_to_own_inst`; `with 50%N` ↦ `(some 50)`; cost 0 (`priority := 1001 - 0`) |
| `own_val_to_own_place` | Lemma | 126 | identical: `RefinedC.Typing.own_val_to_own_place` (counterpart dictionary) |
| `own_val_to_own_place_singleton` | Lemma | 131 | identical: `RefinedC.Typing.own_val_to_own_place_singleton` (counterpart dictionary) |
| `type_offset_of_sub` | Lemma | 136 | identical: `RefinedC.Typing.type_offset_of_sub` (counterpart dictionary) |
| `type_offset_of_sub_inst` | Definition | 151 | identical: `RefinedC.Typing.type_offset_of_sub_inst`; cost 0 (`priority := 1001 - 0`) |
| `type_cast_ptr_ptr` | Lemma | 154 | identical: `RefinedC.Typing.type_cast_ptr_ptr` (counterpart dictionary) |
| `type_cast_ptr_ptr_inst` | Definition | 162 | identical: `RefinedC.Typing.type_cast_ptr_ptr_inst`; cost 0 (`priority := 1001 - 0`) |
| `type_if_ptr_own` | Lemma | 165 | identical: `RefinedC.Typing.type_if_ptr_own` (counterpart dictionary) |
| `type_if_ptr_own_inst` | Definition | 176 | identical: `RefinedC.Typing.type_if_ptr_own_inst`; cost 0 (`priority := 1001 - 0`) |
| `type_assert_ptr_own` | Lemma | 179 | identical: `RefinedC.Typing.type_assert_ptr_own` (counterpart dictionary) |
| `type_assert_ptr_own_inst` | Definition | 191 | identical: `RefinedC.Typing.type_assert_ptr_own_inst`; cost 0 (`priority := 1001 - 0`) |
| `type_place_cast_ptr_ptr` | Lemma | 194 | identical: `RefinedC.Typing.type_place_cast_ptr_ptr` (counterpart dictionary) |
| `type_place_cast_ptr_ptr_inst` | Definition | 205 | identical: `RefinedC.Typing.type_place_cast_ptr_ptr_inst`; cost 0 (`priority := 1001 - 0`) |
| `type_cast_int_ptr` | Lemma | 208 | identical: `RefinedC.Typing.type_cast_int_ptr` (counterpart dictionary) |
| `type_cast_int_ptr_inst` | Definition | 219 | identical: `RefinedC.Typing.type_cast_int_ptr_inst`; cost 50 (`priority := 1001 - 50`) |
| `type_copy_aid` | Lemma | 222 | identical: `RefinedC.Typing.type_copy_aid` (counterpart dictionary) |
| `type_copy_aid_inst` | Definition | 237 | identical: `RefinedC.Typing.type_copy_aid_inst`; cost 0 (`priority := 1001 - 0`) |
| `type_relop_ptr_ptr` | Lemma | 242 | identical: `RefinedC.Typing.type_relop_ptr_ptr` (counterpart dictionary) |
| `type_lt_ptr_ptr_inst` | Definition | 270 | identical: `RefinedC.Typing.type_lt_ptr_ptr_inst`; upstream's `Hop` side condition by `rfl`; cost 0 (`priority := 1001 - 0`) |
| `type_gt_ptr_ptr_inst` | Definition | 273 | identical: `RefinedC.Typing.type_gt_ptr_ptr_inst`; upstream's `Hop` side condition by `rfl`; cost 0 (`priority := 1001 - 0`) |
| `type_le_ptr_ptr_inst` | Definition | 276 | identical: `RefinedC.Typing.type_le_ptr_ptr_inst`; upstream's `Hop` side condition by `rfl`; cost 0 (`priority := 1001 - 0`) |
| `type_ge_ptr_ptr_inst` | Definition | 279 | identical: `RefinedC.Typing.type_ge_ptr_ptr_inst`; upstream's `Hop` side condition by `rfl`; cost 0 (`priority := 1001 - 0`) |
| `shr_copyable` | Instance | 310 | identical: `RefinedC.Typing.shr_copyable` (counterpart dictionary); cost 0 (`priority := 1001 - 0`) |
| `find_in_context_type_loc_own` | Lemma | 319 | identical: `RefinedC.Typing.find_in_context_type_loc_own` (counterpart dictionary) |
| `find_in_context_type_loc_own_inst` | Definition | 328 | identical: `RefinedC.Typing.find_in_context_type_loc_own_inst`; `with FICSyntactic`; cost 10 (`priority := 1001 - 10`) |
| `find_in_context_type_val_own` | Lemma | 332 | identical: `RefinedC.Typing.find_in_context_type_val_own` (counterpart dictionary) |
| `find_in_context_type_val_own_inst` | Definition | 336 | identical: `RefinedC.Typing.find_in_context_type_val_own_inst`; `with FICSyntactic`; cost 10 (`priority := 1001 - 10`) |
| `find_in_context_type_val_own_singleton` | Lemma | 340 | identical: `RefinedC.Typing.find_in_context_type_val_own_singleton` (counterpart dictionary) |
| `find_in_context_type_val_own_singleton_inst` | Definition | 344 | identical: `RefinedC.Typing.find_in_context_type_val_own_singleton_inst`; `with FICSyntactic`; cost 20 (`priority := 1001 - 20`) |
| `place'` | Definition | 352 | identical: `RefinedC.Typing.place'` (counterpart dictionary) |
| `find_in_context_type_val_P_own_singleton` | Lemma | 353 | identical: `RefinedC.Typing.find_in_context_type_val_P_own_singleton` (counterpart dictionary) |
| `find_in_context_type_val_P_own_singleton_inst` | Definition | 357 | identical: `RefinedC.Typing.find_in_context_type_val_P_own_singleton_inst`; `with FICSyntactic`; cost 30 (`priority := 1001 - 30`) |
| `ptr_type` | Definition | 375 | identical: `RefinedC.Typing.ptr_type` (counterpart dictionary) |
| `ptr` | Definition | 390 | identical: `RefinedC.Typing.ptr` (counterpart dictionary) |
| `ptr_loc_in_bounds` | Instance | 392 | identical: `RefinedC.Typing.ptr_loc_in_bounds` (counterpart dictionary); a theorem, not registered: upstream's `Instance` lacks `Global` and is local to `Section ptr` (absent from the hint database after it closes; the priority pass's finding, taken at checkpoint 15) |
| `simplify_ptr_hyp_place` | Lemma | 399 | identical: `RefinedC.Typing.simplify_ptr_hyp_place` (counterpart dictionary) |
| `simplify_ptr_hyp_place_inst` | Definition | 406 | identical: `RefinedC.Typing.simplify_ptr_hyp_place_inst`; `with 0%N` ↦ `(some 0)`; cost 0 (`priority := 1001 - 0`) |
| `simplify_ptr_goal_val` | Lemma | 409 | identical: `RefinedC.Typing.simplify_ptr_goal_val` (counterpart dictionary) |
| `simplify_ptr_goal_val_inst` | Definition | 412 | identical: `RefinedC.Typing.simplify_ptr_goal_val_inst`; `with 10%N` ↦ `(some 10)`; cost 0 (`priority := 1001 - 0`) |
| `subsume_own_ptr` | Lemma | 415 | identical: `RefinedC.Typing.subsume_own_ptr` (counterpart dictionary) |
| `subsume_own_ptr_inst` | Definition | 424 | identical: `RefinedC.Typing.subsume_own_ptr_inst`; cost 0 (`priority := 1001 - 0`) |
| `type_copy_aid_ptr` | Lemma | 427 | identical: `RefinedC.Typing.type_copy_aid_ptr` (counterpart dictionary) |
| `type_copy_aid_ptr_inst` | Definition | 445 | identical: `RefinedC.Typing.type_copy_aid_ptr_inst`; cost 0 (`priority := 1001 - 0`) |
| `null` | Definition | 451 | identical: `RefinedC.Typing.null` (counterpart dictionary) |
| `null_loc_in_bounds` | Instance | 463 | identical: `RefinedC.Typing.null_loc_in_bounds` (counterpart dictionary); cost 0 (`priority := 1001 - 0`) |
| `type_null` | Lemma | 470 | identical: `RefinedC.Typing.type_null` (counterpart dictionary) |
| `type_null_inst` | Definition | 474 | identical: `RefinedC.Typing.type_null_inst`; cost 0 (`priority := 1001 - 0`) |
| `null_copyable` | Instance | 477 | identical: `RefinedC.Typing.null_copyable` (counterpart dictionary); cost 0 (`priority := 1001 - 0`) |
| `eval_bin_op_ptr_cmp` | Lemma | 485 | identical: `RefinedC.Typing.eval_bin_op_ptr_cmp` (counterpart dictionary) |
| `type_binop_null_null` | Lemma | 496 | identical: `RefinedC.Typing.type_binop_null_null` (counterpart dictionary) |
| `type_binop_null_null_inst` | Definition | 508 | identical: `RefinedC.Typing.type_binop_null_null_inst`; cost 0 (`priority := 1001 - 0`) |
| `type_binop_ptr_null` | Lemma | 511 | identical: `RefinedC.Typing.type_binop_ptr_null` (counterpart dictionary) |
| `type_binop_ptr_null_inst` | Definition | 529 | identical: `RefinedC.Typing.type_binop_ptr_null_inst`; the `LocInBounds` premise; cost 2 (`priority := 1001 - 2`) |
| `type_binop_null_ptr` | Lemma | 532 | identical: `RefinedC.Typing.type_binop_null_ptr` (counterpart dictionary) |
| `type_binop_null_ptr_inst` | Definition | 551 | identical: `RefinedC.Typing.type_binop_null_ptr_inst`; the `LocInBounds` premise; cost 2 (`priority := 1001 - 2`) |
| `type_cast_null_int` | Lemma | 554 | identical: `RefinedC.Typing.type_cast_null_int` (counterpart dictionary) |
| `type_cast_null_int_inst` | Definition | 564 | identical: `RefinedC.Typing.type_cast_null_int_inst`; cost 0 (`priority := 1001 - 0`) |
| `type_cast_zero_ptr` | Lemma | 567 | identical: `RefinedC.Typing.type_cast_zero_ptr` (counterpart dictionary) |
| `type_cast_zero_ptr_inst` | Definition | 576 | identical: `RefinedC.Typing.type_cast_zero_ptr_inst`; cost 10 (`priority := 1001 - 10`) |
| `type_cast_null_ptr` | Lemma | 579 | identical: `RefinedC.Typing.type_cast_null_ptr` (counterpart dictionary) |
| `type_cast_null_ptr_inst` | Definition | 587 | identical: `RefinedC.Typing.type_cast_null_ptr_inst`; cost 0 (`priority := 1001 - 0`) |
| `type_if_null` | Lemma | 590 | identical: `RefinedC.Typing.type_if_null` (counterpart dictionary) |
| `type_if_null_inst` | Definition | 598 | identical: `RefinedC.Typing.type_if_null_inst`; cost 0 (`priority := 1001 - 0`) |
| `frac_ptr_optional` | Instance | 605 | identical: `RefinedC.Typing.frac_ptr_optional` (counterpart dictionary); cost 0 (`priority := 1001 - 0`) |
| `frac_ptr_optional_agree` | Instance | 617 | identical: `RefinedC.Typing.frac_ptr_optional_agree` (counterpart dictionary); cost 0 (`priority := 1001 - 0`) |
| `subsume_optional_place_val_null` | Lemma | 632 | identical: `RefinedC.Typing.subsume_optional_place_val_null` (counterpart dictionary) |
| `subsume_optional_place_val_null_inst` | Definition | 639 | identical: `RefinedC.Typing.subsume_optional_place_val_null_inst`; cost 20 (`priority := 1001 - 20`) |
| `subsume_optionalO_place_val_null` | Lemma | 642 | identical: `RefinedC.Typing.subsume_optionalO_place_val_null` (counterpart dictionary) |
| `subsume_optionalO_place_val_null_inst` | Definition | 649 | identical: `RefinedC.Typing.subsume_optionalO_place_val_null_inst`; cost 20 (`priority := 1001 - 20`) |
| `type_cast_optional_own_ptr` | Lemma | 653 | identical: `RefinedC.Typing.type_cast_optional_own_ptr` (counterpart dictionary) |
| `type_cast_optional_own_ptr_inst` | Definition | 663 | identical: `RefinedC.Typing.type_cast_optional_own_ptr_inst`; cost 0 (`priority := 1001 - 0`) |
| `type_cast_optionalO_own_ptr` | Lemma | 666 | identical: `RefinedC.Typing.type_cast_optionalO_own_ptr` (counterpart dictionary) |
| `type_cast_optionalO_own_ptr_inst` | Definition | 679 | identical: `RefinedC.Typing.type_cast_optionalO_own_ptr_inst`; cost 0 (`priority := 1001 - 0`) |
| `type_place_optional_null` | Lemma | 692 | identical: `RefinedC.Typing.type_place_optional_null` (counterpart dictionary) |
| `type_place_optional_null_inst` | Definition | 700 | identical: `RefinedC.Typing.type_place_optional_null_inst`; cost 100 (`priority := 1001 - 100`) |
| `type_place_optionalO_null` | Lemma | 703 | identical: `RefinedC.Typing.type_place_optionalO_null` (counterpart dictionary) |
| `type_place_optionalO_null_inst` | Definition | 711 | identical: `RefinedC.Typing.type_place_optionalO_null_inst`; cost 100 (`priority := 1001 - 100`) |
| `Typeclasses Opaque place'` | opaque | 361 | identical: `RefinedC.Typing.place'`; a `def`; in the `typeclass_instances` database's opaque set (`RefinedC/Typing/Opacity.lean`, the generated table of upstream's set, W7-ltac checkpoint 11) |
| `place'< l >` | notation | 362 | not-mirrored: `only printing` sugar; not ported (no value) |
| `&frac{ β }` | notation | 364 | identical: `RefinedC.Typing.frac_ptr` notation `&frac{β}` (`notation:max`, the token `&frac{`) |
| `&own` | notation | 365 | identical: `RefinedC.Typing.frac_ptr` notation `&own` (`frac_ptr OwnState.Own`) |
| `&shr` | notation | 366 | identical: `RefinedC.Typing.frac_ptr` notation `&shr` (`frac_ptr OwnState.Shr`) |
| `&frac< β , ty >` / `&own< ty >` / `&shr< ty >` | notation | 368 | not-mirrored: `only printing` sugar in the opt-in `printing_sugar` scope; nothing consults it; not ported (no value) |
| `Typeclasses Opaque ptr_type ptr` | opaque | 683 | identical: `RefinedC.Typing.ptr_type`, `RefinedC.Typing.ptr`; both `def`s; in the `typeclass_instances` database's opaque set (`RefinedC/Typing/Opacity.lean`, the generated table of upstream's set, W7-ltac checkpoint 11) — both registered since the Ltac stream's checkpoint 39 (engine run 32's finding: `scripts/reports/opaque-set.map` had sent upstream's `ptr` to `ptr_type`'s Lean constant, registering it twice and leaving the port's wrapper `RefinedC.Typing.ptr` transparent to instance search where upstream declares both opaque; the map corrected, `opaque-set.py` red on a wrapper mapped to its `_type` alone) |
| `Typeclasses Opaque frac_ptr_type frac_ptr` | opaque | 684 | identical: `RefinedC.Typing.frac_ptr_type`, `RefinedC.Typing.frac_ptr`; both `def`s; in the `typeclass_instances` database's opaque set (`RefinedC/Typing/Opacity.lean`, the generated table of upstream's set, W7-ltac checkpoint 11) — both registered since the Ltac stream's checkpoint 39 (engine run 32's finding: `scripts/reports/opaque-set.map` had sent upstream's `frac_ptr` to `frac_ptr_type`'s Lean constant, registering it twice and leaving the port's wrapper `RefinedC.Typing.frac_ptr` transparent to instance search where upstream declares both opaque; the map corrected, `opaque-set.py` red on a wrapper mapped to its `_type` alone) |
| `Typeclasses Opaque null` | opaque | 685 | identical: `RefinedC.Typing.null`; a `def`; in the `typeclass_instances` database's opaque set (`RefinedC/Typing/Opacity.lean`, the generated table of upstream's set, W7-ltac checkpoint 11) |


## Source: padded.v

| Coq item | kind | line | status / Lean counterpart |
|---|---|---|---|
| `padded` | Definition | 8 | identical: `RefinedC.Typing.padded` (counterpart dictionary) |
| `padded_le` | Instance | 49 | identical: `RefinedC.Typing.padded_le` (counterpart dictionary; registered `@[li_proper padded]` for `f_equiv'`'s instance search, checkpoint 39) |
| `padded_proper` | Instance | 51 | identical: `RefinedC.Typing.padded_proper` (counterpart dictionary; registered `@[li_proper padded]` for `f_equiv'`'s instance search, checkpoint 39) |
| `loc_in_bounds_padded` | Instance | 54 | identical: `RefinedC.Typing.loc_in_bounds_padded` (counterpart dictionary); cost 0 (`priority := 1001 - 0`) |
| `learn_align_padded` | Instance | 59 | identical: `RefinedC.Typing.learn_align_padded` (counterpart dictionary); cost 0 (`priority := 1001 - 0`) |
| `simpl_padded_hyp_eq_layout` | Lemma | 63 | identical: `RefinedC.Typing.simpl_padded_hyp_eq_layout` (counterpart dictionary); since checkpoint 23 with upstream's class premise `TCFastDone (ly1.ly_size = ly2.ly_size)` (stdpp `tactics.v:77`, a counterpart in `RefinedC/Lithium/base.lean` as `TCExists` is; W5 took the equation as an explicit hypothesis) |
| `simpl_padded_hyp_eq_layout_inst` | Definition | 67 | identical: `RefinedC.Typing.simpl_padded_hyp_eq_layout_inst`; cost 1 (`priority := 1001 - 1`) (`with 0%N` as `(some 0)`; the `TCFastDone` class premise) |
| `simpl_padded_goal_eq_layout` | Lemma | 70 | identical: `RefinedC.Typing.simpl_padded_goal_eq_layout` (counterpart dictionary) |
| `simpl_padded_goal_eq_layout_inst` | Definition | 82 | identical: `RefinedC.Typing.simpl_padded_goal_eq_layout_inst`; cost 0 (`priority := 1001 - 0`) (`with 0%N` as `(some 0)`) |
| `type_place_padded` | Lemma | 89 | identical: `RefinedC.Typing.type_place_padded` (counterpart dictionary) |
| `type_place_padded_inst` | Definition | 99 | identical: `RefinedC.Typing.type_place_padded_inst`; cost 50 (`priority := 1001 - 50`) (`| 50`, below `type_place_id_inst`'s cost 20 as upstream's comment intends; probed with `#synth` at checkpoint 23: `TypedPlace [] l β (padded ty lyty ly)` resolves to `type_place_id_inst`) |
| `subsume_padded_uninit` | Lemma | 104 | identical: `RefinedC.Typing.subsume_padded_uninit` (counterpart dictionary) |
| `subsume_padded_uninit_inst` | Definition | 119 | identical: `RefinedC.Typing.subsume_padded_uninit_inst`; cost 0 (`priority := 1001 - 0`) |
| `subsume_uninit_padded` | Lemma | 122 | identical: `RefinedC.Typing.subsume_uninit_padded` (counterpart dictionary) |
| `subsume_uninit_padded_inst` | Definition | 134 | identical: `RefinedC.Typing.subsume_uninit_padded_inst`; cost 0 (`priority := 1001 - 0`) |
| `type_place_padded_uninit_struct` | Lemma | 137 | identical: `RefinedC.Typing.type_place_padded_uninit_struct` (counterpart dictionary) |
| `type_place_padded_uninit_struct_inst` | Definition | 147 | identical: `RefinedC.Typing.type_place_padded_uninit_struct_inst`; cost 0 (`priority := 1001 - 0`) |
| `padded_focus` | Lemma | 150 | identical: `RefinedC.Typing.padded_focus` (counterpart dictionary) |
| `padded_mono` | Lemma | 156 | identical: `RefinedC.Typing.padded_mono` (counterpart dictionary) |
| `padded_mono_inst` | Definition | 165 | identical: `RefinedC.Typing.padded_mono_inst`; cost 0 (`priority := 1001 - 0`) |
| `split_padded` | Lemma | 168 | identical: `RefinedC.Typing.split_padded` (counterpart dictionary) |
| `type_add_padded` | Lemma | 191 | identical: `RefinedC.Typing.type_add_padded` (counterpart dictionary) |
| `type_add_padded_inst` | Definition | 209 | identical: `RefinedC.Typing.type_add_padded_inst`; cost 0 (`priority := 1001 - 0`) |
| `annot_to_uninit_padded` | Lemma | 213 | identical: `RefinedC.Typing.annot_to_uninit_padded` (counterpart dictionary) |
| `annot_to_uninit_padded_inst` | Definition | 224 | identical: `RefinedC.Typing.annot_to_uninit_padded_inst`; cost 0 (`priority := 1001 - 0`) |
| `padded< ty , lyty , ly >` | notation | 228 | not-mirrored: `only printing` sugar (`printing_sugar`), the search does not consult it |
| `Typeclasses Opaque padded` | opaque | 231 | identical: `RefinedC.Typing.padded`; a `def`; in the `typeclass_instances` database's opaque set (`RefinedC/Typing/Opacity.lean`, the generated table of upstream's set, W7-ltac checkpoint 11) |


## Source: programs.v

Modules: `ProgramJudgements`, `Places`, `PointerPlaces`, `AggregatePlaces`, `ProgramContext`, `ProgramModal`, `ProgramSubsumption`,
`ProgramControl`, `ProgramSimplify`, `ProgramRules`, `ControlTyping`, `HeapTyping`, `FunctionCall`, `CallSyntax` (the known layout miss).
Notes: `Arguments typed_annot_expr/typed_annot_stmt/typed_macro_expr : simpl never` decorate those rows; `Arguments typed_stmt`/
`typed_val_expr` scopes, `learnable_data`/`learnalign_learn` implicitness and `W.to_expr : simpl nomatch` are elaboration artefacts.
The `Existing Instance *_inst | n` priorities belong to the `*_inst` rows (open with Lithium's `[instance …]`).

| Coq item | kind | line | status / Lean counterpart |
|---|---|---|---|
| `Learnable` | Class | 10 | identical: `RefinedC.Typing.Learnable` (counterpart dictionary) |
| `Learnable.learnable_data` | field | 10 | identical: `RefinedC.Typing.Learnable.learnable_data` (counterpart dictionary) |
| `Learnable.learnable_learn` | field | 10 | identical: `RefinedC.Typing.Learnable.learnable_learn` (counterpart dictionary) |
| `LearnAlignment` | Class | 15 | identical: `RefinedC.Typing.LearnAlignment` (counterpart dictionary) |
| `LearnAlignment.learnalign_learn` | field | 15 | identical: `RefinedC.Typing.LearnAlignment.learnalign_learn` (counterpart dictionary) |
| `SimpleSubsumePlace` | Class | 22 | identical: `RefinedC.Typing.SimpleSubsumePlace` (counterpart dictionary) |
| `SimpleSubsumePlace.simple_subsume_place` | field | 22 | identical: `RefinedC.Typing.SimpleSubsumePlace.simple_subsume_place` (counterpart dictionary) |
| `SimpleSubsumeVal` | Class | 27 | identical: `RefinedC.Typing.SimpleSubsumeVal` (counterpart dictionary) |
| `SimpleSubsumeVal.simple_subsume_val` | field | 27 | identical: `RefinedC.Typing.SimpleSubsumeVal.simple_subsume_val` (counterpart dictionary) |
| `copy_as` | Definition | 35 | identical: `RefinedC.Typing.copy_as` (counterpart dictionary) |
| `CopyAs` | Class | 37 | identical: `RefinedC.Typing.CopyAs`; the `iProp_to_Prop` wrapper class (`RefinedC.Lithium.IPropToProp`), hint mode all inputs |
| `CopyAs.copy_as_proof` | field | 37 | identical: `RefinedC.Typing.CopyAs.copy_as_proof` |
| `typed_annot_expr` | Definition | 41 | identical: `RefinedC.Typing.typed_annot_expr` (counterpart dictionary) |
| `TypedAnnotExpr` | Class | 43 | identical: `RefinedC.Typing.TypedAnnotExpr`; the `iProp_to_Prop` wrapper class (`RefinedC.Lithium.IPropToProp`), hint mode all inputs |
| `TypedAnnotExpr.typed_annot_expr_proof` | field | 43 | identical: `RefinedC.Typing.TypedAnnotExpr.typed_annot_expr_proof` |
| `typed_annot_stmt` | Definition | 46 | identical: `RefinedC.Typing.typed_annot_stmt` (counterpart dictionary) |
| `TypedAnnotStmt` | Class | 48 | identical: `RefinedC.Typing.TypedAnnotStmt`; the `iProp_to_Prop` wrapper class (`RefinedC.Lithium.IPropToProp`), hint mode all inputs |
| `TypedAnnotStmt.typed_annot_stmt_proof` | field | 48 | identical: `RefinedC.Typing.TypedAnnotStmt.typed_annot_stmt_proof` |
| `typed_if` | Definition | 51 | identical: `RefinedC.Typing.typed_if` (counterpart dictionary) |
| `TypedIf` | Class | 62 | identical: `RefinedC.Typing.TypedIf`; the `iProp_to_Prop` wrapper class (`RefinedC.Lithium.IPropToProp`), hint mode all inputs |
| `TypedIf.typed_if_proof` | field | 62 | identical: `RefinedC.Typing.TypedIf.typed_if_proof` |
| `typed_stmt_post_cond` | Definition | 66 | identical: `RefinedC.Iris.typed_stmt_post_cond` (counterpart dictionary) |
| `typed_stmt` | Definition | 68 | identical: `RefinedC.Iris.typed_stmt` (counterpart dictionary) |
| `typed_block` | Definition | 72 | identical: `RefinedC.Typing.typed_block` (counterpart dictionary) |
| `typed_switch` | Definition | 75 | identical: `RefinedC.Typing.typed_switch` (counterpart dictionary) |
| `TypedSwitch` | Class | 81 | identical: `RefinedC.Typing.TypedSwitch`; the `iProp_to_Prop` wrapper class (`RefinedC.Lithium.IPropToProp`), hint mode all inputs |
| `TypedSwitch.typed_switch_proof` | field | 81 | identical: `RefinedC.Typing.TypedSwitch.typed_switch_proof` |
| `typed_assert` | Definition | 84 | identical: `RefinedC.Typing.typed_assert` (counterpart dictionary) |
| `TypedAssert` | Class | 92 | identical: `RefinedC.Typing.TypedAssert`; the `iProp_to_Prop` wrapper class (`RefinedC.Lithium.IPropToProp`), hint mode all inputs |
| `TypedAssert.typed_assert_proof` | field | 92 | identical: `RefinedC.Typing.TypedAssert.typed_assert_proof` |
| `typed_val_expr` | Definition | 96 | identical: `RefinedC.Iris.typed_val_expr` (counterpart dictionary) |
| `typed_value` | Definition | 100 | identical: `RefinedC.Iris.typed_value` (counterpart dictionary) |
| `TypedValue` | Class | 102 | identical: `RefinedC.Typing.TypedValue`; the `iProp_to_Prop` wrapper class (`RefinedC.Lithium.IPropToProp`), hint mode all inputs |
| `TypedValue.typed_value_proof` | field | 102 | identical: `RefinedC.Typing.TypedValue.typed_value_proof` |
| `typed_bin_op` | Definition | 105 | identical: `RefinedC.Typing.typed_bin_op` (counterpart dictionary) |
| `TypedBinOp` | Class | 108 | identical: `RefinedC.Typing.TypedBinOp`; the `iProp_to_Prop` wrapper class (`RefinedC.Lithium.IPropToProp`), hint mode all inputs |
| `TypedBinOp.typed_bin_op_proof` | field | 108 | identical: `RefinedC.Typing.TypedBinOp.typed_bin_op_proof` |
| `typed_un_op` | Definition | 111 | identical: `RefinedC.Typing.typed_un_op` (counterpart dictionary) |
| `TypedUnOp` | Class | 114 | identical: `RefinedC.Typing.TypedUnOp`; the `iProp_to_Prop` wrapper class (`RefinedC.Lithium.IPropToProp`), hint mode all inputs |
| `TypedUnOp.typed_un_op_proof` | field | 114 | identical: `RefinedC.Typing.TypedUnOp.typed_un_op_proof` |
| `typed_call` | Definition | 117 | identical: `RefinedC.Typing.typed_call` (counterpart dictionary) |
| `TypedCall` | Class | 119 | identical: `RefinedC.Typing.TypedCall`; the `iProp_to_Prop` wrapper class (`RefinedC.Lithium.IPropToProp`), hint mode all inputs |
| `TypedCall.typed_call_proof` | field | 119 | identical: `RefinedC.Typing.TypedCall.typed_call_proof` |
| `typed_copy_alloc_id` | Definition | 122 | identical: `RefinedC.Typing.typed_copy_alloc_id` (counterpart dictionary) |
| `TypedCopyAllocId` | Class | 125 | identical: `RefinedC.Typing.TypedCopyAllocId`; the `iProp_to_Prop` wrapper class (`RefinedC.Lithium.IPropToProp`), hint mode all inputs |
| `TypedCopyAllocId.typed_copy_alloc_id_proof` | field | 125 | identical: `RefinedC.Typing.TypedCopyAllocId.typed_copy_alloc_id_proof` |
| `typed_cas` | Definition | 128 | identical: `RefinedC.Typing.typed_cas` (counterpart dictionary) |
| `TypedCas` | Class | 130 | identical: `RefinedC.Typing.TypedCas`; the `iProp_to_Prop` wrapper class (`RefinedC.Lithium.IPropToProp`), hint mode all inputs |
| `TypedCas.typed_cas_proof` | field | 130 | identical: `RefinedC.Typing.TypedCas.typed_cas_proof` |
| `typed_macro_expr` | Definition | 136 | identical: `RefinedC.Typing.typed_macro_expr` (counterpart dictionary) |
| `TypedMacroExpr` | Class | 138 | identical: `RefinedC.Typing.TypedMacroExpr`; the `iProp_to_Prop` wrapper class (`RefinedC.Lithium.IPropToProp`), hint mode all inputs |
| `TypedMacroExpr.typed_macro_expr_proof` | field | 138 | identical: `RefinedC.Typing.TypedMacroExpr.typed_macro_expr_proof` |
| `typed_write` | Definition | 146 | identical: `RefinedC.Typing.typed_write` (counterpart dictionary) |
| `typed_read` | Definition | 157 | identical: `RefinedC.Typing.typed_read` (counterpart dictionary) |
| `typed_addr_of` | Definition | 165 | identical: `RefinedC.Typing.typed_addr_of` (counterpart dictionary) |
| `typed_read_end` | Definition | 174 | identical: `RefinedC.Typing.typed_read_end` (counterpart dictionary) |
| `TypedReadEnd` | Class | 180 | identical: `RefinedC.Typing.TypedReadEnd`; the `iProp_to_Prop` wrapper class (`RefinedC.Lithium.IPropToProp`), hint mode all inputs |
| `TypedReadEnd.typed_read_end_proof` | field | 180 | identical: `RefinedC.Typing.TypedReadEnd.typed_read_end_proof` |
| `typed_write_end` | Definition | 186 | identical: `RefinedC.Typing.typed_write_end` (counterpart dictionary) |
| `TypedWriteEnd` | Class | 189 | identical: `RefinedC.Typing.TypedWriteEnd`; the `iProp_to_Prop` wrapper class (`RefinedC.Lithium.IPropToProp`), hint mode all inputs |
| `TypedWriteEnd.typed_write_end_proof` | field | 189 | identical: `RefinedC.Typing.TypedWriteEnd.typed_write_end_proof` |
| `typed_addr_of_end` | Definition | 194 | identical: `RefinedC.Typing.typed_addr_of_end` (counterpart dictionary) |
| `TypedAddrOfEnd` | Class | 196 | identical: `RefinedC.Typing.TypedAddrOfEnd`; the `iProp_to_Prop` wrapper class (`RefinedC.Lithium.IPropToProp`), hint mode all inputs |
| `TypedAddrOfEnd.typed_addr_of_end_proof` | field | 196 | identical: `RefinedC.Typing.TypedAddrOfEnd.typed_addr_of_end_proof` |
| `place_ectx_item` | Inductive | 204 | identical: `RefinedC.Typing.place_ectx_item` (counterpart dictionary; in `ProgramJudgements.lean` since checkpoint 26, beside the other judgements as programs.v holds it) |
| `place_ectx_item.DerefPCtx` | constructor | 204 | identical: `RefinedC.Typing.place_ectx_item.DerefPCtx` (counterpart dictionary) |
| `place_ectx_item.GetMemberPCtx` | constructor | 204 | identical: `RefinedC.Typing.place_ectx_item.GetMemberPCtx` (counterpart dictionary) |
| `place_ectx_item.GetMemberUnionPCtx` | constructor | 204 | identical: `RefinedC.Typing.place_ectx_item.GetMemberUnionPCtx` (counterpart dictionary) |
| `place_ectx_item.AnnotExprPCtx` | constructor | 204 | identical: `RefinedC.Typing.place_ectx_item.AnnotExprPCtx` (counterpart dictionary) |
| `place_ectx_item.BinOpPCtx` | constructor | 204 | identical: `RefinedC.Typing.place_ectx_item.BinOpPCtx` (counterpart dictionary) |
| `place_ectx_item.UnOpPCtx` | constructor | 204 | identical: `RefinedC.Typing.place_ectx_item.UnOpPCtx` (counterpart dictionary) |
| `place_item_to_wp` | Definition | 217 | identical: `RefinedC.Typing.place_item_to_wp` (counterpart dictionary; in `ProgramJudgements.lean` since checkpoint 26, beside the other judgements as programs.v holds it) |
| `place_to_wp` | Definition | 227 | identical: `RefinedC.Typing.place_to_wp` (counterpart dictionary; in `ProgramJudgements.lean` since checkpoint 26, beside the other judgements as programs.v holds it) |
| `place_to_wp_app` | Lemma | 228 | identical: `RefinedC.Typing.place_to_wp_app` (counterpart dictionary) |
| `place_item_to_wp_mono` | Lemma | 231 | identical: `RefinedC.Typing.place_item_to_wp_mono` (counterpart dictionary) |
| `place_to_wp_mono` | Lemma | 242 | identical: `RefinedC.Typing.place_to_wp_mono` (counterpart dictionary) |
| `place_to_wp_fupd` | Lemma | 251 | identical: `RefinedC.Typing.place_to_wp_fupd` (counterpart dictionary) |
| `find_place_ctx` | Fixpoint | 257 | identical: `RefinedC.Typing.find_place_ctx`; over `RefinedC.Iris.W.expr` with `W.to_expr` (the on-demand port of `caesium/tactics.v`'s `W` module, checkpoint 8); the option bind `T' ← …; Some …` is `>>=` (the dictionary) |
| `IntoPlaceCtx` | Class | 278 | identical: `RefinedC.Typing.IntoPlaceCtx`; its instances come from `solve_into_place_ctx` over `find_place_ctx`, as upstream's, invoked by hand (the hint-extern row); the W5 `into_place_*` stand-ins are retired (checkpoint 8) |
| `IntoPlaceCtx.into_place_ctx` | field | 278 | identical: `RefinedC.Typing.IntoPlaceCtx.into_place_ctx` |
| `find_place_ctx_correct` | Lemma | 283 | identical: `RefinedC.Typing.find_place_ctx_correct`; upstream's `wp_bind` steps are `W.ectx_item_correct` through a private helper |
| `typed_place` | Definition | 324 | identical: `RefinedC.Typing.typed_place` (counterpart dictionary; in `ProgramJudgements.lean` since checkpoint 26, beside the other judgements as programs.v holds it) |
| `TypedPlace` | Class | 327 | identical: `RefinedC.Typing.TypedPlace`; the `iProp_to_Prop` wrapper class (`RefinedC.Lithium.IPropToProp`), hint mode all inputs; in `ProgramJudgements.lean` since checkpoint 26 with the other classes |
| `TypedPlace.typed_place_proof` | field | 327 | identical: `RefinedC.Typing.TypedPlace.typed_place_proof` |
| `solve_into_place_ctx` | Ltac | 332 | identical: `RefinedC.Typing.solve_into_place_ctx`; an `elab` tactic with upstream's control flow step by step: reflect `e` by `W.of_expr`, `change` the goal to `IntoPlaceCtx (W.to_expr e') T` (Lean's checked `change` for upstream's `change_no_check`; `W.to_expr` is structural since checkpoint 13 and reduces definitionally), `refine (find_place_ctx_correct _ _ _)`, then upstream's `rewrite/=/W.to_expr/=; done` on the context equation through the counterparts (`liSimplTac`, `liRewrite (.unfoldSlash #[W.to_expr, W.to_expr_list, W.to_expr_fields])` (all members of Lean's mutual encoder, including call arguments and aggregate fields), `liSimplTac`, `done`), which instantiates `T` with the continuation `W.to_expr`-free and β-reduced as upstream's — the Ltac worker's checkpoint 39, milestone 4's O4.2c: until then the equation was closed by `rfl`, whose unification instantiated `T` with `find_place_ctx`'s body spelling, `W.to_expr (…)` unreduced, the goal the `typed_val_expr` arm then failed to recognise on `t07_arrays`'s `permute` (the tactics specification's 3.37, the probe pair 7.30); invoked by hand (the hint-extern row) |
| `simplify_hyp_place_eq` | Lemma | 369 | identical: `RefinedC.Typing.simplify_hyp_place_eq` (counterpart dictionary) |
| `simplify_goal_place_eq` | Lemma | 373 | identical: `RefinedC.Typing.simplify_goal_place_eq` (counterpart dictionary) |
| `simplify_hyp_val_eq` | Lemma | 377 | identical: `RefinedC.Typing.simplify_hyp_val_eq` (counterpart dictionary) |
| `simplify_goal_val_eq` | Lemma | 381 | identical: `RefinedC.Typing.simplify_goal_val_eq` (counterpart dictionary) |
| `typed_place_subsume'` | Lemma | 385 | identical: `RefinedC.Typing.typed_place_subsume'` (counterpart dictionary) |
| `typed_place_subsume` | Lemma | 391 | identical: `RefinedC.Typing.typed_place_subsume` (counterpart dictionary) |
| `typed_val_expr_wand` | Lemma | 399 | identical: `RefinedC.Typing.typed_val_expr_wand` (counterpart dictionary) |
| `typed_if_wand` | Lemma | 409 | identical: `RefinedC.Typing.typed_if_wand` (counterpart dictionary) |
| `typed_bin_op_wand` | Lemma | 427 | identical: `RefinedC.Typing.typed_bin_op_wand` (counterpart dictionary) |
| `typed_un_op_wand` | Lemma | 437 | identical: `RefinedC.Typing.typed_un_op_wand` (counterpart dictionary) |
| `type_val_expr_mono_strong` | Lemma | 445 | identical: `RefinedC.Typing.type_val_expr_mono_strong` (counterpart dictionary) |
| `typed_read_end_mono_strong` | Lemma | 459 | identical: `RefinedC.Typing.typed_read_end_mono_strong` (counterpart dictionary) |
| `typed_read_end_wand` | Lemma | 475 | identical: `RefinedC.Typing.typed_read_end_wand` (counterpart dictionary) |
| `fupd_typed_read_end` | Lemma | 487 | identical: `RefinedC.Typing.fupd_typed_read_end` (counterpart dictionary) |
| `elim_modal_fupd_typed_read_end` | Instance | 494 | not-mirrored: a proof-mode `ElimModal`/`ElimAcc` registration consulted by `iMod` in the theories' proofs, which are not mirrored (the port's typing lemmas are proved on iris-lean's laws directly); no ported Ltac step asks `ElimModal` on these judgements (the dictionary's `liModal` goes through the `li_modal` laws, the Lithium instances of `definitions.lean` serve `‖M‖`); the closure condition: a ported step that does (checkpoint 35, the fidelity review's F7) FINDING (the breadth survey's batch 3, `[AGENT 2026-10-30]`, `docs/2026-10-30_breadth-survey-batch-3.md`): upstream's manual proofs consult it too — `linux/pkvm/spinlock.c`'s `spinlock_proof.v` runs `iInv "Hinv" as ">Inv"` on `typed_read_end`/`typed_write_end` goals (`:220`, `:251`, `:266`, `:293`), which the `ElimAcc` instances make possible; the port opens the invariant with `inv_acc` under `typed_read_end_mono_strong`/`typed_write_end_mono_strong` instead (a Lean proof of the identical statement, the port's own route in `AtomicBool.lean`), so the discrepancy is observable in a manual proof's script and unobservable in its theorem; the row's "consulted by the theories' proofs alone" is withdrawn |
| `is_except_0_typed_read_end` | Instance | 502 | identical: `RefinedC.Typing.is_except_0_typed_read_end` (counterpart dictionary); cost 0 (`priority := 1001 - 0`) |
| `elim_modal_fupd_typed_read_end_atomic` | Instance | 505 | not-mirrored: a proof-mode `ElimModal`/`ElimAcc` registration consulted by `iMod` in the theories' proofs, which are not mirrored (the port's typing lemmas are proved on iris-lean's laws directly); no ported Ltac step asks `ElimModal` on these judgements (the dictionary's `liModal` goes through the `li_modal` laws, the Lithium instances of `definitions.lean` serve `‖M‖`); the closure condition: a ported step that does (checkpoint 35, the fidelity review's F7) FINDING (the breadth survey's batch 3, `[AGENT 2026-10-30]`, `docs/2026-10-30_breadth-survey-batch-3.md`): upstream's manual proofs consult it too — `linux/pkvm/spinlock.c`'s `spinlock_proof.v` runs `iInv "Hinv" as ">Inv"` on `typed_read_end`/`typed_write_end` goals (`:220`, `:251`, `:266`, `:293`), which the `ElimAcc` instances make possible; the port opens the invariant with `inv_acc` under `typed_read_end_mono_strong`/`typed_write_end_mono_strong` instead (a Lean proof of the identical statement, the port's own route in `AtomicBool.lean`), so the discrepancy is observable in a manual proof's script and unobservable in its theorem; the row's "consulted by the theories' proofs alone" is withdrawn |
| `elim_acc_typed_read_end_atomic` | Instance | 519 | not-mirrored: a proof-mode `ElimModal`/`ElimAcc` registration consulted by `iMod` in the theories' proofs, which are not mirrored (the port's typing lemmas are proved on iris-lean's laws directly); no ported Ltac step asks `ElimModal` on these judgements (the dictionary's `liModal` goes through the `li_modal` laws, the Lithium instances of `definitions.lean` serve `‖M‖`); the closure condition: a ported step that does (checkpoint 35, the fidelity review's F7) FINDING (the breadth survey's batch 3, `[AGENT 2026-10-30]`, `docs/2026-10-30_breadth-survey-batch-3.md`): upstream's manual proofs consult it too — `linux/pkvm/spinlock.c`'s `spinlock_proof.v` runs `iInv "Hinv" as ">Inv"` on `typed_read_end`/`typed_write_end` goals (`:220`, `:251`, `:266`, `:293`), which the `ElimAcc` instances make possible; the port opens the invariant with `inv_acc` under `typed_read_end_mono_strong`/`typed_write_end_mono_strong` instead (a Lean proof of the identical statement, the port's own route in `AtomicBool.lean`), so the discrepancy is observable in a manual proof's script and unobservable in its theorem; the row's "consulted by the theories' proofs alone" is withdrawn |
| `typed_write_end_mono_strong` | Lemma | 533 | identical: `RefinedC.Typing.typed_write_end_mono_strong` (counterpart dictionary) |
| `typed_write_end_wand` | Lemma | 548 | identical: `RefinedC.Typing.typed_write_end_wand` (counterpart dictionary) |
| `fupd_typed_write_end` | Lemma | 559 | identical: `RefinedC.Typing.fupd_typed_write_end` (counterpart dictionary) |
| `elim_modal_fupd_typed_write_end` | Instance | 566 | not-mirrored: a proof-mode `ElimModal`/`ElimAcc` registration consulted by `iMod` in the theories' proofs, which are not mirrored (the port's typing lemmas are proved on iris-lean's laws directly); no ported Ltac step asks `ElimModal` on these judgements (the dictionary's `liModal` goes through the `li_modal` laws, the Lithium instances of `definitions.lean` serve `‖M‖`); the closure condition: a ported step that does (checkpoint 35, the fidelity review's F7) FINDING (the breadth survey's batch 3, `[AGENT 2026-10-30]`, `docs/2026-10-30_breadth-survey-batch-3.md`): upstream's manual proofs consult it too — `linux/pkvm/spinlock.c`'s `spinlock_proof.v` runs `iInv "Hinv" as ">Inv"` on `typed_read_end`/`typed_write_end` goals (`:220`, `:251`, `:266`, `:293`), which the `ElimAcc` instances make possible; the port opens the invariant with `inv_acc` under `typed_read_end_mono_strong`/`typed_write_end_mono_strong` instead (a Lean proof of the identical statement, the port's own route in `AtomicBool.lean`), so the discrepancy is observable in a manual proof's script and unobservable in its theorem; the row's "consulted by the theories' proofs alone" is withdrawn |
| `is_except_0_typed_write_end` | Instance | 574 | identical: `RefinedC.Typing.is_except_0_typed_write_end` (counterpart dictionary); cost 0 (`priority := 1001 - 0`) |
| `elim_modal_fupd_typed_write_end_atomic` | Instance | 577 | not-mirrored: a proof-mode `ElimModal`/`ElimAcc` registration consulted by `iMod` in the theories' proofs, which are not mirrored (the port's typing lemmas are proved on iris-lean's laws directly); no ported Ltac step asks `ElimModal` on these judgements (the dictionary's `liModal` goes through the `li_modal` laws, the Lithium instances of `definitions.lean` serve `‖M‖`); the closure condition: a ported step that does (checkpoint 35, the fidelity review's F7) FINDING (the breadth survey's batch 3, `[AGENT 2026-10-30]`, `docs/2026-10-30_breadth-survey-batch-3.md`): upstream's manual proofs consult it too — `linux/pkvm/spinlock.c`'s `spinlock_proof.v` runs `iInv "Hinv" as ">Inv"` on `typed_read_end`/`typed_write_end` goals (`:220`, `:251`, `:266`, `:293`), which the `ElimAcc` instances make possible; the port opens the invariant with `inv_acc` under `typed_read_end_mono_strong`/`typed_write_end_mono_strong` instead (a Lean proof of the identical statement, the port's own route in `AtomicBool.lean`), so the discrepancy is observable in a manual proof's script and unobservable in its theorem; the row's "consulted by the theories' proofs alone" is withdrawn |
| `elim_acc_typed_write_end_atomic` | Instance | 591 | not-mirrored: a proof-mode `ElimModal`/`ElimAcc` registration consulted by `iMod` in the theories' proofs, which are not mirrored (the port's typing lemmas are proved on iris-lean's laws directly); no ported Ltac step asks `ElimModal` on these judgements (the dictionary's `liModal` goes through the `li_modal` laws, the Lithium instances of `definitions.lean` serve `‖M‖`); the closure condition: a ported step that does (checkpoint 35, the fidelity review's F7) FINDING (the breadth survey's batch 3, `[AGENT 2026-10-30]`, `docs/2026-10-30_breadth-survey-batch-3.md`): upstream's manual proofs consult it too — `linux/pkvm/spinlock.c`'s `spinlock_proof.v` runs `iInv "Hinv" as ">Inv"` on `typed_read_end`/`typed_write_end` goals (`:220`, `:251`, `:266`, `:293`), which the `ElimAcc` instances make possible; the port opens the invariant with `inv_acc` under `typed_read_end_mono_strong`/`typed_write_end_mono_strong` instead (a Lean proof of the identical statement, the port's own route in `AtomicBool.lean`), so the discrepancy is observable in a manual proof's script and unobservable in its theorem; the row's "consulted by the theories' proofs alone" is withdrawn |
| `FindLoc` | Definition | 607 | identical: `RefinedC.Typing.FindLoc` (counterpart dictionary) |
| `FindVal` | Definition | 609 | identical: `RefinedC.Typing.FindVal` (counterpart dictionary) |
| `FindValP` | Definition | 611 | identical: `RefinedC.Typing.FindValP` (counterpart dictionary) |
| `FindValOrLoc` | Definition | 613 | identical: `RefinedC.Typing.FindValOrLoc` (counterpart dictionary) |
| `FindLocInBounds` | Definition | 615 | identical: `RefinedC.Typing.FindLocInBounds` (counterpart dictionary) |
| `FindAllocAlive` | Definition | 617 | identical: `RefinedC.Typing.FindAllocAlive` (counterpart dictionary) |
| `generate_i2p_instance_to_tc_hook` | Ltac | 622 | identical: `RefinedC.Typing.generate_i2p_instance_to_tc_hook_override` registered on `generate_i2p_instance_to_tc_hook_ref` by `initialize` (`ProgramJudgements.lean`; upstream's `::=`): the seventeen `lazymatch` arms mapping a judgement, applied to all its arguments but the continuations, to its class at the same arguments, each at the `lazymatch`'s exact arity, `fail "unknown judgement"` otherwise (the place contexts, `typed_place` and `TypedPlace` moved from `Places.lean` into `ProgramJudgements.lean` for it, beside the other judgements and classes as programs.v holds them: an initializer runs only in the modules importing its own, and `Places.lean` registers `type_place_id_inst` itself); the 318 registrations of the typing modules go through the elaborator since checkpoint 26 (the run-8 dispatch's item 1), `def x := [instance …]` with `attribute [instance 1001 − cost] x` as upstream's `Definition x := [instance …]` with `Global Existing Instance x \| cost`, upstream's `with n%N` as `with n`, its applied arguments (`[instance c n1 n2 (EqOp)]`) in the port's spelling with `(GF := GF)` naming the section's functor (the host needs it to resolve the `TypeG` instance of an applied lemma; the bare identifier form takes the lemma's own binders) |
| `find_in_context_type_loc_id` | Lemma | 647 | identical: `RefinedC.Typing.find_in_context_type_loc_id` (counterpart dictionary) |
| `find_in_context_type_loc_id_inst` | Definition | 651 | identical: `RefinedC.Typing.find_in_context_type_loc_id_inst`; `[instance find_in_context_type_loc_id with FICSyntactic]` through the port's `[instance …]` elaborator (its statement evaluated and its premises ordered as upstream's attribute does; the hand-written expansion `⟨fun T => i2p (… T)⟩` until checkpoint 26), cost 1 (`priority := 1001 - 1`) |
| `find_in_context_type_val_id` | Lemma | 655 | identical: `RefinedC.Typing.find_in_context_type_val_id` (counterpart dictionary) |
| `find_in_context_type_val_id_inst` | Definition | 659 | identical: `RefinedC.Typing.find_in_context_type_val_id_inst`; `[instance find_in_context_type_val_id with FICSyntactic]` through the port's `[instance …]` elaborator (its statement evaluated and its premises ordered as upstream's attribute does; the hand-written expansion `⟨fun T => i2p (… T)⟩` until checkpoint 26), cost 1 (`priority := 1001 - 1`) |
| `find_in_context_type_val_P_id` | Lemma | 663 | identical: `RefinedC.Typing.find_in_context_type_val_P_id` (counterpart dictionary) |
| `find_in_context_type_val_P_id_inst` | Definition | 667 | identical: `RefinedC.Typing.find_in_context_type_val_P_id_inst`; `[instance find_in_context_type_val_P_id with FICSyntactic]` through the port's `[instance …]` elaborator (its statement evaluated and its premises ordered as upstream's attribute does; the hand-written expansion `⟨fun T => i2p (… T)⟩` until checkpoint 26), cost 1 (`priority := 1001 - 1`) |
| `find_in_context_type_val_P_loc_id` | Lemma | 671 | identical: `RefinedC.Typing.find_in_context_type_val_P_loc_id` (counterpart dictionary) |
| `find_in_context_type_val_P_loc_id_inst` | Definition | 675 | identical: `RefinedC.Typing.find_in_context_type_val_P_loc_id_inst`; `[instance find_in_context_type_val_P_loc_id with FICSyntactic]` through the port's `[instance …]` elaborator (its statement evaluated and its premises ordered as upstream's attribute does; the hand-written expansion `⟨fun T => i2p (… T)⟩` until checkpoint 26), cost 10 (`priority := 1001 - 10`) |
| `find_in_context_type_val_or_loc_P_id_val` | Lemma | 679 | identical: `RefinedC.Typing.find_in_context_type_val_or_loc_P_id_val` (counterpart dictionary) |
| `find_in_context_type_val_or_loc_P_id_val_inst` | Definition | 683 | identical: `RefinedC.Typing.find_in_context_type_val_or_loc_P_id_val_inst`; `[instance find_in_context_type_val_or_loc_P_id_val with FICSyntactic]` through the port's `[instance …]` elaborator (its statement evaluated and its premises ordered as upstream's attribute does; the hand-written expansion `⟨fun T => i2p (… T)⟩` until checkpoint 26), cost 1 (`priority := 1001 - 1`) |
| `find_in_context_type_val_or_loc_P_val_loc` | Lemma | 687 | identical: `RefinedC.Typing.find_in_context_type_val_or_loc_P_val_loc` (counterpart dictionary) |
| `find_in_context_type_val_or_loc_P_val_loc_inst` | Definition | 691 | identical: `RefinedC.Typing.find_in_context_type_val_or_loc_P_val_loc_inst`; `[instance find_in_context_type_val_or_loc_P_val_loc with FICSyntactic]` through the port's `[instance …]` elaborator (its statement evaluated and its premises ordered as upstream's attribute does; the hand-written expansion `⟨fun T => i2p (… T)⟩` until checkpoint 26), cost 10 (`priority := 1001 - 10`) |
| `find_in_context_type_val_or_loc_P_id_loc` | Lemma | 695 | identical: `RefinedC.Typing.find_in_context_type_val_or_loc_P_id_loc` (counterpart dictionary) |
| `find_in_context_type_val_or_loc_P_id_loc_inst` | Definition | 699 | identical: `RefinedC.Typing.find_in_context_type_val_or_loc_P_id_loc_inst`; `[instance find_in_context_type_val_or_loc_P_id_loc with FICSyntactic]` through the port's `[instance …]` elaborator (its statement evaluated and its premises ordered as upstream's attribute does; the hand-written expansion `⟨fun T => i2p (… T)⟩` until checkpoint 26), cost 20 (`priority := 1001 - 20`) |
| `find_in_context_loc_in_bounds` | Lemma | 703 | identical: `RefinedC.Typing.find_in_context_loc_in_bounds` (counterpart dictionary) |
| `find_in_context_loc_in_bounds_inst` | Definition | 707 | identical: `RefinedC.Typing.find_in_context_loc_in_bounds_inst`; `[instance find_in_context_loc_in_bounds with FICSyntactic]` through the port's `[instance …]` elaborator (its statement evaluated and its premises ordered as upstream's attribute does; the hand-written expansion `⟨fun T => i2p (… T)⟩` until checkpoint 26), cost 1 (`priority := 1001 - 1`) |
| `find_in_context_loc_in_bounds_loc` | Lemma | 711 | identical: `RefinedC.Typing.find_in_context_loc_in_bounds_loc` (counterpart dictionary) |
| `find_in_context_loc_in_bounds_loc_inst` | Definition | 715 | identical: `RefinedC.Typing.find_in_context_loc_in_bounds_loc_inst`; `[instance find_in_context_loc_in_bounds_loc with FICSyntactic]` through the port's `[instance …]` elaborator (its statement evaluated and its premises ordered as upstream's attribute does; the hand-written expansion `⟨fun T => i2p (… T)⟩` until checkpoint 26), cost 10 (`priority := 1001 - 10`) |
| `find_in_context_alloc_alive_global` | Lemma | 719 | identical: `RefinedC.Typing.find_in_context_alloc_alive_global` (counterpart dictionary) |
| `find_in_context_alloc_alive_global_inst` | Definition | 723 | identical: `RefinedC.Typing.find_in_context_alloc_alive_global_inst`; `[instance find_in_context_alloc_alive_global with FICSyntactic]` through the port's `[instance …]` elaborator (its statement evaluated and its premises ordered as upstream's attribute does; the hand-written expansion `⟨fun T => i2p (… T)⟩` until checkpoint 26), cost 1 (`priority := 1001 - 1`) |
| `find_in_context_alloc_alive_loc` | Lemma | 727 | identical: `RefinedC.Typing.find_in_context_alloc_alive_loc` (counterpart dictionary) |
| `find_in_context_alloc_alive_loc_inst` | Definition | 731 | identical: `RefinedC.Typing.find_in_context_alloc_alive_loc_inst`; `[instance find_in_context_alloc_alive_loc with FICSyntactic]` through the port's `[instance …]` elaborator (its statement evaluated and its premises ordered as upstream's attribute does; the hand-written expansion `⟨fun T => i2p (… T)⟩` until checkpoint 26), cost 10 (`priority := 1001 - 10`) |
| `related_to_loc` | Instance | 735 | identical: `RefinedC.Typing.related_to_loc`; cost 100 (`priority := 1001 - 100`) (counterpart dictionary) |
| `related_to_val` | Instance | 737 | identical: `RefinedC.Typing.related_to_val`; cost 100 (`priority := 1001 - 100`) (counterpart dictionary) |
| `related_to_loc_in_bounds` | Instance | 739 | identical: `RefinedC.Typing.related_to_loc_in_bounds`; cost 100 (`priority := 1001 - 100`) (counterpart dictionary) |
| `related_to_alloc_alive` | Instance | 741 | identical: `RefinedC.Typing.related_to_alloc_alive`; cost 100 (`priority := 1001 - 100`) (counterpart dictionary) |
| `learnalignment_none` | Instance | 744 | identical: `RefinedC.Typing.learnalignment_none`; cost 1000 (`priority := 1001 - 1000`) (counterpart dictionary) |
| `subsume_loc_in_bounds` | Lemma | 747 | identical: `RefinedC.Typing.subsume_loc_in_bounds` (counterpart dictionary) |
| `subsume_loc_in_bounds_inst` | Definition | 756 | identical: `RefinedC.Typing.subsume_loc_in_bounds_inst`; `[instance subsume_loc_in_bounds]` through the port's `[instance …]` elaborator (its statement evaluated and its premises ordered as upstream's attribute does; the hand-written expansion `⟨fun T => i2p (… T)⟩` until checkpoint 26), cost 10 (`priority := 1001 - 10`) |
| `subsume_loc_in_bounds_evar` | Lemma | 759 | identical: `RefinedC.Typing.subsume_loc_in_bounds_evar` (counterpart dictionary) |
| `subsume_loc_in_bounds_evar_inst` | Definition | 769 | identical: `RefinedC.Typing.subsume_loc_in_bounds_evar_inst`; `[instance subsume_loc_in_bounds_evar]` through the port's `[instance …]` elaborator (its statement evaluated and its premises ordered as upstream's attribute does; the hand-written expansion `⟨fun T => i2p (… T)⟩` until checkpoint 26), cost 20 (`priority := 1001 - 20`) |
| `subsume_alloc_alive_global` | Lemma | 772 | identical: `RefinedC.Typing.subsume_alloc_alive_global` (counterpart dictionary) |
| `subsume_alloc_alive_global_inst` | Definition | 776 | identical: `RefinedC.Typing.subsume_alloc_alive_global_inst`; `[instance subsume_alloc_alive_global]` through the port's `[instance …]` elaborator (its statement evaluated and its premises ordered as upstream's attribute does; the hand-written expansion `⟨fun T => i2p (… T)⟩` until checkpoint 26); cost 0 (`priority := 1001 - 0`) |
| `subsume_alloc_alive` | Lemma | 779 | identical: `RefinedC.Typing.subsume_alloc_alive` (counterpart dictionary) |
| `subsume_alloc_alive_inst` | Definition | 784 | identical: `RefinedC.Typing.subsume_alloc_alive_inst`; `[instance subsume_alloc_alive]` through the port's `[instance …]` elaborator (its statement evaluated and its premises ordered as upstream's attribute does; the hand-written expansion `⟨fun T => i2p (… T)⟩` until checkpoint 26), cost 5 (`priority := 1001 - 5`) |
| `subsume_alloc_alive_type_alive` | Lemma | 787 | identical: `RefinedC.Typing.subsume_alloc_alive_type_alive` (the `CheckOwnInContext` premise restored; checkpoint 6) (counterpart dictionary) |
| `subsume_alloc_alive_type_alive_inst` | Definition | 791 | identical: `RefinedC.Typing.subsume_alloc_alive_type_alive_inst`; `[instance subsume_alloc_alive_type_alive]` through the port's `[instance …]` elaborator (its statement evaluated and its premises ordered as upstream's attribute does; the hand-written expansion `⟨fun T => i2p (… T)⟩` until checkpoint 26), cost 10 (`priority := 1001 - 10`) |
| `simplify_goal_type_alive` | Lemma | 794 | identical: `RefinedC.Typing.simplify_goal_type_alive` (counterpart dictionary) |
| `simplify_goal_type_alive_inst` | Definition | 801 | identical: `RefinedC.Typing.simplify_goal_type_alive_inst`; `[instance simplify_goal_type_alive with 0%N]` through the port's `[instance …]` elaborator (its statement evaluated and its premises ordered as upstream's attribute does; the hand-written expansion `⟨fun T => i2p (… T)⟩` until checkpoint 26); cost 2 (`priority := 1001 - 2`) |
| `subsume_loc_in_bounds_leq` | Lemma | 804 | identical: `RefinedC.Typing.subsume_loc_in_bounds_leq` (counterpart dictionary) |
| `subsume_loc_in_bounds_leq_inst` | Definition | 808 | identical: `RefinedC.Typing.subsume_loc_in_bounds_leq_inst`; `[instance subsume_loc_in_bounds_leq]` through the port's `[instance …]` elaborator (its statement evaluated and its premises ordered as upstream's attribute does; the hand-written expansion `⟨fun T => i2p (… T)⟩` until checkpoint 26), cost 10 (`priority := 1001 - 10`) |
| `subsume_loc_in_bounds_leq_evar` | Lemma | 811 | identical: `RefinedC.Typing.subsume_loc_in_bounds_leq_evar` (counterpart dictionary) |
| `subsume_loc_in_bounds_leq_evar_inst` | Definition | 815 | identical: `RefinedC.Typing.subsume_loc_in_bounds_leq_evar_inst`; `[instance subsume_loc_in_bounds_leq_evar]` through the port's `[instance …]` elaborator (its statement evaluated and its premises ordered as upstream's attribute does; the hand-written expansion `⟨fun T => i2p (… T)⟩` until checkpoint 26), cost 20 (`priority := 1001 - 20`) |
| `apply_subsume_place_true` | Lemma | 818 | identical: `RefinedC.Typing.apply_subsume_place_true` (counterpart dictionary) |
| `apply_subsume_place` | Lemma | 827 | identical: `RefinedC.Typing.apply_subsume_place` (counterpart dictionary) |
| `simplify_place_refine_l` | Lemma | 836 | identical: `RefinedC.Typing.simplify_place_refine_l` (counterpart dictionary); stated on `x @ r` since checkpoint 7 (the run-1 review\'s finding 3) |
| `simplify_place_refine_l_inst` | Definition | 841 | identical: `RefinedC.Typing.simplify_place_refine_l_inst`; `[instance simplify_place_refine_l with 0%N]` through the port's `[instance …]` elaborator (its statement evaluated and its premises ordered as upstream's attribute does; the hand-written expansion `⟨fun T => i2p (… T)⟩` until checkpoint 26); cost 0 (`priority := 1001 - 0`) |
| `simplify_val_refine_l` | Lemma | 844 | identical: `RefinedC.Typing.simplify_val_refine_l` (counterpart dictionary); stated on `x @ r` since checkpoint 7 (the run-1 review\'s finding 3) |
| `simplify_val_refine_l_inst` | Definition | 849 | identical: `RefinedC.Typing.simplify_val_refine_l_inst`; `[instance simplify_val_refine_l with 0%N]` through the port's `[instance …]` elaborator (its statement evaluated and its premises ordered as upstream's attribute does; the hand-written expansion `⟨fun T => i2p (… T)⟩` until checkpoint 26); cost 0 (`priority := 1001 - 0`) |
| `simplify_goal_place_refine_r` | Lemma | 854 | identical: `RefinedC.Typing.simplify_goal_place_refine_r` (counterpart dictionary); stated on `x @ r` since checkpoint 7 (the run-1 review\'s finding 3) |
| `simplify_goal_place_refine_r_inst` | Definition | 857 | identical: `RefinedC.Typing.simplify_goal_place_refine_r_inst`; `[instance simplify_goal_place_refine_r with 10%N]` through the port's `[instance …]` elaborator (upstream's `with 10%N`: the hand-written registration had carried `(some 0)` — a divergence the conversion of checkpoint 26 removed; the row had said `0%N`) (its statement evaluated and its premises ordered as upstream's attribute does; the hand-written expansion `⟨fun T => i2p (… T)⟩` until checkpoint 26); cost 0 (`priority := 1001 - 0`) |
| `simplify_goal_val_refine_r` | Lemma | 860 | identical: `RefinedC.Typing.simplify_goal_val_refine_r` (counterpart dictionary); stated on `x @ r` since checkpoint 7 (the run-1 review\'s finding 3) |
| `simplify_goal_val_refine_r_inst` | Definition | 863 | identical: `RefinedC.Typing.simplify_goal_val_refine_r_inst`; `[instance simplify_goal_val_refine_r with 10%N]` through the port's `[instance …]` elaborator (upstream's `with 10%N`: the hand-written registration had carried `(some 0)` — a divergence the conversion of checkpoint 26 removed; the row had said `0%N`) (its statement evaluated and its premises ordered as upstream's attribute does; the hand-written expansion `⟨fun T => i2p (… T)⟩` until checkpoint 26); cost 0 (`priority := 1001 - 0`) |
| `simplify_goal_NULL_loc_in_bounds` | Lemma | 867 | identical: `RefinedC.Typing.simplify_goal_NULL_loc_in_bounds` (counterpart dictionary) |
| `simplify_goal_NULL_loc_in_bounds_inst` | Definition | 871 | identical: `RefinedC.Typing.simplify_goal_NULL_loc_in_bounds_inst`; `[instance simplify_goal_NULL_loc_in_bounds with 0%N]` through the port's `[instance …]` elaborator (its statement evaluated and its premises ordered as upstream's attribute does; the hand-written expansion `⟨fun T => i2p (… T)⟩` until checkpoint 26); cost 2 (`priority := 1001 - 2`) |
| `simple_subsume_place_id` | Instance | 874 | identical: `RefinedC.Typing.simple_subsume_place_id`; cost 1 (`priority := 1001 - 1`) (counterpart dictionary) |
| `simple_subsume_val_id` | Instance | 876 | identical: `RefinedC.Typing.simple_subsume_val_id`; cost 1 (`priority := 1001 - 1`) (counterpart dictionary) |
| `simple_subsume_place_refinement_id` | Instance | 878 | identical: `RefinedC.Typing.simple_subsume_place_refinement_id` (counterpart dictionary); stated on `x @ r` since checkpoint 7 (the run-1 review\'s finding 3); cost 100 (`priority := 1001 - 100`) |
| `simple_subsume_val_refinement_id` | Instance | 881 | identical: `RefinedC.Typing.simple_subsume_val_refinement_id` (counterpart dictionary); stated on `x @ r` since checkpoint 7 (the run-1 review\'s finding 3); cost 100 (`priority := 1001 - 100`) |
| `simple_subsume_place_rty_to_ty_l` | Instance | 885 | identical: `RefinedC.Typing.simple_subsume_place_rty_to_ty_l` (counterpart dictionary); stated on `x @ r` since checkpoint 7 (the run-1 review\'s finding 3); cost 1 (`priority := 1001 - 1`) |
| `simple_subsume_place_rty_to_ty_r` | Instance | 891 | identical: `RefinedC.Typing.simple_subsume_place_rty_to_ty_r` (counterpart dictionary); stated on `x @ r` since checkpoint 7 (the run-1 review\'s finding 3); cost 1 (`priority := 1001 - 1`) |
| `simple_subsume_place_to_subsume` | Lemma | 895 | identical: `RefinedC.Typing.simple_subsume_place_to_subsume` (counterpart dictionary) |
| `simple_subsume_place_to_subsume_inst` | Definition | 899 | identical: `RefinedC.Typing.simple_subsume_place_to_subsume_inst`; `[instance simple_subsume_place_to_subsume]` through the port's `[instance …]` elaborator (its statement evaluated and its premises ordered as upstream's attribute does; the hand-written expansion `⟨fun T => i2p (… T)⟩` until checkpoint 26); cost 2 (`priority := 1001 - 2`) |
| `simple_subsume_val_to_subsume` | Lemma | 902 | identical: `RefinedC.Typing.simple_subsume_val_to_subsume` (counterpart dictionary) |
| `simple_subsume_val_to_subsume_inst` | Definition | 905 | identical: `RefinedC.Typing.simple_subsume_val_to_subsume_inst`; `[instance simple_subsume_val_to_subsume]` through the port's `[instance …]` elaborator (its statement evaluated and its premises ordered as upstream's attribute does; the hand-written expansion `⟨fun T => i2p (… T)⟩` until checkpoint 26); cost 2 (`priority := 1001 - 2`) |
| `subsume_place_own_ex` | Lemma | 908 | identical: `RefinedC.Typing.subsume_place_own_ex` (counterpart dictionary) |
| `subsume_place_own_ex_inst` | Definition | 914 | identical: `RefinedC.Typing.subsume_place_own_ex_inst`; a `Definition` (no `Existing Instance`), applied by the `Hint Extern` of line 1614 (registered, `subsume_place_own_ex_hint`) |
| `subsume_place_ty_ex` | Lemma | 916 | identical: `RefinedC.Typing.subsume_place_ty_ex` (counterpart dictionary) |
| `subsume_place_ty_ex_inst` | Definition | 922 | identical: `RefinedC.Typing.subsume_place_ty_ex_inst`; a `Definition` (no `Existing Instance`), applied by the `Hint Extern` of line 1617 (registered, `subsume_place_ty_ex_hint`) |
| `subtype_var` | Lemma | 924 | identical: `RefinedC.Typing.subtype_var` (counterpart dictionary) |
| `subtype_var_inst` | Definition | 929 | identical: `RefinedC.Typing.subtype_var_inst`; a `Definition` (no `Existing Instance`), applied by the `Hint Extern` of line 1611 (open) |
| `typed_binop_simplify` | Lemma | 931 | identical: `RefinedC.Typing.typed_binop_simplify` (the `SimplifyHyp`/`TCOneIsSome` premises as class premises, the ranking `let` as upstream writes it; checkpoint 6) (counterpart dictionary) |
| `typed_binop_simplify_inst` | Definition | 949 | identical: `RefinedC.Typing.typed_binop_simplify_inst`; `[instance typed_binop_simplify]` through the port's `[instance …]` elaborator (its statement evaluated and its premises ordered as upstream's attribute does; the hand-written expansion `⟨fun T => i2p (… T)⟩` until checkpoint 26), cost 1000 (`priority := 1001 - 1000`) |
| `typed_binop_comma` | Lemma | 952 | identical: `RefinedC.Typing.typed_binop_comma` (counterpart dictionary) |
| `typed_binop_comma_inst` | Definition | 960 | identical: `RefinedC.Typing.typed_binop_comma_inst`; `[instance typed_binop_comma]` through the port's `[instance …]` elaborator (its statement evaluated and its premises ordered as upstream's attribute does; the hand-written expansion `⟨fun T => i2p (… T)⟩` until checkpoint 26); cost 0 (`priority := 1001 - 0`) |
| `typed_unop_simplify` | Lemma | 963 | identical: `RefinedC.Typing.typed_unop_simplify` (the `SimplifyHyp` premise as a class premise; checkpoint 6) (counterpart dictionary) |
| `typed_unop_simplify_inst` | Definition | 969 | identical: `RefinedC.Typing.typed_unop_simplify_inst`; `[instance typed_unop_simplify]` through the port's `[instance …]` elaborator (its statement evaluated and its premises ordered as upstream's attribute does; the hand-written expansion `⟨fun T => i2p (… T)⟩` until checkpoint 26), cost 1000 (`priority := 1001 - 1000`) |
| `typed_copy_alloc_id_simplify` | Lemma | 972 | identical: `RefinedC.Typing.typed_copy_alloc_id_simplify` (as `typed_binop_simplify`; checkpoint 6) (counterpart dictionary) |
| `typed_copy_alloc_id_simplify_inst` | Definition | 990 | identical: `RefinedC.Typing.typed_copy_alloc_id_simplify_inst`; `[instance typed_copy_alloc_id_simplify]` through the port's `[instance …]` elaborator (its statement evaluated and its premises ordered as upstream's attribute does; the hand-written expansion `⟨fun T => i2p (… T)⟩` until checkpoint 26), cost 1000 (`priority := 1001 - 1000`) |
| `typed_cas_simplify` | Lemma | 993 | identical: `RefinedC.Typing.typed_cas_simplify` (as `typed_binop_simplify`, with `TCOneIsSome3` and the `let min`; checkpoint 6) (counterpart dictionary) |
| `typed_cas_simplify_inst` | Definition | 1014 | identical: `RefinedC.Typing.typed_cas_simplify_inst`; `[instance typed_cas_simplify]` through the port's `[instance …]` elaborator (its statement evaluated and its premises ordered as upstream's attribute does; the hand-written expansion `⟨fun T => i2p (… T)⟩` until checkpoint 26), cost 1000 (`priority := 1001 - 1000`) |
| `typed_annot_stmt_simplify` | Lemma | 1017 | identical: `RefinedC.Typing.typed_annot_stmt_simplify` (the `SimplifyHyp` premise as a class premise; checkpoint 6) (counterpart dictionary) |
| `typed_annot_stmt_simplify_inst` | Definition | 1026 | identical: `RefinedC.Typing.typed_annot_stmt_simplify_inst`; `[instance typed_annot_stmt_simplify]` through the port's `[instance …]` elaborator (its statement evaluated and its premises ordered as upstream's attribute does; the hand-written expansion `⟨fun T => i2p (… T)⟩` until checkpoint 26), cost 1000 (`priority := 1001 - 1000`) |
| `typed_annot_expr_simplify` | Lemma | 1029 | identical: `RefinedC.Typing.typed_annot_expr_simplify` (the `SimplifyHyp` premise as a class premise; checkpoint 6) (counterpart dictionary) |
| `typed_annot_expr_simplify_inst` | Definition | 1038 | identical: `RefinedC.Typing.typed_annot_expr_simplify_inst`; `[instance typed_annot_expr_simplify]` through the port's `[instance …]` elaborator (its statement evaluated and its premises ordered as upstream's attribute does; the hand-written expansion `⟨fun T => i2p (… T)⟩` until checkpoint 26), cost 1000 (`priority := 1001 - 1000`) |
| `typed_if_simplify` | Lemma | 1041 | identical: `RefinedC.Typing.typed_if_simplify` (the `SimplifyHyp` premise as a class premise; checkpoint 6) (counterpart dictionary) |
| `typed_if_simplify_inst` | Definition | 1049 | identical: `RefinedC.Typing.typed_if_simplify_inst`; `[instance typed_if_simplify]` through the port's `[instance …]` elaborator (its statement evaluated and its premises ordered as upstream's attribute does; the hand-written expansion `⟨fun T => i2p (… T)⟩` until checkpoint 26), cost 1000 (`priority := 1001 - 1000`) |
| `typed_assert_simplify` | Lemma | 1052 | identical: `RefinedC.Typing.typed_assert_simplify` (the `SimplifyHyp` premise as a class premise; checkpoint 6) (counterpart dictionary) |
| `typed_assert_simplify_inst` | Definition | 1060 | identical: `RefinedC.Typing.typed_assert_simplify_inst`; `[instance typed_assert_simplify]` through the port's `[instance …]` elaborator (its statement evaluated and its premises ordered as upstream's attribute does; the hand-written expansion `⟨fun T => i2p (… T)⟩` until checkpoint 26), cost 1000 (`priority := 1001 - 1000`) |
| `elim_modal_li_fupd_wps` | Instance | 1064 | identical: `RefinedC.Typing.elim_modal_li_fupd_wps` (`ProgramSimplify.lean`; the Ltac stream's checkpoint 39, O4.1b) — `‖={⊤}=‖ P` is `|={⊤}=> P` by `lm_fupd`'s definition, so the instance is iris-lean's `elimModal_fupd_fupd` over `fupd_stmt` (`inferInstanceAs`); until 39 not-mirrored by use |
| `elim_modal_bupd_typed_stmt` | Instance | 1068 | identical: `RefinedC.Typing.elim_modal_bupd_typed_stmt` (`ProgramSimplify.lean`; checkpoint 39, O4.1b: the manual proof of `sl_init` runs `iMod alloc_lock_token as (γ) "?"` on the block goal `typed_stmt …` — until 39 not-mirrored by use, and iris-lean's `imod` reported `… is not a modality`) — `typed_stmt` a wand into `WPs`, the elimination iris-lean's `elim_modal_wand` over `elim_modal_bupd_wps` (`RefinedC/Iris/StmtRules.lean`, lifting.v:1030, ported with it); tested (`AutomationTests`: the step on `init_int`'s block goal, the lock id and its token in the context) |
| `elim_modal_fupd_typed_stmt` | Instance | 1075 | identical: `RefinedC.Typing.elim_modal_fupd_typed_stmt` (`ProgramSimplify.lean`; checkpoint 39, O4.1b), `elim_modal_wand` over `elim_modal_fupd_wps` |
| `type_goto` | Lemma | 1082 | identical: `RefinedC.Iris.type_goto` (counterpart dictionary) |
| `type_goto_precond` | Lemma | 1091 | identical: `RefinedC.Typing.type_goto_precond` (counterpart dictionary) |
| `type_assign` | Lemma | 1099 | identical: `RefinedC.Typing.type_assign` (counterpart dictionary) |
| `type_if` | Lemma | 1112 | identical: `RefinedC.Typing.type_if` (counterpart dictionary) |
| `type_switch` | Lemma | 1129 | identical: `RefinedC.Typing.type_switch` (counterpart dictionary) |
| `type_assert` | Lemma | 1150 | identical: `RefinedC.Typing.type_assert` (counterpart dictionary) |
| `type_exprs` | Lemma | 1166 | identical: `RefinedC.Typing.type_exprs` (counterpart dictionary) |
| `type_skips` | Lemma | 1175 | identical: `RefinedC.Typing.type_skips` (counterpart dictionary) |
| `type_skips'` | Lemma | 1181 | identical: `RefinedC.Typing.type_skips'` (counterpart dictionary) |
| `type_annot_stmt` | Lemma | 1185 | identical: `RefinedC.Typing.type_annot_stmt` (counterpart dictionary) |
| `type_annot_stmt_assert` | Lemma | 1195 | identical: `RefinedC.Typing.type_annot_stmt_assert` (counterpart dictionary) |
| `typed_block_rec` | Lemma | 1200 | identical: `RefinedC.Typing.typed_block_rec` (counterpart dictionary) |
| `type_val_context` | Lemma | 1214 | identical: `RefinedC.Typing.type_val_context` (counterpart dictionary); stated as upstream's, over `find_in_context (FindVal v) T`, since checkpoint 30 (the engine's run-16 finding 3: the statement had the existential unfolded, and `init_int_test` went down the existential's path) |
| `type_val_context_inst` | Definition | 1221 | identical: `RefinedC.Typing.type_val_context_inst`; `[instance type_val_context]` through the port's `[instance …]` elaborator (its statement evaluated and its premises ordered as upstream's attribute does; the hand-written expansion `⟨fun T => i2p (… T)⟩` until checkpoint 26), cost 100 (`priority := 1001 - 100`) |
| `type_val` | Lemma | 1224 | identical: `RefinedC.Iris.type_val` (counterpart dictionary) |
| `type_bin_op` | Lemma | 1233 | identical: `RefinedC.Typing.type_bin_op` (counterpart dictionary) |
| `type_un_op` | Lemma | 1243 | identical: `RefinedC.Typing.type_un_op` (counterpart dictionary) |
| `type_call_syn` | Lemma | 1252 | identical: `RefinedC.Typing.type_call_syn`; stated in upstream's syntax (`:-`, the binds, `iterate: … with [], []`) over `RefinedC.Lithium`'s `li` |
| `type_call` | Lemma | 1269 | identical: `RefinedC.Typing.type_call`; `[type_from_syntax type_call_syn]` is the statement with the syntax unfolded by cbv (`li.iterate` is `foldr`, `li.bind2`/`li.ret` identities), which is what the Lean lemma states; since checkpoint 6 it is `[type_from_syntax type_call_syn]` proved by `type_call_syn`, as upstream; the `typed_call_args` helper is a proof-local private name (the run-1 review's finding 9 closed) |
| `type_copy_alloc_id` | Lemma | 1272 | identical: `RefinedC.Typing.type_copy_alloc_id` (counterpart dictionary) |
| `type_cas` | Lemma | 1282 | identical: `RefinedC.Typing.type_cas` (counterpart dictionary) |
| `type_ife` | Lemma | 1293 | identical: `RefinedC.Typing.type_ife` (counterpart dictionary) |
| `type_logical_and` | Lemma | 1308 | identical: `RefinedC.Typing.type_logical_and` (counterpart dictionary) |
| `type_logical_or` | Lemma | 1324 | identical: `RefinedC.Typing.type_logical_or` (counterpart dictionary) |
| `type_skipe` | Lemma | 1340 | identical: `RefinedC.Typing.type_skipe` (counterpart dictionary) |
| `type_skipe'` | Lemma | 1350 | identical: `RefinedC.Typing.type_skipe'` (counterpart dictionary) |
| `type_annot_expr` | Lemma | 1358 | identical: `RefinedC.Typing.type_annot_expr` (counterpart dictionary) |
| `type_macro_expr` | Lemma | 1376 | identical: `RefinedC.Typing.type_macro_expr` (counterpart dictionary) |
| `type_use` | Lemma | 1381 | identical: `RefinedC.Typing.type_use` (counterpart dictionary) |
| `type_read` | Lemma | 1398 | identical: `RefinedC.Typing.type_read`; through `find_in_context (FindLoc l)` as upstream; the `IntoPlaceCtx e T'` premise is an instance-implicit binder (plumbing) |
| `type_read_copy` | Lemma | 1418 | identical: `RefinedC.Typing.type_read_copy` (the `CopyAs` premise as a class premise, the premise its certificate's `i2p_P`; checkpoint 6) (counterpart dictionary) |
| `type_read_copy_inst` | Definition | 1443 | identical: `RefinedC.Typing.type_read_copy_inst`; `[instance type_read_copy]` through the port's `[instance …]` elaborator (its statement evaluated and its premises ordered as upstream's attribute does; the hand-written expansion `⟨fun T => i2p (… T)⟩` until checkpoint 26), cost 10 (`priority := 1001 - 10`) |
| `type_write` | Lemma | 1446 | identical: `RefinedC.Typing.type_write`; through `find_in_context (FindLoc l)` as upstream; the premise as for `type_read` |
| `type_write_own_copy` | Lemma | 1465 | identical: `RefinedC.Typing.type_write_own_copy` (the `TCDone` premise as a class premise; stated in upstream's syntax; checkpoint 6; its `where` premises after `T` in upstream's order, `Copyable` then `TCDone`, since checkpoint 26 — the generated instance then takes them reversed as upstream's `Print` shows, `TCDone` first: the engine's one unexplained search of run 12, the run-8 dispatch's item 2) (counterpart dictionary) |
| `type_write_own_copy_inst` | Definition | 1484 | identical: `RefinedC.Typing.type_write_own_copy_inst`; `[instance type_write_own_copy]` through the port's `[instance …]` elaborator (its statement evaluated and its premises ordered as upstream's attribute does; the hand-written expansion `⟨fun T => i2p (… T)⟩` until checkpoint 26), cost 20 (`priority := 1001 - 20`) |
| `type_write_own_move` | Lemma | 1488 | identical: `RefinedC.Typing.type_write_own_move` (as `type_write_own_copy`; checkpoint 6) (counterpart dictionary) |
| `type_write_own_move_inst` | Definition | 1505 | identical: `RefinedC.Typing.type_write_own_move_inst`; `[instance type_write_own_move]` through the port's `[instance …]` elaborator (its statement evaluated and its premises ordered as upstream's attribute does; the hand-written expansion `⟨fun T => i2p (… T)⟩` until checkpoint 26), cost 70 (`priority := 1001 - 70`) |
| `type_addr_of_place` | Lemma | 1508 | identical: `RefinedC.Typing.type_addr_of_place` (counterpart dictionary) |
| `type_place_id` | Lemma | 1527 | identical: `RefinedC.Typing.type_place_id`; the identity continuation is an explicit lambda, matching ssreflect's `id` notation (`ssrfun.v:490`), so beta reduction exposes the refined value before protected unification |
| `type_place_id_inst` | Definition | 1533 | identical: `RefinedC.Typing.type_place_id_inst`; `[instance type_place_id]` through the port's `[instance …]` elaborator (its statement evaluated and its premises ordered as upstream's attribute does; the hand-written expansion `⟨fun T => i2p (… T)⟩` until checkpoint 26), cost 20 (`priority := 1001 - 20`) |
| `copy_as_id` | Lemma | 1536 | identical: `RefinedC.Typing.copy_as_id` (counterpart dictionary) |
| `copy_as_id_inst` | Definition | 1539 | identical: `RefinedC.Typing.copy_as_id_inst`; `[instance copy_as_id]` through the port's `[instance …]` elaborator (its statement evaluated and its premises ordered as upstream's attribute does; the hand-written expansion `⟨fun T => i2p (… T)⟩` until checkpoint 26), cost 1000 (`priority := 1001 - 1000`) |
| `copy_as_refinement` | Lemma | 1542 | identical: `RefinedC.Typing.copy_as_refinement` (the `∀ x, CopyAs …` premise as a class premise; checkpoint 6) (counterpart dictionary); stated on `x @ r` since checkpoint 7 |
| `copy_as_refinement_inst` | Definition | 1548 | identical: `RefinedC.Typing.copy_as_refinement_inst`; `[instance copy_as_refinement]` through the port's `[instance …]` elaborator (its statement evaluated and its premises ordered as upstream's attribute does; the hand-written expansion `⟨fun T => i2p (… T)⟩` until checkpoint 26); cost 1 (`priority := 1001 - 1`) |
| `subsume_share` | Lemma | 1552 | identical: `RefinedC.Typing.subsume_share` (counterpart dictionary) |
| `subsume_share_inst` | Definition | 1556 | identical: `RefinedC.Typing.subsume_share_inst`; `[instance subsume_share]` through the port's `[instance …]` elaborator (its statement evaluated and its premises ordered as upstream's attribute does; the hand-written expansion `⟨fun T => i2p (… T)⟩` until checkpoint 26), cost 200 (`priority := 1001 - 200`) |
| `annot_share` | Lemma | 1559 | identical: `RefinedC.Typing.annot_share` (counterpart dictionary) |
| `annot_share_inst` | Definition | 1566 | identical: `RefinedC.Typing.annot_share_inst`; `[instance annot_share]` through the port's `[instance …]` elaborator (its statement evaluated and its premises ordered as upstream's attribute does; the hand-written expansion `⟨fun T => i2p (… T)⟩` until checkpoint 26); cost 0 (`priority := 1001 - 0`) |
| `STOPPED` | Definition | 1569 | identical: `RefinedC.Typing.STOPPED` (counterpart dictionary) |
| `annot_stop` | Lemma | 1570 | identical: `RefinedC.Typing.annot_stop` (counterpart dictionary) |
| `annot_stop_inst` | Definition | 1574 | identical: `RefinedC.Typing.annot_stop_inst`; `[instance annot_stop]` through the port's `[instance …]` elaborator (its statement evaluated and its premises ordered as upstream's attribute does; the hand-written expansion `⟨fun T => i2p (… T)⟩` until checkpoint 26); cost 0 (`priority := 1001 - 0`) |
| `annot_unfold_once` | Lemma | 1577 | identical: `RefinedC.Typing.annot_unfold_once` (the `SimplifyHyp` premise as a class premise; `Some (Npos n)` as `some (n + 1)`; checkpoint 6) (counterpart dictionary) |
| `annot_unfold_once_inst` | Definition | 1584 | identical: `RefinedC.Typing.annot_unfold_once_inst`; `[instance annot_unfold_once]` through the port's `[instance …]` elaborator (its statement evaluated and its premises ordered as upstream's attribute does; the hand-written expansion `⟨fun T => i2p (… T)⟩` until checkpoint 26); cost 2 (`priority := 1001 - 2`) |
| `annot_learn` | Lemma | 1587 | identical: `RefinedC.Typing.annot_learn` (counterpart dictionary) |
| `annot_learn_inst` | Definition | 1595 | identical: `RefinedC.Typing.annot_learn_inst`; `[instance annot_learn]` through the port's `[instance …]` elaborator (its statement evaluated and its premises ordered as upstream's attribute does; the hand-written expansion `⟨fun T => i2p (… T)⟩` until checkpoint 26); cost 1 (`priority := 1001 - 1`) |
| `annot_learn_aligment` | Lemma | 1598 | identical: `RefinedC.Typing.annot_learn_aligment` (counterpart dictionary) |
| `annot_learn_aligment_inst` | Definition | 1606 | identical: `RefinedC.Typing.annot_learn_aligment_inst`; `[instance annot_learn_aligment]` through the port's `[instance …]` elaborator (its statement evaluated and its premises ordered as upstream's attribute does; the hand-written expansion `⟨fun T => i2p (… T)⟩` until checkpoint 26); cost 2 (`priority := 1001 - 2`) |
| `Hint Extern 0 (IntoPlaceCtx _ _) => solve_into_place_ctx` | hint-extern | 339 | identical: `RefinedC.Typing.into_place_ctx_hint`, `@[li_hint_extern 0 (IntoPlaceCtx _ _) : typeclass_instances, li_extern_single_success]` (`Places.lean`, the tactic `solve_into_place_ctx` as its body); the hand-invoked form (`haveI … := by solve_into_place_ctx`, the corpus's four sites) remains available; tested on `!{PtrOp} (Val (val_of_loc l))` (the engine's run-9 finding 2; the second project review's F3; checkpoint 23) |
| `Hint Mode Learnable + +` | hint-mode | 341 | identical: `RefinedC.Typing.Learnable` with `attribute [li_hint_mode + +]` (the mode table of `base.lean`, read by the search engine; upstream's arity — neither class takes the `typeG` instance; checked against upstream's `Print HintDb` by `scripts/reports/hint-modes.sh`; the Ltac worker's checkpoint 24) |
| `Hint Mode LearnAlignment + + + + -` | hint-mode | 342 | identical: `RefinedC.Typing.LearnAlignment` with `attribute [li_hint_mode + + + + -]` (`n : outParam (Option Nat)` as the `-`; checkpoint 24) |
| `Hint Mode CopyAs + + + + +` | hint-mode | 343 | identical: `RefinedC.Typing.CopyAs` with `attribute [li_hint_mode + + + + +]` (checkpoint 24) |
| `Hint Mode SimpleSubsumePlace + + + ! -` | hint-mode | 344 | identical: `RefinedC.Typing.SimpleSubsumePlace` with `attribute [li_hint_mode + + + ! -]` (`P : outParam (IProp GF)` as the `-`; the `!` on `ty2` is Coq's `ModeNoHeadEvar` — a known head, metavariables inside allowed — which the engine checks through `LiHintMode.allows`; the earlier row's "Lean has no `!` mode (an input that must hold no evars)" corrected: the second project review's F2, whose probe had the engine assign an unknown target where upstream is stuck; checkpoint 24) |
| `Hint Mode SimpleSubsumeVal + + ! ! -` | hint-mode | 345 | identical: `RefinedC.Typing.SimpleSubsumeVal` with `attribute [li_hint_mode + + ! ! -]` (the two `!` as above; checkpoint 24) |
| `Hint Mode (TypedIf … TypedMacroExpr, TypedReadEnd, TypedWriteEnd, TypedAddrOfEnd, TypedPlace, TypedAnnotExpr/Stmt: the 15 wrapper classes)` | hint-mode | 346 | identical: `RefinedC.Typing.TypedIf` and the others, all inputs, each with its `attribute [li_hint_mode + …]` of upstream's length (lines 346–359: `TypedIf` and `TypedAssert` 5, `TypedValue` 3, `TypedBinOp` 9, `TypedUnOp` and `TypedCall` 6, `TypedCopyAllocId` 7, `TypedReadEnd` 9, `TypedWriteEnd` 10, `TypedAddrOfEnd` 5, `TypedPlace` 6 in `ProgramJudgements.lean` (`TypedPlace` since checkpoint 26, with its judgement), `TypedAnnotExpr` 7, `TypedAnnotStmt` 6, `TypedMacroExpr` 4), every class at upstream's arity (checkpoint 24) |
| `Local Typeclasses Opaque typed_read_end / typed_write_end` | opaque | 493 | identical: `RefinedC.Typing.typed_read_end`; a `def` (and `typed_write_end`, line 565); in the `typeclass_instances` database's opaque set (`RefinedC/Typing/Opacity.lean`, the generated table of upstream's set, W7-ltac checkpoint 11) |
| `Typeclasses Opaque typed_read_end, typed_write_end` | opaque | 604 | identical: `RefinedC.Typing.typed_read_end`; `def`s; in the `typeclass_instances` database's opaque set (`RefinedC/Typing/Opacity.lean`, the generated table of upstream's set, W7-ltac checkpoint 11) |
| `Typeclasses Opaque FindLoc … FindAllocAlive` | opaque | 619 | identical: `RefinedC.Typing.FindLoc`; the six are `def`s; in the `typeclass_instances` database's opaque set (`RefinedC/Typing/Opacity.lean`, the generated table of upstream's set, W7-ltac checkpoint 11) |
| `Hint Extern 50 (Subsume (_ ◁ₗ{_} ?ty _) _ (λ _, _ ◁ₗ{_} ?ty2 _)) => subtype_var_inst` | hint-extern | 1611 | identical: `RefinedC.Typing.subtype_var_hint`, `@[li_hint_extern 50 (…) : typeclass_instances, li_extern_single_success]` (`ProgramSubsumption.lean`: the source's and the target's type functions the same term — upstream's `match ty with | ty2 =>` — and a local variable, upstream's `is_var`, then `class_apply subtype_var_inst`); tested on a variable function and on a constant one (checkpoint 23) |
| `Hint Extern 5 (Subsume (_ ◁ₗ{_} _) _ (λ _, _ ◁ₗ{_.1ₗ} _)) => subsume_place_own_ex_inst` | hint-extern | 1614 | identical: `RefinedC.Typing.subsume_place_own_ex_hint`, `@[li_hint_extern 5 (Subsume (RefinedType.ty_own _ _ _) _ (fun _ => RefinedType.ty_own _ (li_fst _) _)) : typeclass_instances]` with the tactic `liClassApply` of `subsume_place_own_ex_inst` (the engine's apply, the extern's pattern and cost in the port's extern table; the run-7 instance-at-cost form retired — W7-ltac checkpoint 11, the tables dispatch) — single-success by its upstream body (`class_apply`), for the engine's `Extern.singleSuccessExterns` (the Ltac worker's checkpoint 17); tagged `li_extern_single_success` (checkpoint 23) |
| `Hint Extern 5 (Subsume (_ ◁ₗ{_} _) _ (λ _, _ ◁ₗ{_} _.1ₗ)) => subsume_place_ty_ex_inst` | hint-extern | 1617 | identical: `RefinedC.Typing.subsume_place_ty_ex_hint`, `@[li_hint_extern 5 (Subsume (RefinedType.ty_own _ _ _) _ (fun _ => RefinedType.ty_own (li_fst _) _ _)) : typeclass_instances]` with the tactic `liClassApply` of `subsume_place_ty_ex_inst` (as the hint of line 1614; W7-ltac checkpoint 11) — single-success by its upstream body (`class_apply`), for the engine's `Extern.singleSuccessExterns` (the Ltac worker's checkpoint 17); tagged `li_extern_single_success` (checkpoint 23) |
| `Typeclasses Opaque typed_block` | opaque | 1621 | identical: `RefinedC.Typing.typed_block`; a `def`; in the `typeclass_instances` database's opaque set (`RefinedC/Typing/Opacity.lean`, the generated table of upstream's set, W7-ltac checkpoint 11) |


## Source: singleton.v

| Coq item | kind | line | status / Lean counterpart |
|---|---|---|---|
| `value` | Definition | 8 | identical: `RefinedC.Typing.value` (counterpart dictionary) |
| `value_simplify` | Lemma | 22 | identical: `RefinedC.Typing.value_simplify` (counterpart dictionary) |
| `value_simplify_inst` | Definition | 26 | identical: `RefinedC.Typing.value_simplify_inst`; `with 0%N` ↦ `(some 0)`; cost 0 (`priority := 1001 - 0`) |
| `value_subsume_goal` | Lemma | 29 | identical: `RefinedC.Typing.value_subsume_goal` (counterpart dictionary) |
| `value_subsume_goal_inst` | Definition | 37 | identical: `RefinedC.Typing.value_subsume_goal_inst`; cost 0 (`priority := 1001 - 0`) |
| `value_subsume_goal_loc` | Lemma | 40 | identical: `RefinedC.Typing.value_subsume_goal_loc` (counterpart dictionary) |
| `value_subsume_goal_loc_inst` | Definition | 51 | identical: `RefinedC.Typing.value_subsume_goal_loc_inst`; cost 0 (`priority := 1001 - 0`) |
| `value_subsume_own_ptrop` | Lemma | 54 | identical: `RefinedC.Typing.value_subsume_own_ptrop` (counterpart dictionary) |
| `value_subsume_own_ptrop_inst` | Definition | 61 | identical: `RefinedC.Typing.value_subsume_own_ptrop_inst`; cost 0 (`priority := 1001 - 0`) |
| `value_merge` | Lemma | 64 | identical: `RefinedC.Typing.value_merge` (counterpart dictionary) |
| `value_merge_inst` | Definition | 71 | identical: `RefinedC.Typing.value_merge_inst`; `with 50%N` ↦ `(some 50)`; cost 20 (`priority := 1001 - 20`) |
| `type_read_move` | Lemma | 74 | identical: `RefinedC.Typing.type_read_move` (counterpart dictionary); since checkpoint 18 with upstream's `TCDone` class premise |
| `type_read_move_inst` | Definition | 89 | identical: `RefinedC.Typing.type_read_move_inst`; cost 50 (`priority := 1001 - 50`) |
| `type_write_own` | Lemma | 94 | identical: `RefinedC.Typing.type_write_own` (counterpart dictionary); since checkpoint 18 in upstream's `:-` form with its `TCDone` premise (the `where` clause bound before the colon: the same term) |
| `type_write_own_inst` | Definition | 111 | identical: `RefinedC.Typing.type_write_own_inst`; cost 50 (`priority := 1001 - 50`) |
| `at_value` | Definition | 121 | identical: `RefinedC.Typing.at_value` (counterpart dictionary) |
| `at_value_simplify_hyp_val` | Lemma | 137 | identical: `RefinedC.Typing.at_value_simplify_hyp_val` (counterpart dictionary) |
| `at_value_simplify_hyp_val_inst` | Definition | 141 | identical: `RefinedC.Typing.at_value_simplify_hyp_val_inst`; `with 0%N` ↦ `(some 0)`; cost 0 (`priority := 1001 - 0`) |
| `at_value_simplify_goal_val` | Lemma | 144 | identical: `RefinedC.Typing.at_value_simplify_goal_val` (counterpart dictionary) |
| `at_value_simplify_goal_val_inst` | Definition | 148 | identical: `RefinedC.Typing.at_value_simplify_goal_val_inst`; `with 0%N` ↦ `(some 0)`; cost 0 (`priority := 1001 - 0`) |
| `at_value_simplify_hyp_loc` | Lemma | 151 | identical: `RefinedC.Typing.at_value_simplify_hyp_loc` (counterpart dictionary) |
| `at_value_simplify_hyp_loc_inst` | Definition | 155 | identical: `RefinedC.Typing.at_value_simplify_hyp_loc_inst`; `with 0%N` ↦ `(some 0)`; cost 0 (`priority := 1001 - 0`) |
| `at_value_simplify_goal_loc` | Lemma | 158 | identical: `RefinedC.Typing.at_value_simplify_goal_loc` (counterpart dictionary) |
| `at_value_simplify_goal_loc_inst` | Definition | 162 | identical: `RefinedC.Typing.at_value_simplify_goal_loc_inst`; `with 0%N` ↦ `(some 0)`; cost 0 (`priority := 1001 - 0`) |
| `place` | Definition | 172 | identical: `RefinedC.Typing.place` (counterpart dictionary) |
| `place_simplify` | Lemma | 180 | identical: `RefinedC.Typing.place_simplify` (counterpart dictionary) |
| `place_simplify_inst` | Definition | 184 | identical: `RefinedC.Typing.place_simplify_inst`; `with 0%N` ↦ `(some 0)`; cost 0 (`priority := 1001 - 0`) |
| `place_simplify_goal` | Lemma | 187 | identical: `RefinedC.Typing.place_simplify_goal` (counterpart dictionary) |
| `place_simplify_goal_inst` | Definition | 191 | identical: `RefinedC.Typing.place_simplify_goal_inst`; `with 0%N` ↦ `(some 0)`; cost 0 (`priority := 1001 - 0`) |
| `simplify_goal_ex_place` | Lemma | 194 | identical: `RefinedC.Typing.simplify_goal_ex_place` (counterpart dictionary); since checkpoint 18 in upstream's `:-` form |
| `simplify_goal_ex_place_inst` | Definition | 198 | identical: `RefinedC.Typing.simplify_goal_ex_place_inst`; a `@[reducible] def` as upstream's `Definition` without `Existing Instance` (applied by the `Hint Extern 99` registered below), `with 99%N` ↦ `(some 99)` |
| `type_addr_of_singleton` | Lemma | 200 | identical: `RefinedC.Typing.type_addr_of_singleton` (counterpart dictionary) |
| `type_addr_of_singleton_inst` | Definition | 204 | identical: `RefinedC.Typing.type_addr_of_singleton_inst`; cost 0 (`priority := 1001 - 0`) |
| `typed_place_simpl` | Lemma | 207 | identical: `RefinedC.Typing.typed_place_simpl` (counterpart dictionary); since checkpoint 18 with upstream's `SimplifyHyp (…) (={⊤}=) (Some n)` class premise applied in the statement (`(SH (…)).(i2p_P)` ↦ `(SH.simplify_hyp_proof (…)).i2p_P`, the modality `lm_fupd ⊤`); W5's explicit assertion and certificate before |
| `typed_place_simpl_inst` | Definition | 222 | identical: `RefinedC.Typing.typed_place_simpl_inst`; the `SimplifyHyp` premise instance-implicit; cost 1000 (`priority := 1001 - 1000`) |
| `typed_read_end_simpl` | Lemma | 225 | identical: `RefinedC.Typing.typed_read_end_simpl` (counterpart dictionary); since checkpoint 18 with upstream's `SimplifyHyp` class premise applied in the statement, as `typed_place_simpl` |
| `typed_read_end_simpl_inst` | Definition | 236 | identical: `RefinedC.Typing.typed_read_end_simpl_inst`; the `SimplifyHyp` premise instance-implicit; cost 1000 (`priority := 1001 - 1000`) |
| `typed_write_end_simpl` | Lemma | 239 | identical: `RefinedC.Typing.typed_write_end_simpl` (counterpart dictionary); since checkpoint 18 with upstream's `SimplifyHyp` class premise applied in the statement, as `typed_place_simpl` |
| `typed_write_end_simpl_inst` | Definition | 250 | identical: `RefinedC.Typing.typed_write_end_simpl_inst`; the `SimplifyHyp` premise instance-implicit; cost 1000 (`priority := 1001 - 1000`) |
| `Typeclasses Opaque value` | opaque | 114 | identical: `RefinedC.Typing.value`; a `def`; in the `typeclass_instances` database's opaque set (`RefinedC/Typing/Opacity.lean`, the generated table of upstream's set, W7-ltac checkpoint 11) |
| `value< ot , v >` | notation | 115 | not-mirrored: `only printing` sugar in the opt-in `printing_sugar` scope; nothing consults it; not ported (no value) |
| `Typeclasses Opaque at_value` | opaque | 166 | identical: `RefinedC.Typing.at_value`; a `def`; in the `typeclass_instances` database's opaque set (`RefinedC/Typing/Opacity.lean`, the generated table of upstream's set, W7-ltac checkpoint 11) |
| `at_value< v , ty >` | notation | 167 | not-mirrored: `only printing` sugar; not ported (no value) |
| `Typeclasses Opaque place` | opaque | 254 | identical: `RefinedC.Typing.place`; a `def`; in the `typeclass_instances` database's opaque set (`RefinedC/Typing/Opacity.lean`, the generated table of upstream's set, W7-ltac checkpoint 11) |
| `place< l >` | notation | 255 | not-mirrored: `only printing` sugar; not ported (no value) |
| `Hint Extern 99 (SimplifyGoal _ (_ ◁ₗ{_} _.1ₗ) _) => class_apply simplify_goal_ex_place_inst` | hint-extern | 257 | identical: `RefinedC.Typing.simplify_goal_ex_place_hint`, `@[li_hint_extern 99 (SimplifyGoal _ (RefinedType.ty_own (li_fst _) _ _) _) : typeclass_instances]` with the tactic `liClassApply` of `simplify_goal_ex_place_inst` (the engine's apply, the extern's pattern and cost in the port's extern table; the run-7 instance-at-cost form retired — W7-ltac checkpoint 11) — single-success by its upstream body (`class_apply`), for the engine's `Extern.singleSuccessExterns` (the Ltac worker's checkpoint 17); tagged `li_extern_single_success` (checkpoint 23) |

## Source: struct.v

| Coq item | kind | line | status / Lean counterpart |
|---|---|---|---|
| `is_struct_ot` | Definition | 10 | identical: `RefinedC.Typing.is_struct_ot` (counterpart dictionary) |
| `is_struct_ot_layout` | Lemma | 22 | identical: `RefinedC.Typing.is_struct_ot_layout` (counterpart dictionary) |
| `is_struct_ot_forall` | Lemma | 26 | identical: `RefinedC.Typing.is_struct_ot_forall` (counterpart dictionary) |
| `struct` | Definition | 54 | identical: `RefinedC.Typing.struct` (counterpart dictionary) |
| `struct_le` | Instance | 157 | identical: `RefinedC.Typing.struct_le` (counterpart dictionary; registered `@[li_proper struct]` for `f_equiv'`'s instance search, checkpoint 39) |
| `struct_proper` | Instance | 175 | identical: `RefinedC.Typing.struct_proper` (counterpart dictionary; registered `@[li_proper struct]` for `f_equiv'`'s instance search, checkpoint 39) |
| `struct_focus` | Lemma | 178 | identical: `RefinedC.Typing.struct_focus` (counterpart dictionary) |
| `struct_focus_val` | Lemma | 225 | identical: `RefinedC.Typing.struct_focus_val` (counterpart dictionary) |
| `struct_loc_in_bounds` | Instance | 248 | identical: `RefinedC.Typing.struct_loc_in_bounds` (counterpart dictionary); cost 0 (`priority := 1001 - 0`) |
| `struct_alloc_alive` | Instance | 253 | identical: `RefinedC.Typing.struct_alloc_alive`, with upstream's class premise `TCExists (fun ty => AllocAlive ty β P) tys` (stdpp's class, the counterpart in `RefinedC/Lithium/base.lean` since run 4's checkpoint 22; W5's explicit witness retired); cost 1 (`priority := 1001 - 1`); `synthInstance.checkSynthOrder` off on this declaration (the out-parameter `P` is determined through the counterpart's predicate position; the reason beside it, listed in `AGENTS.md`) |
| `struct_mono` | Lemma | 268 | identical: `RefinedC.Typing.struct_mono` (counterpart dictionary); since checkpoint 16 in upstream's `:-` form with its two `iterate:` loops |
| `struct_mono_inst` | Definition | 299 | identical: `RefinedC.Typing.struct_mono_inst`; cost 0 (`priority := 1001 - 0`) |
| `struct_mono_val` | Lemma | 302 | identical: `RefinedC.Typing.struct_mono_val` (counterpart dictionary); since checkpoint 16 in upstream's `:-` form (the W5 fold `introduce_struct_values` deleted) |
| `struct_mono_val_inst` | Definition | 334 | identical: `RefinedC.Typing.struct_mono_val_inst`; cost 0 (`priority := 1001 - 0`) |
| `type_place_struct` | Lemma | 337 | identical: `RefinedC.Typing.type_place_struct` (counterpart dictionary) |
| `type_place_struct_inst` | Definition | 357 | identical: `RefinedC.Typing.type_place_struct_inst`; cost 10 (`priority := 1001 - 10`) |
| `type_struct_init_syn` | Lemma | 363 | identical: `RefinedC.Typing.type_struct_init_syn`; since checkpoint 16 in upstream's `:-` form with its `iterate:` over `field_members` (the loop's `'(n, ly)` pattern binder is the pair `m` with its projections: binder plumbing); the W5 fold `typed_struct_fields` is a private proof device (its named-field equivalence bridges the proof) |
| `type_struct_init` | Lemma | 406 | identical: `RefinedC.Typing.type_struct_init`; `[type_from_syntax type_struct_init_syn]` since checkpoint 16 |
| `uninit_struct_equiv` | Lemma | 410 | identical: `RefinedC.Typing.uninit_struct_equiv` (counterpart dictionary); since checkpoint 16 upstream's `uninit <$> omap (λ '(n, ly), const ly <$> n) sl.(sl_members)` is spelled out (`filterMap`/`Option.map`/`map`), the W5 helper `uninit_field_types` a private proof device |
| `uninit_struct_simpl_hyp` | Lemma | 443 | identical: `RefinedC.Typing.uninit_struct_simpl_hyp` (counterpart dictionary); since checkpoint 16 upstream's `uninit <$> omap (λ '(n, ly), const ly <$> n) sl.(sl_members)` is spelled out (`filterMap`/`Option.map`/`map`), the W5 helper `uninit_field_types` a private proof device |
| `uninit_struct_simpl_hyp_inst` | Definition | 447 | identical: `RefinedC.Typing.uninit_struct_simpl_hyp_inst`; `with 0%N` ↦ `(some 0)`; cost 0 (`priority := 1001 - 0`) |
| `uninit_struct_simpl_goal` | Lemma | 450 | identical: `RefinedC.Typing.uninit_struct_simpl_goal` (counterpart dictionary); since checkpoint 16 upstream's `uninit <$> omap (λ '(n, ly), const ly <$> n) sl.(sl_members)` is spelled out (`filterMap`/`Option.map`/`map`), the W5 helper `uninit_field_types` a private proof device |
| `uninit_struct_simpl_goal_inst` | Definition | 454 | identical: `RefinedC.Typing.uninit_struct_simpl_goal_inst`; `with 50%N` ↦ `(some 50)`; cost 0 (`priority := 1001 - 0`) |
| `subsume_struct_uninit` | Lemma | 457 | identical: `RefinedC.Typing.subsume_struct_uninit` (counterpart dictionary); since checkpoint 16 upstream's `uninit <$> omap (λ '(n, ly), const ly <$> n) sl.(sl_members)` is spelled out (`filterMap`/`Option.map`/`map`), the W5 helper `uninit_field_types` a private proof device; in upstream's `:-` form |
| `subsume_struct_uninit_inst` | Definition | 467 | identical: `RefinedC.Typing.subsume_struct_uninit_inst`; cost 0 (`priority := 1001 - 0`) |
| `Typeclasses Opaque struct` | opaque | 471 | identical: `RefinedC.Typing.struct`; a `def`; in the `typeclass_instances` database's opaque set (`RefinedC/Typing/Opacity.lean`, the generated table of upstream's set, W7-ltac checkpoint 11) |


## Source: tagged_ptr.v

| Coq item | kind | line | status / Lean counterpart |
|---|---|---|---|
| `tagged_ptr_type` | Definition | 8 | identical: `RefinedC.Typing.tagged_ptr_type` (counterpart dictionary) |
| `tagged_ptr_type_le` | Instance | 38 | identical: `RefinedC.Typing.tagged_ptr_type_le` (counterpart dictionary; registered `@[li_proper tagged_ptr_type]` for `f_equiv'`'s instance search, checkpoint 39) |
| `tagged_ptr_type_proper` | Instance | 40 | identical: `RefinedC.Typing.tagged_ptr_type_proper` (counterpart dictionary; registered `@[li_proper tagged_ptr_type]` for `f_equiv'`'s instance search, checkpoint 39) |
| `tagged_ptr` | Definition | 43 | identical: `RefinedC.Typing.tagged_ptr` (counterpart dictionary) |
| `tagged_ptr_loc_in_bounds` | Instance | 46 | identical: `RefinedC.Typing.tagged_ptr_loc_in_bounds` (counterpart dictionary); cost 0 (`priority := 1001 - 0`) |
| `tagged_ptr_related_to_frac_ptr` | Instance | 54 | identical: `RefinedC.Typing.tagged_ptr_related_to_frac_ptr` (counterpart dictionary); cost 1 (`priority := 1001 - 1`) (probed at checkpoint 36: on `v ◁ᵥ r @ tagged_ptr (β x) (n x) (ty x)` it wins over `related_to_val`'s cost 100; with the refinement depending on `x` only the generic instance matches, as in upstream) |
| `subsume_tagged_ptr` | Lemma | 58 | identical: `RefinedC.Typing.subsume_tagged_ptr` (counterpart dictionary) |
| `subsume_tagged_ptr_inst` | Definition | 66 | identical: `RefinedC.Typing.subsume_tagged_ptr_inst`; cost 0 (`priority := 1001 - 0`) |
| `subsume_frac_ptr_tagged_ptr` | Lemma | 69 | identical: `RefinedC.Typing.subsume_frac_ptr_tagged_ptr` (counterpart dictionary) |
| `subsume_frac_ptr_tagged_ptr_inst` | Definition | 80 | identical: `RefinedC.Typing.subsume_frac_ptr_tagged_ptr_inst`; cost 2 (`priority := 1001 - 2`) (the `LearnAlignment` class premise) |
| `simplify_hyp_tagged_ptr_0` | Lemma | 83 | identical: `RefinedC.Typing.simplify_hyp_tagged_ptr_0` (counterpart dictionary); since checkpoint 36 with upstream's class premise `CanSolve (r.2 = 0)` (W5 took the equation as an explicit hypothesis) |
| `simplify_hyp_tagged_ptr_0_inst` | Definition | 90 | identical: `RefinedC.Typing.simplify_hyp_tagged_ptr_0_inst`; cost 1 (`priority := 1001 - 1`) (`with 0%N` as `(some 0)`; the `CanSolve` premise) |
| `type_cast_tagged_ptr_intptr_val` | Lemma | 93 | identical: `RefinedC.Typing.type_cast_tagged_ptr_intptr_val` (counterpart dictionary) |
| `type_cast_tagged_ptr_intptr_val_inst` | Definition | 121 | identical: `RefinedC.Typing.type_cast_tagged_ptr_intptr_val_inst`; cost 0 (`priority := 1001 - 0`) |
| `type_copy_aid_tagged_ptr` | Lemma | 124 | identical: `RefinedC.Typing.type_copy_aid_tagged_ptr` (counterpart dictionary) |
| `type_copy_aid_tagged_ptr_inst` | Definition | 143 | identical: `RefinedC.Typing.type_copy_aid_tagged_ptr_inst`; cost 0 (`priority := 1001 - 0`) |
| `Typeclasses Opaque tagged_ptr_type tagged_ptr` | opaque | 146 | identical: `RefinedC.Typing.tagged_ptr_type`, `RefinedC.Typing.tagged_ptr`; `def`s; in the `typeclass_instances` database's opaque set (`RefinedC/Typing/Opacity.lean`, the generated table of upstream's set, W7-ltac checkpoint 11) — both registered since the Ltac stream's checkpoint 39 (engine run 32's finding: `scripts/reports/opaque-set.map` had sent upstream's `tagged_ptr` to `tagged_ptr_type`'s Lean constant, registering it twice and leaving the port's wrapper `RefinedC.Typing.tagged_ptr` transparent to instance search where upstream declares both opaque; the map corrected, `opaque-set.py` red on a wrapper mapped to its `_type` alone) |
| `&tagged< align , ty >` / `tagged_ptr< β , align , ty >` | notation | 148, 151 | not-mirrored: `only printing` sugar (`printing_sugar`), the search does not consult it |
| `&tagged` | notation | 155 | identical: `RefinedC.Typing.tagged_ptr` notation `&tagged` (`notation:max`, `tagged_ptr OwnState.Own`, as `&own`) |

## Source: tyfold.v

| Coq item | kind | line | status / Lean counterpart |
|---|---|---|---|
| `tyfold_type` | Definition | 8 | identical: `RefinedC.Typing.tyfold_type` (counterpart dictionary) |
| `tyfold` | Definition | 26 | identical: `RefinedC.Typing.tyfold` (counterpart dictionary) |
| `simplify_hyp_place_tyfold_optional` | Lemma | 30 | identical: `RefinedC.Typing.simplify_hyp_place_tyfold_optional` (counterpart dictionary: `maybe2 cons tys` is `RefinedC.Lithium.maybe2_cons tys` since W7 run 6 — the list match before, which no instance head could key on —, the `rtype` coercions `ty_of_rty`); since checkpoint 33 the nested type is written inline as upstream writes it — W5's named helper `tyfold_optional_type`, a definition upstream lacks, is deleted; upstream's `Local Typeclasses Transparent` (line 29) serves its proof only |
| `simplify_hyp_place_tyfold_optional_inst` | Definition | 43 | identical: `RefinedC.Typing.simplify_hyp_place_tyfold_optional_inst`; cost 0 (`priority := 1001 - 0`) (`with 50%N` as `(some 50)`) |
| `simplify_goal_place_tyfold_nil` | Lemma | 47 | identical: `RefinedC.Typing.simplify_goal_place_tyfold_nil` (counterpart dictionary) |
| `simplify_goal_place_tyfold_nil_inst` | Definition | 50 | identical: `RefinedC.Typing.simplify_goal_place_tyfold_nil_inst`; cost 0 (`priority := 1001 - 0`) (`with 0%N` as `(some 0)`) |
| `simplify_goal_place_tyfold_cons` | Lemma | 53 | identical: `RefinedC.Typing.simplify_goal_place_tyfold_cons` (counterpart dictionary) |
| `simplify_goal_place_tyfold_cons_inst` | Definition | 62 | identical: `RefinedC.Typing.simplify_goal_place_tyfold_cons_inst`; cost 0 (`priority := 1001 - 0`) (`with 0%N` as `(some 0)`) |
| `subsume_tyfold_eq` | Lemma | 65 | identical: `RefinedC.Typing.subsume_tyfold_eq` (counterpart dictionary) |
| `subsume_tyfold_eq_inst` | Definition | 72 | identical: `RefinedC.Typing.subsume_tyfold_eq_inst`; cost 0 (`priority := 1001 - 0`) (probed at checkpoint 33 against `subsume_tyfold_snoc_inst`, equal cost: the snoc shape resolves to the snoc rule, the same-list shape to this one) |
| `subsume_tyfold_snoc` | Lemma | 75 | identical: `RefinedC.Typing.subsume_tyfold_snoc` (counterpart dictionary) |
| `subsume_tyfold_snoc_inst` | Definition | 92 | identical: `RefinedC.Typing.subsume_tyfold_snoc_inst`; cost 0 (`priority := 1001 - 0`) (`f <$> tys` as `tys.map f`) |
| `Typeclasses Opaque tyfold_type tyfold` | opaque | 95 | identical: `RefinedC.Typing.tyfold_type`, `RefinedC.Typing.tyfold`; `def`s; in the `typeclass_instances` database's opaque set (`RefinedC/Typing/Opacity.lean`, the generated table of upstream's set, W7-ltac checkpoint 11) — both registered since the Ltac stream's checkpoint 39 (engine run 32's finding: `scripts/reports/opaque-set.map` had sent upstream's `tyfold` to `tyfold_type`'s Lean constant, registering it twice and leaving the port's wrapper `RefinedC.Typing.tyfold` transparent to instance search where upstream declares both opaque; the map corrected, `opaque-set.py` red on a wrapper mapped to its `_type` alone) |

Coq's refinement coercion uses Lean `CoeOut`: the index type is determined by
the source `RType`, while the target `RefinedType` does not contain that index.


## Source: type.v

Modules: `RefinedC/Iris/Type.lean`, `TypeShare.lean` (the class, the ownership state, the record, the integer op-type) and
`RefinedC/Typing/TypeBase`, `TypeOwnership`, `Memcast`, `TypeClasses`, `TypeRelations` (the rest), the known layout miss.
Notes: `Arguments ty_own/ty_own_val : simpl never` are registered `simpl_never RefinedC.Iris.RefinedType.ty_own`/`ty_own_val` in `RefinedC/Typing/TypeBase.lean` for the Lithium `simpl` counterpart's projection rule (the Ltac worker's checkpoint 14; `RefinedC/Lithium/CORRESPONDENCE.md`'s dictionary), `Arguments heap_mapsto_own_state/with_refinement : simpl never` decorate rows of this file (definitions the rule never unfolds);
`Arguments ty_has_op_type {_ _} _` and the `Add Printing Constructor`/`Bind Scope` commands are elaboration artefacts.

| Coq item | kind | line | status / Lean counterpart |
|---|---|---|---|
| `typeG` | Class | 8 | identical: `RefinedC.Iris.TypeG`; the one-field class, its field the `refinedcG` instance projection (W7 restored it from the W5 alias) |
| `typeG.type_heapG` | field | 8 | identical: `RefinedC.Iris.TypeG.type_heapG`; the `::` subclass projection is `attribute [reducible, instance]` |
| `shrN` | Definition | 119 | identical: `RefinedC.Iris.shrN` (counterpart dictionary) |
| `mtN` | Definition | 120 | identical: `RefinedC.Iris.mtN` (counterpart dictionary) |
| `mtE` | Definition | 121 | identical: `RefinedC.Iris.mtE` (counterpart dictionary) |
| `own_state` | Inductive | 122 | identical: `RefinedC.Iris.OwnState` (counterpart dictionary) |
| `own_state.Own` | constructor | 122 | identical: `RefinedC.Iris.OwnState.Own` (counterpart dictionary) |
| `own_state.Shr` | constructor | 122 | identical: `RefinedC.Iris.OwnState.Shr` (counterpart dictionary) |
| `own_state_min` | Definition | 124 | identical: `RefinedC.Typing.own_state_min` (counterpart dictionary) |
| `heap_mapsto_own_state` | Definition | 129 | identical: `RefinedC.Iris.heap_mapsto_own_state` (counterpart dictionary) |
| `heap_mapsto_own_state_layout` | Definition | 140 | identical: `RefinedC.Typing.heap_mapsto_own_state_layout` (counterpart dictionary) |
| `own_state_min_left_id` | Instance | 147 | identical: `RefinedC.Typing.own_state_min_left_id`; an `Iris.Std.LeftId Eq` instance (stdpp `LeftId` ↦ iris-lean's); cost 0 (`priority := 1001 - 0`) |
| `own_state_min_right_id` | Instance | 149 | identical: `RefinedC.Typing.own_state_min_right_id`; an `Iris.Std.RightId Eq` instance; cost 0 (`priority := 1001 - 0`) |
| `heap_mapsto_own_state_shr_persistent` | Instance | 152 | identical: `RefinedC.Iris.heap_mapsto_own_state_shr_persistent` (counterpart dictionary); cost 0 (`priority := 1001 - 0`) |
| `heap_mapsto_own_state_loc_in_bounds` | Lemma | 155 | identical: `RefinedC.Typing.heap_mapsto_own_state_loc_in_bounds` (counterpart dictionary) |
| `heap_mapsto_own_state_nil` | Lemma | 162 | identical: `RefinedC.Typing.heap_mapsto_own_state_nil` (counterpart dictionary) |
| `heap_mapsto_own_state_to_mt` | Lemma | 166 | identical: `RefinedC.Typing.heap_mapsto_own_state_to_mt` (counterpart dictionary) |
| `heap_mapsto_own_state_from_mt` | Lemma | 187 | identical: `RefinedC.Typing.heap_mapsto_own_state_from_mt` (counterpart dictionary) |
| `heap_mapsto_own_state_alloc` | Lemma | 201 | identical: `RefinedC.Typing.heap_mapsto_own_state_alloc` (counterpart dictionary) |
| `heap_mapsto_own_state_share` | Lemma | 212 | identical: `RefinedC.Iris.heap_mapsto_own_state_share` (counterpart dictionary) |
| `heap_mapsto_own_state_exist_share` | Lemma | 216 | identical: `RefinedC.Typing.heap_mapsto_own_state_exist_share` (counterpart dictionary) |
| `heap_mapsto_own_state_app` | Lemma | 223 | identical: `RefinedC.Typing.heap_mapsto_own_state_app` (counterpart dictionary) |
| `heap_mapsto_own_state_layout_alt` | Lemma | 232 | identical: `RefinedC.Typing.heap_mapsto_own_state_layout_alt` (counterpart dictionary) |
| `memcast_compat_type` | Inductive | 246 | identical: `RefinedC.Iris.MemcastCompat` (counterpart dictionary) |
| `memcast_compat_type.MCNone` | constructor | 246 | identical: `RefinedC.Iris.MemcastCompat.MCNone` (counterpart dictionary) |
| `memcast_compat_type.MCCopy` | constructor | 246 | identical: `RefinedC.Iris.MemcastCompat.MCCopy` (counterpart dictionary) |
| `memcast_compat_type.MCId` | constructor | 246 | identical: `RefinedC.Iris.MemcastCompat.MCId` (counterpart dictionary) |
| `type` | Record | 249 | identical: `RefinedC.Iris.RefinedType` (counterpart dictionary) |
| `type.Build_type` | constructor | 249 | identical: `RefinedC.Iris.RefinedType.mk` (counterpart dictionary) |
| `type.ty_has_op_type` | field | 249 | identical: `RefinedC.Iris.RefinedType.ty_has_op_type` (counterpart dictionary) |
| `type.ty_own` | field | 249 | identical: `RefinedC.Iris.RefinedType.ty_own` (counterpart dictionary) |
| `type.ty_own_val` | field | 249 | identical: `RefinedC.Iris.RefinedType.ty_own_val` (counterpart dictionary) |
| `ty_memcast_compat_copy` | Lemma | 306 | identical: `RefinedC.Typing.ty_memcast_compat_copy` (counterpart dictionary) |
| `ty_memcast_compat_id` | Lemma | 311 | identical: `RefinedC.Typing.ty_memcast_compat_id` (counterpart dictionary) |
| `mem_cast_compat_id` | Lemma | 316 | identical: `RefinedC.Typing.mem_cast_compat_id` (counterpart dictionary) |
| `mem_cast_compat_Untyped` | Lemma | 321 | identical: `RefinedC.Typing.mem_cast_compat_Untyped` (counterpart dictionary) |
| `is_int_ot` | Definition | 327 | identical: `RefinedC.Iris.is_int_ot` (counterpart dictionary) |
| `is_ptr_ot` | Definition | 329 | identical: `RefinedC.Typing.is_ptr_ot` (counterpart dictionary) |
| `is_value_ot` | Definition | 331 | identical: `RefinedC.Typing.is_value_ot` (counterpart dictionary) |
| `is_int_ot_layout` | Lemma | 334 | identical: `RefinedC.Iris.is_int_ot_layout` (counterpart dictionary) |
| `is_ptr_ot_layout` | Lemma | 338 | identical: `RefinedC.Typing.is_ptr_ot_layout` (counterpart dictionary) |
| `is_value_ot_layout` | Lemma | 342 | identical: `RefinedC.Typing.is_value_ot_layout` (counterpart dictionary) |
| `mem_cast_compat_int` | Lemma | 346 | identical: `RefinedC.Typing.mem_cast_compat_int` (counterpart dictionary) |
| `mem_cast_compat_loc` | Lemma | 356 | identical: `RefinedC.Typing.mem_cast_compat_loc` (counterpart dictionary) |
| `Copyable` | Class | 367 | identical: `RefinedC.Typing.Copyable` (counterpart dictionary) |
| `LocInBounds` | Class | 377 | identical: `RefinedC.Typing.LocInBounds` (counterpart dictionary) |
| `movable_loc_in_bounds` | Lemma | 386 | identical: `RefinedC.Typing.movable_loc_in_bounds` (counterpart dictionary) |
| `intro_persistent_loc_in_bounds` | Instance | 394 | identical: `RefinedC.Typing.intro_persistent_loc_in_bounds`; `IntroPersistent` is `RefinedC.Lithium.IntroPersistent` (`definitions.v`, with upstream's `outParam` mode since run 2); cost 0 (`priority := 1001 - 0`) |
| `AllocAlive` | Class | 399 | identical: `RefinedC.Typing.AllocAlive` (counterpart dictionary) |
| `type_alive` | Definition | 405 | identical: `RefinedC.Typing.type_alive` (counterpart dictionary) |
| `movable_alloc_alive` | Lemma | 412 | identical: `RefinedC.Typing.movable_alloc_alive` (counterpart dictionary) |
| `intro_persistent_alloc_global` | Instance | 422 | identical: `RefinedC.Typing.intro_persistent_alloc_global`; cost 0 (`priority := 1001 - 0`) |
| `intro_persistent_type_alive` | Instance | 426 | identical: `RefinedC.Typing.intro_persistent_type_alive`; cost 0 (`priority := 1001 - 0`) |
| `AllocAlive_simpl_and` | Instance | 430 | identical: `RefinedC.Typing.AllocAlive_simpl_and` (upstream's `AllocAlive` and `IsEx` class premises over `lithium/simpl_classes.v`'s `SimplAndUnsafe`, W7 run 6); cost 2 (`priority := 1001 - 2`) |
| `tytrue` | Definition | 451 | identical: `RefinedC.Typing.tytrue` (counterpart dictionary) |
| `inhabited_type` | Instance | 459 | identical: `RefinedC.Typing.inhabited_type` (counterpart dictionary); cost 0 (`priority := 1001 - 0`) |
| `rtype` | Record | 464 | identical: `RefinedC.Iris.RType` (counterpart dictionary); in `RefinedC/Iris/Type.lean` beside the type record since checkpoint 7 (the file split is the layout miss) |
| `rtype.RType` | constructor | 464 | identical: `RefinedC.Iris.RType.mk` (counterpart dictionary) |
| `rtype.rty` | field | 464 | identical: `RefinedC.Iris.RType.rty` (counterpart dictionary) |
| `with_refinement` | Definition | 474 | identical: `RefinedC.Iris.with_refinement` (counterpart dictionary); the proof-side equation `RefinedC.Iris.with_refinement_mk` (`x @@ ⟨f⟩ = f x`) beside it is proof machinery for the selective unfolding iris-lean's syntactic `iapply`/`iframe` matching needs, not an item |
| `ty_of_rty` | Definition | 478 | identical: `RefinedC.Typing.ty_of_rty` (counterpart dictionary) |
| `copyable_ty_of_rty` | Instance | 526 | identical: `RefinedC.Typing.copyable_ty_of_rty` (counterpart dictionary); stated on `x @ r` since checkpoint 7 (the run-1 review\'s finding 3); cost 1 (`priority := 1001 - 1`) |
| `type_le'` | Inductive | 541 | identical: `RefinedC.Typing.TypeLe` (counterpart dictionary) |
| `type_le'.Type_le` | constructor | 541 | identical: `RefinedC.Typing.TypeLe.mk` (counterpart dictionary) |
| `type_le` | Instance | 547 | identical: `RefinedC.Typing.type_le`; the `LE` instance over `TypeLe` (stdpp `SqSubsetEq` ↦ core `LE`, `⊑` read as `≤`); cost 0 (`priority := 1001 - 0`) |
| `type_equiv'` | Inductive | 549 | identical: `RefinedC.Typing.TypeEquiv` (counterpart dictionary) |
| `type_equiv'.Type_equiv` | constructor | 549 | identical: `RefinedC.Typing.TypeEquiv.mk` (counterpart dictionary) |
| `type_equiv` | Instance | 555 | identical: `RefinedC.Typing.type_equiv`; the `HasEquiv` instance over `TypeEquiv` (stdpp `Equiv` ↦ core `HasEquiv`); cost 0 (`priority := 1001 - 0`) |
| `type_equiv_antisym` | Instance | 557 | identical: `RefinedC.Typing.type_equiv_antisym`; an `Iris.Std.Antisymmetric TypeEquiv TypeLe` instance (stdpp `AntiSymm` ↦ iris-lean's); cost 0 (`priority := 1001 - 0`) |
| `type_le_preorder` | Instance | 561 | identical: `RefinedC.Typing.type_le_preorder`; stdpp `PreOrder` ↦ core `Std.Refl` with `Trans` (`type_le_preorder_trans`), the two halves of one registration; cost 0 (`priority := 1001 - 0`) |
| `type_equivalence` | Instance | 569 | identical: `RefinedC.Typing.type_equivalence`; core's `Equivalence` is a structure, not a class, so the registration is a theorem |
| `ty_le_proper` | Instance | 578 | identical: `RefinedC.Typing.ty_le_proper` (counterpart dictionary; registered `@[li_proper TypeLe]` for `f_equiv'`'s instance search, checkpoint 39) |
| `type_le_equiv_list` | Lemma | 588 | identical: `RefinedC.Typing.type_le_equiv_list` (counterpart dictionary) |
| `ty_own_le` | Instance | 597 | identical: `RefinedC.Typing.ty_own_le` (counterpart dictionary; registered `@[li_proper RefinedType.ty_own]` for `f_equiv'`'s instance search, checkpoint 39) |
| `ty_own_proper` | Instance | 599 | identical: `RefinedC.Typing.ty_own_proper` (counterpart dictionary; registered `@[li_proper RefinedType.ty_own]` for `f_equiv'`'s instance search, checkpoint 39) |
| `ty_own_entails` | Lemma | 601 | identical: `RefinedC.Typing.ty_own_entails` (counterpart dictionary) |
| `ty_own_val_le` | Instance | 606 | identical: `RefinedC.Typing.ty_own_val_le` (counterpart dictionary; registered `@[li_proper RefinedType.ty_own_val]` for `f_equiv'`'s instance search, checkpoint 39) |
| `ty_own_val_proper` | Instance | 608 | identical: `RefinedC.Typing.ty_own_val_proper` (counterpart dictionary; registered `@[li_proper RefinedType.ty_own_val]` for `f_equiv'`'s instance search, checkpoint 39) |
| `ty_of_rty_le` | Lemma | 611 | identical: `RefinedC.Typing.ty_of_rty_le` (counterpart dictionary) |
| `ty_of_rty_proper` | Lemma | 620 | identical: `RefinedC.Typing.ty_of_rty_proper` (counterpart dictionary) |
| `simpl_type` | Ltac | 635 | identical: `RefinedC.Typing.simpl_type` with its front (`TypeTactics.lean`, the file's Ltac after `TypeMono`; checkpoint 36, the review of 35's M3: a generated-interface obligation, not proof-only — 34 oracle `generated_spec.v` files discharge `TypeMono` instances with `solve_type_proper`, the Lean-annotated corpus's `EXPECTED` recording three modules stopped at it) — `simpl`, the `repeat match goal` over the four `change` arms, `simpl`: `ty_own {| ty_own := f |}`/`ty_own_val …` (the projection of a literal, `simpl never`) replaced by its field; `ty_own (x @ {| rty := f |})` by upstream's `let '{| ty_own := y |} := f x in y`, a `match` the next `simpl` reduces once `f x` is a literal — here by the projection of `f x` β-reduced, which the first arm then reduces when it is a literal (the same end on a literal; a projection instead of a `match` otherwise, recorded: what follows, `fast_reflexivity`'s syntactic comparison, treats both sides alike) |
| `unfold_type_equiv` | Ltac | 648 | identical: `RefinedC.Typing.unfold_type_equiv` with its front (`TypeTactics.lean`; checkpoint 36) — the `lazymatch goal`'s arms in order: `Forall2 _ (_ <$> _) (_ <$> _)` by `apply list_fmap_Forall2_proper`; `(?a @ ?ty1) ⊑ (?b @ ?ty2)` and `≡` `change`d to `rty ty1 a ⊑ rty ty2 b` and `simpl`; `ty_of_rty _ ⊑ ty_of_rty _` by `simple refine (ty_of_rty_le _ _ _ _) => ? /=` (`≡`: `ty_of_rty_proper`); two literals by `constructor => *; simpl_type`; a `let '_ := ?x in _` in the goal by `destruct x`; else the `lazymatch`'s failure — `⊑` the typing's `TypeLe`, `≡` its `TypeEquiv`; tested (`AutomationTests`: the `ty_of_rty` arm, the no-arm failure) |
| `f_equiv'` | Ltac | 664 | identical: `RefinedC.Typing.f_equiv'` with its front (`TypeTactics.lean`; checkpoint 36, the `Proper` arm realised at checkpoint 39, O4.1e) — the `match goal`'s arms in order: `pointwise_relation _ _ _ _ => intros ?` (a `∀` whose body relates two applications of its variable, the dictionary's pointwise relation); `prod_relation _ _ ?p _ => is_var p; destruct p` absent (no `prod_relation` counterpart; the laws state pairs by `=`); the two `match`-destructing arms (`destruct x`, `destruct H`; a free-variable scrutinee only, the record of 37's L5); `_ = _ => reflexivity`; the eight `?R (?f _ … _) _ => simple apply (_ : Proper (R ==> … ==> R) f)` arms as one: the theorems registered for the head `f` (`@[li_proper f]`, `base.lean`'s table — upstream's `Proper` instances carried as theorems, the counterpart dictionary: the typing's 25 and the two `Forall2` counterparts, and since the checkpoint-39 review's F2 upstream's instances on the bi connectives from the hint-db print, carried by iris-lean's lemmas — `TypeTactics.lean`'s `ProperBI` section, 46 iris-lean lemma names over 25 heads: the print's `For Proper` group holds 805 entries (each `(cost …, pattern …, id …)` of the group — the lines from `For Proper ->` to before `For CMorphisms.ProperProxy ->` of `scripts/reports/hint-costs.sh`'s print, 805 by each of the tokens `(cost `, `, id N)` and `pattern `; the 802 the row carried until checkpoint 39's fix-up was a scratch count's whose rule was not kept, the fourth re-check's F2), and the rule selecting the bi-side ones is by name — for each head the section carries (`sep`, `and`, `or`, `impl`, `wand`, `forall`, `exist`, `pure`, `persistently`, `affinely`, `intuitionistically`, `absorbingly`, `later`, `except_0`, `bupd`, `fupd`, `plainly`, `laterN`, `big_sepL`, `big_sepM`, `big_sepL2`, `big_sepS`, `big_sepMS`, `big_andL`, `big_orL`) the entries named `<head>_mono'`, `<head>_flip_mono'` (`pure_flip_mono`), `<head>_proper` and `<head>_ne` (`big_sepL2`'s primed `_proper'`/`_ne'`): 86 entries, of which 69 are carried — a `_mono'` and its `_flip_mono'` by the one `_mono` lemma (the host's `apply` unifies the conclusion with the goal as it stands, so the flip is the same lemma read the other way; the port's goals relate by `⊢`, `⊣⊢` and `⊑`, never by `flip (⊢)`), a `_proper` by the `_congr` lemma, a `_ne` where iris-lean states it (`forall`, `exist`, `affinely`, `intuitionistically`, `absorbingly`, `except_0`) — and 17 are not (class 2 at the head when they are the only instance of its relation): the `_ne` iris-lean does not state (`sep`, `and`, `or`, `impl`, `wand`, `pure`, `persistently`, `later`, `laterN`, `bupd`, `fupd`, `plainly`), `bupd_proper`, `fupd_proper`, `plainly_proper`, `big_sepL2_proper'`/`_ne'`; the group's other 719 entries are on other heads (the typing's own `*_type_proper` instances, the port's pointwise theorems; list, map and setoid heads; the `_if_` family, `only_0`, `iff`, `wand_iff`, `emp_valid`, `entails_proper`, the class `Proper`s, `big_sepM2`, `big_andM`) and no `Proper` theorem is carried for them (the checkpoint-39 third re-check's F4: the earlier "46 of 133" named no rule and is withdrawn; the figures above are re-derived by the rule stated, checkable against the print)) applied in registration order, the most recent first (Coq's resolution; `apply`'s unification selects the theorem of the goal's relation); a constant head with no theorem carried is refused (class 2 — upstream's resolution may hold an instance the table lacks; read as upstream's ordinary failure, as 39's first state did after the witness `tutorial/t04_alloc.c`'s `alloc_entry_t_rec` (`TypeMono` through `optionalO_type`, milestone 4's O4.1e) opened the arm, it let `solve_proper_core`'s `first` take the no-unfold branch upstream never takes — the review's F2), a variable or lambda head failing as upstream's search does; then `H : pointwise_relation _ ?R ?f ?g |- ?R (?f ?x) (?g ?x) => simple apply H` and its two-argument form. Tested (`AutomationTests`: `TypeMono` obligations through `optionalO_type`, `padded`, `struct`, their composition; the review's probe `(P ∗ Q) ⊢ (P' ∗ Q')` leaving the two goals; a constant head with no instance carried refusing as class 2). Since Ltac checkpoint 40 (O4.1e's second head) the left side's head is read through the dictionary's notation-abbrevs (`liNotationExpansion`, `proof_state.lean`): upstream's `constrained ty P` is the notation `own_constrained (persistent_own_constraint P) ty` (`constrained.v:141`, the port's `abbrev`), whose instances the table carries under `own_constrained`, and Coq's `match goal` sees the expansion, a notation being parsing — the arm refused `constrained` as an unregistered head before (the witness `tutorial/t04_alloc.c`'s `alloc_entry_t_rec`, `t05_main.c`'s spec behind it); tested (`AutomationTests`: `TypeMono` through `constrained`, and the witness's constructor arm with its constraint) |
| `solve_type_proper` | Ltac | 693 | identical: `RefinedC.Typing.solve_type_proper` (`[AGENT 2026-10-28]`, R5's fourth feature, `btree` the acceptance case: its spec's `TypeMono btree_t_rec := by solve_type_proper` closes — the recursive typedef through `tyexists`, `constrained`, `optional`, `ty_of_rty`/`frac_ptr`, `struct`, the field list's `::`, `array`, `++`, `at_type`'s `<$>`, down to the hypothesis — once the registered `Proper` theorems of `tyexists_type`, `frac_ptr_type`, `optional_type` and `optionalO_type` were stated over those heads (their rows) and the `++` counterpart keyed on `HAppend.hAppend` (`Forall2_app_proper`); an observation on the way, not a recorded counterpart limit (no bounded witness is committed; the R5 review's F4): the host's `reflexivity` as the last arm on a big `TypeLe` goal whose sides differ — Lean's `isDefEq` unfolding both sides where Coq's unifier fails at the heads — spent the feature's diagnostic probe's 30000-heartbeat budget in 1.1 s on `btree_t_rec`'s second step, `TypeLe (tyexists_type F x) (tyexists_type G x)`, when the `Proper` arm wrongly failed before it; with the heads carried the arm is not reached on `btree`, and the `reflexivity` counterpart's row (`RefinedC/Tactics/STATUS.md`) is unchanged; was "open: partial" after the independent review's F5): `RefinedC.Typing.solve_type_proper` with its front (`TypeTactics.lean`). Previously: `RefinedC.Typing.solve_type_proper` with its front (`TypeTactics.lean`; checkpoint 36, the review of 35's M3: a generated-interface obligation) — `solve_proper_core ltac:(fun _ => first [fast_reflexivity | unfold_type_equiv | f_contractive | f_equiv' | reflexivity])` over the Lithium package's counterparts of stdpp's `solve_proper` family (`solve_proper_prepare`, `solve_proper_unfold`, `simplify_eq`, `clean_flip`, `solve_proper_finish`, `solve_proper_core`; `RefinedC/Lithium/solvers.lean`, each with its row's statement of what the counterpart covers), lithium's `fast_reflexivity` and Iris's `f_contractive` (no `dist`: no arm). A non-recursive `_rec` (the type's `self` unused: `t06_struct`'s `color_rec`) is closed as upstream closes it — the class opened, the head unfolded, `fast_reflexivity` on the identical sides; a recursive one reaches `f_equiv'`'s `Proper` search and is refused with the closure condition stated there. Tested (`AutomationTests`: `TypeMono t36_rec` by `solve_type_proper`; the refusal on `frac_ptr_type`). Since the tactics extraction's step 0 the last arm (`liReflexivity`, with `fast_done`'s `True`/`unit` shim folded into it) closes `True`/`unit` as Coq's `reflexivity` does, where before the fold the site failed on them — a fix in passing (`[AGENT 2026-10-23]`, the step-1 review's F4), probed in `AutomationTests`' M3 section. The three `EXPECTED` entries (`RefinedCExamples/EXPECTED`, removed on 2026-12-01) were the port's test on the corpus |
| `type_alive_own` | notation-abbrev | 407 | identical: `RefinedC.Typing.type_alive_own` (counterpart dictionary) |
| `TypeMono` | notation-abbrev | 631 | identical: `RefinedC.Typing.TypeMono` (counterpart dictionary); since run 4's checkpoint 22 a `class` (the notation names a `Proper` instance type, a class in Coq), so that `fixpoint.v`'s `` `{!TypeMono T} `` premises are instance-implicit; its instances are the pointwise laws, supplied by `haveI` where upstream's `solve_type_proper` hint extern finds them |
| `type.ty_share` | field | 249 | identical: `RefinedC.Iris.RefinedType.ty_share` (counterpart dictionary) |
| `type.ty_shr_pers` | field | 249 | identical: `RefinedC.Iris.RefinedType.ty_shr_pers` (counterpart dictionary); cost 0 (`priority := 1001 - 0`) |
| `type.ty_aligned` | field | 249 | identical: `RefinedC.Iris.RefinedType.ty_aligned` (counterpart dictionary) |
| `type.ty_size_eq` | field | 249 | identical: `RefinedC.Iris.RefinedType.ty_size_eq` (counterpart dictionary) |
| `type.ty_deref` | field | 249 | identical: `RefinedC.Iris.RefinedType.ty_deref` (counterpart dictionary) |
| `type.ty_ref` | field | 249 | identical: `RefinedC.Iris.RefinedType.ty_ref` (counterpart dictionary) |
| `type.ty_memcast_compat` | field | 249 | identical: `RefinedC.Iris.RefinedType.ty_memcast_compat` (counterpart dictionary) |
| `Copyable.copy_own_persistent` | field | 367 | identical: `RefinedC.Typing.Copyable.copy_own_persistent` (counterpart dictionary); cost 1 (`priority := 1001 - 1`) |
| `Copyable.copy_shr_acc` | field | 367 | identical: `RefinedC.Typing.Copyable.copy_shr_acc` (counterpart dictionary) |
| `LocInBounds.loc_in_bounds_in_bounds` | field | 377 | identical: `RefinedC.Typing.LocInBounds.loc_in_bounds_in_bounds` (counterpart dictionary) |
| `AllocAlive.alloc_alive_alive` | field | 399 | identical: `RefinedC.Typing.AllocAlive.alloc_alive_alive` (counterpart dictionary) |
| `l ↦[ β ] v` | notation | 138 | identical: `RefinedC.Iris.heap_mapsto_own_state` notation (Coq level 20 ↦ Lean 50, tighter than `∗` at 35) |
| `l ↦[ β ]‖ ly ‖` | notation | 142 | identical: `RefinedC.Typing.heap_mapsto_own_state_layout` notation (the bars are `\|` in Coq, written `‖` here for the table) |
| `l ◁ₗ{ β } ty` | notation | 437 | identical: `RefinedC.Iris.RefinedType.ty_own` notation (level 15 ↦ 50) |
| `l ◁ₗ ty` | notation | 438 | identical: `RefinedC.Iris.RefinedType.ty_own` notation at `Own` |
| `v ◁ᵥ ty` | notation | 439 | identical: `RefinedC.Iris.RefinedType.ty_own_val` notation |
| `printing_sugar (frac/own/shr/∶)` | notation | 441 | not-mirrored: four `only printing` notations in an opt-in scope; nothing consults them; not ported (no value) |
| `x @ r` | notation | 475 | Lean-forced: `RefinedC.Iris.with_refinement` notation `x @@ r` (level 14 ↦ 60, tighter than `◁ₗ`); Lean's `@` is the explicit-argument keyword, and a trailing `@` notation makes `List.map @id [1, 2]` ambiguous (the run-1 review's probe), so the token is `@@`; the statement column keeps upstream's `x @ r` |
| `` l `at_type` ty `` | notation | 533 | identical: `RefinedC.Iris.with_refinement` under `List.map`, the dictionary's list `fmap`; Lean-forced token: a notation atom cannot contain backquotes, so the infix is `at_type`. `[AGENT 2026-10-26]` (carriers-sweep-1, O4.2e): spelled `Functor.map` before — the host's `rewrite` matches at reducible transparency, where the `Functor` instance does not unfold, so the normalisation set's `length_fmap` entry (`List.length_map`) left `(elts at_type int i32).length` in `permute`'s bounds side condition; the dictionary's spelling makes the entry fire as upstream's does on `length (l `at_type` ty)` |
| `Hint Mode LocInBounds + + + + -` | hint-mode | 381 | identical: `RefinedC.Typing.LocInBounds` with `attribute [li_hint_mode + + + + -]` (`n : outParam Nat` as the `-`; `TypeClasses.lean`; checkpoint 24) |
| `Hint Mode AllocAlive + + + + -` | hint-mode | 403 | identical: `RefinedC.Typing.AllocAlive` with `attribute [li_hint_mode + + + + -]` (`P : outParam (IProp GF)` as the `-`; checkpoint 24) |
| `Hint Extern 1 (AssumeInj (=) (=) (with_refinement _))` | hint-extern | 535 | identical: `RefinedC.Typing.assume_inj_with_refinement_hint`, `@[li_hint_extern 1 (AssumeInj (@Eq _) (@Eq _) (with_refinement _)) : typeclass_instances, li_extern_single_success]` (`TypeBase.lean`; `exact: I` ↦ `exact ⟨trivial⟩`, the class's one field `True`) (checkpoint 23) |
| `Existing Instance ty_shr_pers` | existing-instance | 301 | identical: `RefinedC.Iris.RefinedType.ty_shr_pers`; `attribute [instance]`; cost 0 (`priority := 1001 - 0`) |
| `Existing Instance copy_own_persistent` | existing-instance | 375 | identical: `RefinedC.Typing.Copyable.copy_own_persistent`; `attribute [instance]`; cost 1 (`priority := 1001 - 1`) |
| `Coercion ty_of_rty` | coercion | 506 | identical: `RefinedC.Typing.ty_of_rty`; the `CoeOut (RType GF A) (RefinedType GF)` instance |
| `Typeclasses Opaque type_alive` | opaque | 435 | identical: `RefinedC.Typing.type_alive`; a `def` is not unfolded by Lean's instance search; in the `typeclass_instances` database's opaque set (`RefinedC/Typing/Opacity.lean`, the generated table of upstream's set, W7-ltac checkpoint 11) |
| `Typeclasses Opaque ty_own ty_own_val ty_of_rty with_refinement` | opaque | 633 | identical: `RefinedC.Iris.RefinedType.ty_own`, `RefinedC.Iris.RefinedType.ty_own_val`, `RefinedC.Typing.ty_of_rty`, `RefinedC.Typing.with_refinement`; in the `typeclass_instances` database's opaque set (`RefinedC/Typing/Opacity.lean`, the generated table, W7-ltac checkpoint 11) |


## Source: type_options.v

| Coq item | kind | line | status / Lean counterpart |
|---|---|---|---|

## Source: typing.v

| Coq item | kind | line | status / Lean counterpart |
|---|---|---|---|

## Source: union.v

| Coq item | kind | line | status / Lean counterpart |
|---|---|---|---|
| `active_union` | Definition | 9 | identical: `RefinedC.Typing.active_union` (counterpart dictionary) |
| `type_place_uninit_union` | Lemma | 19 | identical: `RefinedC.Typing.type_place_uninit_union` (counterpart dictionary) |
| `type_place_uninit_union_inst` | Definition | 32 | identical: `RefinedC.Typing.type_place_uninit_union_inst`; cost 0 (`priority := 1001 - 0`) |
| `type_place_active_union` | Lemma | 35 | identical: `RefinedC.Typing.type_place_active_union` (counterpart dictionary) |
| `type_place_active_union_inst` | Definition | 50 | identical: `RefinedC.Typing.type_place_active_union_inst`; cost 0 (`priority := 1001 - 0`) |
| `tunion_info` | Record | 56 | identical: `RefinedC.Typing.tunion_info` (counterpart dictionary) |
| `tunion_info.Build_tunion_info` | constructor | 56 | identical: `RefinedC.Typing.tunion_info.mk` (counterpart dictionary) |
| `tunion_info.ti_base_layout` | field | 56 | identical: `RefinedC.Typing.tunion_info.ti_base_layout` (counterpart dictionary) |
| `tunion_info.ti_tag_field_name` | field | 56 | identical: `RefinedC.Typing.tunion_info.ti_tag_field_name` (counterpart dictionary) |
| `tunion_info.ti_union_field_name` | field | 56 | identical: `RefinedC.Typing.tunion_info.ti_union_field_name` (counterpart dictionary) |
| `tunion_info.ti_union_layout` | field | 56 | identical: `RefinedC.Typing.tunion_info.ti_union_layout` (counterpart dictionary) |
| `tunion_info.ti_tag` | field | 56 | identical: `RefinedC.Typing.tunion_info.ti_tag` (counterpart dictionary) |
| `tunion_info.ti_type` | field | 56 | identical: `RefinedC.Typing.tunion_info.ti_type` (counterpart dictionary) |
| `tunion_info.ti_base_layout_members` | field | 56 | identical: `RefinedC.Typing.tunion_info.ti_base_layout_members` (counterpart dictionary) |
| `ti_member` | Definition | 72 | identical: `RefinedC.Typing.ti_member` (counterpart dictionary) |
| `index_of_ti_member` | Lemma | 75 | identical: `RefinedC.Typing.index_of_ti_member` (counterpart dictionary) |
| `layout_of_member_ti_member` | Lemma | 83 | identical: `RefinedC.Typing.layout_of_member_ti_member` (counterpart dictionary) |
| `tunion_tag` | Definition | 92 | identical: `RefinedC.Typing.tunion_tag` (counterpart dictionary); upstream's record (`ty_has_op_type`, `ty_own`, `ty_own_val` stated over `ti_tag x @ int size_t`, the obligations its) since run 5's record-items checkpoint — W5 had a `def` alias of the refinement (the run-4 review's finding 2) |
| `copyable_tunion_tag` | Instance | 104 | identical: `RefinedC.Typing.copyable_tunion_tag` (counterpart dictionary); cost 0 (`priority := 1001 - 0`) |
| `subsume_int_tunion_tag` | Lemma | 112 | identical: `RefinedC.Typing.subsume_int_tunion_tag` (counterpart dictionary) |
| `subsume_int_tunion_tag_inst` | Definition | 116 | identical: `RefinedC.Typing.subsume_int_tunion_tag_inst`; cost 0 (`priority := 1001 - 0`) |
| `subsume_tunion_tag` | Lemma | 119 | identical: `RefinedC.Typing.subsume_tunion_tag` (counterpart dictionary) |
| `subsume_tunion_tag_inst` | Definition | 123 | identical: `RefinedC.Typing.subsume_tunion_tag_inst`; cost 0 (`priority := 1001 - 0`) |
| `trace_union` | Inductive | 126 | identical: `RefinedC.Typing.trace_union` (the trace payload of `type_binop_tunion_tag_int`) |
| `trace_union.TraceUnion` | constructor | 126 | identical: `RefinedC.Typing.trace_union.TraceUnion` (the trace payload of `type_binop_tunion_tag_int`) |
| `type_binop_tunion_tag_int` | Lemma | 129 | identical: `RefinedC.Typing.type_binop_tunion_tag_int` (counterpart dictionary); since checkpoint 27 in upstream's `case_destruct`/`li_trace` form with the `trace_union` payload (W5 had unfolded them to `∃ _ : Bool, …`) |
| `type_binop_tunion_tag_int_eq_inst` | Definition | 134 | identical: `RefinedC.Typing.type_binop_tunion_tag_int_eq_inst`; cost 0 (`priority := 1001 - 0`); `[instance type_binop_tunion_tag_int (EqOp i32)]` |
| `type_binop_tunion_tag_int_ne_inst` | Definition | 136 | identical: `RefinedC.Typing.type_binop_tunion_tag_int_ne_inst`; cost 0 (`priority := 1001 - 0`); `[instance type_binop_tunion_tag_int (NeOp i32)]` |
| `type_binop_tunion_tag_int_gt_inst` | Definition | 138 | identical: `RefinedC.Typing.type_binop_tunion_tag_int_gt_inst`; cost 0 (`priority := 1001 - 0`); `[instance type_binop_tunion_tag_int (GtOp i32)]` |
| `type_binop_tunion_tag_int_lt_inst` | Definition | 140 | identical: `RefinedC.Typing.type_binop_tunion_tag_int_lt_inst`; cost 0 (`priority := 1001 - 0`); `[instance type_binop_tunion_tag_int (LtOp i32)]` |
| `type_binop_tunion_tag_int_ge_inst` | Definition | 142 | identical: `RefinedC.Typing.type_binop_tunion_tag_int_ge_inst`; cost 0 (`priority := 1001 - 0`); `[instance type_binop_tunion_tag_int (GeOp i32)]` |
| `type_binop_tunion_tag_int_le_inst` | Definition | 144 | identical: `RefinedC.Typing.type_binop_tunion_tag_int_le_inst`; cost 0 (`priority := 1001 - 0`); `[instance type_binop_tunion_tag_int (LeOp i32)]` |
| `variant` | Definition | 149 | identical: `RefinedC.Typing.variant` (counterpart dictionary); upstream's record over `padded ty (ti_member ti x).2 (ul_layout ti_union_layout)` since run 5's record-items checkpoint (W5 a `def` alias) |
| `subsume_active_union_variant` | Lemma | 161 | identical: `RefinedC.Typing.subsume_active_union_variant` (counterpart dictionary) |
| `subsume_active_union_variant_inst` | Definition | 173 | identical: `RefinedC.Typing.subsume_active_union_variant_inst`; cost 0 (`priority := 1001 - 0`) |
| `subsume_variant_variant` | Lemma | 176 | identical: `RefinedC.Typing.subsume_variant_variant` (counterpart dictionary) |
| `subsume_variant_variant_inst` | Definition | 187 | identical: `RefinedC.Typing.subsume_variant_variant_inst`; cost 0 (`priority := 1001 - 0`) |
| `type_place_variant` | Lemma | 190 | identical: `RefinedC.Typing.type_place_variant` (counterpart dictionary); since checkpoint 27 with upstream's class premise `TCEq (ti_member ti x).1 n` (stdpp's class as iris-lean's `Iris.Std.TCEq` since run 7, the run-4 counterpart replaced; W5 took the equation as an explicit hypothesis) |
| `type_place_variant_inst` | Definition | 206 | identical: `RefinedC.Typing.type_place_variant_inst`; cost 20 (`priority := 1001 - 20`) (`| 20`; the `TCEq` premise selects the member) |
| `type_place_variant_neq` | Lemma | 209 | identical: `RefinedC.Typing.type_place_variant_neq` (counterpart dictionary) |
| `type_place_variant_neq_inst` | Definition | 217 | identical: `RefinedC.Typing.type_place_variant_neq_inst`; cost 50 (`priority := 1001 - 50`) (`| 50`, after the member rule) |
| `tunion` | Definition | 225 | identical: `RefinedC.Typing.tunion` (counterpart dictionary); upstream's `rtype` whose `rty r` is the record over `struct ti_base_layout [tunion_tag ti r; variant ti r (ti_type r)]` since run 5's record-items checkpoint (W5 a `def` alias) |
| `simplify_hyp_tunion` | Lemma | 245 | identical: `RefinedC.Typing.simplify_hyp_tunion` (counterpart dictionary) |
| `simplify_hyp_tunion_inst` | Definition | 251 | identical: `RefinedC.Typing.simplify_hyp_tunion_inst`; cost 0 (`priority := 1001 - 0`; `with 0%N` as `(some 0)`) |
| `simplify_goal_tunion` | Lemma | 254 | identical: `RefinedC.Typing.simplify_goal_tunion` (counterpart dictionary) |
| `simplify_goal_tunion_inst` | Definition | 260 | identical: `RefinedC.Typing.simplify_goal_tunion_inst`; cost 0 (`priority := 1001 - 0`; `with 0%N` as `(some 0)`) |
| `Typeclasses Opaque active_union variant tunion tunion_tag` | opaque | 265 | identical: `RefinedC.Typing.active_union`; all four `def`s; in the `typeclass_instances` database's opaque set (`RefinedC/Typing/Opacity.lean`, the generated table of upstream's set, W7-ltac checkpoint 11) |
| `tunion_info.ti_tags_valid` | field | 56 | identical: `RefinedC.Typing.tunion_info.ti_tags_valid` (counterpart dictionary) |


## Source: wand.v

| Coq item | kind | line | status / Lean counterpart |
|---|---|---|---|
| `wand_ex` | Definition | 11 | identical: `RefinedC.Typing.wand_ex` (counterpart dictionary) |
| `subsume_wand` | Lemma | 22 | identical: `RefinedC.Typing.subsume_wand` (counterpart dictionary) |
| `subsume_wand_inst` | Definition | 34 | identical: `RefinedC.Typing.subsume_wand_inst`; cost 0 (`priority := 1001 - 0`) |
| `simplify_hyp_resolve_wand` | Lemma | 37 | identical: `RefinedC.Typing.simplify_hyp_resolve_wand` (counterpart dictionary) |
| `simplify_hyp_resolve_wand_inst` | Definition | 42 | identical: `RefinedC.Typing.simplify_hyp_resolve_wand_inst`; cost 0 (`priority := 1001 - 0`) (`with 9%N` as `(some 9)`; upstream's comment "must be before `simplify_goal_place_refine_r`" is about the simplification index, 9 before programs.v:857's `10%N`, not a hint cost) |
| `simplify_goal_wand` | Lemma | 45 | identical: `RefinedC.Typing.simplify_goal_wand` (counterpart dictionary); since checkpoint 30 in upstream's `:-` syntax (`and: | drop_spatial; ∀ x, inhale P x; exhale l ◁ₗ ty x; done | return T`; W5 stated the premise as `(□ …) ∗ T` where upstream's `and:` is `∧`) |
| `simplify_goal_wand_inst` | Definition | 51 | identical: `RefinedC.Typing.simplify_goal_wand_inst`; cost 50 (`priority := 1001 - 50`) (`with 50%N` as `(some 50)`, `| 50`) |
| `wand_val_ex` | Definition | 66 | identical: `RefinedC.Typing.wand_val_ex` (counterpart dictionary) |
| `wand_val_loc_in_bounds` | Instance | 86 | identical: `RefinedC.Typing.wand_val_loc_in_bounds` (counterpart dictionary); cost 0 (`priority := 1001 - 0`) |
| `subsume_wand_val` | Lemma | 94 | identical: `RefinedC.Typing.subsume_wand_val` (counterpart dictionary) |
| `subsume_wand_val_inst` | Definition | 106 | identical: `RefinedC.Typing.subsume_wand_val_inst`; cost 0 (`priority := 1001 - 0`) |
| `simplify_hyp_resolve_wand_val` | Lemma | 109 | identical: `RefinedC.Typing.simplify_hyp_resolve_wand_val` (counterpart dictionary) |
| `simplify_hyp_resolve_wand_val_inst` | Definition | 117 | identical: `RefinedC.Typing.simplify_hyp_resolve_wand_val_inst`; cost 0 (`priority := 1001 - 0`) (`with 9%N` as `(some 9)`; upstream's comment as at line 41) |
| `simplify_goal_wand_val` | Lemma | 120 | identical: `RefinedC.Typing.simplify_goal_wand_val` (counterpart dictionary); since checkpoint 30 in upstream's `:-` syntax (`and: | drop_spatial; ∀ x, inhale P x; exhale v ◁ᵥ ty x; done | exhale ⌜v `has_layout_val` ly⌝; return T`; W5 stated the premise as `(□ …) ∗ ⌜…⌝ ∗ T`) |
| `simplify_goal_wand_val_inst` | Definition | 129 | identical: `RefinedC.Typing.simplify_goal_wand_val_inst`; cost 50 (`priority := 1001 - 50`) (`with 50%N` as `(some 50)`, `| 50`) |
| `wand` | notation-abbrev | 56 | identical: `RefinedC.Typing.wand` (counterpart dictionary); an `abbrev` since checkpoint 30 (W5's `def` was opaque to instance search where upstream's notation is transparent: probed with `#synth`, `wand_ex`'s instances fire on `wand P ty` and not on a `def` of the same body) |
| `Typeclasses Opaque wand_ex` | opaque | 55 | identical: `RefinedC.Typing.wand_ex`; a `def`; in the `typeclass_instances` database's opaque set (`RefinedC/Typing/Opacity.lean`, the generated table of upstream's set, W7-ltac checkpoint 11) |
| `wand< P , ty >` | notation | 57 | not-mirrored: `only printing` sugar (`printing_sugar`), the search does not consult it |
| `wand_val` | notation-abbrev | 134 | identical: `RefinedC.Typing.wand_val` (counterpart dictionary); an `abbrev` since checkpoint 30, as `wand` |
| `Typeclasses Opaque wand_val_ex` | opaque | 133 | identical: `RefinedC.Typing.wand_val_ex`; a `def`; in the `typeclass_instances` database's opaque set (`RefinedC/Typing/Opacity.lean`, the generated table of upstream's set, W7-ltac checkpoint 11) |
| `wand_val< ly , P , ty >` | notation | 135 | not-mirrored: `only printing` sugar (`printing_sugar`), the search does not consult it |

## Tagged pointers, bitfields, ownership and unions policy

[AGENT 2026-10-20, history] `bitfield_raw_type`/`bitfield_type` were `def` aliases of the integer refinement until run
5's checkpoint 37 (upstream's records since, and the arithmetic rules' `li_tactic (normalize_bitfield …)` continuation
restored); `simplify_hyp_tagged_ptr_0` took its `CanSolve` equality as an explicit hypothesis until checkpoint 36; the union
records `tunion_tag`,
`variant`, `tunion` were `def` aliases of the integer, padded and struct records until run 5's record-items checkpoint
(the run-4 review's finding 2), and the `case_destruct` form with the `trace_union` payload is upstream's since run 4's
checkpoint 27 (the `union.v` rows).

## Final ownership and array policy

[AGENT 2026-10-20, history] W5's ownership and array rules took the `CanSolve` conditions as explicit pure premises,
expanded upstream's `:-` syntax and represented `sep_list`'s identifier by `Nat` (`array_sep_list`); since W7 run 3
(`own.v`, `optional.v`) and run 4's checkpoint 28 (`array.v`) they are upstream's (the files' rows).
