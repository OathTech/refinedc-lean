# RefinedCFrontend — the stated normalisation of the byte comparison

These are the comparison rules and measurements at the frontend pins recorded
below. For current inputs and reproduction, see [upstream RefinedC reports](../docs/UPSTREAM-REPORTS.md).
The [release punch list](../docs/PUBLIC-ALPHA.md) records differences and
refusals found at later pins.

The W2 exit criterion (plan §4, charter §2) compares the port's `generated_code.v` and `generated_spec.v` with
RefinedC's own output in `tests/upstream-reference/` for the 57 `C_SRC` sources, "under the stated normalisation", which may remove only
what the Cerberus version gap (`f11e6b33` → `b9aeedcb4`, the 41 upstream commits) or a listed recipe difference forces
— identifier numbering, source locations, the order of equal-status declarations — never a semantic difference. This
file states it, once: N1, N2 and N3 below, and nothing else (N3 touches no file of the comparison). Everything not listed is compared byte for byte: every other
location definition (file, start, end), the `file_N` numbering, the `f_local_vars` order, every line break, every
struct layout, every specification, and (beyond the criterion) the 348 `generated_proof_*.v`, which need no
normalisation at all.

`scripts/upstream/check-frontend.sh` applies `scripts/upstream/frontend-normalise.py` to BOTH files before the diff. THE
COMPARISON IS SELF-TESTED at every run — two different oracle files and an altered copy must compare different, an
empty normalised output for a non-empty input fails the run — because its first version was vacuous (a heredoc took
the place of the normaliser's stdin, both sides normalised to nothing, and "identical" could not fail; found by both
fresh reviews of checkpoints 2–3, recorded as finding F13 of the progress note). The result is cross-checked
independently of the normaliser (progress note, checkpoint 4): of the 57 code files 7 are raw-identical and every raw
differing line of the other 50 is an N1 line (98 lines in 49 files) or an N2 line (30 lines in 4 files), none other.

## N1 — the number of an unnamed tag's symbol (identifier numbering)

`struct___cerbty_unnamed_tag_<n>` (`Pp_symbol.to_string_pretty` of an `SD_unnamed_tag` symbol, e.g. `max_align_t`'s
anonymous struct from `stddef.h`): `<n>` is Cerberus's fresh-symbol counter at the symbol's creation. The OCaml driver's
counter is global and has already minted the symbols of the Core standard library and the implementation file when the
C frontend runs; cerberus-lean interns those by hash (`CoreParser.mkSym`) and starts each translation unit's supply at 0
(`frontendTU`, mirrored by `RefinedCFrontend.Pipeline`). Normalised: `__cerbty_unnamed_tag_[0-9]+` ↦
`__cerbty_unnamed_tag_N`. The script checks beside it that the oracle's number minus the port's is ONE constant over
every occurrence of the corpus (483, over 98 occurrences): the two desugarers mint the same symbols in the same order
and only the counter's base differs, so distinct tags stay distinct. N1 is NOT a version-gap difference: TRACED (review
W2-audit-1, reproduced at checkpoint 6) by running the OCaml producer of OUR OWN pin, cerberus-lean 854aaeb65's
`main.exe --pp=ail`, on `examples/queue.c` under the recipe — it prints the oracle's `__cerbty_unnamed_tag_520` (RefinedC's
Cerberus f11e6b33 prints the same), so the number is the OCaml driver's global counter at either version and the port's
differs by its supply from 0. The spec and proof files never print an unnamed tag. This is a difference of the
cerberus-lean pipeline named by the plan (§1: the Cabs JSON producer and the Lean pipeline replace the OCaml driver),
under the charter's "identifier numbering" clause; it is not among the plan's §10 recipe items — a wording tension raised
with the user (progress note, R2.9).

## N2 — the start position of a labeled statement's location (source locations; upstream 853a61ab3)

Upstream `853a61ab3` "(parsing) fix the start locations of labeled statements" (`parsers/c/c_parser.mly`, the only
location change of the parser across the gap) changed the start of a `label:`, `case …:`, `case … ... …:` and
`default:` statement from `$startpos` of the whole production — which, with no attribute before the label, is the END
of the previous token — to the label / `CASE` / `DEFAULT` token. RefinedC's Cerberus (`f11e6b33`) prints the old start
(e.g. `LocationInfo file_1 103 14 104 14` for a `case` on line 104), ours the new (`104 2 104 14`); the end position
is unchanged. Normalised: the port records the coq-pool keys of the PARSED labeled statements it translates
(`AilScase`, `AilScase_rangeGNU`, `AilSdefault`, and `AilSlabel` whose label is not the desugarer's `__cerb_…`;
`refinedc-frontend --labeled-locs FILE`), and for exactly those keys `Definition loc_K : location_info := LocationInfo
file_F L1 C1 L2 C2.` becomes `… file_F _ _ L2 C2.` on both sides: the file and the end position stay compared, and
no other location is touched (no textual shape matching: a `goto` statement, a `for` statement, a Switch's
continuation slot keep their full location). The script prints the number of hidden starts and verifies, for every
key, that the hidden start points at a label token (`case`, `default`, `ident :`) of the preprocessed text, so a port
listing anything else fails the run. In the corpus: 30 keys — `tutorial/t09_switch` 18, `examples/tests` 10
(`case`/`default`), `examples/btree` 1 (`done:`), `examples/mpool` 1 (`exit:`) — and they are exactly the 30 raw
differing non-N1 lines. The desugarer's `__cerb_continueN` labels are not parsed, not listed, and compared in full.

## N3 — a location under RefinedC's include directory prints relative to that directory's parent (a label; a user project)

`[AGENT 2026-10-28]`, R7's review F1. upstream RefinedC's `Filename.relative_path root_dir file` (`main.ml`'s `pp_file_def`
through `coq_pp.ml`) falls back to the file's absolute path when the file is outside the project root; RefinedC's own
include directory is `$OPAM_SWITCH_PREFIX/lib/refinedc/include` (`main.ml`'s `refinedc_include`), so in a user project
upstream RefinedC prints a machine-specific absolute path for every location inside `refinedc.h` (the inlined `copy_alloc_id`).
The oracle shows `"include/refinedc.h"` only because upstream RefinedC's own repository is the project root there
(`rc-project.toml`: `use_rc_include = false`, `include = ["include", …]`). The port, given `--rc-include DIR` (which
the driver (`RefinedCFrontend/Driver.lean`) passes: RefinedC's include directory with its holes in Lean, `RefinedC/include`),
prints a file under DIR relative to DIR's parent — `include/refinedc.h`, the form upstream RefinedC's repository prints — so a
user project's committed generated modules carry no machine or worktree path. A location LABEL only: the `file_N` string of `generated_code`, not a term, not a position; every location's
start and end, every `loc_K`, every `file_N` numbering is untouched. Not applied in the 57-source comparison
(`scripts/upstream/check-frontend.sh` passes no `--rc-include`; the corpus's root is the include directory's parent, so the
label is `include/refinedc.h` either way) nor in the corpus's 16 consumer copies (`scripts/reports/corpus-drift.sh`
through `refinedc-frontend`, where the corpus's `rc-project.toml` makes the root that parent: the copies are unchanged by
N3). Witnesses: `examples/project/ExampleProject/src/{pointers,paper_example_2_1,t03_list}/generated_code.lean`'s `file_0`,
`"include/refinedc.h"` since N3, a worktree's absolute path before it.

A departure in the same label, `[AGENT 2026-11-28]` under the owner's rule that an unambiguous upstream bug is fixed:
`Filename.relative_path` (`extra.ml:103-114`) takes the root for a prefix of the file's path as a string and drops
that many characters and one more, without asking for a separator. With the project root `…/Walk`, a header
`…/WalkExt/inc/ext.h` reached through `-I` prints as `"xt/inc/ext.h"`. The port's `relativePath` (`Main.lean`)
requires the separator: a file that is not under the root keeps the path the preprocessor gave it, as a file anywhere
else outside the root does (`--external DIR=LABEL` names it without a machine path). Both back-ends; no file of the
comparison is outside its root with such a name.

## Not a normalisation: the recipe, and the preprocessed line a location prints

The inputs are produced under RefinedC's cpp command from a scratch copy of its tree (the script's header;
`cerb_wrapper.ml cpp_cmd` + `rc-project.toml`), the producer run with `--nostdinc` (so it adds no include dirs of its
own) and through a wrapper dropping its unconditional `-include builtins.h` (not in RefinedC's recipe; cerberus-lean's
desugarer does not honour `[[cerb::hidden]]`, so those declarations would print as skipped functions and clash with
`include/refinedc_builtins_specs.h`). Before the D20 pin the desugaring and typing ran under cerberus-lean's own `DefaultImpl` (`char` signed,
`CerberusImpl.is_signed_ity`, then a constant of the pinned semantics) while RefinedC's run under `HafniumImpl` (`char`
unsigned) and the port's layouts use `HafniumImpl`'s values as `ail_to_coq.ml` does. It was NOT normalised and not a difference
the 57 sources show, but a DEMONSTRATED semantic difference on other inputs (review W2-audit-1 finding 2; the plan's §10
item "programs whose meaning depends on `char` signedness"): wherever the desugarer evaluates a character constant at
desugar time — a `case` label (`cabs_to_ail.lem:3764`), an array size (`:1908`), an enumerator (`:2772`), each through
`evaluate_integer_constant_expression`'s mini-pipeline, which elaborates the expression to Core
(`translation.lem:212`, `Decode.decode_character_constant`) and runs it, the decoder's wrap under `is_signed_ity Char`
(`decode.ml:201–219`, `CerbDecode.lean:60–66`) being where the signedness enters — the port's value was the signed one.
Witnesses (`frontend/tests/acceptance/a12_char_case.c`, `a13_char_array.c`, both frontends on the same input under
the recipe): `case '\377': … case '\200':` prints `<[ 255 := 0%nat ]> $ <[ 128 := 1%nat ]>` in RefinedC and
`<[ -1 := 0%nat ]> $ <[ -128 := 1%nat ]>` in the port before D20; `int a['\377' > 0 ? 2 : 1];` is `mk_array_layout (it_layout i32)
2` in RefinedC and was `… 1` in the port. (`ail_to_coq.ml`'s `not_impl "constant char"` rejects character constants in
expressions, not the integers the desugarer computes from them.) `[USER 2026-10-29]` The closure is upstream RefinedC's recipe:
the port's route desugars under `HafniumImpl`, as RefinedC's `cerb_wrapper.ml:44` sets it
(`Ocaml_implementation.(set (HafniumImpl.impl))` before its frontend runs), never a normalisation of the printed values.
At the pins before D20 (`03c8b4451` and `77229f846`), typed translation used
signed plain `char` while the port’s layout used unsigned plain `char`. In the
stronger enumerator control, that mismatch survived kernel replay and proved
the wrong C result. Main has pinned a revision with D20 since `9e6cf1b54` and translates under
`CerberusImpl.hafniumImpl`: the port prints 255, 128 and a two-element array
for these witnesses. The comparison with RefinedC's own frontend was rerun on
2026-11-26: both witnesses are identical, and their rows in
`tests/acceptance/EXPECTED` say `accept`. [Witnesses and reproductions](../docs/dev/RELEASE-EVIDENCE.md#c-translation-and-layout)

The Cerberus D20 interface supplies the selection. Its Cabs JSON is
independent of the profile. `Pipeline.lean` selects the Hafnium instance for
desugaring and typing, `AilToCoq.lean` for type interpretation, and the
execution driver receives `--impl-profile=hafnium`. The host preprocessor does
not read the profile, so the port’s `cc -E` recipe adds `-funsigned-char`
(the driver (`RefinedCFrontend/Driver.lean`), the corpus leg and the differential). This is a
departure from RefinedC’s recipe: there, `#if '\377' < 0` is evaluated as
signed while the translation is unsigned. upstream RefinedC comparison scripts keep
RefinedC’s recipe unchanged. The enumerator, switch and array were rerun
through the public tool, and the corpus (65 sources at the time) regenerated byte-identically
apart from the scheduler refusal. The full execution differential was not
repeated; rerun it and explain changed outcomes before updating classifications. [Integration criteria](../docs/PUBLIC-ALPHA.md#2-match-the-program-presented-to-the-verifier) · [Original upstream request](../docs/dev/history/02-cerberus-lean-implementation-switch.md)

Two further refusals depart from RefinedC, which accepts each input and can
prove a false result from it. The translator refuses an identifier that C
resolves to a file-scope declaration while the function has a local or
parameter of the same name (the `AilEident` arm of `AilToCoq.lean`, by
Cerberus symbol identity). It also refuses a unit in which two declarations
with static storage share a name, which happens when a block-scope `static`
is hoisted beside a global or another function’s static. A third input of
this kind, a preprocessor condition on an implementation limit, is refused by
the checker; see "Model differences and refusals in force" below.
[Witnesses](../docs/dev/RELEASE-EVIDENCE.md#preprocessor-limits-and-name-capture)

**Port extension: `//@rc::skip_body`** (`frontend/RefinedCFrontend/SkipBody.lean`).
RefinedC translates every function body in a unit and fails the unit on the
first construct it does not support. The comment annotation
`//@rc::skip_body f g h` (repeatable) names function definitions that are
instead treated as their prototypes: the body’s statements are neither
inspected by the source pre-check nor translated, no `impl_` definition and no
proof module is printed, and no theorem can be stated about the function. A
contract on a named function is an assumption of its callers. This lets a real
source file be the translation input unmodified, from a wrapper that includes
it. The selector is the annotation: a unit without it is translated as before,
and the Coq back-end and the execution harness refuse a unit that carries it.

Nothing is skipped implicitly. A refused body that is not named is still an
error, and so is a name given twice, a name with no definition in the unit, a
name that is not a function of the unit, and a name that is `rc::inlined`.
Like every `//@rc::` line, the annotation is read from the preprocessed text
at the start of a line, so an included header can supply it. Still applied to
a named function: the checks on its signature and attributes, the unit-level
refusals (variadic definitions, clashing static-storage names), and Cerberus’s
own parsing and typing of the body. A struct type declared inside a skipped
body is still printed with its natural layout, without the layout pre-checks;
no translated function can name it.

`refinedc-frontend` lists each named function as `ASSUMED` (it carries a
contract) or `not translated` (it does not), lists a prototype that carries a
contract as `ASSUMED` too, and counts the assumed contracts in its last line. It writes the table
`coverage.tsv` in the unit’s scratch directory: function, then `translated`,
`not-translated` or `declared`, then `theorem-stated`, `manual-proof`,
`trusted`, `inlined`, `none` or `assumed`. The table says what was printed,
not what was proved: whether a stated theorem checks is in the report. A
checked caller’s row does not yet name the assumed contracts it relies on.
RefinedC’s own `rc::skip` and `rc::trust_me` are different: both still
translate the body. Results that rely on this annotation are not
upstream-parity results.

Ambiguous annotations (a string with more than one complete parse; an antiquotation with more than one) are a FINDING:
the exe refuses to write. Under `--lenient-locs` the first parse in rule order is written, which is not the derivation
Earley keeps (it merges derivations per span by its own order), by any shared principle: lenient output on such a program
is not RefinedC's translation.

RefinedC prints the line of the LEXING position (the preprocessed file); the Cabs JSON carries only the SOURCE line and
column (finding F1): the preprocessed line is RECONSTRUCTED, not normalised, from the cpp output by inverting the
lexer's line map (`LineMap`). Where a `_Pragma`-expanding macro gives one source line several preprocessed lines, the
candidate is chosen by three rules: the kind of boundary the position is on its line decides first — a token start
for a start, a token end for an end; failing that any token boundary; failing that a line the column fits (a `#` line
carries no token); a region's end is never before its start (the earlier candidates are excluded); within the decided
kind, the enclosing statement's or expression's region breaks a tie (never a filter: a desugarer-made location may lie
outside). A position left ambiguous, a candidate fitting no rule, or a position without a preimage, is a FINDING: the
exe prints it and refuses to write (exit 1; `--lenient-locs` overrides), so the differential fails that source. On the
57 sources no finding remains; the rules are reconstruction heuristics over lossy input and stand only as far as the
oracle comparison checks them.

## D — departures from RefinedC's frontend, each ratified by the user (AGENTS.md, "Upstream fidelity and examples")

Not normalisations: places where the port deliberately does NOT reproduce RefinedC's frontend, because the frontend has
a bug that blocked us. Each is ratified fix by fix, has an acceptance witness whose EXPECTED verdict is `accept-policy`
(the port writes, RefinedC's frontend dies) or `accept-policy-differs` (both write; `generated_code.v` differs exactly by
the policy's lines, pinned line by line in `tests/acceptance/<witness>.policy.diff` — the port's against RefinedC's — so
that any other difference, or none, fails the check: D2, where the frontend writes wrong code rather than dying), and a
row in `docs/dev/UPSTREAM-TRAY.md` — with the filing draft under `docs/dev/upstream-tray/` — until RefinedC has the fix, at which
point the entry is retired and the witness becomes `accept`. The 57-source comparison is unaffected: none of RefinedC's
sources exercises the construct (the check proves it at every run).

### D1 — compound assignment with a pointer left operand (`p -= n`), ratified 2026-10-20

`ail_to_coq.ml:1156-1161` (the compound-assignment typing's `Sub` arm) tests `is_pointer0 gty2`, the right operand, and
otherwise calls `usual_arithmetic gty1 gty2`; for `p -= n` the left operand is the pointer, so the helper is called on a
pointer and fails its precondition (RefinedC's frontend dies with an uncaught `Failure`; the port, which transcribed the
arm verbatim, panicked in the same helper). The `Add` arm tests the left operand and is right. The port now tests the
left operand in the `Sub` arm too (`AilToCoq.lean`, the `.Sub0` case): pointer `-=` integer has the pointer's type,
pointer `-` pointer `ptrdiff_t`, as C17 6.5.16.2 and 6.5.6 give. Witness `tests/acceptance/a22_ptr_compound_sub.c`
(from libxml2 2.9.14 `parserInternals.c:357`, found by the fragment census). Applies in both modes. Not yet reported to RefinedC; it is listed in `docs/dev/UPSTREAM-TRAY.md`.

### D2 — a null pointer constant spelled as an integer in a pointer slot, ratified 2026-10-27

`[USER 2026-10-27]` (the complete fix in its restricted
form, one policy for the four arms). RefinedC's frontend supplies the goal type of a returned, assigned or passed
expression only when the slot's op-type is `OpInt` or `OpBool` — `ail_to_coq.ml:1086–1095` (the `AilSreturn` arm),
`:1126–1131` (the assignment arm), `:757–758` and `:881–882` (the argument arms of a direct call and of a call through
a function pointer) — so the end-of-expression conversion (`:724–729`, `translate_expr`'s cast when the goal and the
result op-types differ) is never reached for a pointer slot, and the conversion C requires there is not inserted: C11
6.8.6.4¶3 (a return expression "is converted as if by assignment to the return type"), 6.5.16.1¶2 (simple assignment),
6.5.2.2¶7 (each argument, to its parameter's type), with 6.3.2.3¶3 making the integer constant `0` a null pointer
constant that converts to the null pointer. `return 0;` in a pointer-returning function therefore lowers to
`Return (i2v 0 i32)`, `p = 0;` stores the integer, `f(0)` passes it: four bytes where a pointer is expected (the initialiser
arm, `:1421`, and the conditional arm, `:575–576`, pass the full op-type and convert). On RefinedC's own side the gap
fails closed (no typing rule puts `0 @ int i32` into a pointer type). Found by the simulation worker
(`w4-shared-heap-simulation` 61a2f223) and reproduced with RefinedC's own built frontend. Applies in both modes.

The port (`AilToCoq.lean`, `nullConstGoal` at the four arms) supplies the slot's `OpPtr` goal when the expression's
op-type is `OpInt _`, nothing else: `translateExpr`'s end conversion then emits `UnOp (CastOp PtrOp) (IntOp it) e` — the
upstream RefinedC's own spelling of an explicit `(T *)0`, which Caesium's `CastOpIP` (`lang.v:365–376`) evaluates to `NULL_loc` and
`type_cast_zero_ptr` (`own.v:567–575`; ported, `RefinedC/Typing/NullPointer.lean:208`) types as `null`: no new semantics, no
new typing rule, on either side. Not in D2: a pointer-typed expression at these arms keeps upstream RefinedC's `None` (a
pointer-to-pointer conversion is the identity in Caesium, `CastOpPP`, and supplying the full op-type would wrap every
`return NULL;` — `(void*)0`, `OpPtr LVoid` — in a cast and move up to twenty of the 57 sources), the
compound-assignment arm (`:1168–1173`: pointer arithmetic, no null constant), the initialiser and conditional arms. An
integer-typed expression in a pointer slot that is not a null pointer constant is a constraint violation the pinned
Cerberus frontend rejects before the port runs, so the restriction to `OpInt _` reaches exactly the null constant.

Witnesses, one per arm, each `accept-policy-differs` with its pinned diff (the port's normalised `generated_code.v`
against RefinedC's: one line each, the port's `UnOp (CastOp $ PtrOp) (IntOp i32) (LocInfoE loc_n (i2v 0 i32))` where the
upstream RefinedC writes `i2v 0 i32`; the spec identical): `tests/acceptance/a23_null_return.c` (the return arm; a reproducer from the downstream simulation work, copied with its provenance), `a24_null_assign.c`
(`p->next = NULL;`), `a25_null_call_arg.c` (`is_end(NULL)`), `a26_null_fnptr_arg.c` (`check(NULL)` through a function
pointer). The Lean back-end prints the cast as the corpus's explicit ones (`UnOp (CastOp <| PtrOp) (IntOp i32) …`,
L-dollar). The 57-source comparison is unchanged (57 identical at this policy's commit: none of the 57 has an
integer-typed expression at a pointer slot — the 19 literal-zero returns are all in `int` functions), the printed corpus
under `RefinedCExamples/` unchanged by construction (the consumer's and the derivations' drift checks). Not yet
reported to RefinedC: the draft is `docs/dev/upstream-tray/01-refinedc-null-pointer-constant-conversion.md`, checked 2026-12-10.

## Inputs refused to preserve the C program or contract

The pinned RefinedC frontend checks the fourth argument of strong
compare-and-exchange twice. Its Caesium CAS models sequential consistency
on success and failure. The port checks the fourth and fifth arguments
independently before emitting CAS in either output mode. The
[coverage specimens](../tests/features/COVERAGE.md#failures-requiring-investigation)
exercise a sequentially consistent call and three calls with relaxed failure.

The translator refuses annotations it can detect as discarded. At the previous
pin, eight tested postcondition placements could disappear earlier. The
[release evidence](../docs/dev/RELEASE-EVIDENCE.md#annotations-and-generated-contracts)
records the control and the correction described below.

For a tagged union, `tagged_union` must be the only annotation on its
wrapper struct. The port enforces this in either source order. On function
calls, `annot_args` attaches every supplied payload to its argument, as
specified in the pinned RefinedC annotation grammar. The original lowering
could drop all but one payload.

Both output modes refuse compound and postfix updates whose duplicated
evaluations can differ, unsupported variadic uses, and annotations for which
no struct body or model would be emitted. The atomics qualifier
workaround runs before the pinned desugarer. The
[release punch list](../docs/PUBLIC-ALPHA.md#2-match-the-program-presented-to-the-verifier)
records the accepted forms and the commands that reproduce the differences.

A `switch` whose `default` label is followed by a `case` label is refused with
its location (`Not implemented: a case label after the default label of its
switch`). RefinedC's frontend dies there on `assert false`
(`ail_to_coq.ml:1354`), which the port used to reproduce as an internal error.
Nothing new is translated. The refusal is a line of the table in
`tests/cli/test_controls.py`.

Unary `+`, `-` and `~` on an operand narrower than `int` (`unsigned char a;
int r = ~a;`). RefinedC's frontend applies the operator at the operand's type
(`UnOp NotIntOp (IntOp u8) …`) and uses the result at the promoted type with
no conversion (`ail_to_coq.ml:474–488`), so the value differs from C's and
every proof about such a function is stuck. [USER 2026-11-28] The default mode
translates the integer promotion (C17 6.3.1.1¶2, 6.5.3.3): the operand is
converted to the expression's type, which is the promoted type, as the
operands of the binary operators are, and the operator is applied there
(`UnOp NotIntOp (IntOp i32) (UnOp (CastOp <| IntOp i32) (IntOp u8) …)`; `+a`
is the conversion alone). The upstream-compatible mode, and so the Coq
back-end, refuses the operator with its location: it does not translate
differently from upstream. An operand whose type is the expression's is
translated as upstream translates it in both modes, so the corpus is
unchanged. A `_Bool` operand is converted the same way; `~` or `-` on the
resulting boolean-typed integer is proved in the default mode with the
`BoolArith` extension rules and is stuck without them (fails closed). The compat mode's refusal is a line of the
table in `tests/cli/test_controls.py`.

A compound literal of scalar type (`&(int){3}`, `(int){3}`) is refused with
its location, in both modes. RefinedC's frontend translates every compound
literal as its initialiser (`ail_to_coq.ml:631`, `AilEcompound(q,c_ty,e) ->
translate e (* FIXME? *)`), which is right for a struct value and gives the
address of, or a load from, the integer 3 for a scalar: the generated program
stores an integer into a pointer slot. A struct compound literal used as a
value is translated as before; an array or a union literal is refused by its
initialiser's arm. No corpus source has a scalar compound literal, so the
byte comparison is unaffected. The refusal is a line of the table in
`tests/cli/test_controls.py`, in both modes.

### Model differences and refusals in force

**Two modes.** [USER 2026-11-28] Matching upstream binds the
upstream-compatible mode only. The frontend option `--compat`
(`refinedc-frontend --compat`, or `compat = true` in
`rc-project.toml`) selects it, and the Coq back-end, which exists for the
comparison with upstream's output, is always in it. There the translation is
upstream's: evaluation order, block-scoped locals and `const` are translated
as RefinedC translates them, RefinedC's two extra analyses (`frontend/warn.ml`)
run as it has them and print warnings, `--no-extra-analysis` turns them off,
and where RefinedC's frontend has a bug this port fixes the input is refused
instead of translated differently, except two corrections that apply in both
modes: D1 and D2 above have no `compat` guard. The default mode is not bound to upstream:
it does not prove what its analyses can tell is false for C, so the findings
below are refusals there. [AGENT 2026-11-28] Whether a finding of the default
mode refuses or warns is one definition, `ExtraAnalysis.defaultModeRefuses`.
The option is one half of a project's switch: the driver (`RefinedCFrontend/Driver.lean`) passes
it for a project with `compat = true` and makes that project's generated
specification modules import `RefinedC.Compat`, this port's counterparts of upstream's rules with no extension,
where a default-mode project's import `RefinedC`, which adds the extensions.
The frontend itself prints neither import line. Caesium is the same in both
modes (`docs/SETUP.md`, "Two modes").

A warning is one line on stderr, `[location] Warning: text`; it does not stop
the translation or change the exit status, and `refinedc-frontend`
relays it and counts it in its last line.

Each item below came from a false result found through the public checker on
2026-11-27 and has a line in the refusal table of
`tests/cli/test_controls.py`, for the default mode.

**The upstream-compatible mode's two analyses** (`ExtraAnalysis.lean`,
`upstreamWarnings`). `warn.ml` is ported as it is, with its texts ("the
address of a block-scoped variable may be escaping", "a function call
potentially introduces non-determinism"), each followed in parentheses by
what a user can do. As in `main.ml` they run before the translation, so a
source the translation then refuses has its warnings printed first. The scope
is upstream's: the escape analysis warns at an assignment whose right side
may point to an object that dies before the object the left side designates,
which includes a parameter or a local of the outermost block stored in a
global or through an unknown pointer, and the address of a global stored
through an unknown pointer (`warn.ml`'s `Wild, _ -> true`); the decay of an
array is not an address; a pointer holds what the last variable recorded for
it holds. The order analysis looks at the two operands of every binary
operator (`&&`, `||` and the comma included, since `taint_expr` does not
consult `is_unseq`), not at call arguments, assignments or initialisers;
"anything" aliases every object, a function's own locals included, so
`setl(1) + setl(2)` warns when `setl` assigns a local. Three things are kept
that `warn.ml` does not have, each where `warn.ml` ends in a failed assertion
or a panic: an `AilSmarker` statement is walked through and an Ail node the
translation refuses contributes nothing; an identifier no scope holds is
"anything"; and calls are resolved until none remains, where `warn.ml`
resolves two levels and `may_alias` then fails its assertion on a call that
is left (`deep1(1) + deep1(2)` with `deep1` calling `deep2` calling `deep3`:
native RefinedC 2e89846b ends with `warn.ml`, line 530, `Assertion failed`).
Wherever `warn.ml` ends normally the warnings are the same. Checked against
native RefinedC 2e89846b on 2026-11-28: the same warnings at the same
positions in the same order on 407 sources (the feature suite's and the 108
programs of 2026-11-27) and on a file written to exercise each rule. The
corpus has 3 warnings, all of the order analysis, in
`linux/casestudies/pgtable.c` (lines 83 and 112).

**Attribute namespaces** (`Pipeline.lean`, `checkSourceConstructs`; both
modes). `[[rd::ensures("{False}")]]`, a misspelt `rc::`, is ignored and the
function proved against the weaker contract. Standard C ignores an attribute
it does not know and so does RefinedC, so this is not a refusal: an attribute
whose namespace is not `rc`, `gnu` (or `__gnu__`) or `clang` gets the warning
"attribute [rd::ensures] is in a namespace this tool does not read and is
ignored; if it is a RefinedC annotation, spell it [rc::ensures]". An
attribute with no namespace is untouched. RefinedC prints nothing.

**Unspecified evaluation order** (`ExtraAnalysis.lean`, `unsequenced`).
With `next` returning `*p` and incrementing it, `sub(next(&n), next(&n))` and
`next(&n) - next(&n)` were proved to be -1; GCC evaluates the arguments right
to left and returns 1. RefinedC's frontend has an analysis for this
(`warn.ml`, "a function call potentially introduces non-determinism") whose
finding is a warning, and which looks only at the operands of binary
operators. The upstream-compatible mode has that analysis and that warning.
The default mode raises its finding as a refusal and looks at every group
of operands C leaves unordered: the operands of a binary operator other than
`&&`, `||` and the comma, the two sides of an assignment, the called
expression and arguments of a call, and the initialisers of an aggregate. A
group is refused when one operand may modify an object that another reads or
modifies. As in `warn.ml`, an object is a named variable or "anything" (every
access through a pointer, an array element, `p->f`); a function with no
definition in the unit, and a call through a pointer, may store anywhere.
Where `warn.ml` is silent the default mode is not: `x++` is a store, an lvalue
conversion carries what computing the lvalue does, an assignment's own store
is compared with the side effects of its operands (`i = i++`), and a
function's effects are closed over all its callees, not one level.

One refinement departs from `warn.ml` in the other direction. "Anything" does
not include a local or parameter of the current function whose address is
never taken (no `&x`, no array decay), because no pointer can designate it.
Without it, `*t = f(k)` is refused (reading the local `t` against whatever `f`
stores), which hits five corpus sources: `examples/btree.c:312`,
`examples/scheduler/include/fdsched/scheduler.h:67`,
`linux/casestudies/pgtable.c:99`, `tutorial/t08_tree.c:119` and
`tutorial/t11_tree_set.c:125`. With it the corpus is unaffected.

Over-refused: two calls among unordered operands when one is to a function
defined elsewhere, or one that writes through a pointer or to a global, and
the other touches memory at all (`ext(a) + ext(b)`); a read through a pointer
beside such a call (`*p + ext(1)`). The result may not depend on the order:
the feature case `semantics.call_order` (`next(&n) + next(&n)`, which is 1 in
both orders) is refused in the default mode. Fix by evaluating into locals
in separate statements.

**Block-scoped locals** (`ExtraAnalysis.lean`, `escapes` and `reentered`).
The translation, like RefinedC's, allocates every local of a function once,
at entry, and frees it at return; a declaration without an initialiser is no
statement. Three programs were proved to return 5 where C gives an
indeterminate value or has no defined behaviour. The default mode refuses
them; the upstream-compatible mode translates them and warns about the first
(the other two are outside `warn.ml`):

```c
int f(void) { int *p; { int n = 5; p = &n; } return *p; }
int f(void) { int i = 0;
again:  { int x; if (i == 0) { x = 5; i = 1; goto again; } return x; } }
int f(void) { int i = 0;
again:  if (i == 1) goto in;
        { int x = 5; i = 1; goto again; in: return x; } }
```

*The address of a block-scoped variable.* RefinedC's second analysis
(`warn.ml`, "the address of a block-scoped variable may be escaping") is the
basis of the default mode's refusal: at an assignment, what the right side may
point to must not die before the object the left side designates. As in
`warn.ml` a pointer is followed through direct assignments and initialisers
only, in the order the statements are written. Two differences. The decay of
an array counts as its address (`p = b`). Only a local of a nested block is
reported: a parameter or a local of the outermost block dies at the return in
the translation as in C, so `g = &n` there is not this fault. Not covered,
as in `warn.ml`: an address that leaves through a call (`p = id(&n)`,
`set(&p, &n)`), through a struct returned by value, or by an assignment that
is written before the one that stores the address and executed after it (a
loop). Counting a pointer-returning call as returning any pointer argument
was tried and refuses `examples/btree.c:363` and
`examples/VerifyThis2021/challenge2.c:80`. Over-refused: an address stored in
a longer-lived pointer that is not used after the block.

*Jumps past a declaration.* Refused: a `goto`, or a `switch` to one of its
`case` or `default` labels, that enters the scope of a variable past its
declaration, when the variable is named at or after the target, or the target
lies between a label and a later `goto` to it. Over-refused: the first such
jump of an execution, where the translation's variable is uninitialised too,
and a use that no path from the target reaches. A jump past a declaration to a
label after which the variable is not named (`goto done;` before later
declarations, `examples/btree.c:329`) is accepted.

*Declarations passed again.* Refused: a declaration without an initialiser
between a label and a later `goto` to that label, whether or not the variable
is assigned before it is read.

*Declarations in a loop body.* [AGENT 2026-11-28] A declaration without an
initialiser in the body of a `while`, `for` or `do` loop, at any depth, is
refused when the annotations of that loop carry the variable's value from one
iteration to the next. What a loop head keeps is what its annotations state:

- A loop with no annotation gets the invariant "every local is
  uninitialised", and an invariant gives every local that `rc::inv_vars` does
  not name the type `uninit`. The value is forgotten at the head, as in C.
  Accepted.
- `rc::inv_vars` names the variable. Refused, whatever type it gives. On a
  `do` loop, whose head is its condition and is first reached after the
  body, and on a loop whose body a `goto` enters, `x : {5} @ int<i32>` held
  at the head and `int x; if (i == 0) x = 5; else return x; i = 1;` was
  proved to return 5. On a `while` or `for` loop entered at its head the
  variable is uninitialised when the invariant is first established, and the
  type must hold of it then: `{5} @ int<i32>` is stuck there, and a type
  conditional on the iteration is established and then stuck where the
  variable is read, because the automation does not reduce it. That is no
  guarantee, and naming a variable that is uninitialised at every head has
  no use, so the rule does not look at the kind of loop.
- `rc::block` takes for its invariant everything that holds when the head is
  first reached. In a `while` or `for` loop entered at its head that is
  before the declaration: the variable is uninitialised then and at every
  later arrival. Accepted; this is `examples/mpool.c:411`–`414`. In a `do`
  loop, and in a loop whose body is entered from outside it by a `goto` or a
  `case` of an enclosing `switch`, it is after the declaration, and the false
  program above was proved. Refused.

Over-refused: the variable named by `rc::inv_vars` of a loop entered at its
head (above); under `rc::block` on a `do` loop or a loop entered by a jump, a
variable that is assigned before it is read in every iteration. Not detected: an annotation that names the translation's
own variable (`local_x`) in `rc::constraints` instead of `rc::inv_vars`. In
an invariant that is a second ownership of a variable the invariant already
holds as `uninit`, and it cannot be established; under `rc::block` on a loop
entered at its head it has to hold of the uninitialised variable, as above.
No false contract was built that way. No corpus source and no case of the
feature suite is refused by the rule.

**`const`** (`AilToCoq.lean`, the `AilEcast` arm). `const` is not modelled:
`const int n = 7; int *p = (int *)&n; *p = 8; return n;` was proved to return
8, where the write is undefined in C. In the default mode the translator
refuses a cast between pointer types that removes `const` from the
pointed-to type; the upstream-compatible mode translates it, and `warn.ml`
has no analysis of it, so nothing is printed. An implicit
conversion that does so is a constraint violation the Cerberus frontend
already rejects. The corpus has no such cast. Over-refused: casting away
`const` on a pointer to an object that was not defined `const`, or without
writing through the result (`free((void *)p)`). Not covered: a qualifier at a
deeper level of the type, and a pointer laundered through an integer, a union
or `memcpy`.

**Preprocessor conditions** (`RefinedCFrontend/Driver.lean`, `preprocess`; refused in
both modes [USER 2026-11-28]). The recipe
runs `cc -E -undef` over the runtime's headers, where a limit such as
`INT_MAX` is a placeholder (`__cerbvar_INT_MAX`) the translation resolves and
no macro describes the target. An identifier that is not a macro reads as 0
in `#if`, so `#if INT_MAX >= 2147483647`, `#if CHAR_BIT == 8`,
`#if __SIZEOF_LONG__ == 8` and `#if __BYTE_ORDER__ == __ORDER_BIG_ENDIAN__`
took the wrong branch, `#if defined(__LP64__)` and `#ifdef __CHAR_UNSIGNED__`
likewise, and a function returning the selected value was proved.

The checker preprocesses each source a second time and discards the output;
the recipe that produces the translated text is unchanged, so the corpus and
the feature suite translate to the same modules. The second pass refuses two
things. With `-Wundef`, a `#if` or `#elif` that evaluates an identifier that
is not a macro at that point (the operand of `defined` is not evaluated, nor
is the right side of `defined(X) && X > 1` when `X` is undefined). With
`#pragma GCC poison`, any use, `#ifdef` and `defined` included, of a name by
which a compiler describes its target (`targetMacros` in `Driver.lean`): the
`__LP64__` and `__SIZEOF_*__` families, `__CHAR_BIT__`, `__CHAR_UNSIGNED__`,
the byte-order names, the `__*_MAX__` and `__*_WIDTH__` limits.

Two exemptions. A macro by which a compiler names itself (`__GNUC__`,
`__clang__`, `_MSC_VER`, …; `compilerIdentity` in `Driver.lean`) may read as 0,
under the standing decision that the program verified is the one a compiler
that is none of those would compile; without it the headers of the libxml2
example are refused (`xmlexports.h:42`, `libxml.h:70`). The runtime's own
headers are system headers in the second pass, so their two such conditions
are not reported: `stdint.h:257` (`#if UINTPTR_MAX == UINT64_MAX`, which
reads 0 == 0 and selects the `L` suffixes, right for this target) and
`stdio.h:73` (`#if __bmc_cerb__`). They are pinned sources.

Over-refused: `#if FEATURE` with `FEATURE` undefined, which is standard C and
means 0 to every compiler; define it (`-D FEATURE=0`, or `define =
["FEATURE=0"]` under `[cpp]` in `rc-project.toml`; the refusal says so). A limit in a condition
is refused even when the branch taken happens to be right. Not covered: the
feature tests `__has_attribute`, `__has_builtin` and `__has_include`, which
answer for the host compiler, and `__STDC_VERSION__`, which is the host's
default. An earlier attempt at the first check was withdrawn because a unit
can silence it (`#pragma GCC diagnostic ignored "-Wundef"`,
`#pragma GCC system_header`); that is still so, and is not defended against:
the checker guards against mistakes, not against a source written to defeat
it. `-ftrack-macro-expansion=0` and the poison pragma are GCC's (Clang has
the pragma; the flag was not tried there). The comparison scripts under
`scripts/upstream/` keep RefinedC's recipe and are unchanged.

### Annotation and layout corrections

This section describes the corrections reviewed as `4572443` and now on main.
They arrived with the D19 pin and hold at the D20 pin.

The port refuses RefinedC annotations that would otherwise be discarded.
Cerberus `77229f846` places attributes after a function name in the ordinary
function contract. It labels attributes written in other positions with their
source placement. The shared translator refuses `rc::` in these unhandled
positions, on typedefs and on flexible array members. Its attribute decoder
also requires plain string literals where a payload is present. A compound
statement cannot pass its own annotations to the next loop. A block introduced
when Cerberus lowers an annotated `for` retains the loop annotation. The
[release evidence](../docs/dev/RELEASE-EVIDENCE.md#annotations-and-generated-contracts)
gives the negative controls and their public verification commands.

The port refuses the GNU `packed` and `aligned` attributes on the preprocessed
Cabs tree, before Cerberus can fold a layout-dependent constant. The check
uses the decoded namespace and attribute identifier, including GCC's
double-underscore aliases. Ordinary natural layouts retain the RefinedC
translation. The [source controls](../docs/dev/RELEASE-EVIDENCE.md#layout-controls)
distinguish this refusal from ISO C member alignment.

**GNU attributes** (`Pipeline.lean`, `checkSourceConstructs`,
`harmlessGnuAttributes`; `[AGENT 2026-12-01]`, on the owner's instruction to
refuse the attributes that change the program's meaning). RefinedC reads the
`rc` namespace alone (`ail_to_coq.ml`, `collect_rc_attrs`) and passes over
every other attribute without a message. What reaches the port is narrower
than GNU C: the pinned Cerberus parser refuses `__attribute__((...))` in
every position and an attribute argument that is not a string literal, so
`mode(DI)`, `vector_size(16)`, `cleanup(f)`, `aligned(8)`,
`format(printf, 1, 2)` and `nonnull(1)` stop at the parser. An attribute
spelt `[[gnu::name]]` or `[[gnu::name("text")]]` is carried on the Cabs tree.
The default mode keeps an allowlist of the `gnu::` and `clang::` attributes
that change nothing the model describes (the double-underscore spellings
included) and refuses every other one by name, so an attribute nobody
classified is not passed over:

| Attribute | Default mode | Reason |
| --- | --- | --- |
| `packed`, `aligned` | refused, in both modes | change a layout (above) |
| `weak` | refused | the definition proved can be replaced at link time; a weak declaration can be null |
| `alias`, `ifunc` | refused | the symbol is another definition, or chosen at load time; the declaration's contract is about neither |
| `constructor`, `destructor` | refused | the function runs before `main` or after it returns, which no theorem about `main` accounts for |
| `noreturn` | refused | returning is undefined in GNU C and is a return in Caesium |
| `naked` | refused | the body has no prologue and may only be assembly |
| `transparent_union` | refused | changes how an argument of the union type is passed and which argument types are compatible |
| `section` | refused | an object placed in a section such as `.noinit` is not zero-initialised, which the model assumes of static storage |
| `nonnull`, `pure`, `const` | refused | promises to the compiler: a program that breaks one is undefined in GNU C and defined in the model |
| any other attribute not listed below | refused | not classified |
| `unused`, `used`, `deprecated`, `warn_unused_result`, `format`, `format_arg`, `fallthrough` | accepted | diagnostics only |
| `always_inline`, `noinline`, `cold`, `hot` | accepted | optimisation hints |
| `visibility` | accepted | symbol visibility in the object file; Caesium has none |

`mode`, `vector_size` and `cleanup` would be refused by the same rule if the
parser carried them. The upstream-compatible mode ignores an attribute off
the list as RefinedC does and adds a warning that names it, on the channel
of the attribute-namespace warning above; the Coq back-end is always in that
mode. No corpus source and no example project uses such an attribute. The
feature cases are `frontend.gnu_weak`, `frontend.gnu_noreturn` and
`frontend.gnu_unused`; two refused attributes are lines of the table in
`tests/cli/test_controls.py`. `section` and the three promises left the accepted
list on 2026-12-01 [USER, relayed]: a problematic attribute is refused
rather than accepted with a caveat. Not read: Clang's namespace spellings
`__clang__` and `_Clang` (the unknown-namespace warning), and an attribute
without a namespace other than `noreturn` on a definition.

**`_Noreturn`** [USER 2026-12-01, relayed]. Caesium has no `_Noreturn`, as
upstream's has none: a function that returns where C says it must not is a
return in the model. The default mode refuses a function that is defined in
the unit with the keyword (`AilToCoq.lean`, on Ail's flag; `noreturn` of
`<stdnoreturn.h>` is the keyword) or with the standard attribute
`[[noreturn]]`, `[[__noreturn__]]` or `[[_Noreturn]]` (`Pipeline.lean`: Ail
does not carry the attribute), with one message naming the function. A
declaration is accepted, since the unit says nothing about its body (the C
library's `abort` and `exit`), and so is a definition named by
`rc::skip_body`. `gnu::noreturn` is refused wherever it is written, by the
attribute rule above. The upstream-compatible mode is unchanged. Feature
case: `frontend.noreturn_keyword`.

ISO C `_Alignas` on a member is checked against the natural layout from the
RefinedC translator. The aggregate base and field offset must both guarantee
the requested alignment. The port retains numeric literals and Cerberus
integer built-ins (including macro expansions) from the source and checks a
single type-valued requirement against its resolved AIL type. Zero has no
effect. The port refuses other constant expressions, lists mixing type and
numeric requirements, and multiple type requirements: folding in Cerberus
can erase the type or value needed to check their meaning. Type alignment
evidence covers the translated integer, pointer, array and aggregate layouts.
For a flexible member, AIL has no slot for a type-valued alignment, so that
form is refused. A flexible member must also fit the fixed aggregate's
alignment. Unions needing tail padding are refused because the Caesium union
layout takes the maximum member size. Translating a by-value atomic struct or
union layout is refused because its representation can differ from that of
its non-atomic type. The existing refusal for the `_Alignof` expression
also applies before constant folding. Each source `sizeof` needs a distinct
source position. Translating the corresponding AIL expression checks the
operand layout and discharges the occurrence. A folded or discarded size with
no such witness refuses the translation unit, even for an ordinary integer.
This affects the scheduler message buffer's constant array bound.
The [upstream tray](../docs/dev/UPSTREAM-TRAY.md)
records the source-level size witnesses for both defects in RefinedC and the
separate loss in Cerberus.

The D19 provider itself refuses `#pragma pack`, `cerb::with_address`, a
qualifier-form atomic parameter, a block-scope `_Atomic` qualifier with a
pointer declarator, and qualifiers inside array-parameter brackets. Its
consumer note is `lean_frontend/docs/2026-11-20_consumer-note-refinedc-lean-attribute-carriage.md`
at the Cerberus pin.
