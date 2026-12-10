# Public research alpha punch list

**Releases and what is claimed.** A release is an annotated tag on `main`,
and its claimed trust check is recorded in the tag's message, by tree hash:
the tree that is checked is the tree that is released. `scripts/check.sh`,
run in Lake's sandbox on Linux, prints `TRUST: GREEN (tree <hash>; …)`;
`git rev-parse '<tag>^{tree}'` gives the hash to compare. What has been
checked is what the message of the latest release tag states, for that tag's
tree; an untagged commit, on `main` between releases included, carries no
claim. The first release is `v0.0.1` (pre-alpha), tagged on 2026-12-09 on a
fresh history (section 4). The first-project rehearsal has run twice on macOS,
reaching goals 3 to 10 on 2026-12-03 and goals 1 and 2 on 2026-12-09 at the
Cerberus revision pinned in `v0.0.1` (`3d07098b`); and the frontend gate
(`scripts/check-frontend.sh`) passed on Linux at that pin. No work item is
listed as blocking, and the reports run on 2026-12-09 are green. The known
limits and open items below are the conditions a pre-alpha user should read.

Commit hashes of this repository that this document cites (for example `2c24a081`) are of the development history before the first public commit, which is not published: they are kept as a record and cannot be looked up in the public repository. Hashes of other projects (RefinedC `2e89846b`, the pinned cerberus-lean `3d07098b`, Lem, Iris, Mathlib) are those projects' own and are public.

The whole list was checked, entry by entry, against `main` at `e153947e` on
2026-12-09: by reading the tree, by searching it, and with the reports, which
were run at that revision on Linux (`scripts/report.sh`, alone and with
`--upstream` and `--differentials`; `scripts/reports/proof-table.py` with
upstream's sources present; the feature suite's Lean side with `--compare`).
Their verdicts are in
[UPSTREAM-REPORTS.md](UPSTREAM-REPORTS.md#the-run-of-2026-12-09). The trust
check and the frontend gate were not run for it. Earlier runs of the trust
check on the development history are dated records in
[dev/RELEASE-EVIDENCE.md](dev/RELEASE-EVIDENCE.md#trust-checks-in-the-development-history);
none of them is a claim about a released tree.
An entry that could not be checked on this machine says so.

Each item is marked **Open**, **Fixed** or **Decision** (the owner's call).
*Reproduced* means the behaviour was observed through the public tool.
*Reported* means a review found it by reading code and nobody has run it.
Identifiers such as B3 or D1 name the item of the
[remediation plan](dev/history/RELEASE-REMEDIATION.md) that holds the detail, and the
[evidence record](dev/RELEASE-EVIDENCE.md) holds witnesses and reproductions.
A figure with a date is the record of a run on that date and was not measured
again for this revision.

## What blocks the release

**Owner actions.**

1. Done for `v0.0.1` on 2026-12-09, and to be done for each release:
   `scripts/check.sh` is run in its own sandbox on the release tree and the
   verdict line, `TRUST: GREEN (tree <hash>; …)`, is put in the tag's
   message. Nothing is recorded in the tree: a commit made after the check to
   record it would change the tree that was checked.
2. Done on 2026-12-07: the pin is a Cerberus revision (`3d07098b`) that
   removes the Bash 4 construct and the case-colliding file names
   (section 4, B3), and that revision is on the public remote.
   `scripts/check-frontend.sh` passed on the repin on Linux, with the
   committed generated modules unchanged. On macOS it was run on 2026-12-09
   (item 3). The repin changes the frontend's dependency only: no source,
   lakefile or manifest of the root package, so it changes nothing that the
   trust check covers.
3. Done on 2026-12-09: goals 1 and 2 of the rehearsal
   ([dev/REHEARSAL.md](dev/REHEARSAL.md)) were reached on macOS (arm64) at
   the new pin, on `main` at `5a96193c`, from the documents alone and with
   no fetched file changed
   ([record](dev/history/REHEARSAL-2026-12-09-MACOS.md)). The root
   `lake build`, `lake test` and kernel check were not run again there; on
   macOS they rest on the run of 2026-12-03 at `2c24a081`.
4. Done on 2026-12-09: the first release is made on a fresh history: the
   release tree as one initial commit on `main`, the default
   branch, with the annotated tag `v0.0.1` (pre-alpha), whose message carries
   the verdict line of item 1 (section 4). The development history and its
   branches are not published. Done on 2026-12-10, by an outside reader's
   run: on a machine without credentials the public repository cloned and
   the pinned dependency repositories were fetched.

**Work that blocks.**

- None listed. The rerun of rehearsal goals 1 and 2 on macOS is done (owner
  action 3). What the two runs found is corrected in the documents, the tree
  tutorial and the Cerberus pin (section 4, B3), and the requirements
  section is written from the figures they measured (section 4, B4).
**Open, and not blocking a pre-alpha.** Each is stated in the section named.

- An owner action that does not block: write to the RefinedC authors, and
  report the RefinedC and Cerberus findings of `docs/dev/UPSTREAM-TRAY.md`
  through those projects' trackers (section 4).
- For legal review, not blocking: whether `RefinedC/Search/Net.lean`, or
  another counterpart that follows Rocq's implementation, needs Rocq's
  label; the notice discloses the facts (section 4).
- Section 1: a built theorem is not linked to the assumed contracts it relies
  on; a specification that a side file or a deliberate import supplies for a
  callee the C source leaves unannotated is used without being listed as
  assumed; global initialisers are not read.
- Section 2: the differences between the model and C that the default mode
  does not detect (an address that escapes through a call or a struct, `const`
  laundered through an integer, a union or `memcpy`); the
  compiler the tool stands for and the missing `-std`; a substituted
  parameter in a loop invariant; the scheduler source that does not
  regenerate; friction when instantiating adequacy; the stepper's
  headline statements not written out; contracts compared with upstream's by shape; the 38 open
  proofs; library proof quality.
- Section 4: process codes in the ledgers; no CONTRIBUTING file and no CI.
- Section 4 (B3): on macOS the library is compiled again when the build
  moves between workspaces that take it by path; the cause is not
  established.
- Section 5: no package under `examples/` has a claimed `lake check` (each takes
  the library by path); `lake check` cannot be sandboxed on macOS; the corpus has not been regenerated under clang; the
  frontend's build writes into the fetched Cerberus package; an `instance` without `li_instance` is ignored without a
  message; hints must run in both modes of a shared source; Mathlib's name
  check on generated `__` names; no control for an edit of the library's
  builtin header.

## Release order

1. Done: the false source-level results found so far are closed, refused or
   stated as differences between the model and C (section 2), and assumed
   contracts are listed per run (section 1).
2. Done: the per-proof table exists and the published figures are computed
   from it (section 2).
3. Done: licence labels and notices are in place, what becomes public is
   decided, and the first release, `v0.0.1`, is tagged (2026-12-09; section 4).
4. Done on macOS: the first-project rehearsal, the requirements written
   from what it recorded, and goals 1 and 2 again at the new Cerberus pin
   (2026-12-09).

## 1. Preserve what the author asked to verify

- **Fixed. The listing answers "is a theorem stated for this function?"**
  The translator prints one row per function, and its last line counts the
  theorems stated; a function with no specification is listed as
  `no contract`. Whether a stated theorem is proved is `lake build`'s answer
  for its proof module. [USER 2026-12-03] There is no `--require`: the
  translator builds nothing.
- **Open. Show what a proof assumed (C5).** The translator's listing marks as
  `ASSUMED` every called prototype that carries a contract, every function
  with a contract whose body is excluded by `//@rc::skip_body`, and every
  `rc::trust_me` function. Every function has a row, and the last line counts
  the assumed contracts. It does not say which built theorem
  relies on which assumed contract (the theorem's hypotheses do), so a false
  postcondition on a prototype still lets a caller's theorem build. Global
  initialisers are not read: `rc::global` states a type and the C initialiser
  is not compared with it. A manual proof is listed as a theorem, marked as
  hand-written. Control: `test_an_assumed_contract_is_reported` in
  `tests/cli/test_controls.py`.
- **Warned. Unknown annotation namespaces.** *Reported and reproduced.* A
  misspelt namespace such as `[[rd::ensures(...)]]` was ignored silently. It
  is still ignored, as C and upstream RefinedC ignore an attribute they do not
  know, and the frontend now prints a warning naming it and the spelling
  `rc::ensures`, which the translator counts in its last line. The function
  is checked against the weaker contract. No control.
- **Fixed. Annotation loss.** Of the ten postcondition placements tested for
  the evidence record, two are kept and eight are refused.
  `tests/cli/test_controls.py` holds a control for one kept placement (after
  the function name), and its refusal table has lines for a postcondition on
  a return statement, an annotation on a typedef, one on a local and an
  annotation argument that is not a plain string. The ten were not run again
  for this revision.
  [Contract regressions](dev/RELEASE-EVIDENCE.md#annotations-and-generated-contracts)

## 2. Match the program presented to the verifier

False results found on 2026-11-27 by writing 108 small programs against the
candidate, each reproduced with a minimal program, and where each stands under
the owner's rules of 2026-11-28 (`dev/history/RELEASE-REMEDIATION.md`). The frontend
has two modes ([setup](SETUP.md#two-modes)): the default mode does not prove
what its analyses can tell is false for C, and the upstream-compatible mode
(`compat = true` in `rc-project.toml`, or `--compat`) translates what it
accepts as upstream RefinedC does and prints its warnings. Two of the items
below, the fixed evaluation order and the function-wide lifetime of
block-scoped variables, are not discoveries of this list: upstream documents
both and warns about them (`refinedc check --help`, `--no-extra-analysis`).
Each refusal below is a line of the refusal table in `tests/cli/test_controls.py`:

- **Refused, both modes. Preprocessor conditions.** `#if` on `INT_MAX`,
  `UINT_MAX`, `CHAR_BIT`, `SIZE_MAX`, `INT32_MAX`, `__CHAR_BIT__`,
  `__SIZEOF_LONG__`, `__BYTE_ORDER__`, and `#ifdef`/`defined` on `__LP64__`
  and `__CHAR_UNSIGNED__` took the wrong branch silently. A condition that
  evaluates a name which is not a macro, and any test of a macro by which a
  compiler describes its target, is refused; the message says how to define
  the name.
- **A difference between the model and C. Evaluation order.** Operands and
  call arguments are translated left to right; `sub(next(&n), next(&n))` was
  proved to return -1 where gcc returns 1. Default mode: refused. Compat
  mode: translated, with upstream's warning where upstream's analysis looks
  (binary operators).
- **A difference between the model and C. Block-scoped variables.** A block's
  variable lives until its function returns. Default mode: an escaping
  address of a nested block's variable, a jump past a declaration, a
  declaration without an initialiser in a `goto` loop, and one in a loop body
  whose value the loop's annotations carry over are refused. Compat
  mode: translated, with upstream's warning for the escaping address.
- **A difference between the model and C. `const`.** A write through a cast
  that removes `const` was proved. Default mode: the cast is refused. Compat
  mode: translated; upstream has no analysis of it.
- **Ignored with a warning, both modes. Unknown attribute namespace.**
  `[[rd::ensures("{False}")]]` is ignored, as C and upstream ignore it; a
  warning names it and the spelling `rc::ensures`.

Defects found the same night that failed closed, and their state: a location
in a stuck-goal message and in an annotation error is now a line of the source
(the generated modules keep lines of the preprocessed text, as upstream's do);
a negative enumerator is printed in parentheses and its module builds; a
`switch` whose `default` label precedes a `case` is refused with its
location; `~` and unary `+`, `-` on an operand narrower than `int` are
translated with the integer promotion in the default mode and refused in the
compat mode (upstream omits the promotion), and `~b` and `-b` for a `_Bool b`,
which stopped at the operator because neither upstream nor the port has a
typing rule for a unary operator on a boolean, prove in the default mode with
the extension `RefinedC.LeanSupport.BoolArith`, which is on there (a
non-literal operand also needs a case split on it,
[setup](SETUP.md#your-own-project)); a source whose path repeats a
component (`list/list.c`) builds; a header outside the project is named by
its path, not by a path with the project root's characters cut off.

The driver differential is a measurement tool run by hand, not a report or a
release check. Run on the candidate on 2026-11-27 (33 minutes; 8,216
inputs, 1,458 compared; 869 agreements on a value; no FAIL or INVARIANT row),
it found no difference that is not filed; four programs make the driver
overflow its own stack, a finding about the driver. Its table is filed again
from that run: `_Noreturn` functions that
return (Cerberus reports undefined behaviour, Caesium has no `_Noreturn`; 4
programs) are a filed difference; the out-of-range cast class has 63
programs. A scalar compound literal
`&(int){3}`, which the frontend translated into a store of an integer into a
pointer slot as RefinedC's does, is now refused; its filed row goes at the
next run. Three programs that allocate gigabytes are killed at the memory cap
before the stepper can take its allocation-failure step.
([tools run by hand](UPSTREAM-REPORTS.md#tools-run-by-hand))

Not supported, refused with a message: character constants, string literals,
a local array with an initialiser, `_Alignof`, a variable that shadows
another, nested `offsetof`, bit-fields, `x++` on a type narrower than `int`.
True contracts that do not prove today: the value of `offsetof`, a struct copy
across padding, a union member written then read, `n / d` and `1U << n` under
their natural preconditions, `!b` on `bool`, `static` locals.

A builtin of the library's header (`__builtin_ffsll`) has its specification
declared once, in the library, and each source's spec module states that the
source's own annotations for it equal that definition, by `rfl` (`7f97b119`).
Control in `tests/cli/test_controls.py`: a redeclaration with an added
precondition fails to build. A project header with a weaker result fails to
build too; no control holds that. A route found by review on
2026-12-01: with the header's guard defined before `#include <refinedc.h>`
and the builtin redeclared without annotations, or with a project header
under the library header's name declaring it bare, a caller was built against
the library's contract with no check printed and no `assumed, not proved`
row. The library's definition is now in a namespace of its own
(`RefinedC.Typing.BuiltinsSpecs`), and a caller's proof module opens the one
name only when the spec module holds the check; on those two routes the
caller no longer builds. What holds: a source that includes the library's
header gets the library's contract only through the checked equality. What
does not: a source that deliberately imports the library's module
(`//@rc::import BuiltinsSpecs from RefinedC.Typing`) or supplies a
specification in a side file uses a contract its C annotations do not state,
and the report does not list it (the not-blocking list above). A declaration
of the builtin with annotations before the include is refused
(`Annotation [returns] already specified`) unless the guard is defined; a
bare one takes the header's annotations and is reported as assumed.
**Open:** no control edits the library's header itself; the same equality is
what would catch it.

False results found and closed, each with a control or a line of the refusal
table in `tests/cli/test_controls.py`:

- **Fixed. Plain `char`.** Unsigned in translation, the comparison driver and
  the preprocessor (`-funsigned-char`, a departure from RefinedC's recipe).
- **Fixed. A local capturing a global.** With `int g;`, the body
  `{ { int g = 2; } return g; }` was proved to return two. The translator
  refuses a use that C resolves to a file-scope declaration while a local of
  the same name exists in the function. A local or parameter that shadows the
  global for all its uses is accepted. RefinedC accepts the capturing program.
- **Fixed. A block-scope static sharing a name.** A static local named like a
  global, or like another function's static, became the same generated
  global. Such a unit is refused.
- **Fixed. Layout.** False layout contracts are refused: a packed struct, an
  over-aligned member and a folded `sizeof`.

Still open:

- **Refused. Limits and target macros evaluated in `#if`.** *Reproduced.* The
  tool's `<limits.h>` defines `INT_MAX` and the other limits as identifiers
  the preprocessor reads as zero, so `#if INT_MAX >= 2147483647` took the
  wrong branch and a function returning the selected macro had a built
  theorem. Target macros that `-undef` removes (`__INT_MAX__`, `__LP64__`)
  behaved the same. A second preprocessor pass now refuses a condition that
  evaluates an identifier that is not a macro (compiler-identity macros
  excepted) and any test of a target-describing macro, `#ifdef` included;
  the translated text is unchanged. The refusal table holds four
  conditions, one of each kind; `#if __GNUC__ >= 4` and a name
  defined with `-D` are accepted. Not covered: `__has_attribute`, `__has_builtin`,
  `__has_include` and `__STDC_VERSION__`, which answer for the host compiler
  (next entry), and a unit that silences the warning with a pragma.
  [Rule, exemptions and limits](../frontend/NORMALISATION.md#model-differences-and-refusals-in-force)
  [Witness](dev/RELEASE-EVIDENCE.md#preprocessor-limits-and-name-capture)
- **A difference between the model and C. Unspecified evaluation order.**
  *Reproduced.* With `next` returning `*p` and incrementing it,
  `sub(next(&n), next(&n))` and `next(&n) - next(&n)` were proved to be -1;
  GCC returns 1. The default mode refuses operands in unspecified order when
  one may modify what another reads or modifies (upstream's analysis of
  unsequenced calls, extended to call arguments, assignments and
  initialisers). It over-refuses: the feature case `semantics.call_order`,
  whose result does not depend on the order, is refused. The compat mode
  translates both and warns at the binary operator, as upstream does.
  [Rule and over-refusal](../frontend/NORMALISATION.md#model-differences-and-refusals-in-force)
- **A difference between the model and C. `const` is not modelled.**
  *Reproduced.* `const int n = 7; int *p = (int *)&n; *p = 8; return n;` was
  proved to return 8. The default mode refuses a cast that removes `const`
  from the pointed-to type; the corpus has none. **Open:** not detected are a
  qualifier at a deeper level of the type and a pointer laundered through an
  integer, a union or `memcpy`; the setup guide says so. The compat mode
  translates the cast.
- **Open, Decision. The compiler the tool stands for.** *Reported; the
  preprocessor behaviour was confirmed.* `-undef` leaves `__GNUC__` and the
  other identification macros undefined, so the program verified is the one a
  conforming compiler that is not GNU C, Clang or MSVC would compile.
  RefinedC's recipe does the same, and this is accepted for now
  [USER 2026-11-24]. The common `#ifdef __GNUC__ ... packed` idiom expands to
  nothing and the struct is verified unpacked, which is not what a GCC build
  contains. Feature tests survive `-undef` and answer for the host compiler:
  `__has_attribute(packed)`, `__has_builtin(...)` and `__has_include` select
  their true branches. No `-std` is passed, so `__STDC_VERSION__` is the host
  compiler's. The README states the target and the setup guide says that a
  macro by which a compiler names itself reads as 0; neither gives the consequence for a
  guarded `packed`, and the tool prints nothing. Pin `-std`, and either
  define or refuse the identification macros.
- **A difference between the model and C. Block-scope lifetime.** *Reported
  and reproduced.* Nested-block locals never go out of scope in the
  translation, so reading through the escaped address of a dead local
  verified; a local declared without an initialiser kept its value when a
  backward `goto` passed the declaration again; a jump into a scope past an
  initialised declaration read the value of an earlier pass. The default
  mode refuses all three (upstream's escape analysis for locals of nested
  blocks, and two rules on jumps), with controls. The compat mode translates
  them and warns about the escaping address, as upstream does.
  *Fixed, with controls:* a declaration without an initialiser in a loop
  body. A contract that returns the value of the iteration before was built
  three ways: the loop's `rc::inv_vars` names the variable; the loop is a
  `do` loop annotated `rc::block`; the loop is annotated `rc::block` and its
  body is entered by a jump. The default mode refuses those three. A loop
  with no annotation, an invariant that does not name the variable, and
  `rc::block` on a loop entered at its head (`examples/mpool.c`) forget the
  value at the loop head, are stuck on the same false contract, and stay
  accepted. Not detected: an annotation that names the translation's own
  variable (`local_x`) in `rc::constraints`; no false contract was built
  that way.
  **Open, Decision:** an address that leaves through a call (`p = id(&n)`,
  `set(&p, &n)`), through a struct returned by value, or by an assignment
  written before the one that stores the address and executed after it (a
  loop) is not detected, as in upstream's analysis. Counting a
  pointer-returning call as returning any pointer argument was tried and
  refuses two corpus sources (`examples/btree.c`,
  `examples/VerifyThis2021/challenge2.c`). The setup guide says the call and the
  struct are not detected.
  [Rules and options](../frontend/NORMALISATION.md#model-differences-and-refusals-in-force)
- **A difference between the model and C, refused in the default mode.
  `_Noreturn`.** Not modelled, as in upstream: a `_Noreturn` function that
  returns is undefined in C and returns here. The default mode refuses a
  function defined in the unit with the keyword (`noreturn` of
  `<stdnoreturn.h>` included) or the standard attribute `[[noreturn]]`
  [USER 2026-12-01], as it refuses `gnu::noreturn`; a declaration, such as a
  header's `abort`, is accepted. `--compat` translates it as upstream does
  (`AilToCoq.lean` for the keyword, `Pipeline.lean` for the attribute; the
  feature case `frontend.noreturn_keyword`).
- **Fixed, with a remainder. GNU attributes.** *Reproduced.* The pinned
  Cerberus parser refuses `__attribute__((...))` in every position and an
  attribute argument that is not a string literal, so `mode(DI)`,
  `vector_size(16)`, `cleanup(f)`, `aligned(8)`, `format(printf, 1, 2)` and
  `nonnull(1)` never reach the frontend. Of the attributes spelt
  `[[gnu::name]]` or `[[clang::name]]`, the default mode accepts a list of
  twelve diagnostics and optimisation hints and refuses every other
  one by name (`weak`, `alias`, `ifunc`, `constructor`, `destructor`,
  `noreturn`, `naked`, `transparent_union`, `section`, the promises
  `nonnull`, `pure` and `const`, and any it does not know);
  `--compat` ignores them as upstream does, with a warning that is this
  port's (upstream prints none); `packed` and
  `aligned` stay refused in both modes
  (`frontend/RefinedCFrontend/Pipeline.lean`, `harmlessGnuAttributes`; the
  table is in `frontend/NORMALISATION.md`; two lines of the refusal table and
  the feature cases `frontend.gnu_weak`, `frontend.gnu_noreturn`,
  `frontend.gnu_unused`). The setup guide names the rule. **Remainder:** the
  namespace is read as `gnu`, `__gnu__` or `clang` only (Clang's `__clang__`
  and `_Clang` get the unknown-namespace warning), and an attribute without a
  namespace other than `noreturn` on a definition is passed over.
- **Fixed in what is shown. Locations in preprocessed coordinates.**
  *Reported.* The location of a stuck goal and of an annotation error is
  shown as a line of the source. The generated modules and the build log
  keep lines of the preprocessed text, as upstream's generated code does.
- **Open. A substituted parameter breaks the loop invariant.** *Reported.*
  When a precondition equates a specification parameter with another term,
  the parameter is substituted away before the loop invariant is elaborated,
  and the proof fails with an unknown free variable and no usable message.
  One open proof of the corpus stops this way (class
  `split_blocks-unknown-fvar` in `scripts/reports/corpus-open-stops.tsv`).
- **Open. Pointer byte order (C7).** *Reported.* Pointers are stored
  most-significant byte first and integers least-significant first, as in
  upstream's `val.v`, whose comment says the opposite. The model is kept. In
  the operational semantics, loading a stored pointer at an integer type
  gives the address with its bytes reversed. No typing rule observes this:
  every type that can be read at an integer type owns a value with
  `val_to_Z v it = some _`, which no value containing a pointer fragment has,
  so a proof by the typing rules cannot conclude an integer for the bytes of a
  stored pointer. A proof written directly against the weakest precondition
  (`wp_deref`) can.
  `RefinedCTest/Caesium/PointerBytes.lean` pins both facts; the trace is in
  `RefinedC/Caesium/CORRESPONDENCE.md` under val.v.
- **Fixed. The stepper's allocation failure (C2).** `step_sound` is one-step
  soundness of the executable stepper: no completeness, no theorem about a
  whole run, single-threaded, and a hook's step is not a Caesium step. When
  its allocator refuses a block the stepper takes Caesium's
  allocation-failure step and the run is reported `ALLOC-FAILED`, not stuck
  (`RefinedCTest/Caesium/ExecAllocFailure.lean`). The change altered no
  expected outcome of the execution comparison, a report that was removed on
  2026-12-01 (`b38b952c`).
- **Fixed. Macros are project settings.** The translator defines `__refinedc__`
  and `__cerb__` only. RefinedC's `DEBUG`, `MAX_CPUS=4`, `MAX_VMS=2` and
  `HEAP_PAGES=10` are set by `define` under `[cpp]` in the project files of
  the examples and the feature suite.
- **Open. Scheduler regeneration.** 58 of 59 example sources regenerate. The
  `sizeof` check refuses the scheduler's folded array bound; its twenty stored
  proofs are still checked. The owner accepted the refusal, the README
  discloses it, and `RefinedCExamples/EXPECTED-REFUSALS` records it.

Claims:

- **Fixed, with limits. Function adequacy is instantiated for two examples.**
  `function_adequacy` is applied to the generated `type_add1` and
  `refinedc_adequacy` to the four generated theorems of
  `RefinedCExamples/examples/mpool_simpl.c`, in `RefinedCTest/Adequacy`; the
  statements are written out in full there, so weakening one fails the build.
  No other checked theorem is connected to an execution statement, the
  function-level statement is this project's own sequential form, and the
  program of RefinedC's worked adequacy example is not closed (`talloc` and
  `t03_list`'s `test` are unproved). The README says this.
- **Open. Friction when instantiating adequacy.** A user who wants an
  execution statement meets these:
  - No library lemma takes a raw initial heap to typed ownership of a value:
    `scalar_init` and `regions_init` go through `state_init`, so each instance
    rebuilds the step from heap fragments. The test does it for one `i32` slot
    (`int_slot_from_fragments`).
  - The global `HeapPreG` instance at `typeGF` competes with a local
    `RefinedCG`'s, so a lemma stated at `typeGF` fails with an instance
    mismatch until it is stated for a generic `GF`.
  - `fn_lists_to_fns_cons` yields `fntbl_entry (ProvFnPtr, a)` where
    `function_ptr` wants `fn_loc a`, and `iapply` does not unify the two.
  - Names that are ambiguous with several layers open: `heap_alloc`
    (`RefinedC.Caesium` and `RefinedC.Iris`), `int_readout`
    (`RefinedC.Adequacy` and `RefinedC.Iris`), `Return` (`RefinedC.Adequacy`
    and Caesium's statement constructor), `liRewriteUsing`
    (`RefinedC.Lithium` and `RefinedC.Tactics`); and `fill` is defined twice
    with the same body, in `RefinedC.Caesium` and `RefinedC.Caesium.Exec`.
  - The instance for one `i32` argument slot (`int_slot_from_fragments`, in
    the test module) consumes the whole fragment set, is fixed at `i32`, and
    nothing gives `uninit` ownership of a local slot from fragments: a
    function with two arguments or a local cannot yet discharge `realises`.
  - `function_adequacy` is sequential and says nothing about termination;
    `pending_call_adequacy` and `own_readout` have no instance yet.
- **Open. The stepper's headline statements are not written out (C4).** The
  adequacy headlines are written out in full in
  `RefinedCTest/Adequacy/Statements.lean`. The
  stepper's headlines (`step_sound`, `step_wf`) are not written out, and no
  test names them: only `step_sound_empty` is used, in
  `RefinedCTest/Caesium/ExecAllocFailure.lean`. The imported example proofs
  are compared with `RefinedCExamples/PROOFS.tsv` by a report, not by a test.
  No test looks for a declared axiom that no checked theorem uses, or at the
  imports between the library's layers.
- **Fixed. The parity figure is computed.** `RefinedCExamples/PROOFS.tsv` has a
  row per upstream theorem with its status, its route and its raised budget;
  `scripts/reports/proof-table.py` computes it and `scripts/report.sh` fails
  when it differs from the tree. Of upstream's 296 theorems 257 are built (20
  of them stored: built, from a source the frontend refuses): 205 by
  upstream's script with upstream's holes and contract, 20 re-verified under
  changed contracts (the scheduler), 11 with a Lean extension, 10 with
  additions, 10 with rewritten holes, 1 manual; 38 are open and 1 is not
  ported. The table also has 7 proof modules upstream does not have: 6 built
  and the deliberate stop. Still open: the contracts are compared with
  RefinedC's by their shape only, since the terms inside `{...}` and `[...]`
  are not compared. The table was recomputed on 2026-12-09 at `e153947e`
  with upstream's sources present, so that the route and notes columns were
  computed too, and it equals the committed one.
- **Fixed, with a remainder. Raised heartbeat budgets (D3).** A raise on an
  individual example with a measured reason is accepted [USER 2026-11-26].
  All were measured again on 2026-12-01 (`8a0a5313`): 22 theorems carry a
  theorem-scoped `maxHeartbeats` raise, each with the figure the proof closes
  at, the highest figure at which it stopped, and a budget 25 to 30% above
  that stop. 20 are lines of the `recipe.env` files under `RefinedCExamples`
  and appear in the proof table (17 on upstream's theorems, 3 on the libxml2
  functions); one is the `heartbeats` line of `examples/project/rc-project.toml`;
  one stands beside the hand-written proof of `hyp_spin_unlock`
  (`RefinedCExamples/linux/pkvm/spinlock/spinlock_proof.lean`), which the
  proof table now shows as well (18 of upstream's 257 built theorems carry a
  figure there). No library, tactic or test code raises the
  limit. The README gives the count for upstream's theorems and `AGENTS.md`
  lists the raises among the exceptions that stand. **Open:** 12 of the 38
  open proofs stop first on the heartbeat limit and 3 on the recursion limit
  (`scripts/reports/corpus-open-stops.tsv`), and no record says whether a
  higher budget closes them. The setup guide now says that a proof may stop
  on the heartbeat or recursion limit and how a project gives one function a
  budget with its reason ("When a proof runs out of budget").
- **Fixed. No tactic linter is switched off on a generated theorem.** The
  generated script is the library's tactic
  `generated_proof_script "f" [blocks] [hints]`
  (`RefinedC/Typing/GeneratedScript.lean`; `2894053f`, `77703339`), and the
  theorem carries no linter option. A function's `rc::tactics` and
  `rc::lemmas` items are the tactic's hints. A hint that changes no goal, or
  a branch of a hint that never runs, is a build warning (`029035bc`,
  `3571fb93`), and warnings fail the build. The options that remain are
  listed, each with its reason, under "Exceptions that stand" in `AGENTS.md`.
  **Open:** a source shared between a default-mode project and a `--compat`
  project needs hints that run in both, since a hint that runs in only one is
  a warning in the other ([writing Lean](WRITING-LEAN.md)).
- **Open. What the upstream statement comparison covers (C3).** It compares
  lemma statements and the constructors of the step relation in full. For
  definitions it compares only their types: that the bodies of `val_to_Z`,
  `mem_cast`, `heap_update`, `subst` and the like equal upstream's rests on
  reading.
- **Run on 2026-12-09 and green. The upstream comparisons.** Run at
  `e153947e` on Linux with a built upstream RefinedC
  ([verdict lines](UPSTREAM-REPORTS.md#the-run-of-2026-12-09)). Green: the
  source inventory (664 items, 0 failures), the byte comparison of the
  frontend's output (56 of 57 identical after the normalisations of
  `frontend/NORMALISATION.md`, 1 source refused as expected), the
  acceptance witnesses (26 of 26), the syntax map (369 equal, 1 known gap,
  `wrapping_add`, 22 not run in the refused source, of 392) and the printer
  against the map (the same 369, 1 and 22 for upstream's sources; 350 equal
  and 1 known gap of 351 for the library's own examples, 58 of 59 sources).
  The refused scheduler source is read from
  `RefinedCExamples/EXPECTED-REFUSALS`; a different failure of it, or a stale
  entry, is red.
  The statement comparison is green after two rows of its record were
  brought up to date that day: 664 rows, 633 equal, 5 different, 26 not
  comparable, 0 errors, 0 drift. Its first run was red on
  `NormalizeBitfield` and `normalize_bitfield_proof` of `bitfield.v`, which
  `scripts/upstream/caesium-statements.tsv` recorded as equal: the class's
  second argument is annotated `semiOutParam Int` in the port
  (`RefinedC/Caesium/bitfield.lean`, since `8b02246a`, 2026-11-28), which is
  definitionally `Int`, so that premises posing it as a hole pass Lean's
  synthesis-order check. The annotation stays and is not a change of the
  model [USER 2026-11-30]; the comparison had not been run again after that
  commit. The two rows are now recorded as different, with the reason beside
  them, and the ledger `RefinedC/Caesium/CORRESPONDENCE.md` gives them the
  status `Lean-forced` with the same reason, where it said `identical`. The
  inventory and the statement comparison read the ledger and are green after
  the change: 625 identical and 38 Lean-forced rows, and the five rows that
  differ are 4 Lean-forced and 1 upstream-bug-fixed.
  The driver differential is described in section 2; it and the other
  hand-run tools were not run. The feature suite's Lean side was run with
  `--compare` the same day: 304 outcomes, none differing from
  `tests/features/cases.tsv`. Still stale: the summary table of
  `tests/features/COVERAGE.md` is the assessment of 2026-11-18 and says so.
- **Fixed. One switch for the extensions.** [USER 2026-11-28] The library
  has two roots: `RefinedC.Compat` holds this port's counterparts of upstream's
  rules, with no extension, and
  `RefinedC` adds the extensions of `RefinedC.LeanSupport` (ground bounds,
  the list rewrite, pointer comparison, liveness of owned bytes, boolean arithmetic, the typing rule
  for a negative shift). A project in the default mode imports `RefinedC`,
  so the extensions are on and no source names one; `compat = true` selects
  upstream's translation and `RefinedC.Compat` together, and a compat source
  names the extensions it uses with `rc::import`
  ([setup](SETUP.md#two-modes)). `RefinedC.Lithium.Multiset` is in neither
  root, because it brings in Mathlib. The upstream example corpus is a compat
  project: the 14 example proofs that need an extension keep their import
  lines and are not proved as upstream proves them
  (`RefinedCExamples/SUPPORT-NEEDED.tsv`). This replaces the per-source
  opt-in of 2026-11-26. Measured 2026-11-28, each pair back to back on one
  machine: with the extensions on, the feature suite's Lean side
  (`python3 tests/features/run.py --backend lean --jobs 4 --compare`) took
  391 s against 387 s before, with three stuck cases now proved and no other
  outcome changed; `examples/project/check.sh` took 231 s against 232 s;
  and seven of the heaviest corpus proofs, elaborated with `import RefinedC`
  forced, closed within their budgets in the same time to within the noise
  of the runs.
- **Fixed. The arithmetic right shift is unconditional.** [USER 2026-11-28]
  Caesium's `ShrOp` rule gives a negative left operand a result in every
  build: it adds behaviour where upstream is stuck and changes none, so it
  needs no switch. The configuration field `arithmetic_shift_right`, its
  class and `compat_config` are removed; the alignment configuration is as
  upstream has it. The typing rule for the negative case is the extension
  `RefinedC.LeanSupport.ArithShift`, so a compat project has upstream's rule
  (`0 ≤ x`) over the same semantics. The signed-remainder correction is
  unconditional too. `RefinedCTest/Caesium/BinOpDepartures.lean` pins both
  rules in the trust check.
- **Fixed. The README's limits.** The README states the target, that the
  frontend, the host preprocessor and Cerberus are trusted, and what adequacy
  covers. It says that
  function adequacy ranges over the steps of a single thread and says nothing
  about interleaving. The setup guide names the refusals and the four
  differences between the model and C with what the default mode does not
  detect, and gives the rule for GNU attributes; the README summarises them
  and links there.
- **Open. Library proof quality (D12).** Not for the alpha. Some library
  proofs are several times longer than their Coq originals
  (`find_place_ctx_correct`, `find_expr_fill_correct`, `wp_deref`), a few
  helper facts are proved more than once, and the review of 2026-11-26 found
  material in `RefinedC/Iris` with no consumer.
- **Fixed. Where `alloc_alive_bytewise` lives.** [USER 2026-12-02] The
  instance, which gives liveness of the allocation from ownership of a
  nonempty `bytewise` representation, is a general fact about `bytewise`. It
  has its own extension module, `RefinedC.LeanSupport.BytewiseAlive`, which
  `import RefinedC` brings in and `import RefinedC.Compat` does not. The
  instance and its registration are unchanged. A compat source that named
  `PointerComparison` to get it now names `BytewiseAlive`; no source in the
  tree did.

## 3. Preserve a consumer's files

- **Fixed.** Regenerating or cleaning one source preserves a neighbouring
  source's outputs. Check it again during the release rehearsal.
  [Cleanup regression](dev/RELEASE-EVIDENCE.md#consumer-output-cleanup)

## 4. Prepare the distribution

- **Fixed. The repository's licence.** BSD-3-Clause, the licence of RefinedC,
  from which most of the repository is derived. [USER 2026-11-26]
- **Fixed. Material under other licences stays, labelled where it sits.**
  [USER 2026-11-26] Each directory holding such files has a `LICENSE.md`
  naming them (`RefinedCExamples/linux`, `RefinedCExamples/examples`,
  `RefinedCExamples/libxml2`, `examples/libxml2`,
  `frontend/RefinedCFrontend/OCaml`); the README lists the directories; the
  [notice](../NOTICE.md) has one table against the present layout, with the
  dependencies; `docs/licenses/` holds the GPL-2.0, Apache-2.0, libxml2,
  RefinedC, OCaml, std++, Iris and Rocq texts. A checked-in module generated from such a source
  carries a comment line saying so (`notice` in `rc-project.toml`).
- **Fixed. Linux-derived side files follow upstream's label.** RefinedC places
  its whole `linux` folder under GPL-2.0; the five Lean side files ported from
  the Coq files of that folder, and `types.h`, say so in their headers
  (`SPDX-License-Identifier: GPL-2.0-only`). `spinlock_addition.lean`, written
  here, keeps the repository's licence. These modules are built into the same
  library (`RefinedCExamples`) as BSD-licensed examples, as upstream ships
  them in one repository.
- **Fixed. OCaml transcriptions.** [USER 2026-12-02] `OCaml/Format.lean` and
  `Hashtbl.lean` transcribe OCaml standard-library code and are distributed
  under OCaml's terms, LGPL-2.1 with the OCaml linking exception: each file's
  header, the directory's `LICENSE.md` and the notice say so, and OCaml's
  licence file is shipped. `Escape.lean` implements documented behaviour
  without transcribing and keeps the repository's licence. The files belong
  to the frontend tool; the `RefinedC` library does not import them.
- **Fixed. The copyright line on machine-generated ports.** [USER 2026-12-02]
  The notice names Oath Technologies beside the upstream authors for such
  files, and says how the text was produced: by an AI system under direction,
  following upstream's Coq and OCaml files.
- **Fixed for std++ and Iris; disclosed for Coq, one question open and not
  blocking. Counterparts of Coq, std++ and Iris material.** The library's
  counterparts of std++, Iris and Coq definitions, lemmas and tactics cite
  their sources in comments, and the notice has rows for them. std++ and
  Iris are BSD-3-Clause, as this repository is: their licence texts with
  their copyright lines are shipped in `docs/licenses/` and the notice refers
  to them [USER 2026-12-02]. iris-lean is a dependency under Apache-2.0,
  listed in the notice, with the Apache text shipped. Coq is LGPL-2.1, its
  standard library and the implementation of its tactics alike. The owner
  has read a list of the counterparts whose Lean text follows Coq source
  text closely and decided to disclose and relabel nothing [USER
  2026-12-02]: the notice says that parts of `RefinedC/Search` and
  `RefinedC/Tactics` follow the algorithms of Rocq's OCaml implementation,
  and that `Trie.skipArg` and `Trie.lookup` in `RefinedC/Search/Net.lean`
  follow the structure of `tactics/dn.ml` closely; Rocq's licence text is
  shipped. Open for legal review, not blocking the pre-alpha: whether any
  of these files needs Rocq's label.
- **Decided; one owner action open, not blocking. Unreported findings in a
  tracked file.** [USER 2026-12-09] `docs/dev/UPSTREAM-TRAY.md` holds 48
  findings about RefinedC, Cerberus, Lean 4 and iris-lean, none reported to
  the project it names: frontend behaviours observed on RefinedC at
  `2e89846b`, remarks on its Coq sources, three layout findings, limits met
  in an earlier unpublished development, and findings about Cerberus (one
  already fixed upstream). Each row gives the upstream commit, what was
  observed in a line, the smallest reproducer or the file to read, and
  whether upstream already has an issue for it or marks it in its source.
  The file was cut to these on 2026-12-09: notes about libxml2 from the
  earlier development were removed from it; they have not been examined by a
  person, nothing has been reported and they are not characterised here
  (libxml2's maintainers set their own rules for reports; any report will be
  made by a person), and the notes of the earlier development that stated no
  third-party finding are gone from it. This replaces the decision of
  2026-12-02 to keep the file as it was. Open, and not blocking: the owner
  writes to the RefinedC authors, for which the file is the source, and the
  findings are reported through the projects' trackers.
- **Decided. What becomes public.** [USER 2026-11-26] This repository,
  `OathTech/cerberus-lean` and `OathTech/lem-lean` are publicly fetchable.
  [USER 2026-12-02] The owner owns the two linked repositories, so their
  visibility is not an open decision; after publication a clone made
  without credentials confirms that they are fetchable at the pinned
  revisions (`frontend/lake-manifest.json`). In the rehearsal of
  2026-12-09 Lake fetched the pinned `cerberus-lean` revision without
  credentials; this repository's own address still refused an anonymous
  request then. The repository is public since 2026-12-10, and on that day
  an outside reader's run cloned it and fetched the pinned dependencies on
  a machine without credentials.
  [USER 2026-12-09, replacing the decision of 2026-12-02 for full history]
  Publication is with a fresh history: the release tree is one initial
  commit on `main`, the default branch, with the annotated tag `v0.0.1`
  (pre-alpha; the name agreed on 2026-12-09). The development history is not
  published, and neither are its branches: it contains unexamined notes
  about third-party code that are not in the released tree. Commit hashes of
  the development history that the documents cite are kept as a record and
  cannot be looked up in the public repository.
  Documents and sources on `main` no longer cite the two branches of earlier
  libxml2 material, which are not published; each place says what the
  material was and that it is not part of this repository. The initial
  commit and the tag `v0.0.1`, with the verdict line of the trust check in
  its message, were made on 2026-12-09.
- **Fixed, with a remainder. The first-project path, run from outside
  (B3).**
  [USER 2026-12-03] After a first attempt on a MacBook the path was redesigned
  to be Lean's own: a project is a package made by `lake new` with one
  `require` (the translator's package, which brings the library), the
  translator is `lake exe refinedc-frontend FILE.c`, and checking is
  `lake build` and `lake check`. There is no `init`, no checker script, no
  `env.sh` on the user's path and no environment variable; Cerberus is an
  ordinary Lake requirement whose OCaml and Lem build step runs inside
  Lake's build of the translator. That flow was run on Linux in a package
  made by `lake new` outside the repository's own examples: a proof built, a
  false contract was a Lean error from `lake build`, a refusal exited 1 at
  translation, an assumed contract was listed, and `--compat` selected the
  other library; it ran again with BusyBox's tools in place of GNU's.

  The rehearsal ([dev/REHEARSAL.md](dev/REHEARSAL.md)) was run on 2026-12-03
  on `main` at `2c24a081`, on macOS 27 (arm64, Apple clang as `cc`, BSD
  tools, Bash 3.2 at `/bin/bash`), by an agent that had not worked on the
  project. Its record is [dev/history/REHEARSAL-2026-12-03-MACOS.md](dev/history/REHEARSAL-2026-12-03-MACOS.md).
  Goals 3 to 10 were reached. Goals 1 and 2 were not reached from the
  documents in that run; they were on 2026-12-09 (below).

  *What stopped goals 1 and 2, both in the Cerberus sources pinned then
  (`9e6cf1b5`).* The rehearsal record has the messages.
  - The translator's first build stopped on macOS: a script of Cerberus's
    build used a Bash 4 construct, and macOS's `/bin/bash` is 3.2. With that
    one line of each fetched copy changed by hand, the translator built and
    every later goal was reached, with Apple clang, BSD tools and the
    system's `sha256sum`.
  - Every Lake command reported local changes in a freshly fetched
    Cerberus: four pairs of its test files had names that differ only in
    case, which a case-insensitive file system cannot hold together.

  *The repin* (2026-12-04). The pin has moved to a Cerberus revision
  (`3d07098b`) that removes the Bash 4 construct and the case-colliding file
  names. On macOS it was run on 2026-12-09 (below). On Linux, offline: the translator builds at the
  new revision, `scripts/check-frontend.sh` passes with the committed
  generated modules unchanged, and no Lean source of the root package
  changed. Between the two revisions Cerberus's opam files, its Lake
  manifest, lakefile and toolchain and the Lem revision are unchanged; on
  the path of the translator's build the changes are the Makefile's
  in-place `sed` for the generated Lean, three scripts under `tools/` (no
  `mapfile`; `sha256sum` or `shasum`) and Cerberus's own driver `Main.lean`,
  which the translator does not import. Cerberus's Makefile has two
  grouped-target rules (`&:`, GNU make 4.3) that `make prelude-src` runs;
  on macOS GNU Make 3.81 ran that step in each of the four builds of
  2026-12-09, and the translator it produced printed the committed modules
  of the README's example unchanged. How 3.81 reads a grouped rule was not
  examined.

  *Corrected after the first run* (2026-12-03; each changed command was run
  on Linux as a user types it, offline; macOS followed on 2026-12-09,
  below):
  - The opam requirements could not be installed before the first Lake
    command. They are now an explicit `opam install` of what Cerberus's two
    opam files require at the pin, which needs no checkout. On Linux
    `opam install` itself was not run: opam's solver, run on the list for
    an empty switch, selects the versions of the switch the translator is
    built with there. On macOS the list was installed from an empty opam
    root on 2026-12-09.
  - `opam init`, and GMP and pkg-config for `zarith`, are named.
  - `lake new` installed another Lean; the guide's command is
    `lake +leanprover/lean4:v4.35.0 new`, which also writes the right
    `lean-toolchain`.
  - The guide says that each workspace fetches its own packages and builds
    its own Cerberus and translator, and that projects taking the library
    by path share the checkout's build directory. On macOS library modules
    were rebuilt at each switch between such workspaces; on Linux they were
    not. A library module's build depends on the compiled Iris library it
    loads, which each workspace builds for itself; why the copies differ on
    macOS was not established.
  - The guide explains the `Location` lines and `up to date: true` of a
    stuck proof, shows where an assumed contract is recorded (a premise of
    the caller's generated theorem), and leads from a refusal to "Two
    modes". The guide to writing Lean says what shape an `rc::lemmas` item
    needs.
  - The tree tutorial needed a script of the repository and Python, and left
    a tracked file modified. Its experiments are now edits made by hand,
    each undone with `git checkout`; the script is deleted.

  *The second run* (2026-12-09, on `main` at `5a96193c`, on the machine of
  the first run: macOS 27, arm64, Apple clang, BSD tools, `/bin/bash`
  3.2.57, GNU Make 3.81, opam 2.6.1). Its record is
  [dev/history/REHEARSAL-2026-12-09-MACOS.md](dev/history/REHEARSAL-2026-12-09-MACOS.md).
  It was made by the rehearser of the first run, who had read the revised
  documents, so it tests the corrections and not a first reading. Goals 1
  and 2 were reached from the guide alone, with no fetched file changed:
  - The guide's opam commands worked from an empty opam root, in the order
    given and before any Lake command, and nothing else was needed later.
  - The translator was built four times from nothing (the two examples, a
    project outside the clone, `frontend/`) and translated.
  - A freshly fetched Cerberus was clean: no Lake command reported local
    changes.
  - `lake +leanprover/lean4:v4.35.0 new` downloaded nothing and wrote the
    right `lean-toolchain`.
  - The tree tutorial ended as it says, with three edits by hand and no
    script.

  Goals 4, 7, 8, 9 and 10 were reached again, 10 in the macOS sense (the
  unsandboxed check). Not run again, and so resting on the first run: the
  root `lake build`, `lake test` and kernel check (goal 3), the false
  contract (goal 5) and the refusal (goal 6).

  Remainder, not blocking:
  - On macOS the library is still compiled again when the build moves
    between workspaces that take it by path: the project's first
    `lake build` compiled it (3 min 11 s for that build) just after
    `examples/project` had built it from the same clone. It was not seen on
    Linux, and the cause is not confirmed on macOS. The record suggests a
    reproduction: two small workspaces and one path dependency on a package
    with a native library, which would say whether it is Lake's or
    iris-lean's to fix. The setup guide states the behaviour, and the
    reproduction is item 8 of `BACKLOG.md`.
  - On Linux the explicit opam list has been solved for an empty switch and
    not installed from one.
- **Fixed, with a remainder. Requirements (B4).** The setup guide has a
  requirements section: elan, Git, a C compiler, and OCaml with Lem through
  opam, as commands that need no checkout. No step a user types is a script
  of this repository. Cerberus's own build rules, which Lake runs when it
  builds the translator, need GNU `make`, Bash 3.2 or later at `/bin/bash`
  and a `sha256sum` or `shasum`, and the guide lists them. Its figures are
  measured. On macOS 27 (arm64, 10
  cores, 32 GiB of memory), from the rehearsal of 2026-12-03: from a machine
  with elan and opam and nothing else to the first proof of the README's
  example, about 25 minutes, 11 of them opam; the root `lake build`,
  15 minutes; peak resident memory of the Lean and Lake processes together,
  16.5 GiB; 27 GiB of disk for a checkout with the root, the translator and
  two examples built, and 8.4 GiB for each project. On the same machine on
  2026-12-09, with the Lean toolchain and Mathlib's download cache already
  there: 3 minutes for the opam steps, about 11 minutes from the first opam
  command to that proof, and 20 GiB for a clone with the two examples and
  `frontend/` built and the root not built. On Linux (x86-64, 32
  cores, 125 GiB): about 12 GiB of disk for a checkout with the root and
  the translator built, a build within a limit of 32 GiB, three minutes for
  the translator's first build.
  - **Run on macOS, arm64, with Apple clang as `cc` and BSD tools**: on
    2026-12-03 at `2c24a081`, the library, its tests and
    `lake check --inadvisably-no-sandbox`; on 2026-12-09 at the Cerberus
    revision now pinned, with no fetched file changed (B3), the translator,
    the README's example, a project made by `lake new` and the tree
    tutorial. Translating the README's example left its committed modules
    unchanged. The system had a `sha256sum`. GNU Make 3.81, the one macOS
    ships, ran Cerberus's build.
  - `lake check` sandboxes with `bwrap` and Linux namespaces and stops on any
    other system; on macOS only `lake check --inadvisably-no-sandbox` runs,
    and Lake says that run is not trustworthy. The setup guide says what can
    be claimed in each case, and the rehearsal found that it did. A claimed
    check of a macOS user's package needs a Linux machine.
  - The frontend's first build runs Cerberus's Makefile and dune inside the
    package Lake fetched (`.lake/packages/CerberusLean`), leaving ignored
    build files there, and its stamp records only the Cerberus revision: a
    change of OCaml switch or a damaged build is not noticed until the
    revision changes or the stamp (`.lake/build/cerberus.rev` of the frontend
    package) is removed.
  Remainder, not blocking: a machine with less memory or fewer cores was not
  measured; the regeneration of the whole corpus
  (`scripts/check-frontend.sh`) was not run under clang; Linux on ARM, the
  BSDs and WSL were not run.
- **Open, partly done. Internal references (E5).** The per-directory
  documents use the present names. The comments of the C sources and
  recipes, the script headers and the messages of the checker and frontend
  were cleaned on 2026-11-27 (`1c5db421`, `8ff8e6d2`, `004a563b`); a search of
  the C sources, the headers under `RefinedC/include` and the message strings
  for the old codes finds none, which is a search and not a reading of every
  message. Still carrying process codes and references to things outside the
  tree: the rows of the `CORRESPONDENCE.md` ledgers and of
  `frontend/LEAN-PRINTER.md` (scripts parse the ledgers), and script and
  lakefile header comments.
  The search for the old codes was not made again on 2026-12-09.
  The list of exceptions (now in `AGENTS.md`) was compared with the tree on 2026-12-09
  at `e153947e` by searching the tracked Lean files for each option: 62
  `linter.iris.style.nameCheck` (61 in generated modules and the library's
  `type_of___builtin_ffsll`; Mathlib's check only as a line of the printer),
  6 declaration-scoped `linter.iris.dupNamespace` (four generated
  specifications, `spinlock_def.lean` and its copy in `examples/project`), 7
  `synthInstance.checkSynthOrder`, 2 `checkBinderAnnotations`, 2
  `allowUnsafeReducibility`, 22 raised `maxHeartbeats` and no `maxRecDepth`
  in a committed module. The list matches. Not in the list, and not a raised
  limit: 14 test declarations lower `maxHeartbeats` to 5000.
- **Open. No support statement beyond the README.** No CONTRIBUTING file and
  no CI. The README says the support level and where to report problems.
- **Open. Rehearse and approve.** The rehearsal
  ([dev/REHEARSAL.md](dev/REHEARSAL.md)) has run twice, on macOS, the second
  time at the Cerberus revision now pinned (B3). The trust check of a release is recorded
  in its tag's message (the head of this file); the reports were run at
  `e153947e` on 2026-12-09 with their verdict lines recorded in
  [UPSTREAM-REPORTS.md](UPSTREAM-REPORTS.md#the-run-of-2026-12-09): all
  green, the statement comparison after two rows of its record were brought
  up to date (section 2). The release `v0.0.1` is labelled, in its tag's
  message, as an independent AI-built port. The clone without credentials
  was made on 2026-12-10, by an outside reader's run (owner action 4).
  [Setup](SETUP.md) · [Tree tutorial](../examples/tree-model/README.md)

## 5. Make the checks guard the claims

- **Fixed. The false-contract controls block frontend changes.** They are a
  trust surface. `scripts/check-frontend.sh` builds the frontend, regenerates
  the examples and compares them with the committed modules, and runs
  `tests/cli/test_controls.py`; a change to
  `frontend/` or `RefinedC/include` must pass it
  before landing.
- **Fixed. Unbuilt proof modules are visible.** 66 of the 329 committed
  example proof modules are not imported by `RefinedCExamples.lean` and so
  not built: 38 open proofs, 27 modules without a theorem (the function is
  trusted or has no specification) and one deliberate stop.
  `scripts/reports/proof-table.py` reports the built, open and stored counts
  and fails if the root's imports, the open-stops table and
  `RefinedCExamples/PROOFS.tsv` disagree.
- **Fixed. An expected refusal does not make the report red.** A source the
  frontend is expected to refuse has an entry in
  `RefinedCExamples/EXPECTED-REFUSALS` with the text its refusal must contain.
  The drift check counts translated and refused sources itself, and is red
  on any other failure.
- **Fixed. A new warning fails the build.** The trust check builds with
  `lake build --wfail`. A user's own `lake build` does not, unless they ask. The
  frontend package is built without it: its pinned dependencies (generated
  Cerberus Lean, LemLib, Menhir grammars) emit warnings that are left visible.
- **Fixed. One trust chain.** The repository is one Lake package and its trust
  check is `lake build`, `lake test` and `lake check`: Lake builds the
  library, the tests and the example proofs once, replays all of it through
  the kernel once and checks the axioms. `scripts/check.sh` runs the three
  under a memory cap and adds nothing.
- **Fixed. The translator is a Lake executable and checks nothing.**
  [USER 2026-12-03] `lake exe refinedc-frontend FILE.c` preprocesses, parses
  and translates, writes the modules into the user's package and lists each
  function: a theorem stated, a contract `ASSUMED`, inlined, or the source
  refused (exit 1). It builds nothing. A proof that does not go through is
  the Lean error of its module in the user's own `lake build`, and the kernel
  check is the user's own `lake check`. The bash checker
  (`scripts/refinedc-lean`, with `init`, `check`, `clean`, `cpp`) is deleted.
  The translator is light UX, not an adversarially robust tool.
  ([packaging design](dev/history/PACKAGING-DESIGN.md))
- **Fixed, with a remainder. No script replays on Lake's behalf (A9).**
  `examples/libxml2/check.sh` is a pin check, one translator run and two negative
  controls, followed by `lake build` and `lake check`
  in that package. Remainder: the package takes the library by path, which
  Lake's sandbox hides, so `lake check` has run there only without its sandbox
  and nothing is claimed from it (`BACKLOG.md`, item 3).
- **Open. A forgotten `globs` line builds nothing.** A package made by
  `lake new` builds only what its root module imports. The setup guide's one
  added line (`globs = ["<Library>.*"]`) makes Lake build every generated
  module; without it `lake build` succeeds without checking any proof. The
  translator's last line says that nothing is proved until `lake build`
  succeeds, and does not look at the lakefile.
- **Open. A rule registered without `li_instance` is ignored silently.**
  `instance` alone is accepted and the rule never fires: the proof stops as
  if the rule did not exist, and nothing warns
  ([writing Lean](WRITING-LEAN.md)).
- **Open. Mathlib's name check on generated names.** *Reported, by reading
  the printer; not run.* A generated declaration whose name carries `__`
  gets `linter.iris.style.nameCheck false in`, and Mathlib's
  `linter.style.nameCheck false in` only when its source imports
  `RefinedC.Lithium.Multiset` (`usesMathlib`,
  `frontend/RefinedCFrontend/LeanPp.lean`). A project whose side file brings
  in Mathlib by another import would see Mathlib's warning on those names,
  and a build with warnings as errors would then fail.
- **Fixed. Two unused files are removed.** `RefinedCExamples/EXPECTED` was
  read only by the hand-run `scripts/reports/corpus-sweep.py`, and its rows
  were of an earlier state of the port (277 of 487 said `pending-engine`); it
  is deleted with the sweep's two uses of it, and the sweep lists refused
  sources from `EXPECTED-REFUSALS`. The library `corpus` of
  `frontend/tests/lean/lakefile.toml`, which matched no directory, is deleted.
- **Fixed. Generated modules compose.** A project is an ordinary Lake
  package, and the generated modules are under its library's name, by their
  C file's path. Generated modules and everything declared in them and in
  side files are under that name; a manual proof is referred to inside its
  side module's namespace, and nothing is declared at the top level. The
  examples under `examples/` are such packages, each with a path requirement
  on this repository; the two tutorials and the libxml2 case study name
  their library `proofs`.

## Outside the alpha

Full parity with upstream's examples and a new solver are outside the exit
criteria. The libxml2 work aims at a client-facing contract and is not part
of the alpha. [libxml2 case study](../examples/libxml2/README.md) ·
[Longer-term roadmap](dev/AUTOMATION-ROADMAP.md)
