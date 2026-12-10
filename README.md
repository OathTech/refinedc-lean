# refinedc-lean

**Warning: this is an AI-built research prototype at pre-alpha. Expect bugs.**
The Lean text, the C translator, the tooling and this documentation were
produced by an AI system (Claude) under human direction. Any of it can be
wrong, including what these documents say the tool does. The one thing that
is machine-checked is what `lake check` replays through Lean's kernel, as
[Checks and current limits](#checks-and-current-limits) describes; that check
does not cover the translator, which decides which C program a theorem is
about. Do not rely on a result from this tool for anything that matters.

## What this is

[RefinedC](https://plv.mpi-sws.org/refinedc/)
([source](https://gitlab.mpi-sws.org/iris/refinedc)) is a foundational
verification framework for C code by Michael Sammler, Rodolphe Lepigre,
Robbert Krebbers, Kayvan Memarian, Derek Dreyer and Deepak Garg (MPI-SWS,
Radboud University Nijmegen and the University of Cambridge), with later
contributors to its repository: *RefinedC: Automating the Foundational
Verification of C Code with Refined Ownership Types*, PLDI 2021,
[doi:10.1145/3453483.3454036](https://doi.org/10.1145/3453483.3454036). The
programmer annotates C functions and data types with types that combine
refinement (the mathematical value a C value stands for, and invariants on
it) with ownership (who may use the memory it lives in). RefinedC's frontend,
which is built on [Cerberus](https://github.com/rems-project/cerberus),
translates the annotated C into Caesium, RefinedC's formal semantics of C in
the Coq proof assistant. Its automation, written in its logic-programming
language Lithium, then checks each function against its specification with
little user intervention; a side condition it cannot solve is left to the
user. The result is foundational: the typing rules are themselves proved
sound in the Iris separation logic, so they need not be trusted, and what
Coq's kernel accepts is a theorem about the translated program's Caesium
semantics.

This repository is a port of RefinedC from Coq to Lean 4: Caesium, the type
system, the proof automation and the C frontend. It is an independent port:
the RefinedC authors did not write it and have not reviewed or endorsed it.
Its defects are this port's, to be reported here and not to RefinedC. The
design, the type system, the typing rules, the examples and most of the
proofs' structure are RefinedC's; see [NOTICE.md](NOTICE.md). It follows
upstream at commit `2e89846b` (upstream's `master` of 2026-09-11; upstream has
moved on since) ([comparisons with upstream](docs/UPSTREAM-REPORTS.md)). You write a
contract in the C source with upstream's `[[rc::…]]` attributes. The translator
turns the function into Caesium and generates a Lean specification and a proof
module; the ported automation tries to close the proof, and Lean's kernel
checks it. For more involved data structures you supply a model and reusable
lemmas in Lean.

## What a checked theorem says

A checked theorem is about the *generated* program and specification, under
their stated assumptions. What is machine-checked is what `lake check` replays
through Lean's kernel, accepting only the axioms `propext`, `Classical.choice`
and `Quot.sound`; the frontend, the host C preprocessor and Cerberus decide
which program a theorem is about, and they are not verified. The known cases
of a dropped postcondition and of false results involving plain `char`, layout
and name capture are fixed or refused, and more such cases may remain. The
known limits are in
[What is refused, and where the model differs from C](#what-is-refused-and-where-the-model-differs-from-c)
and [Checks and current limits](#checks-and-current-limits).

## Check your first function

Everything is a Lake command; no script of this repository is needed. Install
the [requirements](docs/SETUP.md#requirements): Lean through elan, a C compiler,
and OCaml with Lem through opam (the C parser is an OCaml program). All of it
can be installed before the first Lake command. Then,
[with the opam switch current](docs/SETUP.md#requirements), try the upstream
introductory example. It is an ordinary Lake
package that requires this repository by path. From an empty machine to its
proof took about 25 minutes on a 10-core laptop, and the package fetches its
own 8.4 GiB of dependencies. It has run on Linux (x86-64) and on
macOS (arm64): the guide's
[Where it has run](docs/SETUP.md#where-it-has-run) says which steps.

```sh
# needs the opam switch current: docs/SETUP.md#requirements has the opam commands
cd examples/project
lake exe cache get                          # Mathlib's compiled cache
lake exe refinedc-frontend src/example.c    # translate; the first run builds the translator
lake build                                  # check the proofs
```

`add3` adds three unsigned integers. Its contract requires both intermediate
sums to fit and promises the exact result. Its caller, `main`, checks two concrete
calls. The translator prints one row per function: look for **two theorems**,
`type_add3` and `type_main`. They are proved when `lake build` succeeds; a
proof the automation cannot finish is a Lean error naming the function, the
place in the C file and the goal. Compare the C with `generated_code.lean` and
`generated_spec.lean` under `ExampleProject/src/example/`.
[Annotated C source](examples/project/src/example.c) ·
[How the C input is selected](docs/SETUP.md#which-c-program-is-checked)

The translator proves nothing. What is proved is what Lake says: `lake build`
builds the proof modules, and `lake check` replays the package through the
kernel and accepts only the axioms `propext`, `Classical.choice` and
`Quot.sound`. `lake check` sandboxes what it checks and can do that on Linux
only; [the setup guide](docs/SETUP.md#what-lake-check-says) says what can be
claimed on macOS and for a package that takes the library by path.

To verify **your own C file**, follow the setup guide's walk-through, which starts
from `lake new`.
For a recursive data structure, the tree tutorial shows where the author puts
constructor rules and how to tell when a side lemma is missing.
[Your own project](docs/SETUP.md#your-own-project) ·
[Tree model tutorial](examples/tree-model/README.md)

## What is refused, and where the model differs from C

This section is reference material for the claim above: what the frontend
refuses, how it treats attributes, and where Caesium, the model a theorem is
about, differs from C.

**Refused, in both modes of the frontend.** No false result of the kinds
named in [What a checked theorem says](#what-a-checked-theorem-says) is known
to remain open:

- A preprocessor condition on a name the preprocessor cannot evaluate. With
  the tool's headers the limits (`INT_MAX`, `UINT_MAX`, `CHAR_BIT`,
  `SIZE_MAX`) are identifiers, not macros, and would read as zero in `#if`;
  a test of a macro by which a compiler describes its target (`__LP64__`,
  `__CHAR_BIT__`, `__SIZEOF_LONG__`, `__BYTE_ORDER__`, `__CHAR_UNSIGNED__`)
  would select the branch for no target. Both are refused; define the name
  yourself (`-D NAME=VALUE`, or `define` in `rc-project.toml`) to decide the
  condition. A macro by which a compiler names itself (`__GNUC__`) reads as 0.
- A scalar compound literal (`&(int){3}`) and a `case` label after the
  `default` label of its `switch`, which upstream's frontend at `2e89846b`
  does not handle: the first is translated as its initialiser (the line is
  marked `FIXME?` in upstream's source), and the second ends the frontend at
  an internal assertion. Neither has been reported to RefinedC yet.

An attribute in a namespace the tool does not read, such as a misspelt
`[[rd::ensures(...)]]`, is ignored as C ignores it, with a warning that names
it: the function is then checked against the weaker contract.

GNU attributes reach the tool only in the `[[gnu::name]]` spelling, with no
argument or with string arguments. `__attribute__((...))` and an attribute
with any other argument (`mode(DI)`, `vector_size(16)`, `cleanup(f)`,
`aligned(8)`, `format(printf, 1, 2)`, `nonnull(1)`) are refused by the C
parser. The default mode refuses GNU and Clang attributes except a short list
of diagnostics and optimisation hints (`unused`, `used`, `always_inline`,
`noinline`, `cold`, `hot`, `format`, `format_arg`, `warn_unused_result`,
`deprecated`, `fallthrough`, `visibility`); the refusal names the attribute.
`packed` and `aligned` are refused in both modes; `--compat` ignores the
others as upstream does. The warning is this port's: upstream prints none.

**Where the Caesium model differs from C.** These are properties of the model,
which upstream RefinedC has too. The frontend has two modes
([setup](docs/SETUP.md#two-modes)). The default mode refuses the programs its
analyses detect, so that a theorem is not about behaviour C does not give. The
upstream-compatible mode (`--compat`) translates what it accepts as upstream
RefinedC does, except two corrections that apply in both modes (a null
pointer constant written as an integer is converted to the pointer type, and
`p -= n` on a pointer is translated), and prints upstream's two analysis
warnings; it refuses some
inputs that upstream accepts and adds warnings of its own
([setup](docs/SETUP.md#two-modes)). Upstream documents the first two
differences below itself, and its warnings are about them (`refinedc check
--help`, under `--no-extra-analysis`).

- **Evaluation order.** Operands and call arguments are evaluated left to
  right; C leaves the order unspecified. The default mode refuses operands
  that may interfere (one modifies an object another reads or modifies),
  including some that do not: two calls to functions defined elsewhere are
  refused. The upstream-compatible mode warns at binary operators only.
- **Block-scoped variables.** A variable declared in a block lives until its
  function returns. The default mode refuses a pointer to a nested block's
  variable that is stored where it outlives the block, a jump into a
  variable's scope past its declaration, a declaration without an
  initialiser between a label and a backward `goto`, and a declaration
  without an initialiser in a loop body when the loop's annotations carry the
  variable's value into the next iteration (`rc::inv_vars` names it, or the
  loop is annotated `rc::block` and is a `do` loop or is entered by a jump
  into its body). It does not detect an address that leaves through a call or
  inside a struct value. The upstream-compatible mode warns about the
  escaping pointer only.
- **`const`.** `const` is not modelled: a write to a `const` object through a
  pointer that lost the qualifier is an ordinary write. The default mode
  refuses a cast that removes `const` from the pointed-to type. It does not
  detect a pointer laundered through an integer, a union or `memcpy`. The
  upstream-compatible mode translates the cast without a warning.
- **`_Noreturn`.** `_Noreturn` is not modelled: a `_Noreturn` function that
  returns is undefined in C and returns here. The default mode refuses a
  function defined with the keyword or with `[[noreturn]]`; the
  upstream-compatible mode translates it.

More such cases may remain. Inspect
the preprocessed C, generated definitions, checked theorem names and callee
contracts before relying on a result. Releases are pre-alpha.
[Known counterexample and release punch list](docs/PUBLIC-ALPHA.md)

## Checks and current limits

| Question | Evidence |
| --- | --- |
| Did Lean accept the stored proofs? | `lake build`, `lake test` and `lake check` at the repository root. `lake check` replays the library, its tests and every example proof that `RefinedCExamples.lean` imports through the kernel and rejects any axiom other than `propext`, `Classical.choice` and `Quot.sound`. `scripts/check.sh` runs the three under a memory cap. Run in Lake's sandbox on Linux, it prints `TRUST: GREEN (tree <hash>; …)`, and only when the kernel accepts with no axiom beyond `propext`, `Classical.choice` and `Quot.sound`. For a tagged release, the claimed run and its tree hash are in the tag's message (`git tag -n99 <tag>` prints it), and `git rev-parse '<tag>^{tree}'` gives the hash to compare. An untagged commit carries no claim. |
| Can this checkout regenerate the proofs from C? | `scripts/check-frontend.sh` regenerates every example from its C source and compares the result with the committed modules. 58 of 59 sources translate; the scheduler's is refused for its folded `sizeof`, an expected refusal listed in `RefinedCExamples/EXPECTED-REFUSALS`, and its twenty stored proofs are still checked. |
| How much upstream RefinedC is represented? | [`RefinedCExamples/PROOFS.tsv`](RefinedCExamples/PROOFS.tsv) has a row for each of the 296 function theorems of upstream's examples, computed from the tree by `scripts/reports/proof-table.py` (`scripts/report.sh --only proof-table` recomputes it and prints the counts). 257 are built (20 of them from stored modules): 205 by the Lean counterpart of upstream's generated script (printed by this port's frontend and run by this port's tactics) with upstream's proof holes and contract, 20 re-verified under changed contracts (the scheduler, whose stored modules cannot be regenerated), 11 that need a Lean extension, 10 with additions in side files, 10 with a hole rewritten in other tactics, and 1 manual proof. 38 are open, each with the reason it stops in `scripts/reports/corpus-open-stops.tsv`, and 1 (`tutorial/lithium.c`) is not ported. "Upstream's contract" means the annotations agree once the Coq and Lean terms inside `{...}` and `[...]` are set aside; those terms were rewritten by hand and are not compared. 18 of the 257 run under a raised heartbeat budget, listed in the table: 17 set by the source's recipe and 1 beside the hand-written proof of `hyp_spin_unlock`. The feature suite measures individual source-level cases on both provers. |

The semantics departs from upstream Caesium under two documented policies.
A1: a signed remainder whose quotient is not representable, such as
`INT_MIN % -1`, is undefined here, where upstream Caesium gives it a result.
B1: a right shift of a negative signed value is an arithmetic shift here,
where upstream Caesium is stuck. Both are unconditional: A1 adds a side
condition that upstream's own source marks as a TODO (`theories/caesium/lang.v`,
at `ModOp`, with thanks there to William Mansky), and B1 only gives a result
where upstream has none. There is one Caesium, in
both modes of a project.
Both rules are pinned by kernel-checked statements about `eval_bin_op` in
`RefinedCTest/Caesium/BinOpDepartures.lean`. Upstream's typing rule for `>>`
is unchanged and still requires a nonnegative left operand; the rule for the
negative case is the extension `RefinedC.LeanSupport.ArithShift`.

The default is the port with its extensions; `--compat` restricts the translation, the typing rules and the
automation to this port's Lean counterparts of upstream's, with no extension module ([setup](docs/SETUP.md#two-modes)).
The automation's tactics and proof search are reimplementations in Lean, not Coq's or std++'s, and 38 of upstream's
theorems do not yet build with them (the table above).

The target is LP64 with unsigned plain `char` and arithmetic right shift of
negative signed values. Integers are
stored least significant byte first, but the representation bytes of a stored
pointer are not modelled as on a little-endian target: as in upstream
Caesium they are most significant first, and no typing rule reads them as an
integer ([ledger](RefinedC/Caesium/CORRESPONDENCE.md), val.v). The frontend, the host C
preprocessor and Cerberus decide which program a theorem is about, and they
are not verified.

A checked theorem `type_<f>` is the RefinedC typing judgement for the
translated function `f` in the port's program logic. A function-adequacy
theorem relating that judgement to Caesium executions is proved in
`RefinedC/Adequacy`: for a typed function whose callees are typed, entered in
a state that realises its precondition, no run reaches a bad configuration
before the matching return, and the pure facts the postcondition entails hold
at that return. It is applied to two examples, in `RefinedCTest/Adequacy`:
the tutorial's `add1`, which is shown not to get stuck and to return its
argument plus one, and `RefinedCExamples/examples/mpool_simpl.c`, whose `main` is shown not to
get stuck by the port of upstream's whole-program theorem, as upstream's
adequacy tutorial does for a larger program that the examples here do not
close. No other checked theorem is connected to an execution statement.
Function adequacy is stated for the sequential execution of a single thread:
its runs are step sequences of one Caesium expression, the caller's context
with the function's frame (`CStep`, which takes no fork step), so no step of
another thread comes between the function's entry and its matching return.
It says nothing about a function that runs while another thread changes the
state. The whole-program theorem ported from upstream is stated over a
thread pool and concludes only that no thread gets stuck.
Certification
against the executing Cerberus driver is a separate development downstream in
`cerberus-caesium`.
[Semantic correspondence](RefinedC/Caesium/CORRESPONDENCE.md) ·
[Function adequacy](RefinedC/Adequacy/README.md) · [Feature coverage](tests/features/COVERAGE.md)

## Repository map

| Path | What it is |
| --- | --- |
| `lakefile.toml`, `RefinedC.lean` | The library's Lake package, `RefinedC`. A project that translates C requires `frontend/`, which brings it; generated modules `import RefinedC` (`import RefinedC.Compat` under `--compat`). |
| `RefinedC/` | The library, one layer per directory: `Caesium` (the C semantics), `Iris` (its program logic), `Lithium`, `Typing` (the RefinedC type system), `Tactics` and `Search` (the automation), `Adequacy`. The first four correspond to upstream's `theories/caesium`, `lithium` and `typing`. `include/` holds the C headers the tool supplies. |
| `RefinedCTest/` | The library's tests: regression proofs, and tests of the search and the tactics. `lake test` builds them. |
| `RefinedCExamples/` | Upstream's examples, tutorial and Linux case studies with Lean annotations, each C file beside the Lean modules generated from it. `RefinedCExamples.lean` imports the ones that are checked. |
| `frontend/` | A separate package, `RefinedCFrontend`: the translator (`lake exe refinedc-frontend`) and the execution harness that compares the semantics with the Cerberus driver. A tool: the kernel's check of a theorem does not depend on it, but it decides which program and specification the theorem is about. |
| `examples/` | A complete user project (`project/`, the place to start), tutorials and the libxml2 case study. |
| `tests/` | The feature suite, the translator's controls and upstream RefinedC's output for the examples. |
| `scripts/` | Developer scripts: the trust check (`check.sh`), the gate for frontend changes (`check-frontend.sh`) and the reports (`report.sh`). Nothing a user needs. |
| `docs/` | Setup, the release punch list, the comparisons with upstream and the packaging design. Development records and plans are in `docs/dev/`. |

Each directory with something to add to has a README saying how.

## Find your way around

- [Documentation index](docs/README.md) — setup, the punch list, and where each directory's documentation is.
- [Public alpha punch list](docs/PUBLIC-ALPHA.md) — open release decisions and the evidence needed to close them.
- [Licence](LICENSE) and [third-party notices](NOTICE.md) — the repository is BSD-3-Clause, as RefinedC is. Some directories hold files under other terms, which they keep; each has a `LICENSE.md` naming the files:
  - `RefinedCExamples/linux/`: Linux-kernel-derived examples, GPL-2.0-only (upstream RefinedC says "GPL-2.0" for its `linux/` folder and ships the kernel's version-2-only text). These modules are part of the default `RefinedCExamples` library.
  - `RefinedCExamples/examples/`: `mpool.c` and the modules generated from it, Apache-2.0 (Hafnium).
  - `RefinedCExamples/libxml2/`: two sources taken from libxml2, MIT and the notice of libxml2's `dict.c`.
  - `examples/libxml2/`: one header repeats declarations from libxml2's headers (MIT).
  - `frontend/RefinedCFrontend/OCaml/`: `Format.lean` and `Hashtbl.lean` transcribe parts of OCaml's standard library and are under its terms, LGPL-2.1 with the OCaml linking exception. They belong to the frontend tool; the `RefinedC` library does not import them.

  A checked-in Lean module generated from such a source says so in the comment line after its "Generated from" line. `NOTICE.md` has the full table, including the dependencies (Mathlib, iris-lean and others: Apache-2.0, fetched, not copied), and `docs/licenses/` the licence texts.

## Status and support

This is pre-alpha research software. Interfaces,
annotations and generated output can change without notice. The dependency
pins (the Lean toolchain, Iris, Mathlib, Cerberus) are exact: build with the
committed pins, and expect other versions not to work. Report problems on the
repository's issue tracker, with the C source, the command and its output.
There is no support commitment.

Commit hashes of this repository that the documents here cite (for example `2c24a081`) are of the development history before the first public commit, which is not published: they are kept as a record and cannot be looked up in the public repository. Hashes of other projects (RefinedC `2e89846b`, the pinned cerberus-lean `3d07098b`, Lem, Iris, Mathlib) are those projects' own and are public.
