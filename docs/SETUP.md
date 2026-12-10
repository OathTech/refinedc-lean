# Setup

Everything a user does is a Lake command: `lake build`, `lake test`, `lake check`, `lake exe`. No script of this
repository is needed to use it. The steps here were run on x86-64 Linux (Ubuntu 26.04) and on macOS (arm64):
[Where it has run](#where-it-has-run) says which steps ran on each, and at which revision.

For a first C proof, install the [requirements](#requirements) and follow [Your own project](#your-own-project).
To work on the library itself, see [Build the library](#build-the-library). If you know RefinedC, read
[Coming from RefinedC](#coming-from-refinedc) first.

## Requirements

- **Lean**, through [elan](https://github.com/leanprover/elan). The toolchain is the one named in `lean-toolchain`
  (`leanprover/lean4:v4.35.0`); elan fetches it on the first `lake` command.
- **Git**, which Lake uses to fetch dependencies.
- **A C compiler as `cc`**, GCC or clang. The translator uses it as the C preprocessor, and Lean's build uses it
  for the native parts of Iris and of the translator.
- **OCaml and Lem, through opam**, to build the translator. The translator reads C with Cerberus
  (`OathTech/cerberus-lean`, an ordinary Lake dependency), whose C parser is an OCaml program and whose Lean model
  is generated from Lem sources. Lake's build of the translator runs Cerberus's own build rules, and those need
  GNU `make`, Bash (3.2 or later) at `/bin/bash`, `ocamlfind`, `dune`, `menhir` and `lem` on `PATH`, a `sha256sum`
  or `shasum` command (Cerberus's build scripts call whichever is there), and an opam switch that is current in
  the shell. Use a switch of its own: the build needs one particular OCaml compiler and Lem from a fork with a
  Lean backend (`OathTech/lem-lean`).

  Which `make`: the two rules of Cerberus's Makefile that `make prelude-src` runs (the OCaml sources that Lem
  generates, and the SibylFS sources) are written as grouped targets (`&:`), a feature of GNU make 4.3;
  `make lean-prelude-src` runs no grouped rule. The build was run on Linux with GNU make 4.4.1, and on macOS (arm64)
  with GNU Make 3.81, the one macOS ships: there it built the translator four times, and the translator printed
  the committed modules of the README's example unchanged. How 3.81 reads a grouped rule was not examined.

  ```bash
  opam switch create cerberus ocaml-base-compiler.5.4.0
  eval $(opam env --switch=cerberus)
  opam pin add lem "git+https://github.com/OathTech/lem-lean.git#2220010bc25f0c5682d8200f016e786ee66d65c6"
  opam install "dune>=3.21.0" "dune<3.24.0" sha pprint ppx_sexp_conv sexplib cmdliner "yojson>=3.0.0" \
    menhir result monomorphic.2.1.0 ppx_deriving zarith
  ```

  Nothing here needs a checkout or a Lake command first. The Lem revision is the `rev` of the package `LemLib`
  in `frontend/lake-manifest.json`. The package list is what Cerberus's `cerberus-lib.opam` and `cerberus.opam`
  require at the pinned revision (`3d07098b`, in the same manifest); dune's range is theirs, and without it opam
  picks a newer dune. If the pin changes, read the list again from those two files, which Lake fetches to
  `.lake/packages/CerberusLean`.

  If opam was never used on the machine, run `opam init` first: without it `opam switch create` stops with "Opam
  has not been initialised". opam's `zarith` needs GMP and `pkg-config` (or `pkgconf`) from the system; opam asks
  for them when they are missing (on macOS with Homebrew: `brew install gmp pkgconf`).

  What was run: on macOS (arm64, opam 2.6.1), on 2026-12-09, `opam init`, the switch, the Lem pin and the
  installation of the list above worked from an empty opam root, in that order and before any Lake command, and
  the translator built against the result. On Linux the list has not been installed from an empty switch:
  opam's solver was run on it for an empty switch, and it selects the versions of the switch the translator is
  built with there.

  The switch must be current (`eval $(opam env --switch=cerberus)`) in the shell that builds the translator for
  the first time. That build checks for `make`, `cc`, `ocamlfind`, `dune`, `menhir`, `lem` and an active opam
  switch, and stops and names what it did not find; it does not check for Bash at `/bin/bash` or for
  `sha256sum`/`shasum`. Later
  runs need none of it until the Cerberus revision changes.
- **`lake check` in its sandbox needs Linux** with `bwrap` (bubblewrap); see [What `lake check` says](#what-lake-check-says).

Only the library and its proofs (`import RefinedC`, no C translation) need neither OCaml nor Lem.

### What it costs

Each Lake workspace has its own packages: the repository root, each example under `examples/` and each project of
your own fetches Mathlib, Iris and Cerberus into its own `.lake/packages`, about 8.4 GiB with Mathlib's compiled
cache, and builds its own copy of Cerberus and of the translator, two to three minutes, once per workspace.
[Your own project](#your-own-project) says what projects that take the library by path share.

Measured on macOS 27 (arm64, 10 cores, 32 GiB of memory, Apple clang as `cc`) on 2026-12-03:

- **Time.** From a machine with elan and opam installed and nothing else (no Lean 4.35.0, no opam root, no build
  output) to the first proof of the README's example: about 25 minutes, 11 of them opam (8 for the OCaml
  compiler). In that: the first Lake command, which fetches the toolchain, the packages and Mathlib's cache,
  5 minutes; the translator's first build, 2 to 3 minutes; the example's `lake build`, which compiles the library,
  4 minutes. At the repository root, `lake build` (the library, its tests and the example proofs) took 15 minutes
  and `lake check --inadvisably-no-sandbox` 3 minutes. A later translation of one C file takes a second.
- **Memory.** During the root build the Lean and Lake processes together peaked at 16.5 GiB of resident memory,
  with Lake's default parallelism on 10 cores; the largest single process had 3.8 GiB in the build and 4.8 GiB in
  the kernel check.
- **Disk.** 27 GiB for a checkout with the root, the translator and two examples built: 9.3 GiB under the root's
  `.lake`, 0.9 GiB under `frontend/.lake`, and 8.5 and 8.4 GiB under the two examples'. Each project of your own
  adds 8.4 GiB. Outside the checkout: 2.8 GiB for the Lean toolchain, 0.5 GiB for the opam root and 0.5 GiB for
  Mathlib's download cache.

On the same machine on 2026-12-09, with Lean 4.35.0 and Mathlib's download cache already there, and an empty opam
root and a new clone with no build output:

| | 2026-12-03, from nothing | 2026-12-09, toolchain and download cache present |
| --- | --- | --- |
| The opam steps | 11 minutes, the compiler built while Mathlib's cache was downloading | 3 minutes |
| To the first proof of the README's example | about 25 minutes | about 11 minutes, from the first opam command |
| Disk, the checkout with two examples and `frontend/` built | 27 GiB, the root built too | 20 GiB, the root not built |

Measured on Linux (x86-64, Ubuntu 26.04, 32 cores, 125 GiB of memory):

- **Disk.** About 12 GiB for a checkout with the root and the translator built and no example: 8.2 GiB of
  dependencies under `.lake/packages`, mostly Mathlib and its build, 0.9 GiB for this package, 1.2 GiB for the
  translator and about 1.2 GiB for the fetched Cerberus package with what is built in it.
- **Memory.** The library, tests and examples build under a limit of 32 GiB with Lake's default parallelism; the
  peak was not measured there.
- **Time.** The translator's first build, with the library already built, took about three minutes.

Not measured on either: a machine with less memory or fewer cores, and a build of Mathlib without its cache.

### Where it has run

- **Linux, x86-64** (Ubuntu 26.04, GCC as `cc`): everything in this guide. The translation steps were also run
  with BusyBox's tools in place of GNU's.
- **macOS, arm64** (macOS 27, Apple clang as `cc`, BSD tools, `/bin/bash` 3.2.57, GNU Make 3.81, opam 2.6.1),
  on 2026-12-09, at the Cerberus revision now pinned (`3d07098b`), from this guide alone and with no fetched
  file changed: the opam steps from an empty opam root; the translator's build in four workspaces (the two
  examples, a project of one's own, `frontend/`); translation; the README's example; a project made by
  `lake +leanprover/lean4:v4.35.0 new`; the tree tutorial; `lake check --inadvisably-no-sandbox` on the project and on the tutorial. Lake reports
  no local changes in a freshly fetched Cerberus.
- **Not run again on macOS at this revision:** the root `lake build`, `lake test` and
  `lake check --inadvisably-no-sandbox`. They ran on that machine on 2026-12-03 at `2c24a081`: the library
  built, the tests passed and the check accepted. The library's sources have not changed since. (At that
  revision's Cerberus pin the translator built there only after one line of a fetched script was changed by
  hand.)
- **Not run:** the BSDs, WSL, Linux on ARM, macOS on x86-64.

## Build the library

The repository root is one Lake package, `RefinedC`: the library, its tests and the example proofs.

```bash
lake exe cache get    # Mathlib's compiled cache; needs network access
lake build            # the library, its tests and the example proofs
lake test             # the tests are default targets: after `lake build` nothing is left to build
lake check            # replays everything through the kernel and checks the axioms
```

Lake fetches Iris, Mathlib and their dependencies at the pins of `lake-manifest.json` on the first command. Iris is
compiled to a native library, so the build needs the C compiler.

The translator is a second package, in `frontend/`, which requires the library by path and Cerberus by git. With
the opam switch current:

```bash
cd frontend
lake build
```

### Caesium configuration

Caesium has a compile-time configuration, exactly as upstream's has (`RefinedC/Caesium/config/`), with upstream's
one setting, `enforce_alignment`: should Caesium check that all pointers are well aligned? `default_config`
(selected) sets it and `no_align_config` does not. `selected_config.lean` holds the configuration a build uses, and
is committed as a copy of `default_config`. Upstream selects one by copying a file from its Makefile; here the
namespace line differs as well, so the switch is

```bash
sed 's/Caesium\.no_align_config/Caesium.selected_config/' RefinedC/Caesium/config/no_align_config.lean \
  > RefinedC/Caesium/config/selected_config.lean
```

followed by a full rebuild (`git checkout RefinedC/Caesium/config/selected_config.lean` restores the default). A
proof that needs alignment takes the class `CaesiumConfigEnforceAlignment` as a premise; the instance exists only
when the selected configuration sets the field. Only the default configuration is checked, released and reported
on. Under `no_align_config`, measured once on 2026-11-28, the library and its tests build and five example proofs do
not: `is_aligned`, `tag_of`, `tag` and `untag2` of `examples/tagged_ptr.c` and `client` of
`examples/ocaml_runtime.c`, which rely on alignment. Whether upstream fails the same way was not checked.

The configuration has nothing to do with the two modes of a project ([Two modes](#two-modes)): there is one
Caesium in both. Its two differences from upstream's Caesium, the signed-remainder correction and the arithmetic
right shift of a negative operand, are unconditional.

### What `lake check` says

`lake check` is Lake's command. It builds the package's default targets, exports them, replays every declaration
through the kernel and rejects any axiom other than `propext`, `Classical.choice` and `Quot.sound`. Lake treats the
code it checks as untrusted, so it builds and exports it inside a sandbox made with `bwrap` and Linux namespaces
(`lake help check`). What follows from that:

- **On Linux with `bwrap`**, `lake check` runs sandboxed. This is the run a result can be claimed from.
- **On any other system**, macOS included, `lake check` stops and says that it sandboxes with `bwrap`, which needs
  Linux namespaces.
- **`lake check --inadvisably-no-sandbox`** runs the same build, replay and axiom check without the sandbox, on
  every system, and Lake prints `WARNING: Sandbox disabled, this run is not trustworthy.` The kernel still replays
  every declaration; what is lost is the confinement of the package's own build code. Use it to find problems. On
  macOS it is the only form available, and a claimed result for the same revision needs a Linux machine.
- **Inside the sandbox the home directories are hidden**, and only the project's own directory is put back. A
  project that takes the library by `path` from outside its own directory therefore cannot be checked in the
  sandbox: Lake does not find the library there. A project that takes it by `git` has it under its own
  `.lake/packages` and can. (Inside the sandbox Lake cannot write the manifest either: run `lake build` first.)

So: with a git requirement on Linux, `lake check` is a claimed kernel check of your package. With a path
requirement, or on macOS, `lake check --inadvisably-no-sandbox` tells you that the kernel accepts the proofs and
which axioms they use, and Lake itself says the run is not to be relied on as a check of untrusted code.

## Your own project

A project is an ordinary Lake package with one requirement: the translator's package, `RefinedCFrontend`, which
brings the library `RefinedC` with it.

```bash
lake +leanprover/lean4:v4.35.0 new increment lib
cd increment
```

`+leanprover/lean4:v4.35.0` makes elan run the library's toolchain, and `lake new` writes that toolchain into the
project's `lean-toolchain`. Without it, `lake new` outside a project runs elan's default toolchain, which elan may
first download, and the project is then made for the wrong Lean.

Add the requirement to `lakefile.toml`. From a checkout of this repository:

```toml
[[require]]
name = "RefinedCFrontend"
path = "/path/to/refinedc-lean/frontend"
```

or by git (Lake then keeps its own copy under `.lake/packages` and builds the library there, which takes a
while):

```toml
[[require]]
name = "RefinedCFrontend"
git = "https://github.com/OathTech/refinedc-lean"
rev = "v0.0.2"
subDir = "frontend"
```

`rev` is a tag (a release's, such as `v0.0.2`) or a full commit hash of the public repository: Lake fetches it by that name, and a
shortened hash is not found. Commit hashes that this repository's documents cite from its development history are not
in the public repository and cannot be used here.

In the `[[lean_lib]]` entry that `lake new` wrote, add one line, so that Lake builds every module under
`Increment/` and not only what `Increment.lean` imports:

```toml
[[lean_lib]]
name = "Increment"
globs = ["Increment.*"]
```

Then, with the opam switch current ([Requirements](#requirements)):

```bash
lake update           # fetches Mathlib, Iris and Cerberus into .lake/packages and writes lake-manifest.json
lake exe cache get    # Mathlib's compiled cache
mkdir src
cat > src/increment.c <<'C'
[[rc::parameters("n : Int")]]
[[rc::args("n @ int<i32>")]]
[[rc::requires("{n + 1 ≤ max_int i32}")]]
[[rc::returns("{n + 1} @ int<i32>")]]
int increment(int value) { return value + 1; }
C
lake exe refinedc-frontend src/increment.c
lake build
lake check            # or: lake check --inadvisably-no-sandbox (see above)
```

`lake update` runs Mathlib's cache download itself, so the `lake exe cache get` after it may find nothing to do.
The first `lake exe refinedc-frontend` in a project builds the translator, which builds Cerberus: two to three
minutes, once for each project, because each Lake workspace fetches its own packages (about 8.4 GiB) and builds
its own Cerberus ([What it costs](#what-it-costs)). Commit `lake-manifest.json` with the lakefile and
`lean-toolchain`, so that the project builds against the same revisions everywhere. Commit the generated modules
or not, as you prefer: they are reproduced from the C by the same command.

**A path requirement shares the checkout's build.** A project that takes the library by `path` compiles it into
the checkout's own build directories (`.lake/build` at its root and under `frontend/`), which the checkout's root,
its examples and every other project naming that path use too. The first `lake build` of the first of them
compiles the library, three to four minutes. After that, Lake rebuilds a library module only when one of its
inputs has changed, and one input is the compiled Iris library the module loads, which each workspace builds for
itself under its own `.lake/packages`. On Linux two workspaces built identical copies of it and nothing was
rebuilt. On macOS the rehearsal saw library modules rebuilt each time the build moved from one such workspace to
another, one to three minutes at each switch. Nothing fails; it costs time. A git requirement does not have this:
the project then has its own copy of the library under `.lake/packages`, and pays for it with its own build of
the library.

### What the translator prints

`lake exe refinedc-frontend FILE.c...` runs the C preprocessor and Cerberus's parser on each file, translates it,
and writes Lean modules into the package: for `src/increment.c`, the directory `Increment/src/increment/` with
`generated_code.lean` (the program), `generated_spec.lean` (the contracts) and one
`generated_proof_<function>.lean` per function. It builds nothing and proves nothing. It prints one row per
function:

```
src/increment.c -> Increment/src/increment/ (module Increment.src.increment)
  increment                    theorem        Increment.src.increment.generated_proof_increment.type_increment
refinedc-frontend: 1 source(s) translated: 1 theorem(s) stated. `lake build` checks the theorems; nothing is proved until it succeeds.
```

- `theorem`: a proof module states this theorem. It is proved when `lake build` builds that module.
- `ASSUMED`: the function's contract is used by its callers and proved by nothing here: the function is only
  declared in this file, or its body is skipped (`//@rc::skip_body f`), or it is marked `rc::trust_me`. Each such
  contract is a hypothesis of its callers' theorems.
- `inlined`, `no contract`, `not translated`: no theorem and no assumption.

The `ASSUMED` rows and their count are printed by the translator and nowhere else: `lake build` and `lake check`
do not repeat them. The assumption is recorded in the generated proof module, as a premise of the statement of
each caller's theorem. For a `combine` that calls two functions `twice` and `succ` that are only declared:

```lean
theorem type_combine (global_succ global_twice : loc)  :
  ⊢ global_succ ◁ᵥ global_succ @@ function_ptr type_of_succ -∗
  global_twice ◁ᵥ global_twice @@ function_ptr type_of_twice -∗
  typed_function (GF := GF) (impl_combine global_succ global_twice) (type_of_combine ) := by
```

Each line before `typed_function` is a contract the theorem takes on trust (`type_of_twice` is in
`generated_spec.lean`). A callee proved in the same file appears there too; what makes it an assumption is that no
theorem `type_twice` exists, which is what the `ASSUMED` row says.

A source the translator cannot be faithful to is **refused**: the reason is printed with the line of the C file,
no module is written for that source (modules written for it before are removed), and the command exits 1. Exit 2
is a wrong argument or a missing input. The message names the construct and, where there is one, a remedy in the
C. When the refusal comes from one of the default mode's analyses (unspecified evaluation order, the address of a
block's variable that outlives the block, a cast that removes `const`), there is a second choice that the message
does not name: `--compat` translates the source as upstream RefinedC does, with upstream's warning, where it has
one, in place of the refusal. [Two modes](#two-modes) says what each mode refuses and what else `--compat`
changes; [What C is accepted](#what-c-is-accepted) lists what is refused in both.

`lake exe` also prints the build log of Cerberus's Lean library each time, with the `info: … depends on axioms`
lines that `#print axioms` commands in a library module of `lem-lean` produce; `lake -q exe refinedc-frontend …`
leaves that out.

`lake build` then checks the proofs. **A proof the automation cannot finish is a Lean error** in its proof module:

```
error: Demo/src/wrong/generated_proof_add_wrong.lean:18:71: Cannot solve side condition in function "add_wrong" !
Location: "src/wrong.c" [ 6 : 2 - 6 : 15 ]
up to date: true
Goal:
a : Nat
b : Nat
H : ↑a + ↑b ≤ max_int u32
…
---------------------------------------
a + b = a + b + 1

The automation could not close the goal above, so this theorem is not proved. …
```

(That is a function `add_wrong` whose contract promises `a + b + 1` for a body that returns `x + y`.) `Location` is
the place in the C file, from line and column to line and column; lines are counted as an editor counts them and
columns from 0. There can be several `Location` lines: the first is the innermost expression the proof was in,
and each later one encloses it, the last being the statement. For an overflow in `return high - low;` the first
names `high - low` and the second the whole `return`; the first is the one to look at. `up to date: true` says
that the proof stopped inside the code those lines name. It is upstream's line, and it reads `false` only when the
automation had already moved on to code that carries no location of its own, so that the location shown is the last
one known. A `Case distinction … at …` line names a branch the proof was in: the condition, the side taken and the
place of the condition. `Goal` is what could not be proved: either the contract is false there or the automation needs help (an invariant, a hint, a side
lemma). The other proof modules are still built. `lake check` replays what was built through the kernel
([What `lake check` says](#what-lake-check-says)).

A C file's path becomes its module path, so use file names and directories that are Lean identifiers. A C file
inside `Increment/` has its generated directory beside it. Do not edit the `generated_*.lean` files: the next run
overwrites them, and removes the proof module of a function that is gone. Hand-written Lean goes in side files
(`//@rc::import X from Increment.src.increment`): write `X.lean` in the generated directory of the C file, beside
the generated modules, as RefinedC does, with its declarations in `namespace Increment.src.increment.X`. The
translator never touches a side file.

### Options and `rc-project.toml`

```
-I DIR, -D MACRO[=VALUE]     preprocessor options
--compat                     the upstream-compatible mode (Two modes, below)
--heartbeats "f N reason"    a larger budget for the theorem of function f (below)
--module-root R              the library that holds the generated modules (default: the first library of lakefile.toml)
```

`lake exe refinedc-frontend --help` lists the rest. A project that would repeat the same options on every command
line can put them in an optional `rc-project.toml` beside its lakefile; it holds the same settings and nothing else:

```toml
compat = false
[cpp]
include = ["include"]
define = ["DEBUG", "MAX_CPUS=4"]
[lean]
heartbeats = ["increment.c:increment 400000 long straight-line body, 310000 measured"]
```

### The library's two roots and its extensions

The library has two roots. `import RefinedC.Compat` is the port of upstream RefinedC without this port's extensions.
`import RefinedC` is that with the extensions: Lean additions with no upstream counterpart, each a module of
`RefinedC.LeanSupport`. A project in the default mode imports `RefinedC`, so the extensions are on in every proof
and no source needs to name one. A project with `compat = true` ([Two modes](#two-modes)) imports
`RefinedC.Compat`: the extensions are off, and a source that wants one names it with an `rc::import` line. A proof
whose module imports one, directly or through a side file or another module it imports, is proved with Lean
support, not as upstream proves it.

In a compat project, expect to need `GroundBounds` early. Without it the `lia` counterpart cannot
prove that `(long)n` is in range for an `int n`, because it reads `max_int i32` and `max_int i64` as opaque terms
where upstream's `lia` evaluates them. A first function with an integer widening cast will therefore likely stop at
a side condition, and the message names the line to add. In the default mode it proves as it stands.

The extensions, with the line that names each in a compat source:

- `//@rc::import List from RefinedC.LeanSupport (for proofs only)`: adds
  `List.reverse_cons` to the `lithium_rewrite` set, so reversal identities
  such as `xs.reverse ++ x :: ys = (x :: xs).reverse ++ ys` normalise.
- `//@rc::import GroundBounds from RefinedC.LeanSupport (for proofs only)`:
  before the `lia` counterpart runs, closed powers and integer-type bounds
  (`Z.pow 2 12`, `max_int u64`) become numerals. Without it `lia` reads them
  as opaque terms.
- `//@rc::import PointerComparison from RefinedC.LeanSupport (for proofs only)`:
  typing rules for `==` and `!=` on two `array_ptr` views of one base.
- `//@rc::import BytewiseAlive from RefinedC.LeanSupport (for proofs only)`:
  owning a nonempty run of bytes witnesses that its allocation is alive,
  which a pointer difference or comparison within the run asks for.
- `//@rc::import BoolArith from RefinedC.LeanSupport (for proofs only)`:
  typing rules for unary `-` and `~` on a `_Bool` operand, which the default
  mode promotes to `int`. A literal operand proves as it stands; for a
  parameter `b` add
  `[[rc::tactics("liAllGoals (liTry (cases b <;> decide))")]]`. (The
  upstream-compatible translation refuses these operators on a `_Bool`, so
  a compat source has no use for this line.)
- `//@rc::import ArithShift from RefinedC.LeanSupport (for proofs only)`:
  the typing rule for `>>` on a possibly negative left operand: only the
  count bounds are asked for. Without it the rule is upstream's, which also
  asks for `0 ≤ x`. `examples/project/src/alignment_sar.c` uses it.

The multiset library is in neither root, because it brings in Mathlib; a
source names it in both modes:

- `//@rc::import Multiset from RefinedC.Lithium`: the multiset library over
  Mathlib's `Multiset`, with a `multiset_solver` counterpart.
  `examples/project/src/ordered_free.c` uses it.

For annotation names and placement, see the
[upstream grammar at the comparison pin](https://gitlab.mpi-sws.org/iris/refinedc/-/blob/2e89846baeaa7f65cbe17e3ae7297a8ed5b4feca/ANNOTATIONS.md).
The [feature examples](../tests/features/README.md) show Lean terms
and tactics inside annotations. The [tree tutorial](../examples/tree-model/README.md)
walks through a recursive model and its side proofs.

### When a proof runs out of budget

Lean bounds the work of one declaration by a count of heartbeats and stops
with `(deterministic) timeout at ...` when it is used up, and bounds nested
calls with `maximum recursion depth has been reached`. `lake build` reports
either as the error of the proof module. It need not mean the contract is wrong:
a long function body or a large side condition can exceed the default
(200000 heartbeats). First look for a cheaper proof: a missing loop
invariant, a hint, or a side lemma often removes the cost.

If the proof is right and only long, give that one function a larger budget
and record why. On the command line, with one C file: `--heartbeats "increment 400000 reason"` and
`--recdepth "f 8192 reason"`. Or in `rc-project.toml`, one line per function, so that every later run has it:

```toml
[lean]
heartbeats = ["increment.c:increment 400000 long straight-line body, 310000 measured"]
recdepth = ["src/parse.c:parse_header 8192 deep typing recursion on the nested struct"]
```

The source is named by its file name, which applies to every source of that
name, or by its path from the directory of `rc-project.toml`. The reason is required.
The generated proof module then has `set_option maxHeartbeats N in` (or
`maxRecDepth`) on that theorem alone, with the reason in a comment beside
it. There is no project-wide setting: a raise is for a single proof.

### What C is accepted

The frontend refuses what it cannot translate, with a message naming the
construct. Refused today, among ordinary C: character constants and string
literals, a local array with an initialiser, a scalar compound literal
(`&(int){3}`; a struct compound literal used as a value is translated),
`_Alignof`, a variable that shadows another (including a loop variable under
an outer one), nested `offsetof`, bit-fields, `#pragma pack`, a `case` label
after the `default` label of its `switch`, and a preprocessor condition on a
name the preprocessor cannot evaluate
([Which C program is checked?](#which-c-program-is-checked)). These are
refused in both modes. Upstream's frontend at `2e89846b` does not handle the
scalar compound literal or the `case` label after `default`: the first is
translated as its initialiser (the line is marked `FIXME?` in upstream's
source), and the second ends the frontend at an internal assertion. Neither
has been reported to RefinedC yet. The default mode also refuses
what its analyses find where the model differs from C; the
upstream-compatible mode refuses unary `+`, `-` and `~` on an operand
narrower than `int` ([Two modes](#two-modes)). Some true contracts do not
prove with the present automation, such as the value of `offsetof`, a struct
copy across padding, anything about a `static` local, or a conversion of a
negative value to an unsigned type. `~` or `-` applied to a `_Bool` proves
in the default mode with the extension `BoolArith` (above). No false result
involving a dropped postcondition, plain `char`, layout or name capture is
known to remain open. The [punch list](PUBLIC-ALPHA.md)
has the current lists, and the known cases where a false contract is accepted.
[`tests/features/cases.tsv`](../tests/features/cases.tsv) records, for about
300 single-feature programs, what this port and upstream RefinedC each do.

### Two modes

There is one switch: `--compat` on the command line, or `compat = true` at the top of
`rc-project.toml` for every source of a project. It selects the translation and the
library root together; the Caesium model is the same in both modes.

| | default | `--compat` |
| --- | --- | --- |
| Translation | refuses the programs it detects where the model differs from C; translates the promotion of a unary operand | upstream RefinedC's except two corrections, with upstream's warnings |
| Generated modules import | `RefinedC`: the port and the extensions | `RefinedC.Compat`: the port alone |
| Extensions | on | off; a source names one with `rc::import` |

The upstream example corpus (`RefinedCExamples/`) is translated with `compat = true`.

Caesium differs from C in four ways a proof does not see: operands and call
arguments are evaluated left to right, where C leaves the order unspecified;
a block's variable lives until its function returns; `const` is not modelled,
so a write to a `const` object through a pointer that lost the qualifier is
an ordinary write; and `_Noreturn` is not modelled, so a `_Noreturn` function
that returns, which is undefined in C, returns here. These are properties of
the model, which upstream RefinedC has too. Upstream RefinedC translates such
programs and warns about some of them: it documents the first two differences
itself, and its warnings are about them (`refinedc check --help`, under
`--no-extra-analysis`).

The **default mode** does not prove what is false for C where it can tell. It
refuses, with the location:

- operands that C leaves unordered (of a binary operator other than `&&`,
  `||` and the comma; the two sides of an assignment; the arguments of a
  call; the initialisers of an aggregate) when one may modify an object that
  another reads or modifies. Evaluate them in separate statements;
- an assignment that may store the address of a nested block's variable where
  it outlives the block; a `goto` or `switch` that enters a variable's scope
  past its declaration; a declaration without an initialiser between a label
  and a later `goto` to that label, or in the body of a loop whose
  annotations carry the variable's value into the next iteration
  (`rc::inv_vars` names it, or the loop is annotated `rc::block` and is a
  `do` loop or is entered by a jump into its body);
- a cast that removes `const` from the pointed-to type;
- a function defined `_Noreturn` or `[[noreturn]]`.

These analyses are approximations in both directions. They refuse some
programs whose result does not depend on the order (two calls to functions
defined in another file). They do not see an address that leaves through a
call or a struct value, or a `const` pointer laundered through an integer, a
union or `memcpy`. A declaration of a `_Noreturn` function is accepted. The
default mode also translates the integer promotion of the operand of unary
`+`, `-` and `~` (`~a` for an `unsigned char a` is the `int` `-1 - a`), which
upstream omits. Its proofs run with the extensions of `RefinedC.LeanSupport`
on ([Your own project](#your-own-project)).

The **upstream-compatible mode** is this port's Lean counterpart of upstream
RefinedC's translation, rules and automation, without the extensions. The
tactics and the proof search are reimplementations in Lean, and the mode
refuses some inputs that upstream accepts (below). It translates
all of the above as upstream does, the cast that removes `const` and the
`_Noreturn` definition without a warning, and prints the warnings of upstream's two
extra analyses, one line each on stderr, `[file:line:columns] Warning: …`:
"the address of a block-scoped variable may be escaping", at an assignment,
and "a function call potentially introduces non-determinism", at a binary
operator whose operands may interfere. A warning does not stop the
translation or change the exit status; the translator's last line counts them.
`--no-extra-analysis` turns the two analyses off, as upstream's option does.
Two corrections apply in both modes: a null pointer constant written as an
integer (`return 0;`, `p = 0;`, `f(0)` where a pointer is expected) is
converted to the pointer type, where upstream emits the bare integer, and
`p -= n` on a pointer is translated, where upstream's frontend dies. Where
upstream's frontend has another bug this port fixes, the mode refuses instead
of translating differently: unary `+`, `-` and `~` on an operand narrower
than `int` are refused (cast the operand to `int`). Its generated
specification modules import `RefinedC.Compat`, so its proofs use upstream's
typing rules and the counterparts of upstream's tactics alone, unless a
source names an extension.

In both modes, an attribute in a namespace other than `rc`, `gnu` and `clang`
is ignored, as C ignores it, with a warning that names it: a misspelt
`[[rd::ensures(...)]]` is such an attribute, and the function is then checked
against the weaker contract.

GNU attributes reach the tool only in the `[[gnu::name]]` spelling, with no
argument or with string arguments. `__attribute__((...))` and an attribute
with any other argument (`mode(DI)`, `vector_size(16)`, `cleanup(f)`,
`aligned(8)`, `format(printf, 1, 2)`, `nonnull(1)`) are refused by the C
parser. The default mode refuses a `gnu::` or `clang::` attribute, with a
message naming it, except a short list of diagnostics and optimisation hints
(`unused`, `used`, `always_inline`, `noinline`, `cold`, `hot`, `format`,
`format_arg`, `warn_unused_result`, `deprecated`, `fallthrough`,
`visibility`). The upstream-compatible mode ignores the others, as upstream
does, and prints a warning, which is this port's: upstream prints none.
`packed` and `aligned` are refused in both modes.

Both modes are proved over the same Caesium: it is upstream's, with the
signed-remainder correction and with a result for the right shift of a
negative operand, where upstream's has none. Neither needs a switch. In a
compat project the typing rule for `>>` is upstream's, which asks for a
nonnegative left operand.

### Which C program is checked?

The translator keeps the preprocessed input of each source under the package's `.lake/refinedc-frontend/`, as
`<module path>/<file>.i` (for `src/increment.c`: `.lake/refinedc-frontend/Increment/src/increment/increment.i`). Compare the
relevant declarations, types and function bodies with your intended build.
The verifier uses RefinedC's corpus settings, including `-undef`, plus
`-funsigned-char` so that the preprocessor agrees with the unsigned plain
`char` of the translation. It uses its own
headers and defines `__refinedc__` and `__cerb__`. Any other macro is yours to
define: with `-D`, or per project with `define = ["NAME", "NAME=VALUE"]` under `[cpp]` in
`rc-project.toml`. A `#if` or `#elif` that evaluates a
name which is not a macro is refused, because the name would read as 0: the
tool's headers declare the limits of `<limits.h>` and `<stdint.h>`
(`INT_MAX`, `UINT_MAX`, `CHAR_BIT`, `SIZE_MAX`) as placeholders the translation resolves,
not as numbers, so `#if INT_MAX >= 2147483647` would take the branch no
compiler takes. A test of a macro by which a compiler describes its target
(`__LP64__`, `__CHAR_BIT__`, `__SIZEOF_LONG__`, `__BYTE_ORDER__`, `__CHAR_UNSIGNED__`), with
`#if`, `#ifdef` or `defined`, is refused for the same reason. To proceed,
decide the condition yourself: `-D NAME=VALUE` on the command line or
`define = ["NAME=VALUE"]` under `[cpp]`, or use the limit as a C expression
(`if (INT_MAX >= 2147483647)`), which the translation evaluates. A macro by
which a compiler names itself (`__GNUC__`, `__clang__`, `_MSC_VER`) may be
tested and reads as 0, and the tool's own headers are not checked. (Upstream RefinedC always defines
`DEBUG`, `MAX_CPUS=4`, `MAX_VMS=2` and `HEAP_PAGES=10`; here those are set in
the example corpus's own project file.) If a source is under other terms than your project's and
you check its generated modules in, `notice = ["<path prefix> <text>"]` at the
top of `rc-project.toml` prints the text as a comment line in each module
generated from a source under the prefix (a `.c` file, or a directory ending
in `/`). After translation, inspect `generated_code.lean` and
`generated_spec.lean` in the directory the translator names. A zero exit can mean zero theorems: the last line
says how many were stated.

## Coming from RefinedC

The annotation language, the proof workflow and the project layout are
RefinedC's. What differs:

- **Annotations hold Lean syntax.** The terms inside `rc::` annotations are
  Lean terms, not Coq terms: `Int` for `Z`, `Nat` for `nat`, `List.length l`
  or `l.length` for `length l`. `rc::tactics` holds Lean tactics and
  `rc::lemmas` Lean lemma names. The annotation names and their placement are
  unchanged.
  [COUNTERPART-DICTIONARY.md](../RefinedC/Caesium/COUNTERPART-DICTIONARY.md)
  is the table of Coq and stdpp names with the Lean name each one has in this
  port; it is written for people working on the library, so it is dense, but
  it answers "what is `Z.land` called here?".
- **A project is a Lake package.** There is no `refinedc init`: `lake new` makes the package, and the module
  root is its library, so generated modules are `Increment.<dir>.<file>.generated_*`. `rc-project.toml` is
  optional and has no `coq_root`; `module_root` names another library when the first one is not wanted.
- **No `refinedc check`.** `lake exe refinedc-frontend FILE.c` translates and `lake build` checks; there is
  no `--no-build`, since the translator never builds.
- **Two modes, one switch.** The default mode refuses programs where the
  model differs from C, translates the integer promotion of a unary
  operator's operand and has the Lean extensions on. `--compat` (or `compat = true` in
  `rc-project.toml`) translates what it accepts as upstream does, except two
  corrections that apply in both modes (a null pointer constant written as an
  integer is converted to the pointer type; `p -= n` on a pointer is translated), with
  the warnings of upstream's two analyses, accepts `--no-extra-analysis`, and proves with the
  port without its extensions ([Two modes](#two-modes)).
- **Side files are in the generated directory, as upstream's are.**
  `//@rc::import X from <module of the C file>` names `X.lean` beside the
  generated modules of that C file. Generated modules go beside the C file or
  under the library's directory, not into `proofs/`.
- **Lean extensions.** The modules listed under
  [Your own project](#your-own-project) have no upstream counterpart. They
  are on in the default mode; a compat source imports the ones it wants.
- **One library.** A project is one Lake library, so `//@rc::require` has no
  effect.
- **The semantics has two departures**, described in the
  [README](../README.md#checks-and-current-limits): the signed-remainder rule,
  and arithmetic right shift of negative values. Both hold in both modes.

Not available: RefinedC's `cpp`, `ail` and `clean` subcommands, `--no-locs` and `--no-mem-cast`. RefinedC's two extra analyses run
as RefinedC has them under `--compat` (where `--no-extra-analysis` turns them off) and are replaced by stricter
ones that refuse in the default mode.

## For developers of this repository

Nothing below is needed to use the tool. `scripts/env.sh` is a convenience the repository's own scripts source:
it puts the pinned Lean first on `PATH` and defines `cap`, which runs a
command under a memory cap on a machine that has a `capped` command and as it stands everywhere else.
`scripts/check.sh` runs `lake build --wfail`, `lake test` and `lake check` under it; `scripts/check.sh
--no-sandbox` runs `lake check --inadvisably-no-sandbox` instead and claims nothing.
`scripts/check-frontend.sh` is the gate for changes to the translator ([scripts/README.md](../scripts/README.md)).

### Feature worktrees

Once the primary checkout's Lean dependencies are provisioned, create a feature
branch and worktree with:

```bash
scripts/new-worktree.sh feature/my-change
cd worktrees/feature-my-change
lake build
```

The optional second argument selects a base ref; the default is the invoking
checkout's committed `HEAD`. Uncommitted edits are not carried over. Worktrees
live under the primary checkout's `worktrees/`, including when the helper is
invoked from an existing worktree. Branch slashes become hyphens in directory
names; an existing destination is refused.

The helper runs offline. It clones the pinned Lean dependency sources from the
invoking checkout, then copies its build output so that builds are incremental.
It also copies the optional local opam executable. Nothing is shared: every
clone and build file is the worktree's own, and no Git redirects are installed.
Normal trust checks still apply; a copied build is not validation. If setup
fails after creation, the worktree remains in place and the helper reports
failure.

When the invoking checkout has the C frontend built at the pin the new branch
uses, the helper checks that checkout's frontend dependencies with
`scripts/setup-lean-deps.py --frontend --check`, clones them into the new
worktree with the worktree's own `scripts/setup-lean-deps.py --frontend`, and
copies the build, so C translation and the harness work at once. The OCaml switch is not copied, because a switch cannot
be moved. It is needed only to rebuild the frontend, which happens when the
pin changes: install it then as [Requirements](#requirements) says. Otherwise
the helper says why the frontend was not copied, and the worktree builds its
own (`cd frontend && lake build`).

After retaining the work and obtaining owner approval for any landing on `main`,
remove a finished, clean worktree from the primary checkout:

```bash
git worktree remove worktrees/feature-my-change
```

### Offline source acquisition

An already provisioned tool checkout can supply all the pinned Git sources.
From the new checkout's root, set `source_checkout` to that checkout and pass
one source for every Git package in the two committed manifests:

```bash
source_checkout=/absolute/path/to/provisioned/refinedc-lean
python3 - "$source_checkout" <<'PY'
import json
from pathlib import Path
import subprocess
import sys

source = Path(sys.argv[1]).resolve()
names = set()
for manifest_file in ("lake-manifest.json", "frontend/lake-manifest.json"):
    manifest = json.loads(Path(manifest_file).read_text())
    names.update(p["name"] for p in manifest["packages"] if p["type"] == "git")
args = [sys.executable, "scripts/setup-lean-deps.py", "--frontend"]
for name in sorted(names):
    args.extend(["--source", f"{name}={source / '.lake' / 'packages' / name}"])
subprocess.run(args, check=True)
PY
```

Each helper clones the source independently and checks the committed pin. An
omitted `--source` makes the Lean helper fall back to the package's manifest URL.
The commands above provision Git sources only. Provision this checkout's opam
root and switch and any desired Mathlib build cache separately. The
[worktree helper](#feature-worktrees) copies build output, and the built frontend when the pin is the same.

### Optional upstream comparisons

The RefinedC/Coq comparison inputs are separate from the runtime setup above.
See [upstream reports](UPSTREAM-REPORTS.md) for exact input pins, commands and current
reconstruction limits. Select them explicitly with `scripts/report.sh --upstream` and
`scripts/report.sh --differentials`.
