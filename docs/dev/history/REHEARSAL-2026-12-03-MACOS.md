# First-project rehearsal on macOS, 2026-12-03

A run of [docs/dev/REHEARSAL.md](../REHEARSAL.md) on commit `2c24a081`
(`main`, the release candidate as handed over), by an agent (Claude) that had
not worked on the project. Figures and messages describe that revision.

## Result

| Goal | Result | In one line |
| --- | --- | --- |
| 1. Install what the guide asks for | **Not reached** | Two things beyond the guide were needed: `opam init`, and a change to the pinned Cerberus source (goal 2). |
| 2. Build; translate a C file | **Not reached from the documents** on macOS | Cerberus's build runs a `#!/bin/bash` script that uses `mapfile`; macOS's `/bin/bash` is 3.2. With a one-line local patch everything builds and translates. |
| 3. See what is machine-checked | Reached | Root `lake build`, `lake test`, `lake check --inadvisably-no-sandbox`: kernel accepts; `propext`, `Classical.choice`, `Quot.sound`. |
| 4. Own function, own project | Reached (after the patch) | `gap` proved; the generated spec states the contract written. |
| 5. False contract rejected | Reached | Stops at `hi - lo ≤ max_int i32`, located at the subtraction on line 6. |
| 6. A refusal | Reached | Two calls in one expression refused; both documented choices work. |
| 7. Assumed contract | Reached | Translator prints `ASSUMED` rows; the caller is proved. |
| 8. Finish an open proof | Reached | Stuck at `0 = clamp100 x`; three side-file lemmas named in `rc::lemmas` close it. |
| 9. Tree tutorial | Reached (after the patch) | Every step ends as the tutorial says. |
| 10. Kernel check on own project | Reached, in the macOS sense | `lake check` stops and says why; the unsandboxed form accepts. The guide said so in advance. |

Goals 4 to 10 depend on translation, so on macOS they are reachable only
with the patch of goal 2. That patch is the one blocking defect found; after
it, the Lake-only flow worked as documented and no script of the repository
was needed, with one exception in the tree tutorial (finding 9).

## Platform and starting state

- macOS 27.2.1 (build 26B131), arm64, 10 cores, 32 GiB of memory, APFS
  (case-insensitive). Shell zsh; `/bin/bash` is 3.2.57; `sed` is BSD.
- Already installed: elan (toolchains 4.32.2 and 4.34.1, not 4.35.0), opam
  2.6.1 (never initialised: no opam root), Homebrew with GMP 6.3.0, Python
  3.15.2, Apple clang 21.0.0 as `cc`, make, git, `/sbin/sha256sum`.
- Not present: `bwrap`, pkg-config, any OCaml tool, any container runtime.
- The checkout had no build output: no `.lake` anywhere.
- The repository was a local checkout provided by the owner. Its public
  address `https://github.com/OathTech/refinedc-lean` refuses an anonymous
  `git ls-remote`, as REHEARSAL.md expects before publication. The pinned
  `OathTech/lem-lean` and `OathTech/cerberus-lean` were fetched without
  credentials, as were the `leanprover-community` and `leanprover` packages.

Installed for the run, each with the owner's approval [USER 2026-12-02]:
Homebrew `pkgconf` 3.0.11; Lean v4.35.0 (elan, on the first `lake` command);
an opam root kept inside the rehearsal directory (`OPAMROOT` set for the
run, `opam init --no-setup --bare`), with the guide's switch, Lem pin and
Cerberus dependencies. Not asked for and installed anyway: Lean v4.36.0, by
`lake new` (finding 4).

## Figures

Times are wall-clock on this machine.

| Step | Time |
| --- | --- |
| `brew install pkgconf` | 21 s |
| `opam init` | 1 min |
| `opam switch create cerberus ocaml-base-compiler.5.4.0` | 8 min 6 s |
| `opam pin add lem …` | 43 s |
| `opam install --deps-only` (Cerberus) | 54 s |
| First `lake` command in `examples/project` (`lake exe cache get`: toolchain, packages, Mathlib cache) | 4 min 59 s |
| Translator's first build (`lake exe refinedc-frontend`), to the failure plus the rerun after the patch | 107 s + 64 s |
| `lake build` in `examples/project` (compiles the library from source) | 3 min 49 s |
| Own project: `lake update` | 1 min 16 s |
| Own project: translator's first build, to the failure plus the rerun | 105 s + 40 s |
| Own project: first `lake build` | 2 min 45 s |
| Own project: `lake check --inadvisably-no-sandbox` | 1 min 46 s |
| Root: `lake exe cache get` | 57 s |
| Root: `lake build` (library, tests, example proofs) | 15 min 2 s |
| Root: `lake test` after that build | 1 s |
| Root: `lake check --inadvisably-no-sandbox` | 3 min 11 s |
| `frontend/`: `lake build`, to the failure plus the rerun | 119 s + 45 s |
| A later translation of one file (`lake -q exe refinedc-frontend`) | 1 s |

From an empty machine state to the first proof of the README example, about
25 minutes, of which 11 are opam.

- **Memory.** During the root build the summed resident memory of the Lean
  and Lake processes, sampled every 10 s, peaked at 16.5 GiB. The largest
  single process was 3.8 GiB in the build and 4.8 GiB in the kernel check.
  The build ran with Lake's default parallelism on 10 cores; no cap was set.
- **Disk.** The checkout after all of the above is 27 GiB: the root `.lake`
  9.3 GiB (8.4 GiB of packages, 1.0 GiB of this package's build),
  `frontend/.lake` 0.9 GiB, `examples/project/.lake` 8.5 GiB and
  `examples/tree-model/.lake` 8.4 GiB. The project of goals 4 to 8 is
  8.4 GiB, all of it `.lake`. The opam root is 0.5 GiB, the Lean 4.35.0
  toolchain 2.8 GiB and Mathlib's download cache under `~/.cache` 0.5 GiB.

## Findings

Ordered by how much each cost. "Guide" is `docs/SETUP.md`.

1. **Blocking on macOS: Cerberus's build needs Bash 4 at `/bin/bash`.** The
   translator's first build runs `make lean-prelude-src` in the fetched
   `CerberusLean` package, which runs `tools/check_handwritten_sync.sh`. The
   script starts with `#!/bin/bash` and uses `mapfile`:

   ```
   tools/check_handwritten_sync.sh: line 93: mapfile: command not found
   tools/check_handwritten_sync.sh: line 94: entries: unbound variable
   make: *** [lean-prelude-src] Error 1
   error: external command 'make' exited with code 2
   ```

   A newer Bash on `PATH` would not help, because the interpreter is named
   by absolute path, and macOS's `/bin/bash` cannot be replaced. The guide's
   promise that the build "stops and names what it did not find" does not
   cover this case: the message names a shell builtin, not a requirement.
   Commit `d344d18b` made this repository's scripts run under Bash 3.2; the
   pinned `cerberus-lean` (`9e6cf1b5`) was not covered. Seven of Cerberus's
   `tools/*.sh` begin with `#!/bin/bash`; this is the only one that uses
   `mapfile`, and the only one the build tripped on. The fix belongs in
   `cerberus-lean`, followed by a repin.

   Workaround used, with the owner's approval [USER 2026-12-03], in each
   fetched copy and nowhere else:

   ```diff
   -mapfile -t entries < <(sed -n '/^[A-Za-z]/p' "$MANIFEST" | sed -e 's/\r$//' -e 's/[[:space:]]*$//' | grep .) || true
   +entries=()
   +while IFS= read -r _e; do entries+=("$_e"); done < <(sed -n '/^[A-Za-z]/p' "$MANIFEST" | sed -e 's/\r$//' -e 's/[[:space:]]*$//' | grep .)
   ```

   With it, the build, the translation and every later step worked with
   Apple clang as `cc`, BSD tools and `/sbin/sha256sum`. The guide's "Not
   run: macOS, …, any ARM machine, clang as `cc`" can be replaced by this
   result once the script is fixed. (The same `sed` line uses `\r`, which
   BSD `sed` does not read as a carriage return; it made no difference
   here.)

2. **Every project fetches and builds its own Cerberus and translator.**
   The guide says of the translator's first run "a few minutes, once".
   It is once per Lake workspace: `examples/project`, `examples/tree-model`,
   the repository root (for `frontend/`) and the project of goal 4 each
   fetched `CerberusLean` into their own `.lake/packages` and ran Cerberus's
   build again (about two to three minutes each), and each needed the patch
   of finding 1 again. Each also holds its own 8.4 GiB of packages, so the
   guide's "about 12 GiB for a built checkout" understates what a user who
   follows the README and then makes a project will use: 27 GiB for the
   checkout with its two examples built, plus 8.4 GiB per project.

3. **Projects that take the library by path rebuild it under each other.**
   The first `lake build` of the project of goal 4 recompiled the library
   (2 min 45 s) although `examples/project` had just built it from the same
   checkout. After the root build, an unchanged `lake build` in that project
   again took 64 s and rebuilt library modules. Path requirements share the
   checkout's build directory, and each workspace appears to invalidate the
   other's output. Nothing fails; it costs minutes at each switch and the
   guide does not mention it. A git requirement would not have this.

4. **`lake new` installs another Lean.** Run outside a project, as the guide
   has it, `lake new increment lib` uses elan's default toolchain. Here that
   resolved to the current stable and downloaded Lean v4.36.0 (3.0 GiB)
   before the next line of the guide overwrites `lean-toolchain` with
   4.35.0. `lake +leanprover/lean4:v4.35.0 new increment lib` would avoid
   both the download and the overwrite.

5. **`opam init` is missing from the guide.** With opam installed and never
   used, `opam switch create` stops with "Opam has not been initialised,
   please run `opam init`". One sentence would cover it. The guide's own
   caveat ("they were not run here from an empty switch") can now be
   dropped for macOS: the four commands worked as written from an empty
   root, and opam did not need to ask for GMP or pkg-config once `pkgconf`
   was installed.

6. **The requirements cannot be installed before the first Lake command.**
   The README and the guide put "install the requirements" first, but the
   fourth opam command needs `<Cerberus checkout>`, which exists only after
   a `lake` command has fetched it, and for the README's quick start that
   path is `examples/project/.lake/packages/CerberusLean`, which the guide
   does not say (it gives the path "once `lake update` has fetched it", a
   command the quick start never runs). The order that works is: elan and
   the switch; `lake exe cache get` in the project; then the Lem pin and
   `opam install --deps-only`. For `cd frontend && lake build` the checkout
   is at the root's `.lake/packages`, not under `frontend/`.

7. **A fresh fetch of Cerberus is reported as modified on macOS.** Every
   `lake` command in every workspace prints

   ```
   warning: CerberusLean: repository has local changes:
   ```

   before any patch. `cerberus-lean` has four pairs of files whose names
   differ only in case (`tests/printf_refusals/A_double.c` and `a_double.c`,
   and the same for `E`, `F`, `G`), which a case-insensitive file system
   cannot hold together. Harmless here, but a new user reads it as a fault
   of their own, and it hides the warning that the patch of finding 1
   would otherwise be the only cause of.

8. **Two lines of a stuck proof's message are not explained.** The guide's
   sample has one `Location:` line. The messages here had two for an
   arithmetic side condition (the operator and the enclosing `return`), and
   all had `up to date: true`, which the guide's sample shows and nowhere
   explains. The first `Location` was the right one each time.

9. **The tree tutorial runs a script and edits a tracked file.**
   `python3 make-variants.py` is a script of the repository, and Python is
   not among the guide's requirements (the source-edit step uses it too).
   The source-edit step leaves `src/tree.c` modified in the checkout and the
   tutorial does not say to restore it (`git checkout src/tree.c`).

10. **The guide to writing Lean does not say what an `rc::lemmas` item must
    look like.** `docs/WRITING-LEAN.md` says hints are taken "as `simp`
    takes lemmas". For goal 8 the lemmas were written in the shape of the
    stuck goal, with the branch condition as a hypothesis, following the
    tree tutorial's `leftmost_empty` rather than that sentence, and that
    worked first time. Whether an equation the other way round, or a lemma
    with a hypothesis the context does not hold verbatim, would be used is
    not said.

11. **Where an assumed contract is recorded.** The `ASSUMED` rows and the
    count are printed by the translator. `lake build` and `lake check` say
    nothing about them, so a reader of a build log alone cannot tell. The
    assumption is visible in the generated theorem's statement (finding
    under goal 7 below), which the guide could point to.

12. **The README's claimed run is for an earlier commit.** The claimed
    `scripts/check.sh` run is of `766f7b91`; the candidate is `2c24a081`,
    six commits later, which replaced the translator. The README says a
    later change needs a new run; none is recorded for the candidate.

Not findings, but worth knowing: `lake update` already runs Mathlib's cache
download, so the guide's next line, `lake exe cache get`, found nothing to
do; and `lake test` at the root has nothing left to build after `lake
build`, because the tests are default targets.

## Per goal

### 1. Install what the guide asks for — not reached

Installed as named: Lean through elan, Git, `cc`, the opam switch with OCaml
5.4.0, Lem pinned at the `LemLib` revision `2220010b`, Cerberus's
dependencies, `pkgconf` for `zarith`. Needed beyond the guide: `opam init`
(finding 5) and the patch to Cerberus (finding 1). Stuck at: the order of
steps (finding 6).

### 2. Build what the guide says to build — not reached from the documents

- README quick start in `examples/project`: `lake exe cache get` worked;
  `lake exe refinedc-frontend src/example.c` failed as in finding 1. After
  the patch it printed the two theorems the README names, `type_add3` and
  `type_main`, and left the committed modules unchanged (`git status`
  clean). `lake build` succeeded.
- Root: `lake exe cache get`, `lake build` (2179 jobs, no warning, no
  error), `lake test`. `lake check` stopped with "`lake check` sandboxes the
  code it checks with `bwrap`, which needs Linux namespaces", as the guide
  says it does on macOS.
- `cd frontend && lake build`: failed as in finding 1, succeeded after the
  patch (1394 jobs; the only warning is that of finding 7).

### 3. See what is machine-checked — reached

From the run: `lake check --inadvisably-no-sandbox` at the root printed
`WARNING: Sandbox disabled, this run is not trustworthy.`, then `Lean
default kernel accepts the solution` and `Uses axioms: propext,
Classical.choice, Quot.sound`. From the README: that replay covers the
library, its tests and every example proof `RefinedCExamples.lean` imports,
which includes function adequacy for one thread applied to two examples. A
theorem `type_f` is the typing judgement for the *translated* function.
Trusted and not checked: the translator, the host C preprocessor and
Cerberus, which decide which program and specification a theorem is about;
and the Caesium model's known differences from C that the README lists. On
this machine nothing can be claimed beyond "the kernel accepts with these
axioms"; a claimed result needs the sandboxed run on Linux.

### 4. Own function, own project — reached (after the patch)

Project `gapcheck`, outside the checkout, made as the guide says, with the
requirement by path. The function:

```c
[[rc::parameters("lo : Int", "hi : Int")]]
[[rc::args("lo @ int<i32>", "hi @ int<i32>")]]
[[rc::requires("{0 ≤ lo}", "{lo ≤ hi}")]]
[[rc::returns("{hi - lo} @ int<i32>")]]
int gap(int low, int high) { return high - low; }
```

`lake build` built `Gapcheck.src.gap.generated_proof_gap`. The generated
specification reads

```lean
fn(∀ (lo, hi) : Int × Int; (lo @@ (int (i32))), (hi @@ (int (i32))); ⌜0 ≤ lo⌝ ∗ ⌜lo ≤ hi⌝)
  → ∃ () : Unit, ((hi - lo) @@ (int (i32))); True
```

which is the contract written. The guide's steps were right as given; the
only stops were findings 1, 2 and 4.

### 5. False contract rejected — reached

With `{0 ≤ lo}` removed, the subtraction can overflow. The translator still
states the theorem; `lake build` fails in the proof module with

```
error: Gapcheck/src/gap/generated_proof_gap.lean:18:59: Cannot solve side condition in function "gap" !
Location: "src/gap.c" [ 6 : 36 - 6 : 46 ]
Location: "src/gap.c" [ 6 : 29 - 6 : 47 ]
…
H : lo ≤ hi
…
H_3 : min_int i32 ≤ lo
---------------------------------------
hi - lo ≤ max_int i32
```

Line 6, columns 36 to 46 is `high - low`: the result of the subtraction is
not known to fit in an `int`. The message was enough on its own.

### 6. A refusal — reached

`int combine(int n) { return twice(n) + succ(n); }`, with both callees
declared only:

```
[src/combine.c:17:29-47 (cursor: 17:38)] Forbidden: unspecified evaluation order: C does not say in which
order the operands of a binary operator are evaluated, and one may modify an object that another reads or
modifies. … Evaluate them in separate statements.
```

It names the construct and one remedy. The guide's "Two modes" gives the
other. Both were tried:

- `--compat` translates, with upstream's warning in place of the refusal.
  The proof then stops at `2 * n + (n + 1) ≤ max_int i32` and the message
  names the `GroundBounds` import, exactly as the guide predicts for a
  compat project.
- Two statements (`int doubled = twice(n); int next = succ(n);`) translate
  in the default mode and the proof builds. This is the version kept.

The refusal message does not mention `--compat`; the guide does.

### 7. Assumed contract — reached

The same file. The translator prints

```
  twice                        ASSUMED        contract used by callers, not proved: declared here, defined elsewhere
  succ                         ASSUMED        contract used by callers, not proved: declared here, defined elsewhere
  combine                      theorem        Gapcheck.src.combine.generated_proof_combine.type_combine
refinedc-frontend: 1 source(s) translated: 1 theorem(s) stated, 2 contract(s) ASSUMED (not proved).
```

and the generated theorem carries the assumptions as premises
(`global_twice ◁ᵥ global_twice @@ function_ptr type_of_twice -∗ …`).
`lake build` proved `type_combine`. See finding 11.

### 8. Finish an open proof — reached

A clamp to 0..100 whose contract returns `{clamp100 x}`, with `clamp100`
defined in a side file as `max 0 (min 100 x)`. The generated proof stops at
the first `return`:

```
Case distinction trace_if_bool.TraceIfBool (decide (x < 0)) -> true
…
H_4 : x < 0
---------------------------------------
0 = clamp100 x
```

The automation does not unfold a definition of the user's, so the side
condition is opaque to its arithmetic solver. Three lemmas in
`Gapcheck/src/clamp/clamp_model.lean`, one per branch
(`x < 0 → 0 = clamp100 x`, `100 < x → 100 = clamp100 x`, and the middle
case), each proved by `unfold clamp100; omega`, and
`[[rc::lemmas("clamp100_below", "clamp100_above", "clamp100_inside")]]` on
the function. The proof then builds, with no unused-hint warning. What
helped was the tree tutorial's example and the guide's paragraph on side
files; see finding 10.

### 9. Tree tutorial — reached (after the patch)

- The translator lists three theorems and `lake build` proves them.
- `lake check --inadvisably-no-sandbox` accepts with the three axioms.
- Variants: all three translate; `lake build` builds the renamed copy's
  three proofs and fails on exactly the two `generated_proof_tree_first`
  modules, at `Leftmost fallback (val.branch val_1 val_2) x'`
  (`missing_lemma`) and `Leftmost fallback empty (fallback + 1)`
  (`wrong_result`), the latter word for word as the tutorial says.
- After removing the two variants the package builds.
- The source edit rebuilds the three proofs and leaves the side file
  byte-identical.
- `leftmost_iff` "does not depend on any axioms".

See finding 9.

### 10. Kernel check on own project — reached, in the macOS sense

`lake check` stops with the `bwrap` message. `lake check
--inadvisably-no-sandbox` prints the untrustworthy-run warning, then `Lean
default kernel accepts the solution` and `Uses axioms: propext, Quot.sound,
Classical.choice`. The guide said both in advance, and says what is left to
say: the kernel accepts the project's three theorems (`type_gap`,
`type_combine`, `type_clamp`), the side-file lemmas and the library they
depend on, with those axioms and no others. It does not cover: that the
generated program is the C that was written (the translator, the
preprocessor and Cerberus are trusted); the contracts of `twice` and `succ`,
which are assumed; or confinement of the package's build code, which is what
the sandbox adds. A claimed result would need Linux and, because the sandbox
hides a library taken by path, a git requirement, which is not possible
before publication.

## How this run departs from the rehearsal as written

- The rehearser read `docs/dev/REHEARSAL.md`, `CLAUDE.md` and `AGENTS.md`,
  and had read the README and setup guide of the previous revision
  (`1b2fb974`) the day before. An attempt on that revision stopped before
  anything was installed, when the documents then called the tool
  Linux-only; the owner revised them and this run started over.
- To diagnose finding 1 the rehearser read the failing Cerberus script, and
  one line of `frontend/lakefile.lean` (`packagesDir`) to find the Cerberus
  copy that `frontend/` builds. Both concern goal 2, which is recorded as
  not reached from the documents.
- The opam root was kept inside the rehearsal directory with `OPAMROOT`; a
  user would more likely have the default `~/.opam`. The guide's commands
  were otherwise run as written.

## State left behind

Outside the checkout: `~/.elan/toolchains` gained Lean v4.35.0 and v4.36.0;
Homebrew gained `pkgconf`; `~/.cache/mathlib` holds the download cache. In
the rehearsal directory: `opam-root/`, the project `gapcheck/`, and `logs/`
with the output of every command above and the patch. In the checkout: build
output under ignored directories, the tutorial's `src/renamed` variant, and
four patched copies of `CerberusLean` under `.lake/packages`; no tracked
file is modified.
