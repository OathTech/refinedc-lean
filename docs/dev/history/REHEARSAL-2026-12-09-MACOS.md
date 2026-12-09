# First-project rehearsal on macOS, second run, 2026-12-09

A partial rerun of [docs/dev/REHEARSAL.md](../REHEARSAL.md) on commit
`5a96193c` (`main`), on the machine of the
[first run](REHEARSAL-2026-12-03-MACOS.md) and by the same agent (Claude).
Its purpose was to confirm on macOS what the first run led to: the Cerberus
pin moved from `9e6cf1b5` to `3d07098b`, and the setup guide, the README, the
tree tutorial and the guide to writing Lean were revised. The guide said of
the new pin "not yet run on macOS"; this is that run. Figures and messages
describe this revision.

## Result

**The translator builds and translates on macOS at the pinned Cerberus
revision, from the guide alone, with nothing changed by hand.** Goals 1 and
2, the two not reached in the first run, are reached.

| Goal | First run | This run |
| --- | --- | --- |
| 1. Install what the guide asks for | Not reached | **Reached.** The guide's commands, in its order, before any Lake command, from an empty opam root. Nothing else was needed later. |
| 2. Build; translate a C file | Not reached from the documents | **Reached.** No patch. Not rerun: the root `lake build`. |
| 3. See what is machine-checked | Reached | Not rerun: the library and its proofs are unchanged since `2c24a081`. |
| 4. Own function, own project | Reached after a patch | **Reached**, with `lake +leanprover/lean4:v4.35.0 new`. |
| 5. False contract rejected | Reached | Not rerun. |
| 6. A refusal | Reached | Not rerun; the rewritten source of the first run translates. |
| 7. Assumed contract | Reached | Reached again: the `ASSUMED` rows and the premises the guide now shows. |
| 8. Finish an open proof | Reached | Reached again, with the first run's side file. |
| 9. Tree tutorial | Reached after a patch | **Reached**, as rewritten: three edits by hand, no script. |
| 10. Kernel check on own project | Reached, in the macOS sense | Reached again in the same sense. |

The first run's twelve findings are all answered, in the documents or by
the repin; this run exercised eight of those answers, listed below. One
behaviour remains, now documented (the library is rebuilt when the build
moves between workspaces that take it by path), and two sentences of the
guide can be brought up to date.

## Platform and starting state

- The machine of the first run: macOS 27.2.1, arm64, 10 cores, 32 GiB of
  memory, APFS (case-insensitive), zsh, `/bin/bash` 3.2.57, BSD `sed`, GNU
  Make 3.81 as `make`, Apple clang as `cc`, opam 2.6.1.
- Left from the first run and used: Lean v4.35.0 under elan, Homebrew
  `pkgconf` and GMP, Mathlib's download cache under `~/.cache`. So the
  toolchain was not fetched again, and the cache downloads were short.
- Made new for this run, so that nothing built before was reused: a clone of
  the repository at `origin/main` in a new directory, with no `.lake`
  anywhere; an empty opam root (`OPAMROOT` set for the run, in the rehearsal
  directory); a new project outside the clone.
- The repository's public address still refuses an anonymous `git
  ls-remote`; the clone was made from the owner's local checkout. The
  pinned `cerberus-lean` revision was fetched by Lake without credentials.
- Nothing was installed outside the rehearsal directory.

## What was run

Each step is the guide's or the README's command as written.

| Step | Result | Time |
| --- | --- | --- |
| `opam init` | worked | 11 s |
| `opam switch create cerberus ocaml-base-compiler.5.4.0` | worked | 1 min 26 s |
| `opam pin add lem …#2220010b…` | worked | 45 s |
| `opam install "dune>=3.21.0" "dune<3.24.0" sha pprint ppx_sexp_conv sexplib cmdliner "yojson>=3.0.0" menhir result monomorphic.2.1.0 ppx_deriving zarith` | worked | 52 s |
| `examples/project`: `lake exe cache get` | Cerberus fetched at `3d07098b`; no warning | 1 min 22 s |
| `examples/project`: `lake exe refinedc-frontend src/example.c` | built Cerberus and the translator; two theorems listed; no warning; `git status` clean | 2 min 23 s |
| `examples/project`: `lake build` | 1750 jobs, succeeded | 3 min 27 s |
| Own project: `lake +leanprover/lean4:v4.35.0 new gapcheck2 lib` | `lean-toolchain` is 4.35.0; no toolchain downloaded | seconds |
| Own project: `lake update` | worked | 1 min 5 s |
| Own project: first `lake -q exe refinedc-frontend` (three sources) | three theorems, two `ASSUMED` | 2 min 3 s |
| Own project: `lake build` | 1214 jobs, succeeded; the library was compiled again | 3 min 11 s |
| Own project: `lake check --inadvisably-no-sandbox` | kernel accepts; `propext`, `Quot.sound`, `Classical.choice` | not timed |
| Tree tutorial: translate, build, the three edits, restore, check | each ends as the tutorial says (below) | 9 min in all |
| `cd frontend && lake build` | 1396 jobs, no warning | 5 min 15 s |

The opam steps took 3 minutes in all, against 11 in the first run, where
the compiler was built while Mathlib's cache was being downloaded and
unpacked. From the first opam command to the first proof of the README's
example: about 11 minutes of command time here, with the toolchain and the download cache
already present.

Disk: the clone with the two examples and `frontend/` built is 20 GiB
(`examples/project/.lake` 8.5 GiB, `examples/tree-model/.lake` 8.4 GiB, the
root's `.lake` 1.8 GiB, `frontend/.lake` 0.9 GiB); the root's is small
because `lake exe cache get` was not run there. The project is 8.4 GiB and
the opam root 0.5 GiB, as before.

## What this run confirms

Numbers are those of the first record's findings.

- **1, the blocking one.** `make lean-prelude-src` runs
  `tools/check_handwritten_sync.sh` under `/bin/bash` 3.2 without error. The
  translator was built four times from nothing (two examples, the project,
  `frontend/`), each time without a change to any fetched file.
- **7.** A fresh fetch of Cerberus is clean: `git status` in the package is
  empty, and no `lake` command printed "repository has local changes".
- **5 and 6.** The guide's opam section works from an empty root in the
  order given, before any checkout or Lake command. The explicit package
  list, which the guide says had "not been installed from an empty switch on
  either system", has now been installed from one on macOS, and the
  translator built against the result.
- **4.** `lake +leanprover/lean4:v4.35.0 new` downloaded nothing and wrote
  the right `lean-toolchain`; the toolchain list was unchanged afterwards.
- **9.** The tree tutorial needs no script and no Python. Deleting the
  `rc::lemmas` line: three theorems listed, the build fails on
  `proofs.src.tree.generated_proof_tree_first` alone, at `Leftmost fallback
  (val.branch val_1 val_2) x'`. Changing the postcondition to `(result +
  1)`: the same module, at `Leftmost fallback empty (fallback + 1)`. The
  local variable in `tree_root`: the three proofs build and `git status`
  shows `src/tree.c` as the only modified file. After `git checkout
  src/tree.c` and the two commands again, the package builds and the
  unsandboxed check accepts with the three axioms.
- **10 and 11.** The clamp of the guide to writing Lean, with lemmas in the
  shape it describes, builds; the caller's theorem has the premises the
  setup guide now prints for `type_combine`.

Also settled: the guide asks whether macOS's GNU Make 3.81 can run
`make prelude-src`, whose two rules are written as grouped targets (`&:`).
It can: the version here is 3.81, the build succeeded each of the four
times, and the translator it produced printed the committed modules of
`src/example.c` unchanged. How 3.81 reads a grouped rule was not examined.
If it reads it as an ordinary rule with several targets, the recipe could
run more than once; nothing of the kind was seen.

## What remains

1. **The library is still rebuilt when the build moves between workspaces
   that take it by path.** The project's first `lake build` compiled the
   library again (3 min 11 s) just after `examples/project` had built it
   from the same clone. The guide now says this, with the likely cause and
   the remark that it was not seen on Linux. The cause has not been
   confirmed on macOS; a reproduction with two small workspaces and one path
   dependency on a package with a native library would say whether it is
   Lake's or iris-lean's to fix.
2. **Sentences to bring up to date.** In `docs/SETUP.md`: the lead
   paragraph's "the translator has not been built at the Cerberus revision
   now pinned"; under "Where it has run", the item "Not yet run on macOS";
   in the requirements, the paragraph on which `make` and the sentence that
   the package list "has not been installed from an empty switch on either
   system". In `README.md`: "On macOS the translator has not yet been built
   at the Cerberus revision now pinned". In `docs/PUBLIC-ALPHA.md`: whatever
   waits on this rerun.
3. **Every `lake exe refinedc-frontend` without `-q` replays about 37 lines
   of `info: … depends on axioms` from `LemLibTheorems.lean`.** The guide
   mentions the replayed log and `-q`. The lines come from `#print axioms`
   commands in a library module of `lem-lean`.
4. **`frontend/` builds without Mathlib's cache.** `cd frontend && lake
   build` in a clone whose root had run no Lake command fetched the packages
   and built in 5 minutes without `lake exe cache get`. The guide does not
   say whether that command is needed there; here it was not.

Not rerun, and so resting on the first run: the root `lake build`, `lake
test` and kernel check (goal 3), the false contract (goal 5) and the refusal
with its two choices (goal 6). The translator's source did not change
between the two revisions; its Cerberus dependency did. The first run's
finding 12 does not arise: the README's claimed run is of `2c24a081`, and
the commits since change documents and the frontend's dependency only.

## How this run departs from the rehearsal as written

- It is a rerun by a rehearser who had done the first run and had read the
  revised documents' diff against the earlier revision, and so is not
  someone new. It tests the corrections, not the documents' first
  impression.
- The sources of goals 4, 7 and 8 were copied from the first run's project
  with the module root renamed; they were not written again.
- The tutorial's edits were made with `sed` and `grep` and not in an editor;
  they are the edits the tutorial describes.
- Lean v4.35.0 and Mathlib's download cache were already on the machine.

## State left behind

In the rehearsal directory: the clone `rc2/`, the project `gapcheck2/`, the
opam root `opam-root2/` and `logs2/` with the output of every command above,
beside what the first run left. Outside it: nothing new. In the clone:
build output under ignored directories; no tracked file is modified.
