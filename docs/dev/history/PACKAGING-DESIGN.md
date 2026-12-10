# Packaging design: how RefinedC is adopted

> Note, 2026-12-03 [USER]. The user flow this record describes was replaced after the first rehearsal on a
> MacBook: there is no checker script, no `init` and no `env.sh` on a user's path. A project is a package made by
> `lake new` with one `require`, the translator is `lake exe refinedc-frontend`, and Cerberus is an ordinary Lake
> requirement built by the frontend's lakefile. The current flow is in [SETUP.md](../../SETUP.md); the record below is
> kept as it was written.

[USER 2026-11-25] RefinedC for Lean should be a good citizen of the Lean
ecosystem: a standard import, as Mathlib is, that is easy to adopt. The
complete trust chain of any proof runs through Lean's own infrastructure.
The repository's own examples should work the way the next customer's will.

This note works out who uses the project and what each of them needs, then
recommends a design. It replaces today's arrangement of fourteen Lake
packages joined by relative paths and shell scripts. Statements about Lake
were checked against the Lean 4.35 toolchain's sources and the pinned
dependencies; where something was not checked, the note says so.

## Who uses it

**1. Someone verifying their first C function.** They have a C file and want
a proof. They need: one line to depend on the library, one command to turn
the C file into Lean, the ordinary Lean build, and a way to know the result
can be trusted that does not depend on reading our scripts.

**2. A team adding verification to an existing C project.** The C code has
its own build, headers and flags. They need the generated Lean to live in a
directory they choose, to be committed and reviewed like other code, to be
regenerated when the C changes, and to be checked in their CI with standard
Lean commands.

**3. A Lean project that already depends on Mathlib and other libraries.**
They add RefinedC beside what they have. They need it to share their
toolchain and their Mathlib, to add few dependencies of its own, and to
claim few names: no declarations at the top level, no module names that
collide with theirs, nothing that changes behaviour merely by being
imported.

**4. An author publishing a verified C library.** This is the libxml2 goal:
contracts for a library that client code can use. They need their package to
export the contracts as ordinary Lean modules, and to carry the proofs that
the library's bodies meet them.

**5. A client of such a library.** They depend on RefinedC and on the
library's package, and verify their own code against its contracts. They
need the two packages' generated modules to coexist, and a Lean theorem that
joins "my code is correct given these contracts" with "the library meets
these contracts".

**6. Someone extending the system.** A new type, typing rule, tactic or
solver lemma, in their own package. They need registration by attribute,
scoped to importers, and they need to be able to depend on a layer without
the layers above it (the machine without the type system, for example, which
is what `cerberus-caesium`, a downstream repository that is not published,
does).

**7. An auditor.** They are given a repository and a claim. They need to
check the proofs with Lean alone, without building our frontend, and
separately to confirm that the committed Lean is what the frontend generates
from the committed C.

**8. A contributor adding the next example here.** They need to add a C file
and run one command. No build schedule to edit, no expected-outcome table,
no list of theorem roots.

## What Lean projects do

| Practice | Mathlib | Batteries, Aesop | iris-lean |
| --- | --- | --- | --- |
| Lakefile at the repository root | yes | yes | no: `Iris/` and `IrisMath/` are sibling packages |
| One main library, named as the package | `Mathlib` | `Batteries`, `Aesop` | `Iris` |
| Tests are a library of the same package | `MathlibTest`, with `testDriver` | `BatteriesTest`, `AesopTest` | `IrisTest` |
| Examples are a library of the same package | `Archive`, `Counterexamples` | | |
| Default target | the main library only | the main library | the main library |
| Tools | `lake exe cache`, and others | `lake exe runLinter` | |
| Heavy optional dependency | | | Mathlib is required only by `IrisMath` |
| Versions | a tag per Lean release (`v4.35.0`) | the same | pinned by revision |

Two facts about `lake check`, the toolchain's trust command, shape
everything:

- It builds the root package's **default targets**, imports all of them into
  one environment, exports everything in scope, replays that through the
  kernel and rejects any axiom other than the three standard ones. One
  build, one replay.
- Its sandbox hides everything outside the project directory. A package is
  checkable when its dependencies are inside it: fetched by git into
  `.lake/packages`, or sub-packages in subdirectories. A package that reaches
  a dependency through `../` cannot be checked. Lake can copy a path
  dependency into `.lake/packages` (`copy = true`), but it copies the whole
  directory, build output included.

## Where today's arrangement fails these users

- No user can write one `require`: the library is nine packages, and a
  customer depends on a subdirectory that reaches the others through `../`.
- No package here can be checked by `lake check`. The gate replaces it with
  shell: seven axiom-census scripts, hand-assembled search paths and separate
  replays. The checker does the same again for every C file, which is why the
  reports took 35 minutes.
- Every generated project uses the module root `proofs` and a root module
  `Theorems`, and manual proofs are declared at the top level (`type_sl_init`).
  Two generated projects therefore cannot be imported together. That breaks
  users 3, 4 and 5 outright. It was observed here: the corpus and the example
  project cannot be loaded into one environment.
- Adding an example means editing a 250-line module list, a theorem root and
  an expected-outcome table by hand (user 8).
- Solver and search customisations are process-global references, so two
  extensions cannot be used together (user 6). That belongs to the
  [engine redesign](../ENGINE-REDESIGN-CHARTER.md) and is noted here only
  because adoption depends on it.

## Recommended design

### One package at the repository root, imported like Mathlib

```
lakefile.toml          package RefinedC
RefinedC.lean          imports the whole library
RefinedC/              RefinedC/Caesium/  Iris/  Lithium/  Typing/  Search/  Tactics/  Adequacy/ ...
RefinedCTest/          regression proofs and the engine's own tests
RefinedCExamples/      upstream's examples, tutorial and case studies, each C file beside its Lean
frontend/              the C frontend: a separate package (below)
```

- A customer writes one `require` for `RefinedC`, with no `subDir`, and
  `import RefinedC`. Someone who wants one layer imports `RefinedC.Caesium`.
- Every module of the package is under the one root `RefinedC`, so the
  package claims one top-level module name, as Mathlib does. Declaration
  namespaces (`RefinedC.Caesium`, `RefinedC.Lithium`, ...) need not change for this.
- Tests are the library `RefinedCTest`, run by `lake test`.
- The examples are the library `RefinedCExamples`, as Mathlib carries
  `Archive`. Customers never build them. The name carries the package's
  prefix so that it cannot collide with a customer's own `Examples`, or, on a
  case-insensitive file system, with this repository's `examples/` directory.
- The default targets are all three libraries, so that one `lake check` at
  the root vouches for the library, its tests and every example proof. This
  departs from Mathlib, whose default target is the main library alone; it
  costs customers nothing, because a dependent builds only what it imports.
- No `packagesDir`, no `srcDir`, no path requirements, no wrapper scripts.

### The trust chain is `lake build` and `lake check`

For this repository and for a customer alike. `scripts/check.sh`, the
per-package Lake wrappers, the axiom censuses, the hand-rolled replays and
the source-token scan are deleted: `lake check` rejects `sorry`,
`native_decide` and any added axiom by rejecting the axioms they introduce.
What remains outside Lean is what must be: reading C.

### A customer's package has the same shape as `RefinedCExamples`

`refinedc init` creates an ordinary Lake package:

```
lakefile.toml          requires RefinedC; one library, named after the project
MyProject.lean         imports the proof modules that are checked; kept by the tool
MyProject/             generated modules, wherever the C files are
```

- Generated modules, and every declaration in them and in side files, live
  under the project's own name. Nothing is declared at the top level, and
  there is no fixed `proofs` or `Theorems`. Two generated packages can then
  be imported together.
- `refinedc check a.c b.c ...` generates, then runs `lake build`. It does
  not replay anything itself. A function whose proof does not close is
  reported from the build, and its module is left out of `MyProject.lean`.
- `lake check` in their package is the trust statement. Their dependencies
  are under their own `.lake/packages`, so the sandbox works for them as it
  does for anyone.
- Generated Lean is committed. An auditor runs `lake check` without our
  frontend; running the checker again and reading `git status` answers the
  separate question of whether the Lean matches the C.

`RefinedCExamples` in this repository is generated by the same tool with the
same conventions, with `RefinedCExamples.lean` as its import list. The next example here
is added the way a customer adds a file: put the C file in, run the tool,
commit. The lakefile does not change. A proof that does not close yet is a
module that `RefinedCExamples.lean` does not import; the list of open proofs is
derived from that, not kept by hand.

### Verified libraries compose as packages

A verified C library (libxml2's contracts) is its own package, in its own
repository or directory, requiring RefinedC. It exports its contracts as
modules under its own name. A client requires both, imports the contract
modules in its annotations, and proves its code against them. The library's
package proves its bodies against the same contracts, and a theorem in the
client's package joins the two. The corpus has this pattern already in the
scheduler and in the libxml2 case study; the design's job is to make the
join a documented, generated step, not a hand-written one.

### The frontend is a separate package, and the hardest part of adoption

The frontend parses C with an OCaml program from Cerberus and translates
with a Lean model that Cerberus's build generates. It cannot be a library of
the `RefinedC` package: every customer would then need that toolchain to
resolve their dependencies. It is one more package, `frontend/`, that
requires `RefinedC` and the Cerberus Lean sources, and provides the
executable.

Today a customer must clone this repository, install OCaml and build
Cerberus to get it. The Lean idiom would be `lake exe refinedc`, available
as soon as the package is required. Getting there needs two things outside
this repository: cerberus-lean published as an ordinary Lake package with
its generated Lean checked in, and its C parser available without OCaml
(a released binary, or a parser in Lean). Until then, release a prebuilt
frontend with each tagged version. None of this affects trust: the frontend
is not in any proof's chain, and an auditor does not need it.

### Dependencies and versions

- Tag a release for each Lean toolchain, named as Mathlib's are, so a
  customer on `v4.35.0` asks for `v4.35.0`.
- Require dependencies by Reservoir scope and tag, not by URL and commit,
  wherever the dependency publishes tags.
- Mathlib is the heaviest thing a customer inherits. One module of the
  library imports it: the multiset model
  (`RefinedC.Lithium.LeanSupport.MathlibImports`), which neither root of the
  library imports. A generated module depends on Mathlib only when its C
  source asks for that model (`//@rc::import Multiset from RefinedC.Lithium`).
  iris-lean keeps its Mathlib-dependent material in a sibling package; doing
  the same here would mean moving the multiset model to a second package that
  a customer adds when they want it. That is a separate decision, not part of
  this restructure.

## How each user is served

| User | With this design |
| --- | --- |
| 1. First function | One `require`, `refinedc init`, `refinedc check`, `lake check`. |
| 2. Existing C project | Generated modules in a directory of their choosing under their own name; committed; regenerated by one command; CI runs `lake build` and `lake check`. |
| 3. Existing Lean project | One more dependency sharing their toolchain; one module root and no top-level declarations claimed; Mathlib not forced on them if the split above holds. |
| 4. Library author | An ordinary package exporting contract modules, checkable by `lake check`. |
| 5. Library client | Requires both packages; names do not collide; a join theorem. |
| 6. Extender | Imports the layer they need. Scoped registration depends on the engine redesign. |
| 7. Auditor | `lake check` on the repository, no frontend needed; regenerate and compare with Git for the C-to-Lean question. |
| 8. Next example | Add the C file, run the tool, commit. |

## What has to change

1. Merge the nine logic packages into the package `RefinedC` at the root,
   with every module under `RefinedC.`; merge the regression proofs and the
   engine and tactic tests into `RefinedCTest`. This changes import lines
   and file locations throughout; declarations keep their names.
2. Make the corpus the library `RefinedCExamples`, regenerated under that
   root, with `RefinedCExamples.lean` as its import list. Retire the hand-kept build schedule,
   theorem root and expected-outcome tables that duplicate it.
3. Change the generator: module root and declaration namespace from the
   package name; manual proofs referenced by qualified name; no top-level
   declarations. Change `refinedc init` and `check` as described, and make
   `check` take several files.
4. Move the frontend and the execution harness into the package `frontend/`.
5. Replace `scripts/check.sh` by `lake build`, `lake test` and `lake check`.
   Delete the wrappers, censuses and path helpers. Keep the reports that are
   not about trust (generated-file drift, false-contract controls).
6. Fold the example project and the libxml2 case study into this shape: the
   first as a template and a test of `refinedc init`, the second as a
   verified-library package.
7. Decide the Mathlib split after measuring what the corpus needs.

Steps 1, 2 and 5 give this repository a single trust chain. Step 3 is what
makes it composable for customers, and is the one with design content.

## Open questions

- **One module root or several.** The recommendation puts every layer under
  `RefinedC.`. The alternative keeps `Caesium`, `Lithium` and the others as
  top-level libraries of the one package, which is less renaming and claims
  more names. `cerberus-caesium` imports the machine today and would follow
  either way.
- **Where `lake check` runs.** It needs its own sandbox, which cannot start
  inside another one. Development inside a sandbox can use the unsandboxed
  mode only as a quick check; a claimed result needs the real one.
- **In-repository customers.** A package inside this repository that
  requires the library through `..` cannot be sandbox-checked. With the
  examples inside the package there is no such package left except test
  fixtures, which make no trust claim. If the libxml2 contracts are to be a
  separate package that is developed here, it belongs in its own repository,
  requiring a tagged RefinedC.
