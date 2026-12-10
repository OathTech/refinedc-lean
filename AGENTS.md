# refinedc-lean working practices

The working practices of this repository, for people and for agents. `CLAUDE.md` is a link to this file.

This is a standalone port of RefinedC to Lean 4. Its source was extracted from an earlier repository that is not published; provenance and the extraction scope are in docs/dev/EXTRACTION.md.

## Upstream fidelity and examples

- Match upstream RefinedC/Caesium wherever feasible in idiomatic Lean.
  Correct known upstream errors or explicitly refuse the affected input.
- Identify and document every departure in design or capability. Give
  extensions a separate module and an explicit selector or import so users
  can enable or disable them. Keep extension results separate from upstream
  coverage.
- Keep the existing semantics, interfaces and dependency pins. Caesium departs
  from upstream in two rules: A1 (signed remainder requires a representable
  quotient) and B1 (right shift of a negative operand is arithmetic). Both are
  unconditional in the machine, and `RefinedCTest/Caesium/BinOpDepartures.lean`
  pins both. The typing rule that uses B1 for a negative operand is an
  extension, `RefinedC/LeanSupport/ArithShift.lean`: present under
  `import RefinedC`, absent under `import RefinedC.Compat`. Changing either
  needs a reviewed decision.
- Example-specific behavior is forbidden in the shared verifier, including
  its frontend, semantics, automation and execution harness. A shared rule
  must implement a language construct, proof principle or documented interface.
  When a rule depends on a particular example's name or incidental shape,
  replace it only if a general correction is clear. Otherwise delete it,
  even when removal reduces measured coverage.
- Prove each example through RefinedC's ordinary interfaces and proof
  decomposition. Keep program-specific models and lemmas with the example.
  Use a one-off proof technique only when justified by the proof or by a Lean
  difference, and explain that reason locally.

## Working on the repository

- The top-level checkout stays on `main`, always: never check out another branch there. Every branch, a release candidate or an integration branch included, lives in a worktree under `worktrees/`; landing on `main` is a fast-forward made from the top-level checkout. `main` is the public line: what lands on `main` is published at the next release, so every landing is a publication decision for the owner. Work that is not ready to be public stays on branches that are not published, and nothing under a directory named `docs/dev/closed/` lands on `main`. A release is an annotated tag on `main`; its claimed trust check is in the tag's message, by tree hash, and an untagged commit carries no claim. Record actual decisions once, with [USER] or [AGENT] and date, in commit messages or project decision notes; a decision a reader of the repository needs is also stated in a document, because the history before the first public commit is not published. Never copy private human messages verbatim.
- Develop every branch in a separate Git worktree; use one agent per worktree. Create a worktree with
  `scripts/new-worktree.sh <branch> [base-ref]`; see [docs/SETUP.md](docs/SETUP.md) for its independent setup and cleanup.
- Landing changes on `main` requires explicit approval from the repository owner, and so does publication, of the
  destination and the refs, at the point of action.
- No machine-global changes or external writes.
- This repository defines the Caesium machine. Other developments, published or not, are downstream consumers of it: build, test, document and release this project independently of any of them, including any frontend extensions shipped here. The C frontend uses the separate pinned `cerberus-lean` dependency.
- Builds and Lean processes use the cap wrapper (capped when available). Check account-wide memory before starting a heavy job. Dependency sources and pins are read-only; build artifacts belong to this repository.
- Review independently with unrestricted scope; disposition every finding. Keep current claims and instructions short. Scratch/build evidence is ephemeral under .tmp; retain conclusions and reproduction commands.

## Checks and claims

- Fail closed and noisily. Fix warnings. A suppressed linter, a relaxed check or a raised limit is presumed to be drift: the default answer is no, the remedy is to remove its cause, and a new one needs the owner's approval. The ones that stand are listed below; do not broaden them.
- The repository is one Lake package, `RefinedC`: the library, its tests (`RefinedCTest`) and the example proofs (`RefinedCExamples`). The C frontend is a separate tool package, `frontend/`. The trust check is Lake's own, at the repository root: `lake build`, `lake test` and `lake check`, which replays every default target through the kernel and accepts only propext, Classical.choice and Quot.sound. It covers function adequacy, stepper soundness, the regression proofs and every example proof that `RefinedCExamples.lean` imports, in one chain. `scripts/check.sh` runs those three commands under the memory cap, with warnings as errors, and adds nothing. It does not cover the `frontend/` tool package or the packages under `examples/`. The frontend decides which program a theorem is about, so it has its own blocking gate: `scripts/check-frontend.sh` (the frontend builds, the examples regenerate to the committed modules, the controls in `tests/cli/test_controls.py` pass: false contracts that must not build and sources that must be refused) must pass before a change to `frontend/` or `RefinedC/include` lands. No sorry, native_decide, unsafe proof shortcuts or kernel-check bypass. Do not add a script that rebuilds, replays or checks axioms on Lake's behalf. The translator is the executable `lake exe refinedc-frontend`: it translates C and writes modules, builds nothing, is light UX and gets no adversarial hardening. A user's flow is Lake's own commands; no user step may need a script of this repository. `examples/libxml2/check.sh` runs the translator on the case study and then `lake build` and `lake check` in that package; a claimed run is not available while the package takes the library by path (see `BACKLOG.md`). The tutorials under `examples/` have no script; their experiments are edits the reader makes. `lake check` needs its own sandbox: inside another sandbox use `scripts/check.sh --no-sandbox` as a quick check and claim nothing from it. `scripts/report.sh` holds separate non-blocking claim-point reports.
- Proof counts come only from the per-proof table `RefinedCExamples/PROOFS.tsv` (`scripts/reports/proof-table.py`), which gives each of upstream's theorems its route; quote no other figure. Keep proofs built as upstream proves them, additions, refusals and manual proofs distinct.

## Project direction

- An accepted translation must preserve the source program and its verification
  contract. A conservative refusal is acceptable for a release candidate.
- Where exact porting is impractical, build Lean-native features with similar
  strategies and stronger overall automation. Keep ported and innovative support
  explicitly separate in modules, imports and correspondence claims. Preserve
  RefinedC's architecture and proof decomposition; extend it through composable
  rules, normalization and mathematical libraries, avoiding accumulating special
  cases or competing partial solvers. Ordinary library extensions should not
  replace the solver or select a separate profile.
- Work toward all upstream examples, distinguishing supported source outcomes
  from verified theorems, manual proofs, trusted bodies and extra assumptions.
  Preserve the existing trust policy.
- Build on A1 and B1 toward an explicit, separate Cerberus-aligned model
  (`docs/dev/CERBERUS-ALIGNMENT-CHARTER.md`), retaining RefinedC-style
  interfaces and automation with explicit correspondence obligations. The
  groundwork exists; the separate model and a general equivalence claim do
  not. (`--compat` names the upstream-compatible mode, not this.)
- Build verified examples and reusable tactic libraries above these foundations.
  The design of the proof-search engine (`RefinedC/Search`, Lithium's
  interpreter) remains frozen pending its redesign. Narrow corrections to the
  existing implementation are permitted when they introduce no new machinery.
  A Lean counterpart of a tactic that upstream's proofs or annotations call
  (`set_solver`, `set_unfold`, a rule of `simpl`) may be added or extended
  when it is measured against `scripts/reports/corpus-open-stops.tsv`: say
  which proofs it closes and that none stops building. Discuss borderline
  cases with the owner before proceeding; new architecture and broader freeze
  changes require separate approval. No fidelity campaign.

## Exceptions that stand

Each has its reason beside it and is scoped to one declaration, except where a line says otherwise.

- `linter.iris.style.nameCheck false in` on a declaration whose name carries `__`:
  the name is upstream's (generated struct and function names; the library's
  `type_of___builtin_ffsll`). Where a generated module imports Mathlib, the printer
  adds Mathlib's `linter.style.nameCheck false in`; no module needs it today.
- `linter.iris.dupNamespace false in` on a declaration named after a component of
  its module path: four generated specs and the hand-written `spinlock_def.lean`
  with its project copy. For a source whose own path repeats a component the printer
  sets the option for that generated module; no committed module needs it.
- `synthInstance.checkSynthOrder false in`: Lithium `into_wand_li_modal_args` (a
  proof-mode instance, as iris-lean's own); Typing `struct_alloc_alive` and
  `array_alloc_alive` (a `TCExists` premise assigns the argument); four engine
  fixtures in `RefinedCTest/Search/Probes.lean` that Lean refuses by design.
- `checkBinderAnnotations false in` on Lithium `TCExists` and `TCForall2`: a premise
  whose head is a variable predicate.
- `allowUnsafeReducibility true in`, twice in `RefinedCTest/Search/Probes.lean`: the
  test changes an `abbrev`'s standing. Test code only.
- `maxHeartbeats` raises stand on single example theorems only, each with a measured
  reason in its `recipe.env` / `rc-project.toml` or beside a hand-written proof;
  never in library or tactic code. A project's `recdepth` setting prints
  `maxRecDepth` on its proofs the same way; no committed module uses it. Test code lowers the
  limit (`maxHeartbeats 5000`, 14 declarations in `RefinedCTest`); a lowering is not an exception.

No tactic linter is switched off on a generated theorem. A function's `rc::tactics`
and `rc::lemmas` items are the hints of `generated_proof_script`; a hint that changes
no goal, or a branch of one that never runs, is a build warning, and the remedy is to
remove it from the C source.

The pinned external frontend dependencies emit warnings: Menhir grammar conflicts,
unused variables and unused termination clauses in generated Cerberus Lean, and
unused variables in LemLib. Extraction preserves pinned source and generated
bytes; fixes belong in the upstream grammars/generator/libraries, followed by a
reviewed repin. Keep these diagnostics visible and report them as inherited
frontend limitations; do not add warning suppression. The measured scope and
reproduction are in docs/dev/history/UPSTREAM-FINDINGS.md.
