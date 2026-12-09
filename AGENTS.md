# refinedc-lean working practices

## Upstream fidelity and examples

- Match upstream RefinedC/Caesium wherever feasible in idiomatic Lean.
  Correct known upstream errors or explicitly refuse the affected input.
- Identify and document every departure in design or capability. Give
  extensions a separate module and an explicit selector or import so users
  can enable or disable them. Keep extension results separate from upstream
  coverage. Caesium's two departures from upstream are A1 (signed remainder),
  and B1 (arithmetic right shift of a negative operand), both unconditional
  in the machine; the typing rule that uses B1 is an extension module, present
  under `import RefinedC` and absent under `import RefinedC.Compat`.
  Changing either needs a reviewed decision.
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

- The primary checkout stays on `main`, always: never check out another branch
  there. Develop every branch in a separate Git worktree, a release candidate
  or an integration branch included. Use one agent per worktree.
- Create a worktree with `scripts/new-worktree.sh <branch> [base-ref]`; see
  [docs/SETUP.md](docs/SETUP.md) for its independent setup and cleanup.
- Landing changes on `main` requires explicit approval from the repository owner.
  `main` is the public line: what lands there is published at the next
  release. Work that is not ready to be public stays on branches that are not
  published.
- Publication also requires explicit approval of the destination and refs.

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
  The design of the proof-search engine remains frozen pending its redesign.
  Narrow corrections to the existing implementation are permitted when they
  introduce no new machinery. A Lean counterpart of a tactic that upstream's
  proofs or annotations call may be added or extended when it is measured
  against the table of open proofs (CLAUDE.md). Discuss borderline cases with
  the owner before proceeding; new architecture and broader freeze changes
  require separate approval.

See [CLAUDE.md](CLAUDE.md) for build commands, trust checks, dependency boundaries
and the remaining working practices.
