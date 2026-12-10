# Engine redesign charter

[USER 2026-11-25] A separate thread designs a proof engine that does not
follow RefinedC's implementation. It is to be idiomatic Lean, support the
cases RefinedC supports, and be principled and extensible. It runs on its own
integration branch and worktree, beside the
[small corrections](history/AUTOMATION-WINS-PLAN.md) to the current engine.

## Why

The current automation reproduces Coq so that upstream's proofs transfer
function by function: Coq's typeclass search (`RefinedC.Search`), Coq's
tactics (`RefinedC.Tactics`), Ltac's control flow and upstream's
registration order (`RefinedC/Lithium/proof_state.lean`, `interpreter.lean`,
`RefinedC/Typing/UpstreamOrder.lean`). That bought most of upstream's 296 theorems (the count is in
`RefinedCExamples/PROOFS.tsv`). Its limits are structural:

- Solver and search overrides are process-global references, so two libraries
  that each customise them cannot be used together.
- The search refuses wherever it cannot reproduce Coq's choice, and a user's
  rule can be ordered against upstream's only by cost.
- `simpl` unfolds definitions from a fixed list of namespaces, so a user's own
  fixpoints stay folded.
- Stops are classified by matching the text of error messages.
- The engine's own metaprograms are interpreted; one recorded proof spends 37
  of 55 seconds there.

An earlier review declined to replace the search because most recorded stops
are in side-condition solving and normalisation, not in rule selection. That
evidence stands. The case for this thread is extensibility and principle, and
its plan must address the side-condition layer, not only the search.

## Fixed

- `RefinedC.Caesium`, `RefinedC.Iris`, `RefinedC.Adequacy` and the trust gate.
- The statements of the typing rules and of the simplification rules.
- The goal language (`RefinedC/Lithium/definitions.lean`,
  `pure_definitions.lean`) and its step-soundness lemmas (the `tac_*`
  theorems). These do not depend on how a step is chosen.
- The frontend's code and specification output, the annotation grammar, and
  the name and statement of each generated theorem.

## Free to change, in the new package only

How rules are registered, indexed, prioritised and guarded; the control flow
of a proof step; how side conditions are solved; the proof script the printer
emits. The freeze on engine design in `AGENTS.md` does not
apply to the new package; it still applies to the existing ones.

## Goals

1. Rules are registered by attribute into scoped rule sets, so importing a
   library adds its rules and nothing is global.
2. A step commits to the first applicable rule. Backtracking happens only at
   named points, each justified.
3. No emulation of Coq's behaviour: no reproduced search order, reduction
   strategy or Ltac failure levels.
4. Side conditions go to Lean's own automation (`simp` sets, `omega`,
   `grind`, Mathlib where imported), extensible by attribute.
5. A failure reports the judgement that stopped and the rules tried, as data.
6. It closes what the current engine closes, at no worse time or proof-term
   size.

Not goals: agreement with Coq's traces or registration order; new semantics;
changed rule statements; coverage beyond upstream; improving the old engine.

## Acceptance

The oracle is the set of theorem roots the current engine closes, the feature
suite including its false-contract controls (which must still fail), and
the outcomes of `examples/project/check.sh`. A function counts when its theorem, with the same
name and statement, is built by the new engine and replayed by the kernel.
The new engine is a separate package selected per generated module; the old
one stays the default until the owner decides otherwise.

## Stages

| Stage | Exit criterion |
| --- | --- |
| 0. Spike, one week | See below. Ends with a recommendation to continue or stop. |
| 1. Core | Every function of `tutorial/t01_basic` closes with unchanged code, specification and rule statements; time and term size no worse than the old engine. |
| 2. Breadth | Every tutorial source the old engine closes; at least 150 accepted roots; each loss explained. |
| 3. Parity | No accepted root lost without a recorded reason; median time at most half; no proof needs a larger budget than before. |
| 4. Hand-over | The extension contract is documented; the owner decides what happens to the old engine. |

### The spike

1. **How much of Coq's search do the accepted proofs use?** With the existing
   search trace, count across the accepted proofs how often the first
   candidate by cost is taken, how often a premise fails and the search
   backtracks, and how often equal-cost order or opacity decides the outcome.
2. **A minimal stepper** that closes the `t01_basic` functions from the
   existing lemmas and rule statements, with the old side-condition solver
   behind it. Compare time and term size.

Stop, and report, if the count shows that outcomes depend on order or
backtracking throughout, or if the stepper needs a rule statement changed.

## Prerequisites from the other thread

A per-root table of time, heartbeats and term size, and a committed record of
each open proof's first stop. Both come from steps 1 and 2 of the
[small corrections plan](history/AUTOMATION-WINS-PLAN.md).

## Open for the owner

- Whether iris-lean's proof-mode synthesis and `Lean.Meta.Sym` are acceptable
  dependencies, given that both are young.
- Whether Mathlib may be in the default assembly.
- The time limit for stages 1 to 3, and the parity level at which the new
  engine becomes the default.
- What happens to the correspondence ledgers once the Coq-shaped layers go.
