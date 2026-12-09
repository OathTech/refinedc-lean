import RefinedC.Tactics.HostPrims
import RefinedC.Tactics.Closing
import RefinedC.Tactics.NatNormal
import RefinedC.Tactics.Structural
import RefinedC.Tactics.CaseSplits
import RefinedC.Tactics.Reduction
import RefinedC.Tactics.Rewriting
import RefinedC.Tactics.Solvers
import RefinedC.Tactics.NaiveSolver
import RefinedC.Tactics.SetSolver
import RefinedC.Tactics.Register

/-!
# RefinedC.Tactics: Lean counterparts of the Coq tactics the proofs call

Upstream's Ltac and proof scripts call Coq tactics (`simpl`, `done`, `reflexivity`, `rewrite`, `autorewrite`, `lia`,
`eauto`, `naive_solver`, `set_solver`, the constructor and case-split families, …). This layer has a Lean counterpart
for each one that the ported code reaches, written against the behaviour the callers rely on. It has no upstream
source file. `Register.lean` installs the counterparts in Lithium's extension points (the `li_*_ref` references of
`RefinedC/Lithium/tactics.lean`), which `import RefinedC` does; a counterpart that cannot do what Coq's tactic does
on a goal fails with an error and does not do something else.

Opening the namespace brings in the counterparts' `TacticM` functions (`liaTactic`, …). The tactic words that a proof
script writes are Lithium's and the typing layer's, not this layer's, so a proof opens `RefinedC.Tactics` only to
name these functions. Start at `STATUS.md`, which lists each counterpart with what it supports and what it refuses;
each counterpart's contract is its docstring. `Solvers.lean` (the `lia` counterpart) is a short first module to read.
-/
