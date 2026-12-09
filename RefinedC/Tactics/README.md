# RefinedC.Tactics

Lean counterparts of the Coq tactics that upstream's Ltac and proof scripts
call: `simpl`, `done`, `reflexivity`, `rewrite`, `autorewrite`, `lia`,
`eauto`, `naive_solver`, `set_solver`, the constructor and case-split
families and others. Nothing here is ported from an upstream file: upstream
calls Coq's own tactics. Each counterpart is written for the behaviour that
the ported code relies on, and fails with an error where it cannot do what
Coq's tactic does.

Start at [STATUS.md](STATUS.md), which lists each counterpart, what it
supports and what it refuses. Each counterpart's contract is its docstring.
[Solvers.lean](Solvers.lean), the `lia` counterpart, is a short module to
read first.

[Register.lean](Register.lean) installs the counterparts in Lithium's
extension points (the `li_*_ref` references of
[`../Lithium/tactics.lean`](../Lithium/tactics.lean)). `import RefinedC`
imports it. The tests are in `../../RefinedCTest/Tactics/`.
