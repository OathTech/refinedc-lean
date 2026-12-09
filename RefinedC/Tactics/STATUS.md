# RefinedC.Tactics: what is supported and what is not

This layer holds Lean counterparts of the Coq tactics that upstream's ported
Ltac (`RefinedC/Lithium/`) and upstream's proof scripts call: `simpl`, `done`,
`reflexivity`, `assumption`, the constructor and case families, `rewrite`,
`autorewrite`, `lia`, `eauto`, `naive_solver`, `set_solver` and others.
`Register.lean` registers them into Lithium's extension points (the
`li_*_ref` references of `RefinedC/Lithium/tactics.lean`). An extension point
with nothing registered fails closed. `import RefinedC` imports this layer.

Each counterpart's contract is its docstring. Where a counterpart cannot do
what Coq's tactic does, it refuses with an error rather than doing something
else; the refusals are listed below. The tests are in
`RefinedCTest/Tactics/`, one module per module here.

## What may change

A counterpart of a tactic that upstream's proofs or annotations call may be
added or extended when the change is measured against the table of open
proofs, `scripts/reports/corpus-open-stops.tsv`: say which proofs it closes
and that none stops building. [AGENTS.md](../../AGENTS.md) and
[CLAUDE.md](../../CLAUDE.md) hold the rule.

## Counterparts and their known limits

| Coq tactic | Module; tests | Known limits |
|---|---|---|
| `simpl` (goal, `in H`, `in *`), `cbn` | `Reduction.lean` (`simplTactic`); `RefinedCTest/Tactics/Reduction.lean` | Unfolds constants under the library's namespaces. The fixpoint rule also unfolds a recursive definition of the project being checked (a module outside the library that imports it). Of the list functions, seven enumerated fixpoints reduce; `(x :: l).reverse` on a variable tail is left folded where Coq gives `rev l ++ [x]` (the extension `RefinedC.LeanSupport.List`, on under `import RefinedC`, covers the reversal identities). A match on a structure variable is left folded. `Z` operations are `simpl never`, as in stdpp. Restricted `cbn [names]` is mapped to the same reduction and can reduce more than Coq's. |
| The `Nat` normal form that `simpl` leaves | `NatNormal.lean`; `RefinedCTest/Tactics/NatNormal.lean` | `Nat` only. A closed term that the pass would evaluate in unary is stopped by a step bound, with an error naming the term. |
| `cbv [cs]`, `unfold cs` (goal, `in H`, `in *`), `rewrite /c` | `Reduction.lean` (`cbvTactic`, `unfoldTactic`); `RefinedCTest/Tactics/Reduction.lean` | Refused: a non-constructor-headed argument under a fixpoint, no fixed point after 10000 rounds, a listed constant that cannot unfold or keeps appearing. In a call whose argument list holds an address-of and an arithmetic expression (`ptr_id(&x, 1 + 1)`), the expression list is left unreduced and the proof stops with a raw error from `of_expr` (`RefinedC/Iris/tactics.lean`). |
| `reduce_closed`, `is_closed_term`, map literals | `Reduction.lean`; `RefinedCTest/Tactics/Solvers.lean` | Closedness is syntactic. |
| `done`, `fast_done`, `trivial`, `splitting_fast_done` | `Closing.lean`; `RefinedCTest/Tactics/Closing.lean`, `RefinedCTest/Tactics/HostPrims.lean` | `trivial`'s `core` hints are a registered table: upstream's 15 `Hint Resolve` entries and its cost-0 externs. |
| `reflexivity`, `symmetry` | `Closing.lean`; `RefinedCTest/Tactics/Closing.lean` | `Reflexive` instances are Lean `@[refl]` lemmas. `⊆` on lists is refused. Lean's `symm` works on `∧`, where Coq's fails. |
| `assumption`, `eassumption`, `discriminate`, `contradiction` | `Closing.lean`; `RefinedCTest/Tactics/Closing.lean` | `contradiction` has Coq's three cases; Lean's further cases are refused. |
| `split`, `constructor`, `left`, `right`, `eexists` | `Structural.lean`; `RefinedCTest/Tactics/Structural.lean` | On `∃ x : unit, P` where `x` does not occur in `P`, `eexists` lists the witness as a goal where Coq shelves it, and `exists t` then finds no witness. |
| `intro`, `intros`, `injection`, `subst`, `specialize`, `clear`, `f_equal` | `Structural.lean`; `RefinedCTest/Tactics/Structural.lean` | `subst` refuses a let-bound variable. `specialize` re-creates the hypothesis at the end of the context, where Coq keeps its place. `clear` refuses a hypothesis that a delayed-assigned hole carries. `f_equal` refuses different heads or arities. |
| `case`, `case_eq`, `destruct` (with and without `eqn:`), `destruct_decide`, `case_match` | `CaseSplits.lean`; `RefinedCTest/Tactics/Structural.lean`, `RefinedCTest/Tactics/Solvers.lean` | Refused: a function-typed binder, a constructor-headed `eqn:` scrutinee, a decided occurrence that `rewrite` cannot reach. `case_match` binds pattern variables to closed terms only. Bare `destruct H` supports `H : False`; on a hypothesis of record type it fails. |
| `change pat with repl` | `Rewriting.lean`; `RefinedCTest/Tactics/Rewriting.lean` | The pattern is matched by reducible unification, where Coq's match is syntactic. |
| `rewrite`, `autorewrite` | `Rewriting.lean`; `RefinedCTest/Tactics/Rewriting.lean` | Matching is at reducible transparency. A rewrite that Coq finds by unifying through definitions is not found: `autorewrite with lithium_rewrite` does not see `ly_set_size` inside `(byte_layout a).ly_size`. |
| `lia` | `Solvers.lean` (`liaTactic`); `RefinedCTest/Tactics/Solvers.lean` | Lean's `grind` and `omega`, not Coq's micromega. It reads `max_int`, `min_int` and `Z.pow` on a ground exponent as opaque terms, so a bound such as `r ≤ max_int u8` under `r < 256` is not proved; the extension `RefinedC.LeanSupport.GroundBounds` (on under `import RefinedC`, off under `import RefinedC.Compat`) turns these into numerals first. It does not read a hypothesis `P → False` as `¬ P`. It can instantiate a quantified hypothesis and close a goal that micromega does not. |
| `eauto`, `naive_solver` | `NaiveSolver.lean`; `RefinedCTest/Tactics/Solvers.lean` | Supported within a stated domain: the four `core` heads and the cases that generated goals for tagged unions meet, the `specialize` case and the `False` case. Refused: other heads, a `core` hint that Coq's `eauto` would apply, `naive_solver`'s backtracking case on an implication hypothesis, `eauto`'s `∨` hint. `naive_solver` unfolds `Not` but not `Ne`. |
| `set_unfold` | `SetSolver.lean` (`setUnfoldTactic`); `RefinedCTest/Tactics/SetSolver.lean` | `simp only` with membership lemmas (`∪`, `∩`, `\`, singleton, `∅`, `insert` and set equality on `gset`; `::`, `++`, `[]` on lists). No `⊆`, `##`, `dom` or `filter`. It closes a goal it rewrites to `True`, where Coq leaves `x = x`. |
| `set_solver`, `multiset_solver` | `SetSolver.lean`, `RefinedC/Lithium/Multiset.lean` (in neither root: a source names it; uses Mathlib); `RefinedCTest/Tactics/SetSolver.lean`, `RefinedCTest/Tactics/MultisetSolver.lean` | Not stdpp's algorithms: `repeat intro`, `simp_all` with the membership lemmas, then `omega` or `grind` on each goal left. Each closes the goal or fails; neither leaves a goal. No `⊆`, `##`, `dom` or `filter`. |

Bare `refined_solver`, as some of upstream's annotations call it, is not
ported, and `trigger_foralls` does not read `set_Forall`.

## Checking

`lake build` at the repository root builds this layer and `lake test` its
tests. The logic and the type system import neither this layer nor the
search; no test checks that. `lake check` replays the layer with the rest of
the package.

The measurements, witnesses and reviews behind these limits are in the
[development record](../../docs/dev/TACTICS-STATUS-RECORD.md).
