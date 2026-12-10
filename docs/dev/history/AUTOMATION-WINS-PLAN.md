# Automation: small corrections and features

[USER 2026-11-25] Chartered: correct real errors in the current automation and
add small features to it, from the ranked list of a read-only assessment made
the same day. This is separate from the [engine redesign](../ENGINE-REDESIGN-CHARTER.md).

The assessment built nothing. Every "would close N functions" below is a
prediction from reading the sources and the 14 November sweep; step 1 measures
it.

## Starting point

247 of the 296 upstream theorems are built and replayed. 48 are open; one
upstream file has no counterpart. Their recorded first stops:

| First stop | Count |
| --- | ---: |
| A hole names a tactic with no Lean syntax; the file does not parse | 17 |
| Heartbeat limit or recursion depth, cause undiagnosed | 13 |
| A user-defined model, record or rewrite stays folded | 10 |
| Ownership subsumption, implementation errors, one-offs | 8 |

## Rules for this work

- A result counts when the proof module is in the corpus build schedule, the
  trust gate passes and the theorem root replays. A prediction is not a result.
- Keep proof routes distinct in every count: upstream's route, a Lean support
  library, a per-function addition, a manual proof.
- Never raise a resource limit to close a proof. A function that needs one is
  reported, not closed.
- Narrow corrections to the search engine and the tactic counterparts are in
  scope where an item below names them. Anything that needs new machinery is
  out of scope: write it up and bring it to the owner.
- A change to how proofs that already close are reduced or searched needs a
  full corpus rebuild showing none is lost.
- Lean support that upstream does not have goes in a separately imported
  module and is reported as Lean support.

## Steps, in order

1. **Measure.** One sweep of the 48 open proof modules, as printed and again
   with unparsable holes cut, recording each first stop. Commit the result as a
   table the sweep can diff against. Replace the stale rows of
   `scripts/reports/corpus-sweep-classes.tsv` from this harvest; two of its
   rules can never match and at least seven describe causes that are gone.
2. **Make measurements check themselves.** `tests/features/run.py` compares
   its outcomes with `cases.tsv` and reports drift. The proof report (now `scripts/reports/proof-table.py`) says
   "48 open, 26 without a theorem, 1 deliberate stop" instead of "74 open".
3. **Regenerate `RefinedC/Typing/UpstreamOrder.lean`.** The
   committed table lacks two bitfield hints and one import that its generator
   emits. The search reads it to order equal-cost candidates. Rebuild the
   corpus and report any outcome that changes. Make the drift check run
   without a built upstream.
4. **Fix the two `examples/reverse.c` holes** (`member`, `member_rec`) with the
   tactic the tutorial's identical contract uses.
5. **Remove additions that are now redundant**: `reverse_cons_append` in
   `reverse.c` and the spinlock integer-bounds addition. Keep one only if its
   proof fails without it.
6. **Re-measure the four `t11_tree_set` functions** whose recorded refusal was
   removed on 19 November.
7. **Hole tactics.** A separately imported library giving `set_solver`,
   `set_unfold`, `etrans` and `nia` Lean-native meanings on list and set goals.
   It does not register the parked `set_unfold` counterpart.
8. **Constructor equations for user fixpoints.** Register the equation lemmas
   of the tree tutorial's model through the existing rewrite-hint route. Do
   not change which definitions `simpl` unfolds.
9. **`naive_solver`.** Unfold `Ne` as `refined_solver` already does. Replace
   the uncatchable refusal on a conjunction or disjunction hypothesis, a
   disjunction goal and the implication tail with upstream's behaviour, each
   with a test. [USER 2026-11-25] in scope as a narrow correction.
10. **Smaller items**, each independent: the arithmetic rewrites `0 * x`,
    `Z.quot 0 x`, `Z.lor 0 l`; the `unknown free variable` error in
    `split_blocks` (three witnesses); manual-proof forwarding to a namespaced
    theorem (`LeanPp.lean`, one feature case); class goals indexed by their
    unfolded head; the outstanding side-file lemmas (`tree_rel_remove`, the
    three `btree_invariant_*`, `type_hyp_spin_lock`).

Out of scope: raising budgets on the thirteen budget stops; faithful ports of
`set_solver`, `multiset_solver` or micromega; the two `challenge1` theorems;
trace parity with Coq; native compilation of the engine.

## Reporting

After each step: what was measured, the theorems gained by route, anything
lost, and the commands that reproduce it. Update the figures in
[PUBLIC-ALPHA.md](../../PUBLIC-ALPHA.md), [upstream-baseline.md](../../upstream-baseline.md)
and `AGENTS.md` only from a measured result.

## Solver counterparts, measured 2026-11-26

[USER 2026-11-26] A counterpart of a tactic that upstream's proofs or
annotations call may be added when it is measured against the table of open
proofs (`AGENTS.md`). Four were tried. This replaces step 7's separately
imported library and reverses step 8's "do not change which definitions
`simpl` unfolds" for the project's own fixpoints. `etrans` and `nia` are
untouched.

| Counterpart | Where | Closes |
| --- | --- | --- |
| `set_solver` | `RefinedC/Tactics/SetSolver.lean` | `tutorial/t11_tree_set`: `init`, `node`; `tutorial/t08_tree`: `sinit` |
| `multiset_solver` | `RefinedC/Lithium/Multiset.lean` (opt-in, Mathlib) | nothing new: `examples/paper_example_2_2`'s `free` already closed with a goal-specific hole |
| `simpl` contracts a fixpoint of the project being checked | `RefinedC/Tactics/Reduction.lean` (`liCarriedFixpoint`) | `tutorial/t08_tree`: `member_rec`, `insert_rec`, `insert`; with a measured budget, `member` and `remove` |
| `set_unfold` | `RefinedC/Tactics/SetSolver.lean`, registered into `li_set_unfold_ref` | nothing: see below |

Open proofs: 46 before, 38 after (`scripts/reports/proof-table.py`; 264
proof modules built). Annotations that name upstream's tactic again:
`examples/reverse.c` (`member`, `member_rec`), `examples/paper_example_2_2.c`
and its copy `examples/project/src/ordered_free.c` (`free`), and
`tutorial/t08_tree.c`'s `sinit`, whose sequencing is now Coq's.

[USER 2026-11-26] A heartbeat raise on an individual example proof is
acceptable with a measured reason. `tutorial/t08_tree`'s `member` has 400000
(closes there in 25 s, stops at 300000) and `remove` 300000 (closes there in
16 s, stops at 200000), in `RefinedCExamples/tutorial/recipe.env`.

`set_unfold` makes six holes of `tutorial/t11_tree_set.c` parse and run, and
none of their proofs closes: what follows it in each hole stops.
`tutorial/t03_list.c` keeps `simp_all <;> omega` for the same reason: upstream's
text is `set_unfold; refined_solver`, the bare `refined_solver` front is not
ported, and `refined_solver eauto` meets the `eauto` counterpart's domain
(`eapply` of an implication hypothesis). In `t11_tree_set`, `insert_rec`
stops at `naive_solver`'s unrealised implication arm, `tree_max` in
`refined_solver (trigger_foralls; lia)` because `trigger_foralls` reads no
`set_Forall`, `member_rec` at an `invalid projection` error and `insert` and
`member` at the default heartbeat budget, all three before their holes.
The next counterparts to try are therefore `eauto`'s `eapply` on a hypothesis
and `naive_solver`'s implication arm. `examples/btree.c`'s stand-ins differ
from upstream's text for another reason (upstream's scripts name hypotheses of
its own run), and `examples/mutable_map.c`'s for unported side-file lemmas;
neither uses `set_unfold` or `set_solver` on its own.

Nothing that built before stops building. The first version of the `simpl`
change did lose one proof, the scheduler example's `check_channels`: Lean's
smart unfolding fires on `n + 1`, which Coq's `simpl` leaves as a stuck
`Nat.add`. The rule now requires the recursive argument to be a constructor
application or a literal as written, and the proof builds unchanged.

Reproduce: `scripts/check.sh`, `scripts/reports/corpus-sweep.py --diff-table`.
