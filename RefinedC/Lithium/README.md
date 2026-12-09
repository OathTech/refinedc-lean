# RefinedC.Lithium

Lithium is RefinedC's separation-logic programming language (the paper's
term), on which its automation is built: a fragment of
separation logic in which typing rules are stated, and an interpreter that
runs a goal of that fragment one step at a time. This layer is the port of
upstream's `theories/lithium`, one module per Coq file of the same name,
except as [CORRESPONDENCE.md](CORRESPONDENCE.md) records.

Start at [definitions.lean](definitions.lean) (the goal language and the
classes a rule is an instance of: `Subsume`, `SimplifyHyp`, `SimplifyGoal`,
`FindInContext`), then [interpreter.lean](interpreter.lean) (`liStep` and
the steps it dispatches to).

- `syntax.lean`: the `li.*` syntax for Lithium goals.
- `simpl_classes.lean`, `simpl_instances.lean`, `pure_definitions.lean`,
  `normalize.lean`: the simplification of pure side conditions.
- `solvers.lean`: `solve_goal`, `normalize_and_simpl_goal`,
  `refined_solver` and the other pure solvers.
- `proof_state.lean`: Ltac's control structures as combinators over
  `TacticM` (`liFirst`, `liTry`, `liRepeat`, `liAllGoals`) and the handling
  of shelved goals.
- `base.lean`: the registration commands and attributes (`li_hint_extern`,
  `li_proper`, …) and the three failure classes: an ordinary failure, which
  the combinators catch as Ltac catches a failed tactic; an unsupported
  capability; an implementation error. Nothing catches the last two.
- `hooks.lean`, `tactics.lean`: the extension points. Lithium neither
  searches for rules nor calls Lean's tactics itself. `RefinedC.Search` and
  `RefinedC.Tactics` register their implementations here when they are
  imported; with nothing registered an extension point fails with an error
  that names it.
- `opacity.lean`: generated, upstream's list of opaque definitions.

[CORRESPONDENCE.md](CORRESPONDENCE.md) relates every upstream item to its
counterpart here.

Not from upstream:
`Multiset.lean` with `LeanSupport/MathlibImports.lean` (the multiset
library over Mathlib, in neither root of the library, which a C source asks for with
`//@rc::import Multiset from RefinedC.Lithium`).
