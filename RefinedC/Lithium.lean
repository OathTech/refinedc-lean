import RefinedC.Lithium.base
import RefinedC.Lithium.pure_definitions
import RefinedC.Lithium.simpl_classes
import RefinedC.Lithium.simpl_instances
import RefinedC.Lithium.definitions
import RefinedC.Lithium.syntax
import RefinedC.Lithium.instances
import RefinedC.Lithium.lvar
import RefinedC.Lithium.normalize
import RefinedC.Lithium.hooks
import RefinedC.Lithium.tactics
import RefinedC.Lithium.proof_state
import RefinedC.Lithium.solvers
import RefinedC.Lithium.interpreter
import RefinedC.Lithium.bitfield
import RefinedC.Lithium.opacity

/-!
# RefinedC.Lithium: the proof language of the automation

The port of upstream's `theories/lithium`. Lithium is the fragment of separation logic in which typing rules are
written, and the interpreter that runs a goal of that fragment step by step:

* the goal language (`definitions.lean`, with its `li.*` syntax in `syntax.lean`) and the classes that a rule is an
  instance of (`Subsume`, `SimplifyHyp`, `SimplifyGoal`, `FindInContext` in `definitions.lean`; the pure
  simplification classes in `simpl_classes.lean`);
* the interpreter (`interpreter.lean`: `liStep` and the steps it dispatches to);
* the pure solvers that discharge side conditions (`solvers.lean`: `solve_goal`, `normalize_and_simpl_goal`,
  `refined_solver`);
* Ltac's control structures as combinators over `TacticM` (`proof_state.lean`: `liFirst`, `liTry`, `liRepeat`,
  `liAllGoals`), with the failure classes they distinguish (`base.lean`: an ordinary failure, which a combinator
  catches; an unsupported capability and an implementation error, which none catches).

Lithium neither searches for rules nor calls Lean's tactics itself. It calls extension points (`hooks.lean`,
`tactics.lean`), which `RefinedC.Search` and `RefinedC.Tactics` fill when they are imported, as `import RefinedC`
does; with nothing registered an extension point fails with an error that names it.

Opening the namespace brings in the classes, the combinators and the scoped tactic words that proof scripts use
(`liRepeat t`, `liTry t`, `liAllGoals t`, `liShow`, `solve_goal`, `done`, `Unshelve`, …); `open scoped
RefinedC.Lithium` brings in the tactic words and notations alone. Start reading at `definitions.lean`, then
`interpreter.lean`. `CORRESPONDENCE.md` relates each item to upstream. The registration attribute `li_instance` is
declared below this layer, in `RefinedC.Caesium.LeanSupport.LithiumInstances`.
-/
