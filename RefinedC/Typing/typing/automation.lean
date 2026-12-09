/- The forwarding module for upstream's `theories/typing/automation.v`: the modules of the files it exports
(`automation/solvers.v`, `simplification.v`, `proof_state.v`, `loc_eq.v`, in its export order; `normalize.v` has no module),
then `automation.v`'s own module — the order of the first upstream line each cites. No
declaration: the root imports upstream's files in `typing.v`'s order through these, so the module order the engine's tie
key observes is upstream's file order; the within-file interleaving of a split file is a recorded residue. -/
import RefinedC.Typing.AutomationSolvers
import RefinedC.Typing.AutomationSimplification
import RefinedC.Typing.AutomationProofState
import RefinedC.Typing.AutomationLocEq
import RefinedC.Typing.Automation
