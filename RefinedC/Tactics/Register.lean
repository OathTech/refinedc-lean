import RefinedC.Tactics.Closing
import RefinedC.Tactics.CaseSplits
import RefinedC.Tactics.Reduction
import RefinedC.Tactics.Rewriting
import RefinedC.Tactics.Solvers
import RefinedC.Tactics.NaiveSolver
import RefinedC.Tactics.SetSolver

/-!
# The registration: the counterparts register themselves into the port's
extension points (`RefinedC/Lithium/tactics.lean`'s refs), one `initialize RefinedC.Lithium.li_<p>_ref.set
<realisation>` per counterpart. Importing this module registers them for the process (the hooks' caveat: an
`initialize` is inert in the module that declares it and runs in every importer). The port never imports it.

Each move adds its lines here and its names to the ledger `Tests/Registration.lean`; a ref not set here holds its
class-2 default.
-/

namespace RefinedC.Tactics

-- `fast_done` with `symmetry`, `assumption`/`eassumption` and `reflexivity`
initialize RefinedC.Lithium.li_fast_done_ref.set fastDoneTactic
initialize RefinedC.Lithium.li_reflexivity_ref.set reflexivityTactic
initialize RefinedC.Lithium.li_symmetry_ref.set symmetryTactic
initialize RefinedC.Lithium.li_assumption_ref.set assumptionTactic

-- `trivial`
initialize RefinedC.Lithium.li_trivial_ref.set trivialTactic

-- `discriminate`, `contradiction`
initialize RefinedC.Lithium.li_discriminate_ref.set discriminateTactic
initialize RefinedC.Lithium.li_contradiction_ref.set contradictionTactic

-- the constructor family
initialize RefinedC.Lithium.li_split_ref.set splitTactic
initialize RefinedC.Lithium.li_constructor_ref.set constructorTactic
initialize RefinedC.Lithium.li_eexists_ref.set eexistsTactic

-- the intro family
initialize RefinedC.Lithium.li_intro_ref.set introTactic
initialize RefinedC.Lithium.li_intros_ref.set introsTactic

-- `done`
initialize RefinedC.Lithium.li_done_ref.set doneTactic

-- the case family (with the case-split search's `destruct` steps), `injection`, `subst`, `specialize`, `clear`
initialize RefinedC.Lithium.li_case_goal_ref.set caseGoalTactic
initialize RefinedC.Lithium.li_case_eq_ref.set caseEqTactic
initialize RefinedC.Lithium.li_destruct_ref.set destructTactic
initialize RefinedC.Lithium.li_destruct_eqn_ref.set destructEqnTactic
-- `destruct t` on a term, beside the `eqn:` counterpart
initialize RefinedC.Lithium.li_destruct_term_ref.set destructTermTactic
initialize RefinedC.Lithium.li_destruct_decide_ref.set destructDecideTactic
initialize RefinedC.Lithium.li_injection_ref.set injectionTactic
initialize RefinedC.Lithium.li_subst_ref.set substTactic
initialize RefinedC.Lithium.li_specialize_ref.set specializeTactic
initialize RefinedC.Lithium.li_clear_all_ref.set clearAllTactic
-- `clear H` with Coq's evar restriction
initialize RefinedC.Lithium.li_clear_ref.set clearTactic

-- `f_equal` (used by `loc_eq.v`'s port)
initialize RefinedC.Lithium.li_f_equal_ref.set fEqualTactic

-- `simpl`
initialize RefinedC.Lithium.li_simpl_ref.set simplTactic

-- `unfold` with the `W` iteration, `reduce_closed`/`is_closed_term`, the map literal
initialize RefinedC.Lithium.li_unfold_ref.set unfoldTactic
initialize RefinedC.Lithium.li_reduce_closed_ref.set reduceClosedTactic
initialize RefinedC.Lithium.li_is_closed_term_ref.set isClosedTermTactic
initialize RefinedC.Lithium.li_map_literal_ref.set mapLiteralTactic
-- `cbv` onto `unfoldTactic`
initialize RefinedC.Lithium.li_cbv_ref.set cbvTactic

-- `change pat with repl`, `rewrite`, `autorewrite`
initialize RefinedC.Lithium.li_change_pattern_ref.set changePatternTactic
initialize RefinedC.Lithium.li_rewrite_ref.set rewriteTactic
initialize RefinedC.Lithium.li_autorewrite_ref.set autorewriteTactic

-- `lia`
initialize RefinedC.Lithium.li_lia_ref.set liaTactic

-- the case-split occurrence search, with `case_match`'s scrutinee selection
initialize RefinedC.Lithium.li_case_split_find_ref.set caseSplitFindTactic

-- stdpp's `naive_solver` and Coq's `eauto` within the generated tagged-union proofs' domain
initialize RefinedC.Lithium.li_naive_solver_ref.set naiveSolverTactic
initialize RefinedC.Lithium.li_eauto_ref.set eautoTactic

-- stdpp's `set_unfold`, which `set_unfold_trigger` calls
initialize RefinedC.Lithium.li_set_unfold_ref.set setUnfoldTactic

end RefinedC.Tactics
