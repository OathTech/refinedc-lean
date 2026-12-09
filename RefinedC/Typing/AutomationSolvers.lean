import RefinedC.Typing.TypeBase
import RefinedC.Typing.AutomationProofState

/-!
# `typing/automation/solvers.v`: the typing automation's solver preparation

FOLLOWED: RefinedC 2e89846b, typing/automation/solvers.v. `unfold_aligned_to`, `unfold_common_defs` and the
`solve_goal_normalized_prepare_hook` override (upstream's `::=`, registered on its ref by `initialize`). The ledger
section is `RefinedC/Typing/CORRESPONDENCE.md`'s `automation/solvers.v`.
-/
namespace RefinedC.Typing
open Lean Elab Meta Tactic RefinedC.Lithium RefinedC.Caesium

/-- `caesium_config.enforce_alignment_value : caesium_config.enforce_alignment = selected_config.enforce_alignment`, the
value equation of the sealed configuration's field (the `rewrite` counterpart reads the left side from it). -/
private def enforceAlignmentValue : Expr :=
  mkApp (mkConst ``RefinedC.Caesium.config_sig.enforce_alignment_value) (mkConst ``RefinedC.Caesium.caesium_config)

/-- solvers.v:4: `unfold_aligned_to := unfold aligned_to in *; try rewrite ->caesium_config.enforce_alignment_value in
*; cbv [selected_config.enforce_alignment] in *` (the `rewrite … in *` on every occurrence of
`caesium_config.enforce_alignment`, the `cbv` the unfolding of the selected configuration's value). -/
def unfold_aligned_to : TacticM Unit := focus do
  liUnfoldInAll #[``RefinedC.Caesium.aligned_to]
  liTry (liRewriteWhere enforceAlignmentValue)
  liUnfoldInAll #[``RefinedC.Caesium.selected_config.enforce_alignment]

scoped elab (name := unfold_aligned_to_tactic) "unfold_aligned_to" : tactic => withoutRecover unfold_aligned_to

/-- solvers.v:9: `unfold_common_defs := unfold aligned_to, Z.divide, addr, ly_size, ly_with_align, ly_align_log,
max_int, min_int, int_half_modulus, int_modulus, it_layout, bits_per_int, bytes_per_int, max_alloc_end,
min_alloc_start, bytes_per_addr, bits_per_byte in *` — at the port's names (`Z.divide` is the host's `Dvd.dvd` with
its `Int` instance, unfolded to the existential as Coq's). -/
def unfold_common_defs : TacticM Unit :=
  liUnfoldInAll #[``RefinedC.Caesium.aligned_to, ``Dvd.dvd, ``Int.instDvd, ``RefinedC.Caesium.addr, ``RefinedC.Caesium.layout.ly_size,
    ``RefinedC.Caesium.ly_with_align, ``RefinedC.Caesium.layout.ly_align_log, ``RefinedC.Caesium.max_int, ``RefinedC.Caesium.min_int,
    ``RefinedC.Caesium.int_half_modulus, ``RefinedC.Caesium.int_modulus, ``RefinedC.Caesium.it_layout, ``RefinedC.Caesium.bits_per_int,
    ``RefinedC.Caesium.bytes_per_int, ``RefinedC.Caesium.max_alloc_end, ``RefinedC.Caesium.min_alloc_start, ``RefinedC.Caesium.bytes_per_addr,
    ``RefinedC.Caesium.bits_per_byte]

scoped elab (name := unfold_common_defs_tactic) "unfold_common_defs" : tactic => withoutRecover unfold_common_defs

/-- solvers.v:26: `Ltac solve_goal_normalized_prepare_hook ::= unfold_common_defs; try rewrite
->caesium_config.enforce_alignment_value in *; simpl in *; rewrite /ly_size/ly_align_log //=` (ssreflect's
`rewrite /c` the unfolding of `c` in the goal, `//=` `simpl` then `try done`), registered on
`solve_goal_normalized_prepare_hook_ref`. -/
def solve_goal_normalized_prepare_hook_override : TacticM Unit := focus do
  unfold_common_defs
  liTry (liRewriteWhere enforceAlignmentValue)
  liSimplAll
  -- ssreflect's `rewrite /ly_size/ly_align_log`: the `rewrite` counterpart's `unfoldSlash` form (R6's unfolding on the goal
  -- alone), the record named as before
  liTacticCall `unfold (liRewrite (.unfoldSlash #[``RefinedC.Caesium.layout.ly_size, ``RefinedC.Caesium.layout.ly_align_log]))
  liSimplTac
  liAllGoals (liTry RefinedC.Lithium.done)

initialize solve_goal_normalized_prepare_hook_ref.set solve_goal_normalized_prepare_hook_override

end RefinedC.Typing
