import RefinedC.Typing
/-!
The additions file of the Lean-annotated `linux/pkvm/spinlock.c` (`//@rc::import spinlock_addition from
RefinedCExamples.linux.pkvm.spinlock (for proofs only)`):
what the port's manual proof `type_hyp_spin_unlock` (`spinlock_proof.lean`) needs beyond the
upstream's `spinlock_proof.v`
— one tactic, called from the tail of the ported manual proof on the goals the
upstream's side-condition tail leaves, the call line marked as the addition's (a manual proof
has no annotation hook): the integer bounds of the casts `u16 → i32` and of the ticket arithmetic (`min_int i32 ≤ owner`,
`owner + 1 ≤ max_int u16`, `owner + 1 ≠ NO_TICKET`, …), which upstream's `solve_goal` closes by `lia` after
`unfold_common_defs` (micromega evaluating the ground powers `2 ^ 31`, `2 ^ 16`) and the port's leaves: the frozen `lia`
counterpart's preprocessing does not see through the dictionary's `Z.pow` in `min_int`/`max_int`
(`RefinedC/Tactics/STATUS.md`).
The addition is the witness of that limit: the theorem is closed with additions, never counted as upstream's
(`type_hyp_spin_lock` is not ported; nothing calls the addition for it).
-/
open RefinedC.Caesium
-- L-namespace: a side file declares in the namespace of its module path, as the printed modules do
namespace RefinedCExamples.linux.pkvm.spinlock.spinlock_addition

/-- the ground bounds `unfold_common_defs` exposes and `lia` evaluates, as equations the kernel decides. -/
theorem min_int_u16_eq : min_int u16 = 0 := by decide
theorem max_int_u16_eq : max_int u16 = 65535 := by decide
theorem min_int_i32_eq : min_int i32 = -2147483648 := by decide
theorem max_int_i32_eq : max_int i32 = 2147483647 := by decide

/-- the addition: the ground bounds rewritten, `omega` on the linear residue (upstream's `lia`). -/
macro "spinlock_int_bounds_addition" : tactic =>
  `(tactic| (simp only [min_int_u16_eq, max_int_u16_eq, min_int_i32_eq, max_int_i32_eq] at *; omega))

end RefinedCExamples.linux.pkvm.spinlock.spinlock_addition
