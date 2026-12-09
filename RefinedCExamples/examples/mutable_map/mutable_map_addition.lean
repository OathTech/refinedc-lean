import RefinedC.Typing

/-! Policy A1 (signed remainder) adds quotient representability to the remainder
rule. This side lemma closes fsm_slot_for_key's new obligation; it is an addition
to the upstream proof, not part of mutable_map_extra.v's port. -/
namespace RefinedCExamples.examples.mutable_map.mutable_map_addition
open RefinedC.Caesium

theorem alignment_quot_upper (key divisor : Int) (nonnegative : 0 ≤ key)
    (bound : key ≤ max_int size_t) : Z.quot key divisor ≤ max_int size_t :=
  Int.le_trans (Int.tdiv_le_self divisor nonnegative) bound

end RefinedCExamples.examples.mutable_map.mutable_map_addition
