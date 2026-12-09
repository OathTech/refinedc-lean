import RefinedCExamples.examples.scheduler.src.fdsched.priority_proof

/-! Lean forms of the upstream priority proof's `to_div_mod` step. The input
priority is nonnegative, so the C quotient and remainder agree with the
Euclidean operations used to index a 64-bit word. -/
namespace RefinedCExamples.examples.scheduler.src.fdsched.priority_addition
open RefinedC.Caesium RefinedC.Lithium

open RefinedCExamples.examples.scheduler.src.fdsched.priority_proof

hint_rewrite cleared_words_length cleared_words_zero encode_empty_prio_bitmap : lithium_rewrite
hint_rewrite using fast_done cleared_words_lookup : lithium_rewrite

theorem word_index_eq_div (p : Int) (h : 0 ≤ p) : Z.quot p 64 = p / 64 :=
  Int.tdiv_eq_ediv_of_nonneg h

theorem bit_index_eq_mod (p : Int) (h : 0 ≤ p) : Z.rem p 64 = p % 64 :=
  Int.tmod_eq_emod_of_nonneg h

hint_rewrite using fast_done word_index_eq_div bit_index_eq_mod : lithium_rewrite

-- A byte priority has four possible word indices, and every bit offset
-- is below 64. Both results fit even the smallest signed C integer.
theorem word_index_in_range (p : Int) (it : int_type) (h : 0 ≤ p)
    (hmax : p ≤ max_int u8) : (p / 64 ∈ it) = True := eq_true <| by
  change p ≤ 255 at hmax
  apply elem_of_int_type_0_to_127
  omega

theorem bit_index_in_range (p : Int) (it : int_type) : (p % 64 ∈ it) = True :=
  eq_true <| elem_of_int_type_0_to_127 _ _ (by omega)

theorem bit_mask_in_range (p : Int) : (1 ≪ (p % 64) ≤ max_int u64) = True :=
  eq_true (Z_shiftl_1_range (p % 64) 64 (by omega)).2

hint_rewrite using fast_done word_index_in_range : lithium_rewrite
hint_rewrite bit_index_in_range bit_mask_in_range : lithium_rewrite

end RefinedCExamples.examples.scheduler.src.fdsched.priority_addition
