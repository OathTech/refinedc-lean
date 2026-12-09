import RefinedC.Typing
import RefinedCExamples.linux.casestudies.page_alloc_find_buddy.generated_code
/-!
The side file the Lean-annotated `linux/casestudies/page_alloc_find_buddy.c` imports (`//@rc::import page_alloc_def from
RefinedCExamples.linux.casestudies.page_alloc_find_buddy`): upstream's
`linux/casestudies/proofs/page_alloc_find_buddy/page_alloc_def.v` (RefinedC 2e89846b; a file of upstream's `linux/` folder, which upstream distributes under GPL-2.0: this port
carries that licence, SPDX-License-Identifier: GPL-2.0-only; a different file from `proofs/page_alloc/page_alloc_def.v`, that source's own) transcribed into Lean
by hand — the constants, the
buddy index `find_buddy` over the dictionary's `Z.lxor`/`≪`/`≫`, and the three lemmas with upstream's statements, their
proofs Lean's (a proof of the identical statement is not mirrored: upstream's `Z.bits_inj_iff'` steps are the port's
`Z.testbit_ext` with its `testbit_*` lemmas, its `Z_shiftl_le_mono_l`-family steps are the shifts rewritten to a product
and a floor quotient by a power of two, decided by `omega`). Upstream's `Section type. Context \`{!typeG Σ}.` is
not mirrored (nothing here names the logic).
-/
open RefinedC.Caesium RefinedC.Lithium RefinedC.Typing
open RefinedCExamples.linux.casestudies.page_alloc_find_buddy.generated_code
-- L-namespace: a side file declares in the namespace of its module path, as the printed modules do
namespace RefinedCExamples.linux.casestudies.page_alloc_find_buddy.page_alloc_def

/-- `page_alloc_def.v:7–8`. -/
def PAGE_SHIFT : Int := 12
def PAGE_SIZE : Int := 4096
/-- `page_alloc_def.v:9`. -/
def find_buddy (_vmemmap : loc) (order : Int) (p : Int) : Int :=
  Z.lxor (p ≪ PAGE_SHIFT) (PAGE_SIZE ≪ order) ≫ PAGE_SHIFT

/-- `page_alloc_def.v:12`: the buddy's address has its twelve low bits clear. -/
theorem find_buddy_land_0 (page order : Int) (h : 0 ≤ order) :
    Z.land (Z.lxor (page ≪ 12) (4096 ≪ order)) (Z.ones 12) = 0 := by
  apply Z.testbit_ext; intro i hi
  rw [Z.testbit_land, Z.testbit_lxor, Z.testbit_ones 12 i (by decide), Z.testbit_zero_l,
    Z.testbit_shiftl _ _ _ (by decide), Z.testbit_shiftl _ _ _ h]
  have h4096 : (4096 : Int) = Z.pow 2 12 := by decide
  rw [h4096, Z.testbit_pow_two 12 _ (by decide)]
  by_cases hi12 : i < 12
  · have hne : ¬ (i - order = 12) := by omega
    simp [hi12, hne]
  · simp [hi12]

/-- `page_alloc_def.v:40`: the buddy's page index is in the pool's range iff its address is. -/
theorem find_buddy_result_eq (page range_start_idx order npages : Int) (h : 0 ≤ order) :
    (range_start_idx ≤ Z.lxor (page ≪ 12) (4096 ≪ order) ≫ 12
      ∧ Z.lxor (page ≪ 12) (4096 ≪ order) ≫ 12 < range_start_idx + npages)
    ↔ (range_start_idx ≪ 12 ≤ Z.lxor (page ≪ 12) (4096 ≪ order)
      ∧ Z.lxor (page ≪ 12) (4096 ≪ order) < range_start_idx ≪ 12 + npages ≪ 12) := by
  have hland := find_buddy_land_0 page order h
  rw [Z.land_ones _ _ (by decide)] at hland
  generalize Z.lxor (page ≪ 12) (4096 ≪ order) = x at hland ⊢
  rw [Z.shiftr_eq_div_pow _ _ (by decide), Z.shiftl_eq_mul_pow _ _ (by decide), Z.shiftl_eq_mul_pow _ _ (by decide)]
  have e12 : (2 : Int) ^ (12 : Int).toNat = 4096 := by decide
  rw [e12] at hland ⊢
  unfold Z.div
  rw [Int.fdiv_eq_ediv]
  simp only [show (0 : Int) ≤ 4096 from by decide, true_or, ite_true, Int.sub_zero]
  omega

/-- `page_alloc_def.v:62`. -/
theorem find_buddy_result' (page range_start_idx order npages n : Int) (h : 0 ≤ order) (h1 : 0 ≤ range_start_idx)
    (h2 : range_start_idx + npages ≤ n)
    (h3 : range_start_idx ≪ 12 ≤ Z.lxor (page ≪ 12) (4096 ≪ order)
      ∧ Z.lxor (page ≪ 12) (4096 ≪ order) < range_start_idx ≪ 12 + npages ≪ 12) :
    0 ≤ Z.lxor (page ≪ 12) (4096 ≪ order) ≫ 12 ∧ Z.lxor (page ≪ 12) (4096 ≪ order) ≫ 12 ≤ n := by
  have := (find_buddy_result_eq page range_start_idx order npages h).mpr h3
  omega
end RefinedCExamples.linux.casestudies.page_alloc_find_buddy.page_alloc_def
