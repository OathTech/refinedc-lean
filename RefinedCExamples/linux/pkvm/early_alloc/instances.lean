import RefinedC.Typing
import RefinedCExamples.linux.pkvm.early_alloc.generated_spec
/-!
The side file the Lean-annotated `linux/pkvm/early_alloc.c` imports for proofs (`//@rc::import instances from
RefinedCExamples.linux.pkvm.early_alloc (for proofs only)`): upstream's `linux/pkvm/proofs/early_alloc/instances.v`
(RefinedC 2e89846b; a file of upstream's `linux/` folder, which upstream distributes under GPL-2.0: this port
carries that licence, SPDX-License-Identifier: GPL-2.0-only) in Lean — upstream's own exhibit of a side-file hint:
its five `#[export] Hint Rewrite … : lithium_rewrite` are the port's `hint_rewrite … : lithium_rewrite` (the rewrite set
`RefinedC/Lithium/normalize.lean` populates the same way); its two `Global Instance … SimplBoth` are Lean instances at the
upstream's cost; `Global Typeclasses Opaque PAGES` is `hint_opaque`, `Global Opaque PAGES` seals nothing (`Opaque` is a
strategy hint: a plain def). The lemmas' statements are upstream's over the port's `layout`, their proofs Lean's (a proof
of the identical statement is not mirrored). Upstream's four `Hint Rewrite … : refinedc_loc_eq_rewrite` are the port's
`hint_rewrite … : refinedc_loc_eq_rewrite` into the set `loc_eq.v`'s port declares (`RefinedC/Typing/Base.lean`'s
`register_simp_attr`, the entries' command `AutomationLocEq.lean`'s).
-/
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing
open RefinedCExamples.linux.pkvm.early_alloc.generated_spec
-- L-namespace: a side file declares in the namespace of its module path, as the printed modules do
namespace RefinedCExamples.linux.pkvm.early_alloc.instances

/-- `instances.v:5`. -/
theorem shift_12_eq_mul_4096 (n : Int) : n ≪ 12 = n * 4096 := by
  rw [Z.shiftl_eq_mul_pow n 12 (by decide)]
  rfl
-- `instances.v:8`: `#[export] Hint Rewrite shift_12_eq_mul_4096 : lithium_rewrite`.
hint_rewrite shift_12_eq_mul_4096 : lithium_rewrite

private theorem toNat_PAGE_SIZE : Int.toNat PAGE_SIZE = 4096 := rfl

/-- `instances.v:10`. -/
theorem ly_size_PAGES (i : Nat) : (PAGES i).ly_size = i * Int.toNat PAGE_SIZE := rfl

/-- Proof tooling (not an item): the odd decomposition of a positive natural (the fact behind lithium's
`Pos_factor2_mult`/`Pos_factor2_pow`, which upstream's proof of `ly_offset_PAGES` uses). -/
private theorem exists_pow_two_mul_odd (m : Nat) (hm : 0 < m) : ∃ k a, m = 2 ^ k * (2 * a + 1) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases Nat.mod_two_eq_zero_or_one m with h | h
    · have h2 : m = 2 * (m / 2) := by omega
      obtain ⟨k, a, hka⟩ := ih (m / 2) (by omega) (by omega)
      refine ⟨k + 1, a, ?_⟩
      rw [Nat.pow_succ, h2, hka]
      ac_rfl
    · exact ⟨0, m / 2, by rw [Nat.pow_zero, Nat.one_mul]; omega⟩

private theorem factor2_4096 : factor2 4096 0 = 12 := by
  show (some (Pos_factor2 (Pos.ofNat 4095))).getD 0 = 12
  rw [Pos_factor2_of_toNat (Pos.ofNat 4095) 12 0 (by rw [Pos.toNat_ofNat])]
  rfl

private theorem factor2_mul_4096 (m : Nat) (hm : 0 < m) : 12 ≤ factor2 (m * 4096) 12 := by
  obtain ⟨k, a, hka⟩ := exists_pow_two_mul_odd m hm
  obtain ⟨m', hm'⟩ : ∃ m', m * 4096 = m' + 1 := ⟨m * 4096 - 1, by omega⟩
  unfold factor2
  rw [hm']
  show 12 ≤ (some (Pos_factor2 (Pos.ofNat m'))).getD 12
  rw [Pos_factor2_of_toNat (Pos.ofNat m') (k + 12) a (by
    rw [Pos.toNat_ofNat, ← hm', hka, Nat.pow_add]
    exact Nat.mul_right_comm _ _ _)]
  show 12 ≤ k + 12
  omega

/-- `instances.v:13`. -/
theorem ly_offset_PAGES (n m : Nat) : ly_offset (PAGES n) (PAGES m).ly_size = PAGES (n - m) := by
  rw [ly_size_PAGES]
  unfold ly_offset PAGES ly_with_align
  rw [toNat_PAGE_SIZE, factor2_4096]
  congr 1
  · exact (Nat.sub_mul n m 4096).symm
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · rfl
    · exact Nat.min_eq_left (factor2_mul_4096 m hm)

/-- `instances.v:25`. -/
@[li_instance] instance (priority := 1001 - 0) simpl_ly_size_page_le (i j : Nat) :
    SimplBoth ((PAGES i).ly_size ≤ (PAGES j).ly_size) (i ≤ j) :=
  fun _ => ⟨⟨by rw [ly_size_PAGES, ly_size_PAGES, toNat_PAGE_SIZE]; omega,
             by rw [ly_size_PAGES, ly_size_PAGES, toNat_PAGE_SIZE]; omega⟩⟩

/-- `instances.v:29`. -/
@[li_instance] instance (priority := 1001 - 0) simpl_ly_size_page_eq (i j : Nat) :
    SimplBoth ((PAGES i).ly_size = (PAGES j).ly_size) (i = j) :=
  fun _ => ⟨⟨by rw [ly_size_PAGES, ly_size_PAGES, toNat_PAGE_SIZE]; omega,
             by rw [ly_size_PAGES, ly_size_PAGES, toNat_PAGE_SIZE]; omega⟩⟩

/-- `instances.v:33`. -/
theorem ly_size_ly_offset (ly : layout) (m : Nat) : (ly_offset ly m).ly_size = ly.ly_size - m := rfl

/-- `instances.v:37`. -/
theorem ly_size_PAGES_sub (n m : Nat) : (PAGES n).ly_size - (PAGES m).ly_size = (PAGES (n - m)).ly_size := by
  rw [ly_size_PAGES, ly_size_PAGES, ly_size_PAGES]
  exact (Nat.sub_mul n m _).symm

-- `instances.v:41`: `Global Typeclasses Opaque PAGES` (line 42's `Global Opaque PAGES` seals nothing: a plain def).
hint_opaque PAGES : typeclass_instances

-- `instances.v:44–47`: the four `#[export] Hint Rewrite … : lithium_rewrite`.
hint_rewrite ly_size_ly_offset ly_size_PAGES_sub ly_size_PAGES ly_offset_PAGES : lithium_rewrite

-- `instances.v:49–52`: the four `#[export] Hint Rewrite … : refinedc_loc_eq_rewrite` (`solve_loc_eq`'s set).
hint_rewrite ly_size_ly_offset ly_size_PAGES_sub ly_size_PAGES ly_offset_PAGES : refinedc_loc_eq_rewrite
end RefinedCExamples.linux.pkvm.early_alloc.instances
