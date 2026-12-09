import RefinedCExamples.examples.scheduler.src.fdsched.priority_extra

/-! Word lookup and updates from RefinedC's scheduler/priority_extra.v.
The Boolean list is little endian. Bits outside a 64-bit word read as false. -/
namespace RefinedCExamples.examples.scheduler.src.fdsched.priority_proof
open RefinedC.Caesium RefinedC.Lithium
open RefinedCExamples.examples.scheduler.src.fdsched.priority_extra

theorem cleared_words_length (n : Nat) : (cleared_words n).length = n := by simp [cleared_words]

theorem cleared_words_lookup (n : Nat) (i : Nat) (hi : i < n) :
    (cleared_words n)[i]? = some 0 := by simp [cleared_words, hi]

theorem cleared_words_zero : cleared_words 0 = [] := by rw [cleared_words]; rfl

theorem encode_empty_prio_bitmap : encode_prio_bitmap empty_prio_bitmap = cleared_words 4 := by
  have fold_zero (n : Nat) : (List.replicate n false).foldr
      (fun b rest => bool_to_Z b + 2 * rest) (0 : Int) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, List.foldr_cons, ih]; rfl
  rw [encode_prio_bitmap, empty_prio_bitmap, fold_zero, cleared_words]
  rfl

/-- When the loop clears word `i`, both array typings agree off that index. -/
theorem clearing_step {α : Type} (x y : α) (n i : Nat) (hi : i < n) :
    list_subequiv [i] (List.replicate i x ++ List.replicate (n - i) y)
      (List.replicate (i + 1) x ++ List.replicate (n - (i + 1)) y) := by
  apply (list_subequiv_split _ _ _ (by simp; omega)).mpr
  constructor
  · simp [List.take_append, List.take_replicate]
  · simp [List.drop_append, List.drop_replicate, Nat.sub_sub]

private theorem packed_bits (bm : List Bool) :
    bm.foldr (fun b n => bool_to_Z b + 2 * n) (0 : Int) = (BitVec.ofBoolListLE bm).toNat := by
  induction bm with
  | nil => rfl
  | cons b bm ih =>
    simp only [List.foldr_cons, ih, BitVec.ofBoolListLE, BitVec.toNat_concat,
      Int.natCast_add, Int.natCast_mul]
    cases b <;> simp [bool_to_Z] <;> omega

private def word (bm : List Bool) (j : Nat) : Int :=
  Z.land (Z.ones 64) ((BitVec.ofBoolListLE bm).toNat ≫ (64 * (j : Int)) : Int)

private theorem encode_eq_words (bm : List Bool) :
    encode_prio_bitmap bm = (List.range 4).map (word bm) := by
  unfold encode_prio_bitmap
  rw [packed_bits]
  rfl

private theorem lookup_word (bm : List Bool) (j : Nat) (hj : j < 4) :
    (encode_prio_bitmap bm)[j]? = some (word bm j) := by
  simp [encode_eq_words, hj]

private theorem testbit_word (bm : List Bool) (j k : Nat) :
    Z.testbit (word bm j) k = (decide (k < 64) && (bm[64 * j + k]?).getD false) := by
  rw [word, Z.testbit_land, Z.testbit_ones _ _ (by decide), Z.testbit_shiftr _ _ _ (by omega) (by omega)]
  have h : (k : Int) + 64 * j = ((64 * j + k : Nat) : Int) := by omega
  rw [h, Z.testbit_natCast _ _ (by omega)]
  simp only [Int.toNat_natCast, Int.natCast_nonneg, true_and]
  simp only [show (k : Int) < 64 ↔ k < 64 by omega]
  change (_ && (BitVec.ofBoolListLE bm).getLsbD (64 * j + k)) = _
  rw [BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD]

/-- Read a bit directly from a word returned by the encoded array. -/
theorem encode_prio_bitmap_spec {bm : List Bool} {j : Nat} {x : Int}
    (hx : (encode_prio_bitmap bm)[j]? = some x) (k : Nat) :
    Z.testbit x k = (decide (k < 64) && (bm[64 * j + k]?).getD false) := by
  have hj := (List.getElem?_eq_some_iff.mp hx).1
  rw [encode_prio_bitmap_length] at hj
  rw [lookup_word _ _ hj] at hx
  cases hx
  exact testbit_word _ _ _

theorem priority_level_set_clear_rest (bm : List Bool) (priority : Int) (b : Bool) :
    list_subequiv [(priority / 64).toNat] (encode_prio_bitmap bm)
      (encode_prio_bitmap (bm.set priority.toNat b)) := by
  rw [show (priority / 64).toNat = priority.toNat / 64 by omega]
  generalize priority.toNat = p
  intro j
  refine ⟨by simp [encode_prio_bitmap_length], ?_⟩
  intro hj
  by_cases hir : j < 4
  · rw [lookup_word _ _ hir, lookup_word _ _ hir]
    congr 1
    apply Z.testbit_ext
    intro k hk
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    rw [testbit_word, testbit_word]
    by_cases h : k < 64
    · have hne : p ≠ 64 * j + k := by simp at hj; omega
      rw [List.getElem?_set_ne hne]
    · simp [h]
  · rw [List.getElem?_eq_none (by simpa [encode_prio_bitmap_length] using Nat.le_of_not_gt hir),
      List.getElem?_eq_none (by simpa [encode_prio_bitmap_length] using Nat.le_of_not_gt hir)]

/-- In the selected word exactly the indexed bit is overwritten. -/
private theorem testbit_updated_word (bm : List Bool) (p : Nat) (b : Bool)
    (hp : p < bm.length) (k : Nat) :
    Z.testbit (word (bm.set p b) (p / 64)) k =
      if k = p % 64 then b else Z.testbit (word bm (p / 64)) k := by
  rw [testbit_word, testbit_word]
  by_cases h : k = p % 64
  · have hk : k < 64 := by omega
    have he : 64 * (p / 64) + k = p := by omega
    rw [ite_eq_left h, he, List.getElem?_set_self hp]
    simp [hk]
  · by_cases hk : k < 64
    · have hne : p ≠ 64 * (p / 64) + k := by omega
      simp [h, List.getElem?_set_ne hne]
    · simp [h, hk]

private theorem testbit_shift_one (bit k : Nat) :
    Z.testbit (1 ≪ (bit : Int)) k = decide (k = bit) := by
  rw [Z.shiftl_eq_mul_pow _ _ (by omega), Int.one_mul, ← Z.pow_two_eq _ (by omega),
    Z.testbit_pow_two _ _ (by omega)]
  simp only [Int.natCast_inj]

private theorem testbit_complement64 (x : Int) (k : Nat) :
    Z.testbit (Z_lunot (bits_per_int u64) x) k =
      (!Z.testbit x k && decide (k < 64)) := by
  change Z.testbit (Z.modulo (Z.lnot x) (Z.pow 2 64)) k = _
  rw [Z.modulo, Z.pow_two_eq _ (by decide), Int.fmod_eq_emod_of_nonneg _ (by decide),
    ← Z.land_ones _ 64 (by decide), Z.testbit_land, Z.testbit_lnot _ _ (by omega),
    Z.testbit_ones _ _ (by decide)]
  congr 2
  apply propext
  omega

/-- The selected array entry after the C bit operation, for either value. -/
theorem priority_level_changed {bm : List Bool} {priority old : Int}
    (b : Bool) (hn : 0 ≤ priority) (hp : priority.toNat < bm.length)
    (hold : (encode_prio_bitmap bm)[(priority / 64).toNat]? = some old) :
    (if b then Z.lor old (1 ≪ (priority % 64))
     else Z.land old (Z_lunot (bits_per_int u64) (1 ≪ (priority % 64)))) =
      (encode_prio_bitmap (bm.set priority.toNat b))[(priority / 64).toNat]! := by
  obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  change p < bm.length at hp
  change (encode_prio_bitmap bm)[p / 64]? = some old at hold
  change (if b then Z.lor old (1 ≪ ((p % 64 : Nat) : Int))
    else Z.land old (Z_lunot (bits_per_int u64) (1 ≪ ((p % 64 : Nat) : Int)))) =
      (encode_prio_bitmap (bm.set p b))[p / 64]!
  have hj := (List.getElem?_eq_some_iff.mp hold).1
  rw [encode_prio_bitmap_length] at hj
  rw [lookup_word _ _ hj] at hold
  cases hold
  rw [List.getElem!_of_getElem? (lookup_word _ _ hj)]
  apply Z.testbit_ext
  intro k hk
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hk
  rw [testbit_updated_word _ _ _ hp]
  cases b
  · simp only [Bool.false_eq_true, ite_false, Z.testbit_land, testbit_complement64, testbit_shift_one]
    by_cases he : k = p % 64 <;> by_cases hr : k < 64 <;> simp [he, hr, testbit_word]
  · simp only [ite_true, Z.testbit_lor, testbit_shift_one]
    by_cases he : k = p % 64 <;> simp [he]

/-- Each stored word is an unsigned 64-bit value, including the all-zero word. -/
theorem encode_prio_bitmap_bound {bm : List Bool} {j : Nat} {x : Int}
    (hx : (encode_prio_bitmap bm)[j]? = some x) : 0 ≤ x ∧ x < Z.pow 2 64 := by
  have hj := (List.getElem?_eq_some_iff.mp hx).1
  rw [encode_prio_bitmap_length] at hj
  rw [lookup_word _ _ hj] at hx
  cases hx
  have masked (v : Int) : Z.land (Z.ones 64) v = v % 2 ^ 64 :=
    (FromMathlib.Int.land_comm _ _).trans (Z.land_ones v 64 (by decide))
  rw [word, masked, Z.pow_two_eq _ (by decide)]
  exact ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩

/-- A global priority in the selected word reads the corresponding local bit. -/
private theorem lookup_in_word {bm : List Bool} {lvl x : Int} (hlen : bm.length = 256)
    (hl : 0 ≤ lvl) (hx : (encode_prio_bitmap bm)[lvl.toNat]? = some x)
    (j : Int) (hlo : lvl * 64 ≤ j) (hhi : j < (lvl + 1) * 64) :
    bm[j.toNat]? = some (Z.testbit x (j - lvl * 64)) := by
  have hwords := (List.getElem?_eq_some_iff.mp hx).1
  rw [encode_prio_bitmap_length] at hwords
  have hj : j.toNat < bm.length := by omega
  let k := (j - lvl * 64).toNat
  have hk : k < 64 := by dsimp [k]; omega
  have hbit := encode_prio_bitmap_spec hx k
  rw [show (k : Int) = j - lvl * 64 by dsimp [k]; omega,
      show 64 * lvl.toNat + k = j.toNat by dsimp [k]; omega,
      List.getElem?_eq_getElem hj] at hbit
  simpa [hk, List.getElem?_eq_getElem hj] using congrArg some hbit.symm

/-- Every priority in a word preceding the current loop index is unset. -/
abbrev earlier_empty (bm : List Bool) (lvl : Int) : Prop :=
  ∀ j : Int, 0 ≤ j → j < lvl * 64 → bm[j.toNat]? = some false

theorem highest_pending_priority_not_in_element {bm : List Bool} {lvl x : Int}
    (hlen : bm.length = 256) (hl : 0 ≤ lvl) (hz : earlier_empty bm lvl)
    (hx : (encode_prio_bitmap bm)[lvl.toNat]? = some x)
    (hempty : Z_least_significant_one x = -1) : earlier_empty bm (lvl + 1) := by
  intro j hj hlt
  by_cases h : j < lvl * 64
  · exact hz _ hj h
  · have hx0 := (encode_prio_bitmap_bound hx).1
    have he : x = 0 := by
      by_cases he : x = 0
      · exact he
      have := Z_least_significant_one_lower_bound_pos x (by omega)
      omega
    rw [lookup_in_word hlen hl hx j (by omega) hlt, he, Z.testbit_zero_l]

theorem highest_pending_priority_found {bm : List Bool} {lvl x : Int}
    (hlen : bm.length = 256) (hl : 0 ≤ lvl) (hz : earlier_empty bm lvl)
    (hx : (encode_prio_bitmap bm)[lvl.toNat]? = some x)
    (hfound : Z_least_significant_one x ≠ -1) :
    find_highest_prio bm = lvl * 64 + Z_least_significant_one x := by
  have hx0 : 0 < x := by
    have := (encode_prio_bitmap_bound hx).1
    by_cases he : x = 0
    · subst x; exact (hfound rfl).elim
    omega
  let k := Z_least_significant_one x
  have hlo : 0 ≤ k := Z_least_significant_one_lower_bound_pos _ hx0
  have hhi : k < 64 := Z_least_significant_one_upper_bound _ _ (encode_prio_bitmap_bound hx)
  obtain ⟨hset, hbefore⟩ := Z_least_significant_one_is_least_significant_one _ hx0
  have hit := lookup_in_word hlen hl hx (lvl * 64 + k) (by omega) (by omega)
  rw [show lvl * 64 + k - lvl * 64 = k by omega, hset] at hit
  obtain ⟨hi, hval⟩ := List.getElem?_eq_some_iff.mp hit
  have hfirst : bm.findIdx? id = some (lvl * 64 + k).toNat := by
    apply List.findIdx?_eq_some_iff_getElem.mpr
    refine ⟨hi, hval, ?_⟩
    intro i hil
    have hfalse : bm[i]? = some false := by
      by_cases he : (i : Int) < lvl * 64
      · exact hz i (by omega) he
      · have h := lookup_in_word hlen hl hx i (by omega) (by omega)
        rw [hbefore _ ⟨by omega, by omega⟩] at h
        exact h
    simp [(List.getElem?_eq_some_iff.mp hfalse).2]
  change find_highest_prio bm = lvl * 64 + k
  simp [find_highest_prio, hfirst, Int.toNat_of_nonneg (show 0 ≤ lvl * 64 + k by omega)]

theorem highest_pending_priority_not_found {bm : List Bool} {lvl : Int}
    (hlen : bm.length = 256) (hl : 4 ≤ lvl) (hz : earlier_empty bm lvl) :
    find_highest_prio bm = -1 := by
  have hnone : bm.findIdx? id = none := by
    apply List.findIdx?_eq_none_iff.mpr
    intro b hb
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    exact (List.getElem?_eq_some_iff.mp (hz i (by omega) (by omega))).2
  simp [find_highest_prio, hnone]

end RefinedCExamples.examples.scheduler.src.fdsched.priority_proof
