/-
RefinedC/Caesium/builtins_specs.lean — the transcription of RefinedC `theories/caesium/builtins_specs.v` (upstream at 2e89846b,
BSD: docs/licenses/RefinedC-BSD.txt); each item's status is recorded in
RefinedC/Caesium/CORRESPONDENCE.md. Coq's `positive` is iris-lean's `Pos` and `Z.pos` the dictionary's counterpart, so the three
positive-digit lemmas are stated as upstream states them (`Z.pos xH`, `Z.pos (p~0)`, `Z.pos (p~1)`).
-/
import RefinedC.Caesium.base
import RefinedC.Caesium.int_type
set_option autoImplicit false

namespace RefinedC.Caesium

/-! * least significant 1-bit -/

def is_least_significant_one (k n : Int) : Prop :=
  Z.testbit n k = true ∧ ∀ i, 0 ≤ i ∧ i < k → Z.testbit n i = false

def Z_least_significant_one (n : Int) : Int :=
  if decide (n = 0) then -1 else Z.log2 (Z.land n (-n))

/-- Proof tooling (not an item): `Z.land n (- n)` is `2 ^ k` when `k` is the least significant one of `n` (the bit
argument of `Z_least_significant_one_sound`'s `bitblast`). -/
private theorem Z.land_neg_eq_pow_two (n k : Int) (hk : 0 ≤ k) (hbit : Z.testbit n k = true)
    (hlow : ∀ i, 0 ≤ i ∧ i < k → Z.testbit n i = false) : Z.land n (-n) = Z.pow 2 k := by
  apply Z.testbit_ext; intro i hi
  rw [Z.testbit_land, Z.testbit_pow_two _ _ hk]
  rcases Int.lt_trichotomy i k with hik | rfl | hik
  · rw [hlow i ⟨hi, hik⟩, Bool.false_and, decide_eq_false (by omega)]
  · rw [Z.testbit_neg_of_low_clear _ _ hk (fun j hj hjk => hlow j ⟨hj, hjk⟩), hbit, decide_eq_true rfl]; rfl
  · rw [Z.testbit_neg_of_low_set _ _ _ hk hik hbit, Bool.and_not_self, decide_eq_false (by omega)]

theorem Z_least_significant_one_sound (k n : Int) :
    0 ≤ k →
    is_least_significant_one k n →
    Z_least_significant_one n = k := by
  intro hk ⟨hbit, hlow⟩
  have hn : ¬ n = 0 := by
    intro h; subst h; rw [Z.testbit_zero_l] at hbit; exact Bool.noConfusion hbit
  unfold Z_least_significant_one
  simp only [hn, decide_false, Bool.false_eq_true, ↓reduceIte]
  rw [Z.land_neg_eq_pow_two n k hk hbit hlow, Z.log2_pow_two _ hk]

theorem Z_least_significant_one_lower_bound_pos (n : Int) :
    0 < n →
    0 ≤ Z_least_significant_one n := by
  intro h
  unfold Z_least_significant_one Z.log2
  have hn : ¬ n = 0 := by omega
  simp only [hn, decide_false, Bool.false_eq_true, ↓reduceIte]
  split <;> simp

theorem Z_least_significant_one_lower_bound (n : Int) :
    -1 ≤ Z_least_significant_one n := by
  unfold Z_least_significant_one
  split
  · exact Int.le_refl _
  · unfold Z.log2; split <;> simp

/-- Proof tooling (not an item): a nonzero natural number has a least significant one (Coq's induction on
`positive`, here strong induction on `Nat`). -/
private theorem exists_least_testBit (m : Nat) (hm : m ≠ 0) :
    ∃ k, m.testBit k = true ∧ ∀ j, j < k → m.testBit j = false := by
  induction m using Nat.strongRecOn with
  | _ m ih =>
    rcases Nat.mod_two_eq_zero_or_one m with h | h
    · obtain ⟨k, hk, hlow⟩ := ih (m / 2) (by omega) (by omega)
      refine ⟨k + 1, ?_, ?_⟩
      · rw [Nat.testBit_add_one]; exact hk
      · intro j hj
        cases j with
        | zero => rw [Nat.testBit_zero]; exact decide_eq_false (by omega)
        | succ j => rw [Nat.testBit_add_one]; exact hlow j (by omega)
    · exact ⟨0, by rw [Nat.testBit_zero]; exact decide_eq_true h, fun j hj => by omega⟩

/-- Proof tooling (not an item): a positive integer has a least significant one. -/
private theorem exists_is_least_significant_one (n : Int) (hn : 0 < n) :
    ∃ k, 0 ≤ k ∧ is_least_significant_one k n := by
  obtain ⟨m, rfl⟩ : ∃ m : Nat, n = m := ⟨n.toNat, (Int.toNat_of_nonneg (Int.le_of_lt hn)).symm⟩
  obtain ⟨k, hk, hlow⟩ := exists_least_testBit m (by omega)
  refine ⟨k, Int.natCast_nonneg k, ?_, ?_⟩
  · rw [Z.testbit_natCast _ _ (Int.natCast_nonneg k), Int.toNat_natCast]; exact hk
  · intro i ⟨hi, hik⟩
    rw [Z.testbit_natCast _ _ hi]; exact hlow i.toNat (by omega)

theorem Z_land_neg_pos (n : Int) :
    0 < n →
    0 < Z.land n (- n) := by
  intro hn
  obtain ⟨k, hk, hbit, hlow⟩ := exists_is_least_significant_one n hn
  rw [Z.land_neg_eq_pow_two n k hk hbit hlow]
  exact Z.pow_two_pos k hk

theorem Z_least_significant_one_xH :
    Z_least_significant_one (Z.pos Pos.xH) = 0 := by decide +kernel

/-- Proof tooling (not an item): the integer forms of the positive cases — `0 < Z.pos p`, `Z.pos (p~0) = 2 * Z.pos p`,
`Z.pos (p~1) = 2 * Z.pos p + 1` — and the two lemmas over `Int` that `Z_least_significant_one_xO`/`_xI` reduce to. -/
private theorem Z.pos_pos (p : Pos) : 0 < Z.pos p := by
  have := Pos.Pos_toNat_pos p; unfold Z.pos; omega
private theorem Z.pos_xO (p : Pos) : Z.pos (p~0) = 2 * Z.pos p := by
  show ((2 * p.toNat : Nat) : Int) = 2 * (p.toNat : Int); omega
private theorem Z.pos_xI (p : Pos) : Z.pos (p~1) = 2 * Z.pos p + 1 := by
  show ((2 * p.toNat + 1 : Nat) : Int) = 2 * (p.toNat : Int) + 1; omega
private theorem Z_least_significant_one_two_mul (p : Int) :
    0 < p →
    Z_least_significant_one (2 * p) = Z_least_significant_one p + 1 := by
  intro hp
  unfold Z_least_significant_one
  have h1 : ¬ 2 * p = 0 := by omega
  have h2 : ¬ p = 0 := by omega
  simp only [h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte]
  have : Z.land (2 * p) (-(2 * p)) = 2 * Z.land p (-p) := by
    apply Z.testbit_ext; intro i _
    rw [Z.testbit_land, Z.testbit_two_mul, show -(2 * p) = 2 * -p by omega, Z.testbit_two_mul,
      Z.testbit_two_mul, Z.testbit_land]
    by_cases h : i < 1
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, Bool.false_and]
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]
  rw [this, Z.log2_two_mul _ (Z_land_neg_pos p hp)]
private theorem Z_least_significant_one_two_mul_add_one (p : Int) :
    0 < p →
    Z_least_significant_one (2 * p + 1) = 0 := by
  intro _
  apply Z_least_significant_one_sound 0 _ (Int.le_refl 0)
  refine ⟨?_, fun i hi => by omega⟩
  rw [Z.testbit_zero_r]; exact decide_eq_true (by omega)

theorem Z_least_significant_one_xO (p : Pos) :
    Z_least_significant_one (Z.pos (p~0)) = Z_least_significant_one (Z.pos p) + 1 := by
  rw [Z.pos_xO]; exact Z_least_significant_one_two_mul _ (Z.pos_pos p)

theorem Z_least_significant_one_xI (p : Pos) :
    Z_least_significant_one (Z.pos (p~1)) = 0 := by
  rw [Z.pos_xI]; exact Z_least_significant_one_two_mul_add_one _ (Z.pos_pos p)

theorem Z_least_significant_one_is_least_significant_one (n : Int) :
    0 < n →
    is_least_significant_one (Z_least_significant_one n) n := by
  intro hn
  obtain ⟨k, hk, h⟩ := exists_is_least_significant_one n hn
  rw [Z_least_significant_one_sound k n hk h]; exact h

theorem Z_least_significant_one_upper_bound (n m : Int) :
    0 ≤ n ∧ n < Z.pow 2 m →
    Z_least_significant_one n < m := by
  intro ⟨hn, hnm⟩
  have hm : 0 ≤ m := by
    rcases Int.lt_or_le m 0 with h | h
    · unfold Z.pow at hnm; rw [ite_eq_left h] at hnm; omega
    · exact h
  rcases Int.lt_or_le 0 n with hpos | hz
  · obtain ⟨hbit, _⟩ := Z_least_significant_one_is_least_significant_one n hpos
    rcases Int.lt_or_le (Z_least_significant_one n) m with h | h
    · exact h
    · rw [Z.testbit_eq_false_of_lt_pow_two _ hn hnm h] at hbit; exact Bool.noConfusion hbit
  · have : n = 0 := by omega
    subst this
    unfold Z_least_significant_one
    simp only [decide_true, ↓reduceIte]
    omega

end RefinedC.Caesium
