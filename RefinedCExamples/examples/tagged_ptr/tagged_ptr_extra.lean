import RefinedC.Typing
/-!
The side file the Lean-annotated copy `RefinedCExamples/examples/tagged_ptr.c` imports for its proofs
(`//@rc::import tagged_ptr_extra from RefinedCExamples.examples.tagged_ptr (for proofs only)`): upstream's
`examples/proofs/tagged_ptr/tagged_ptr_extra.v` (RefinedC 2e89846b, BSD: docs/licenses/RefinedC-BSD.txt) transcribed into
Lean by hand — the three lemmas over the dictionary's counterparts (`Z.land`,
`Z.lor`, `≪`, `Z_lunot`, stdpp's `` a `mod` b `` the dictionary's `Z.modulo a b`, `0 ≤ a < b` as `0 ≤ a ∧ a < b`), the proofs
Lean's (a proof of the identical statement is not mirrored): upstream's bit-by-bit arguments (`Z.bits_inj_iff'`,
`Z.add_nocarry_lxor`) become `testbit_ext` over the port's `testbit_*` lemmas, the no-carry addition lifted from core's
`Nat.testBit_two_pow_mul_add` by the helper `testbit_add_of_low_clear` below (proof tooling of this file, not an item of the
upstream's).
-/

-- L-namespace: a side file declares in the namespace of its module path, as the printed modules do
namespace RefinedCExamples.examples.tagged_ptr.tagged_ptr_extra
open RefinedC.Caesium

/-- Proof tooling: `1 ≪ n` is `2 ^ n.toNat` for `0 ≤ n`. -/
private theorem one_shiftl (n : Int) (hn : 0 ≤ n) : (1 : Int) ≪ n = 2 ^ n.toNat := by
  rw [Z.shiftl_eq_mul_pow _ _ hn, Int.one_mul]

/-- Proof tooling: the bits of `a + c` when the low `n` bits of `a` are clear and `c < 2 ^ n` — no carry, so the bits are
those of `a` and of `c` together (core's `Nat.testBit_two_pow_mul_add`, lifted to `Int` through `testbit_natCast`). -/
private theorem testbit_add_of_low_clear (a c n : Int) (ha : 0 ≤ a) (ham : a % 2 ^ n.toNat = 0)
    (hc : 0 ≤ c ∧ c < 2 ^ n.toNat) (i : Int) (hi : 0 ≤ i) :
    Z.testbit (a + c) i = (Z.testbit a i || Z.testbit c i) := by
  obtain ⟨m, hm⟩ : (2 : Int) ^ n.toNat ∣ a := Int.dvd_of_emod_eq_zero ham
  have hm0 : 0 ≤ m := by
    have hp : (0 : Int) < 2 ^ n.toNat := Int.pow_pos (by decide)
    refine Int.le_of_mul_le_mul_left (a := 2 ^ n.toNat) ?_ hp
    rw [Int.mul_zero, ← hm]; exact ha
  obtain ⟨m', rfl⟩ : ∃ m' : Nat, m = m' := ⟨m.toNat, (Int.toNat_of_nonneg hm0).symm⟩
  obtain ⟨c', rfl⟩ : ∃ c' : Nat, c = c' := ⟨c.toNat, (Int.toNat_of_nonneg hc.1).symm⟩
  subst hm
  have hc' : c' < 2 ^ n.toNat := by
    have := hc.2
    rw [← Z.natCast_two_pow] at this
    exact Int.ofNat_lt.mp this
  have e1 : (2 : Int) ^ n.toNat * (m' : Int) + (c' : Int) = ((2 ^ n.toNat * m' + c' : Nat) : Int) := by
    rw [Int.natCast_add, Int.natCast_mul, Z.natCast_two_pow]
  have e2 : (2 : Int) ^ n.toNat * (m' : Int) = ((2 ^ n.toNat * m' : Nat) : Int) := by
    rw [Int.natCast_mul, Z.natCast_two_pow]
  rw [e1, e2, Z.testbit_natCast _ _ hi, Z.testbit_natCast _ _ hi, Z.testbit_natCast _ _ hi,
    Nat.testBit_two_pow_mul_add _ hc']
  have e3 : (2 ^ n.toNat * m').testBit i.toNat = if i.toNat < n.toNat then false else m'.testBit (i.toNat - n.toNat) := by
    rw [← Nat.add_zero (2 ^ n.toNat * m'), Nat.testBit_two_pow_mul_add _ (Nat.two_pow_pos _), Nat.zero_testBit]
  rw [e3]
  by_cases hlt : i.toNat < n.toNat
  · simp [hlt]
  · simp [hlt, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hc' (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hlt)))]

theorem Z_land_add_l (a b n : Int) :
    0 ≤ n → Z.modulo a (1 ≪ n) = 0 → 0 ≤ b ∧ b < 1 ≪ n → Z.land (a + b) (1 ≪ n - 1) = b := by
  intro hn ha hb
  rw [one_shiftl _ hn] at ha hb ⊢
  rw [← Z.ones_eq_pow_sub_one _ hn, Z.land_ones _ _ hn]
  have hp : (0 : Int) ≤ 2 ^ n.toNat := Int.le_of_lt (Int.pow_pos (by decide))
  rw [Z.modulo, Int.fmod_eq_emod_of_nonneg _ hp] at ha
  rw [Int.add_emod, ha, Int.zero_add, Int.emod_emod, Int.emod_eq_of_lt hb.1 hb.2]

theorem Z_land_add_lunot (bits a b n : Int) :
    0 ≤ n ∧ n ≤ bits → 0 ≤ a ∧ a < 1 ≪ bits → Z.modulo a (1 ≪ n) = 0 → 0 ≤ b ∧ b < 1 ≪ n →
    Z.land (a + b) (Z_lunot bits (1 ≪ n - 1)) = a := by
  intro hn ha ham hb
  have hbits : 0 ≤ bits := by omega
  rw [one_shiftl _ hn.1] at ham hb ⊢
  rw [one_shiftl _ hbits] at ha
  have hpn : (0 : Int) ≤ 2 ^ n.toNat := Int.le_of_lt (Int.pow_pos (by decide))
  have hpb : (0 : Int) ≤ 2 ^ bits.toNat := Int.le_of_lt (Int.pow_pos (by decide))
  rw [Z.modulo, Int.fmod_eq_emod_of_nonneg _ hpn] at ham
  rw [← Z.ones_eq_pow_sub_one _ hn.1]
  -- `Z_lunot bits (ones n)` is `land (lnot (ones n)) (ones bits)`
  have hlunot : Z_lunot bits (Z.ones n) = Z.land (Z.lnot (Z.ones n)) (Z.ones bits) := by
    rw [Z_lunot, Z.modulo, Z.pow_two_eq _ hbits, Int.fmod_eq_emod_of_nonneg _ hpb, Z.land_ones _ _ hbits]
  rw [hlunot]
  apply Z.testbit_ext
  intro i hi
  rw [Z.testbit_land, Z.testbit_land, Z.testbit_lnot _ _ hi, Z.testbit_ones _ _ hn.1 , Z.testbit_ones _ _ hbits,
    testbit_add_of_low_clear a b n ha.1 ham hb i hi]
  have hlow : ∀ j, 0 ≤ j → j < n → Z.testbit a j = false := (Z.emod_pow_two_eq_zero_iff a n hn.1).mp ham
  by_cases hin : i < n
  · simp [hlow i hi hin, hi, hin]
  · by_cases hib : i < bits
    · have hbi : Z.testbit b i = false :=
        Z.testbit_eq_false_of_lt_pow_two (k := n) i hb.1 (by rw [Z.pow_two_eq _ hn.1]; exact hb.2) (Int.not_lt.mp hin)
      simp [hbi, hi, hin, hib]
    · have hai : Z.testbit a i = false :=
        Z.testbit_eq_false_of_lt_pow_two (k := bits) i ha.1 (by rw [Z.pow_two_eq _ hbits]; exact ha.2) (Int.not_lt.mp hib)
      simp [hai, hi, hin, hib]

theorem Z_lor_land_not (bits a b c n : Int) :
    0 ≤ n ∧ n ≤ bits → 0 ≤ a ∧ a < 1 ≪ bits → Z.modulo a (1 ≪ n) = 0 → 0 ≤ b ∧ b < 1 ≪ n → 0 ≤ c ∧ c < 1 ≪ n →
    Z.lor (Z.land (a + b) (Z_lunot bits (1 ≪ n - 1))) c = a + c := by
  intro hn ha ham hb hc
  rw [Z_land_add_lunot bits a b n hn ha ham hb]
  have ham' := ham
  rw [one_shiftl _ hn.1] at ham' hc
  have hpn : (0 : Int) ≤ 2 ^ n.toNat := Int.le_of_lt (Int.pow_pos (by decide))
  rw [Z.modulo, Int.fmod_eq_emod_of_nonneg _ hpn] at ham'
  apply Z.testbit_ext
  intro i hi
  rw [Z.testbit_lor, testbit_add_of_low_clear a c n ha.1 ham' hc i hi]

end RefinedCExamples.examples.tagged_ptr.tagged_ptr_extra
