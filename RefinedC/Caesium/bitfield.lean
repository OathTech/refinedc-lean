/-
RefinedC/Caesium/bitfield.lean — the transcription of RefinedC `theories/caesium/bitfield.v` (upstream at 2e89846b, BSD:
docs/licenses/RefinedC-BSD.txt); each item's status is recorded in
RefinedC/Caesium/CORRESPONDENCE.md.

The Lithium-dependent tail of `bitfield.v` (lines 285–371: the Ltac `normalize_bitfield`, the `iProp` definition
`normalize_bitfield` with `li_normalize_bitfield_tac` and its `Hint Extern`, `simpl_and_normalize_bitfield`, and the `SimplAnd`/`SimplBoth`/`SimplAndUnsafe` instances
`bf_range_empty_nil_inst`, `bf_range_empty_cons_inst`, `bf_cons_singleton_z`, `bf_cons_singleton_z_sym`,
`bf_cons_singleton_nz_1`, `bf_cons_singleton_nz_2`, `bf_cons_eq`) is the recorded SPLIT:
it belongs with the Lithium/Iris side, not to this Iris-free package. The tail's two Lithium-free items
(`normalize_bitfield_eq`, `NormalizeBitfield`) are transcribed in place. `Create HintDb bitfield_rewrite` and its
`Hint Rewrite` entries are the simp set `bitfield_rewrite` (a tactic macro at the end of this module; the policy for
`Hint Extern`/rewrite databases — a `register_simp_attr` would need `import Lean`, which the package does not take).
`Global Opaque bf_nil bf_cons bf_mask_cons bf_slice bf_update` governs Coq's conversion and `simpl`; Lean's only
per-definition opacity is `opaque`/`@[irreducible]`, neither of which these definitions need — not reproduced (P-7; proofs
may differ). `Global Hint Extern 10 (NormalizeBitfield _ _) => normalize_bitfield` (line 316, Lithium-free, Ltac-bodied)
is a tactic-running hint with no counterpart (P-4/P-8).
-/
import RefinedC.Caesium.base
import RefinedC.Caesium.int_type
import RefinedC.Caesium.builtins_specs
set_option autoImplicit false

namespace RefinedC.Caesium

/-! raw bit vector constructors -/

def bf_nil : Int := 0

def bf_cons (a _k x : Int) (l : Int) :=
  Z.lor (x ≪ a) l

def bf_mask_cons (a k : Int) (l : Int) : Int :=
  Z.lor (Z.ones k ≪ a) l

def bf_slice (a k : Int) (bv : Int) : Int :=
  Z.land (bv ≫ a) (Z.ones k)

def bf_update (a k x : Int) (bv : Int) : Int :=
  Z.lor (Z.land bv (Z.lnot (Z.ones k ≪ a))) (x ≪ a)

/-! Proof tooling (not items): the facts about the counterparts these lemmas rest on (iris-lean's `Iris.Std.BitOp` facts and
`base.lean`'s, under the names the proofs below use). -/
private theorem Z.lor_zero_r (a : Int) : Z.lor a 0 = a := FromMathlib.Int.lor_zero a
private theorem Z.lor_zero_l (a : Int) : Z.lor 0 a = a := FromMathlib.Int.zero_lor a
private theorem Z.land_zero_r (a : Int) : Z.land a 0 = 0 := FromMathlib.Int.land_zero a
private theorem Z.land_zero_l (a : Int) : Z.land 0 a = 0 := FromMathlib.Int.zero_land a
private theorem Z.shiftl_nonneg (x a : Int) (ha : 0 ≤ a) : x ≪ a = x * 2 ^ a.toNat := Z.shiftl_eq_mul_pow x a ha
private theorem Z.shiftl_zero_l (a : Int) : (0 : Int) ≪ a = 0 := by
  cases a with
  | ofNat k =>
    show ((FromMathlib.Nat.shiftLeft' false 0 k : Nat) : Int) = 0
    rw [FromMathlib.Nat.shiftLeft'_false, Nat.zero_shiftLeft]; rfl
  | negSucc k =>
    show ((0 >>> (k + 1) : Nat) : Int) = 0
    rw [Nat.zero_shiftRight]; rfl
private theorem Z.shiftr_zero_l (a : Int) : (0 : Int) ≫ a = 0 := Z.shiftl_zero_l (-a)
private theorem Z.ones_eq (k : Int) (hk : 0 ≤ k) : Z.ones k = 2 ^ k.toNat - 1 := Z.ones_eq_pow_sub_one k hk
private theorem Z.two_pow_pos (n : Nat) : (0 : Int) < 2 ^ n := by
  exact_mod_cast Nat.two_pow_pos n

/-! singleton list -/

theorem bf_shr_singleton (a k x : Int) :
    0 ≤ a → (bf_cons a k x bf_nil) ≫ a = x := by
  intro ha
  apply Z.testbit_ext; intro i hi
  rw [bf_cons, bf_nil, Z.lor_zero_r, Z.testbit_shiftr _ _ _ ha hi, Z.testbit_shiftl _ _ _ ha,
    ite_eq_right (by omega), Int.add_sub_cancel]

theorem bf_cons_singleton_z_iff (a k x : Int) :
    0 ≤ a →
    (bf_cons a k x bf_nil = 0 ↔ x = 0) := by
  intro ha
  rw [bf_cons, bf_nil, Z.lor_zero_r, Z.shiftl_nonneg _ _ ha]
  have := Z.two_pow_pos a.toNat
  constructor
  · intro h; rcases Int.mul_eq_zero.mp h with h | h <;> omega
  · intro h; rw [h, Int.zero_mul]

theorem bf_cons_singleton_nz_iff (a k x : Int) :
    0 ≤ a →
    (bf_cons a k x bf_nil ≠ 0 ↔ x ≠ 0) := by
  intro ha; exact not_congr (bf_cons_singleton_z_iff a k x ha)

theorem bf_cons_bool_singleton_false_iff (a : Int) (b : Bool) :
    0 ≤ a →
    (bf_cons a 1 (bool_to_Z b) bf_nil = 0 ↔ b = false) := by
  intro ha
  rw [bf_cons_singleton_z_iff _ _ _ ha]
  cases b <;> simp [bool_to_Z]

theorem bf_cons_bool_singleton_true_iff (a : Int) (b : Bool) :
    0 ≤ a →
    (bf_cons a 1 (bool_to_Z b) bf_nil ≠ 0 ↔ b = true) := by
  intro ha
  rw [bf_cons_singleton_nz_iff _ _ _ ha]
  cases b <;> simp [bool_to_Z]

theorem bf_mask_cons_singleton (a k : Int) :
    bf_mask_cons a k bf_nil = (Z.ones k) ≪ a := by
  rw [bf_mask_cons, bf_nil, Z.lor_zero_r]

theorem bf_mask_cons_singleton_nonempty (a k : Int) :
    0 ≤ a → 0 < k → bf_mask_cons a k bf_nil > 0 := by
  intro ha hk
  rw [bf_mask_cons_singleton, Z.ones_eq _ (Int.le_of_lt hk), Z.shiftl_nonneg _ _ ha]
  have h1 := Z.two_pow_pos a.toNat
  have h2 : (2 : Int) ^ 1 ≤ 2 ^ k.toNat := by
    have : 1 ≤ k.toNat := by omega
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) this
  have h3 : (2 : Int) ^ 1 = 2 := by decide
  have := Int.mul_pos (by omega : (0 : Int) < 2 ^ k.toNat - 1) h1
  omega

/-! Rewriting rules -/

theorem bf_land_nil (bv : Int) :
    Z.land bv bf_nil = bf_nil := by
  rw [bf_nil, Z.land_zero_r]

theorem bf_land_mask_cons (bv a k l : Int) :
    0 ≤ a → 0 ≤ k →
    Z.land bv (bf_mask_cons a k l) = bf_cons a k (bf_slice a k bv) (Z.land bv l) := by
  intro ha hk
  apply Z.testbit_ext; intro i hi
  rw [bf_mask_cons, bf_cons, bf_slice, Z.testbit_land, Z.testbit_lor, Z.testbit_lor, Z.testbit_land,
    Z.testbit_shiftl _ _ _ ha, Z.testbit_shiftl _ _ _ ha]
  by_cases hc : i < a
  · rw [ite_eq_left hc, ite_eq_left hc, Bool.false_or, Bool.false_or]
  · rw [ite_eq_right hc, ite_eq_right hc, Z.testbit_land, Z.testbit_shiftr _ _ _ ha (by omega), Int.sub_add_cancel,
      Z.testbit_ones _ _ hk, Bool.and_or_distrib_left]

theorem bf_land_mask_flip (bv a k N : Int) :
    0 ≤ a → 0 ≤ k → a + k ≤ N →
    0 ≤ bv ∧ bv < Z.pow 2 N →
    Z.land bv (Z_lunot N (bf_mask_cons a k bf_nil)) = bf_update a k 0 bv := by
  intro ha hk hN ⟨hbv0, hbv⟩
  have hN0 : 0 ≤ N := by omega
  apply Z.testbit_ext; intro i hi
  rw [Z_lunot, bf_mask_cons, bf_nil, bf_update, Z.lor_zero_r, Z.shiftl_zero_l, Z.lor_zero_r,
    Z.modulo, Z.pow_two_eq _ hN0, Int.fmod_eq_emod_of_nonneg _ (Int.le_of_lt (Int.pow_pos (by decide))),
    ← Z.land_ones _ _ hN0, Z.testbit_land, Z.testbit_land, Z.testbit_land, Z.testbit_lnot _ _ hi,
    Z.testbit_ones _ _ hN0]
  rcases Int.lt_or_le i N with h | h
  · rw [decide_eq_true ⟨hi, h⟩, Bool.and_true]
  · rw [Z.testbit_eq_false_of_lt_pow_two _ hbv0 hbv h, Bool.false_and, Bool.false_and]

theorem bf_lor_nil_l (bv : Int) :
    Z.lor bf_nil bv = bv := by
  rw [bf_nil, Z.lor_zero_l]

theorem bf_lor_nil_r (bv : Int) :
    Z.lor bv bf_nil = bv := by
  rw [bf_nil, Z.lor_zero_r]

theorem bf_lor_update (a k x x' dl1 dl2 : Int) :
    0 ≤ a → 0 ≤ k →
    x = 0 →
    Z.lor (bf_cons a k x dl1) (bf_cons a k x' dl2) = bf_cons a k x' (Z.lor dl1 dl2) := by
  intro _ _ hx; subst hx
  rw [bf_cons, bf_cons, bf_cons, Z.shiftl_zero_l, Z.lor_zero_l, Z.lor_left_comm]

theorem bf_lor_update_ne (a1 k1 x1 a2 k2 x2 dl1 dl2 : Int) :
    0 ≤ a1 → 0 ≤ k1 → 0 ≤ a2 → 0 ≤ k2 →
    (a1 + k1 ≤ a2 ∨ a2 + k2 ≤ a1) →
    Z.lor (bf_cons a1 k1 x1 dl1) (bf_cons a2 k2 x2 dl2) = bf_cons a1 k1 x1 (Z.lor dl1 (bf_cons a2 k2 x2 dl2)) := by
  intro _ _ _ _ _
  rw [bf_cons, bf_cons, bf_cons, ← Z.lor_assoc]

theorem bf_lor_mask_cons_l (a k x dl1 dl2 : Int) :
    0 ≤ a → 0 ≤ k →
    x = 0 →
    Z.lor (bf_mask_cons a k dl1) (bf_cons a k x dl2) = bf_cons a k (Z.ones k) (Z.lor dl1 dl2) := by
  intro _ _ hx; subst hx
  rw [bf_cons, bf_mask_cons, bf_cons, Z.shiftl_zero_l, Z.lor_zero_l, ← Z.lor_assoc]

theorem bf_lor_mask_cons_ne_l (a1 k1 x1 a2 k2 dl1 ml : Int) :
    0 ≤ a1 → 0 ≤ k1 → 0 ≤ a2 → 0 ≤ k2 →
    (a1 + k1 ≤ a2 ∨ a2 + k2 ≤ a1) →
    Z.lor (bf_mask_cons a1 k1 ml) (bf_cons a2 k2 x1 dl1) = bf_cons a2 k2 x1 (Z.lor dl1 (bf_mask_cons a1 k1 ml)) := by
  intro _ _ _ _ _
  rw [bf_cons, bf_mask_cons, bf_cons, Z.lor_comm, ← Z.lor_assoc]

theorem bf_lor_mask_cons_r (a k x dl1 dl2 : Int) :
    0 ≤ a → 0 ≤ k →
    x = 0 →
    Z.lor (bf_cons a k x dl1) (bf_mask_cons a k dl2) = bf_cons a k (Z.ones k) (Z.lor dl1 dl2) := by
  intro _ _ hx; subst hx
  rw [bf_cons, bf_mask_cons, bf_cons, Z.shiftl_zero_l, Z.lor_zero_l, Z.lor_left_comm]

theorem bf_lor_mask_cons (a1 k1 dl1 a2 k2 dl2 : Int) :
    0 ≤ a1 → 0 ≤ k1 → 0 ≤ a2 → 0 ≤ k2 →
    (a1 + k1 ≤ a2 ∨ a2 + k2 ≤ a1) →
    Z.lor (bf_mask_cons a1 k1 dl1) (bf_mask_cons a2 k2 dl2) = bf_mask_cons a1 k1 (Z.lor dl1 (bf_mask_cons a2 k2 dl2)) := by
  intro _ _ _ _ _
  rw [bf_mask_cons, bf_mask_cons, bf_mask_cons, ← Z.lor_assoc]

theorem bf_lor_mask_cons_ne_r (a1 k1 x1 a2 k2 dl1 ml : Int) :
    0 ≤ a1 → 0 ≤ k1 → 0 ≤ a2 → 0 ≤ k2 →
    (a1 + k1 ≤ a2 ∨ a2 + k2 ≤ a1) →
    Z.lor (bf_cons a1 k1 x1 dl1) (bf_mask_cons a2 k2 ml) = bf_cons a1 k1 x1 (Z.lor dl1 (bf_mask_cons a2 k2 ml)) := by
  intro _ _ _ _ _
  rw [bf_cons, bf_mask_cons, bf_cons, ← Z.lor_assoc]

theorem bf_slice_nil (a k : Int) :
    bf_slice a k bf_nil = 0 := by
  rw [bf_slice, bf_nil, Z.shiftr_zero_l, Z.land_zero_l]

def bf_range_empty (a k bv : Int) : Prop :=
  ∀ i, a ≤ i ∧ i < a + k → Z.testbit bv i = false

theorem bf_range_empty_nil (a k : Int) :
    bf_range_empty a k bf_nil := by
  intro i _
  show Z.testbit (Int.ofNat 0) i = false
  unfold Z.testbit
  split <;> simp

theorem bf_range_empty_cons (a k x l a' k' : Int) :
    0 ≤ a → 0 ≤ k → 0 ≤ a' → 0 ≤ k' →
    0 ≤ x ∧ x < Z.pow 2 k →
    (a + k ≤ a' ∨ a' + k' ≤ a) →
    (bf_range_empty a' k' (bf_cons a k x l) ↔ bf_range_empty a' k' l) := by
  intro ha hk ha' hk' ⟨hx0, hx⟩ hor
  have key : ∀ i, a' ≤ i ∧ i < a' + k' → Z.testbit (bf_cons a k x l) i = Z.testbit l i := by
    intro i ⟨h1, h2⟩
    rw [bf_cons, Z.testbit_lor, Z.testbit_shiftl _ _ _ ha]
    split
    · rw [Bool.false_or]
    · rw [Z.testbit_eq_false_of_lt_pow_two _ hx0 hx (by omega), Bool.false_or]
  unfold bf_range_empty
  constructor
  · intro h i hi; rw [← key i hi]; exact h i hi
  · intro h i hi; rw [key i hi]; exact h i hi

theorem bf_slice_cons (a k x l : Int) :
    0 ≤ a → 0 ≤ k →
    0 ≤ x ∧ x < Z.pow 2 k →
    bf_range_empty a k l →
    bf_slice a k (bf_cons a k x l) = x := by
  intro ha hk ⟨hx0, hx⟩ hl
  apply Z.testbit_ext; intro i hi
  rw [bf_slice, bf_cons, Z.testbit_land, Z.testbit_shiftr _ _ _ ha hi, Z.testbit_lor,
    Z.testbit_shiftl _ _ _ ha, ite_eq_right (by omega), Int.add_sub_cancel, Z.testbit_ones _ _ hk]
  rcases Int.lt_or_le i k with h | h
  · rw [hl (i + a) ⟨by omega, by omega⟩, Bool.or_false, decide_eq_true ⟨hi, h⟩, Bool.and_true]
  · rw [Z.testbit_eq_false_of_lt_pow_two _ hx0 hx h, decide_eq_false (by omega), Bool.and_false]

theorem bf_slice_cons_ne (a k x a' k' l : Int) :
    0 ≤ a → 0 ≤ k → 0 ≤ a' → 0 ≤ k' →
    0 ≤ x ∧ x < Z.pow 2 k →
    (a + k ≤ a' ∨ a' + k' ≤ a) →
    bf_slice a' k' (bf_cons a k x l) = bf_slice a' k' l := by
  intro ha hk ha' hk' ⟨hx0, hx⟩ hor
  apply Z.testbit_ext; intro i hi
  rw [bf_slice, bf_slice, bf_cons, Z.testbit_land, Z.testbit_land, Z.testbit_shiftr _ _ _ ha' hi,
    Z.testbit_shiftr _ _ _ ha' hi, Z.testbit_lor, Z.testbit_shiftl _ _ _ ha, Z.testbit_ones _ _ hk']
  rcases Int.lt_or_le i k' with h | h
  · split
    · rw [Bool.false_or]
    · rw [Z.testbit_eq_false_of_lt_pow_two _ hx0 hx (by omega), Bool.false_or]
  · rw [decide_eq_false (by omega), Bool.and_false, Bool.and_false]

theorem bf_update_nil (a k x : Int) :
    bf_update a k x bf_nil = bf_cons a k x bf_nil := by
  rw [bf_update, bf_cons, bf_nil, Z.land_zero_l, Z.lor_zero_l, Z.lor_zero_r]

theorem bf_update_cons (a k x x' dl : Int) :
    0 ≤ a → 0 ≤ k →
    0 ≤ x ∧ x < Z.pow 2 k →
    bf_range_empty a k dl →
    bf_update a k x' (bf_cons a k x dl) = bf_cons a k x' dl := by
  intro ha hk ⟨hx0, hx⟩ hdl
  apply Z.testbit_ext; intro i hi
  rw [bf_update, bf_cons, bf_cons, Z.testbit_lor, Z.testbit_land, Z.testbit_lor, Z.testbit_lor,
    Z.testbit_lnot _ _ hi, Z.testbit_shiftl _ _ _ ha, Z.testbit_shiftl _ _ _ ha, Z.testbit_shiftl _ _ _ ha,
    Z.testbit_ones _ _ hk]
  by_cases hc : i < a
  · simp only [ite_eq_left hc, Bool.false_or, Bool.not_false, Bool.and_true, Bool.or_false]
  · simp only [ite_eq_right hc]
    rcases Int.lt_or_le i (a + k) with h | h
    · simp only [hdl i ⟨by omega, h⟩, decide_eq_true (show 0 ≤ i - a ∧ i - a < k by omega),
        Bool.or_false, Bool.not_true, Bool.and_false, Bool.false_or]
    · simp only [Z.testbit_eq_false_of_lt_pow_two _ hx0 hx (by omega : k ≤ i - a),
        decide_eq_false (by omega : ¬ (0 ≤ i - a ∧ i - a < k)), Bool.false_or, Bool.not_false, Bool.and_true]
      exact Bool.or_comm _ _

theorem bf_update_cons_ne (a k x a' k' x' dl : Int) :
    0 ≤ a → 0 ≤ k → 0 ≤ a' → 0 ≤ k' →
    0 ≤ x ∧ x < Z.pow 2 k →
    (a + k ≤ a' ∨ a' + k' ≤ a) →
    bf_update a' k' x' (bf_cons a k x dl) = bf_cons a k x (bf_update a' k' x' dl) := by
  intro ha hk ha' hk' ⟨hx0, hx⟩ hor
  apply Z.testbit_ext; intro i hi
  rw [bf_update, bf_update, bf_cons, bf_cons, Z.testbit_lor, Z.testbit_lor, Z.testbit_land, Z.testbit_lor,
    Z.testbit_lor, Z.testbit_land, Z.testbit_lnot _ _ hi, Z.testbit_shiftl _ _ _ ha,
    Z.testbit_shiftl _ _ _ ha', Z.testbit_shiftl _ _ _ ha', Z.testbit_ones _ _ hk']
  have hS : ((if i < a then false else Z.testbit x (i - a)) &&
      !(if i < a' then false else decide (0 ≤ i - a' ∧ i - a' < k'))) =
      (if i < a then false else Z.testbit x (i - a)) := by
    by_cases hc : i < a
    · rw [ite_eq_left hc, Bool.false_and]
    · rw [ite_eq_right hc]
      by_cases hc' : i < a'
      · rw [ite_eq_left hc', Bool.not_false, Bool.and_true]
      · rw [ite_eq_right hc']
        rcases Int.lt_or_le i (a' + k') with h | h
        · rw [Z.testbit_eq_false_of_lt_pow_two _ hx0 hx (by omega), Bool.false_and]
        · rw [decide_eq_false (by omega), Bool.not_false, Bool.and_true]
  rw [Bool.and_or_distrib_right, hS, Bool.or_assoc]

-- enable using normalize_bitfield in function call specifications
-- where one cannot use tactic_hint
-- TODO: figure out how to make the following unnecessary
def normalize_bitfield_eq (bv norm : Int) : Prop := bv = norm

/-- `norm` is a `semiOutParam`: upstream states no `Hint Mode`, and its `Hint Extern 10 (NormalizeBitfield _ _)`
computes `norm` from `bv` (`simpl_and_normalize_bitfield`'s premise is attempted with `norm'` a hole). -/
class NormalizeBitfield (bv : Int) (norm : semiOutParam Int) : Prop where
  normalize_bitfield_proof : bv = norm
export NormalizeBitfield (normalize_bitfield_proof)

/-! Linux macros for bits -/

theorem Z_shl_bound (a k x N : Int) :
    0 ≤ a → 0 ≤ k → a + k ≤ N →
    0 ≤ x ∧ x < Z.pow 2 a →
    x ≤ x ≪ k ∧ x ≪ k ≤ Z.pow 2 N - 1 := by
  intro ha hk hN ⟨hx0, hx⟩
  rw [Z.pow_two_eq _ ha] at hx
  rw [Z.shiftl_eq_mul_pow _ _ hk, Z.pow_two_eq _ (by omega)]
  have h1 := Z.one_le_two_pow k.toNat
  constructor
  · have := Int.mul_le_mul_of_nonneg_left h1 hx0
    rwa [Int.mul_one] at this
  · have h2 : x ≤ 2 ^ a.toNat - 1 := by omega
    have h3 := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt (Int.pow_pos (by decide)) : (0 : Int) ≤ 2 ^ k.toNat)
    rw [Int.sub_mul, Int.one_mul, ← Int.pow_add] at h3
    have h4 : (2 : Int) ^ (a.toNat + k.toNat) ≤ 2 ^ N.toNat := Z.two_pow_le_two_pow (by omega)
    omega

theorem Z_shiftl_1_range (i N : Int) :
    0 ≤ i ∧ i < N → 1 ≤ 1 ≪ i ∧ 1 ≪ i ≤ Z.pow 2 N - 1 := by
  intro ⟨hi, hN⟩
  exact Z_shl_bound 1 i 1 N (by decide) hi (by omega) ⟨by decide, by decide⟩

theorem bf_mask_bit (i : Int) :
    1 ≪ i = bf_mask_cons i 1 bf_nil := by
  rw [bf_mask_cons_singleton, show Z.ones 1 = 1 by decide]

theorem bf_mask_high (N k : Int) :
    0 ≤ k ∧ k ≤ N → Z.pow 2 N - 1 - 1 ≪ k + 1 = bf_mask_cons k (N - k) bf_nil := by
  intro ⟨hk, hN⟩
  rw [bf_mask_cons_singleton, Z.ones_eq_pow_sub_one _ (by omega), Z.shiftl_eq_mul_pow _ _ hk,
    Z.shiftl_eq_mul_pow _ _ hk, Z.pow_two_eq _ (by omega), Int.one_mul, Int.sub_mul, Int.one_mul,
    ← Int.pow_add, show (N - k).toNat + k.toNat = N.toNat by omega]
  omega

theorem bf_mask_gen (h l N : Int) :
    0 ≤ l → l < h ∧ h < N →
    Z.land (Z.pow 2 N - 1 - 1 ≪ l + 1) ((Z.pow 2 N - 1) ≫ (N - 1 - h)) = bf_mask_cons l (h - l + 1) bf_nil := by
  intro hl ⟨hlh, hhN⟩
  rw [bf_mask_high N l ⟨hl, by omega⟩, bf_mask_cons_singleton, bf_mask_cons_singleton,
    show Z.pow 2 N - 1 = Z.ones N by rw [Z.ones_eq_pow_sub_one _ (by omega), Z.pow_two_eq _ (by omega)]]
  apply Z.testbit_ext; intro i hi
  rw [Z.testbit_land, Z.testbit_shiftl _ _ _ hl, Z.testbit_shiftl _ _ _ hl,
    Z.testbit_shiftr _ _ _ (by omega) hi, Z.testbit_ones (N - l) _ (by omega), Z.testbit_ones N _ (by omega),
    Z.testbit_ones (h - l + 1) _ (by omega)]
  by_cases hc : i < l
  · rw [ite_eq_left hc, ite_eq_left hc, Bool.false_and]
  · rw [ite_eq_right hc, ite_eq_right hc, ← Bool.decide_and, decide_eq_decide]; omega

theorem Z_least_significant_one_nonempty_mask (a k : Int) :
    0 ≤ a → 0 < k →
    Z_least_significant_one (bf_mask_cons a k bf_nil) = a := by
  intro ha hk
  apply Z_least_significant_one_sound a _ ha
  rw [bf_mask_cons_singleton]
  constructor
  · rw [Z.testbit_shiftl _ _ _ ha, ite_eq_right (Int.lt_irrefl a), Int.sub_self, Z.testbit_ones _ _ (Int.le_of_lt hk)]
    exact decide_eq_true ⟨Int.le_refl 0, hk⟩
  · intro i ⟨_, hia⟩
    rw [Z.testbit_shiftl _ _ _ ha, ite_eq_left hia]

theorem bf_slice_shl (a k x : Int) :
    0 ≤ a → 0 < k →
    0 ≤ x ∧ x < Z.pow 2 k →
    bf_slice a k (x ≪ a) = x := by
  intro ha hk ⟨hx0, hx⟩
  apply Z.testbit_ext; intro i hi
  rw [bf_slice, Z.testbit_land, Z.testbit_shiftr _ _ _ ha hi, Z.testbit_shiftl _ _ _ ha, ite_eq_right (by omega),
    Int.add_sub_cancel, Z.testbit_ones _ _ (Int.le_of_lt hk)]
  rcases Int.lt_or_le i k with h | h
  · rw [decide_eq_true ⟨hi, h⟩, Bool.and_true]
  · rw [Z.testbit_eq_false_of_lt_pow_two _ hx0 hx h, Bool.false_and]

/-- Coq `Create HintDb bitfield_rewrite discriminated` with its `#[export] Hint Rewrite … : bitfield_rewrite` entries
(`bitfield.v:260–282`), as a simp set, in the order of the entries; the `using lia`/`using can_solve` entries are the
conditional rewrites (their side conditions are discharged by `simp` where it can). -/
scoped macro "bitfield_rewrite" : tactic =>
  `(tactic| simp only [bf_land_nil, bf_land_mask_cons, bf_land_mask_flip,
      bf_lor_nil_l, bf_lor_nil_r, bf_lor_update, bf_lor_update_ne, bf_lor_mask_cons_l, bf_lor_mask_cons_ne_l,
      bf_lor_mask_cons_r, bf_lor_mask_cons_ne_r, bf_lor_mask_cons,
      bf_slice_nil, bf_slice_cons, bf_slice_cons_ne,
      bf_update_nil, bf_update_cons, bf_update_cons_ne])

end RefinedC.Caesium
