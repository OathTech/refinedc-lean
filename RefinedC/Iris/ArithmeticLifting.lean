import RefinedC.Iris.OpLifting

/-!
FOLLOWED: RefinedC 2e89846b, caesium/lifting.v:540–654 (BSD).
Policy A1 (signed remainder): the remainder side condition additionally requires a
representable quotient. The other operation/side-condition entries follow upstream.
-/

namespace RefinedC.Iris
open RefinedC.Caesium _root_.Iris Iris.BI Iris.ProofMode Iris.ProgramLogic

def int_arithop_result (_it : int_type) (n1 n2 : Int) : bin_op → Option Int
  | AddOp => some (n1 + n2)
  | SubOp => some (n1 - n2)
  | MulOp => some (n1 * n2)
  | RefinedC.Caesium.AndOp => some (Z.land n1 n2)
  | RefinedC.Caesium.OrOp => some (Z.lor n1 n2)
  | RefinedC.Caesium.XorOp => some (Z.lxor n1 n2)
  | ShlOp => some (n1 ≪ n2)
  | ShrOp => some (n1 ≫ n2)
  | DivOp => some (Z.quot n1 n2)
  | ModOp => some (Z.rem n1 n2)
  | _ => none

def int_arithop_sidecond (it : int_type) (n1 n2 n : Int) : bin_op → Prop
  | AddOp | SubOp | MulOp => n ∈ it
  | RefinedC.Caesium.AndOp | RefinedC.Caesium.OrOp | RefinedC.Caesium.XorOp => True
  | ShlOp => (0 ≤ n2 ∧ n2 < bits_per_int it) ∧ 0 ≤ n1 ∧ n ≤ max_int it
  | ShrOp => (0 ≤ n2 ∧ n2 < bits_per_int it) ∧ 0 ≤ n1
  | DivOp => n2 ≠ 0 ∧ n ∈ it
  | ModOp => n2 ≠ 0 ∧ n ∈ it ∧ Z.quot n1 n2 ∈ it
  | _ => True

private theorem signed_bits_bound (n k : Int) (hk : 0 ≤ k) :
    (-Z.pow 2 k ≤ n ∧ n < Z.pow 2 k) ↔
      ∀ i, k ≤ i → Z.testbit n i = decide (n < 0) := by
  have hp : 0 < Z.pow 2 k := by
    rw [Z.pow_two_eq k hk]
    exact Int.pow_pos (by decide)
  cases n with
  | ofNat n =>
    change (-Z.pow 2 k ≤ (n : Int) ∧ (n : Int) < Z.pow 2 k) ↔
      ∀ i, k ≤ i → Z.testbit (n : Int) i = decide ((n : Int) < 0)
    have hn : ¬ (n : Int) < 0 := Int.not_lt.mpr (Int.natCast_nonneg n)
    simp only [hn, decide_false]
    constructor
    · intro h i hi
      exact Z.testbit_eq_false_of_lt_pow_two i (Int.natCast_nonneg n) h.2 hi
    · intro h
      have hb := Z.lt_pow_two_of_testbit (Int.natCast_nonneg n) hk h
      constructor <;> omega_loc
  | negSucc n =>
    have hn : Int.negSucc n = -(n : Int) - 1 := by omega_loc
    constructor
    · intro h i hi
      have hb : (n : Int) < Z.pow 2 k := by rw [hn] at h; omega_loc
      have ht := Z.testbit_eq_false_of_lt_pow_two i (Int.natCast_nonneg n) hb hi
      rw [Z.testbit_negSucc n i (by omega_loc)]
      rw [Z.testbit_natCast n i (by omega_loc)] at ht
      simp only [ht, decide_eq_true (show Int.negSucc n < 0 by omega_loc)]
      rfl
    · intro h
      have hb : (n : Int) < Z.pow 2 k := by
        apply Z.lt_pow_two_of_testbit (Int.natCast_nonneg n) hk
        intro i hi
        have ht := h i hi
        rw [Z.testbit_negSucc n i (by omega_loc)] at ht
        rw [Z.testbit_natCast n i (by omega_loc)]
        simp only [decide_eq_true (show Int.negSucc n < 0 by omega_loc)] at ht
        cases hh : n.testBit i.toNat
        · rfl
        · rw [hh] at ht; contradiction
      rw [hn]
      constructor <;> omega_loc

theorem bitwise_op_result_in_range (op : Int → Int → Int) (bop : Bool → Bool → Bool)
    (it : int_type) (n1 n2 : Int)
    (hpos : 0 ≤ n1 → 0 ≤ n2 → 0 ≤ op n1 n2)
    (hsign : decide (op n1 n2 < 0) = bop (decide (n1 < 0)) (decide (n2 < 0)))
    (hbit : ∀ k, Z.testbit (op n1 n2) k = bop (Z.testbit n1 k) (Z.testbit n2 k))
    (h1 : n1 ∈ it) (h2 : n2 ∈ it) : op n1 n2 ∈ it := by
  have hbits := bits_per_int_gt_0 it
  change min_int it ≤ n1 ∧ n1 ≤ max_int it at h1
  change min_int it ≤ n2 ∧ n2 ≤ max_int it at h2
  change min_int it ≤ op n1 n2 ∧ op n1 n2 ≤ max_int it
  cases hs : it.it_signed with
  | true =>
    simp only [min_int, max_int, hs, ite_true, int_half_modulus] at h1 h2 ⊢
    have hb1 := (signed_bits_bound n1 (bits_per_int it - 1) (by omega_loc)).mp (by omega_loc)
    have hb2 := (signed_bits_bound n2 (bits_per_int it - 1) (by omega_loc)).mp (by omega_loc)
    have hb := (signed_bits_bound (op n1 n2) (bits_per_int it - 1) (by omega_loc)).mpr (by
      intro i hi
      rw [hbit, hb1 i hi, hb2 i hi, hsign])
    omega_loc
  | false =>
    simp only [min_int, max_int, hs, Bool.false_eq_true, ite_false, int_modulus] at h1 h2 ⊢
    have hn := hpos h1.1 h2.1
    have hb : op n1 n2 < Z.pow 2 (bits_per_int it) := by
      apply Z.lt_pow_two_of_testbit hn (by omega_loc)
      intro i hi
      rw [hbit, Z.testbit_eq_false_of_lt_pow_two i h1.1 (by omega_loc) hi,
        Z.testbit_eq_false_of_lt_pow_two i h2.1 (by omega_loc) hi]
      simpa only [Int.not_lt.mpr h1.1, Int.not_lt.mpr h2.1, Int.not_lt.mpr hn, decide_false] using hsign.symm
    exact ⟨hn, by omega_loc⟩

private theorem land_nonneg (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ Z.land a b := by
  cases a <;> cases b <;> simp only [Z.land, FromMathlib.Int.land]
  all_goals first | exact Int.natCast_nonneg _ | omega_loc

private theorem lor_nonneg (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ Z.lor a b := by
  cases a <;> cases b <;> simp only [Z.lor, FromMathlib.Int.lor]
  all_goals first | exact Int.natCast_nonneg _ | omega_loc

private theorem lxor_nonneg (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ Z.lxor a b := by
  cases a <;> cases b <;> simp only [Z.lxor, FromMathlib.Int.xor]
  all_goals first | exact Int.natCast_nonneg _ | omega_loc

private theorem nat_sign (n : Nat) : decide (Int.ofNat n < 0) = false :=
  decide_eq_false (Int.not_lt.mpr (Int.natCast_nonneg n))
private theorem neg_sign (n : Nat) : decide (Int.negSucc n < 0) = true := decide_eq_true (by omega_loc)

private theorem land_sign (a b : Int) :
    decide (Z.land a b < 0) = (decide (a < 0) && decide (b < 0)) := by
  cases a <;> cases b <;> simp only [Z.land, FromMathlib.Int.land, ← Int.ofNat_eq_natCast] <;> (repeat first | rw [nat_sign] | rw [neg_sign]) <;> first | rfl | exact neg_sign _

private theorem lor_sign (a b : Int) :
    decide (Z.lor a b < 0) = (decide (a < 0) || decide (b < 0)) := by
  cases a <;> cases b <;> simp only [Z.lor, FromMathlib.Int.lor, ← Int.ofNat_eq_natCast] <;> (repeat first | rw [nat_sign] | rw [neg_sign]) <;> first | rfl | exact neg_sign _

private theorem lxor_sign (a b : Int) :
    decide (Z.lxor a b < 0) = (decide (a < 0) ^^ decide (b < 0)) := by
  cases a <;> cases b <;> simp only [Z.lxor, FromMathlib.Int.xor, ← Int.ofNat_eq_natCast] <;> (repeat first | rw [nat_sign] | rw [neg_sign]) <;> first | rfl | exact neg_sign _

theorem int_arithop_result_in_range (it : int_type) (n1 n2 n : Int) (op : bin_op)
    (h1 : n1 ∈ it) (h2 : n2 ∈ it) (hr : int_arithop_result it n1 n2 op = some n)
    (hsc : int_arithop_sidecond it n1 n2 n op) : n ∈ it := by
  cases op <;> simp only [int_arithop_result, Option.some.injEq, reduceCtorEq] at hr
  all_goals try contradiction
  all_goals subst n
  all_goals simp only [int_arithop_sidecond] at hsc
  case AddOp => exact hsc
  case SubOp => exact hsc
  case MulOp => exact hsc
  case DivOp => exact hsc.2
  case ModOp => exact hsc.2.1
  case AndOp =>
    exact bitwise_op_result_in_range Z.land (· && ·) it n1 n2
      (land_nonneg n1 n2) (land_sign n1 n2) (Z.testbit_land n1 n2) h1 h2
  case OrOp =>
    exact bitwise_op_result_in_range Z.lor (· || ·) it n1 n2
      (lor_nonneg n1 n2) (lor_sign n1 n2) (Z.testbit_lor n1 n2) h1 h2
  case XorOp =>
    exact bitwise_op_result_in_range Z.lxor (· ^^ ·) it n1 n2
      (lxor_nonneg n1 n2) (lxor_sign n1 n2) (Z.testbit_lxor n1 n2) h1 h2
  case ShlOp =>
    refine ⟨Int.le_trans (min_int_le_0 it) ?_, hsc.2.2⟩
    rw [Z.shiftl_eq_mul_pow n1 n2 hsc.1.1]
    exact Int.mul_nonneg hsc.2.1 (Int.pow_nonneg (by decide))
  case ShrOp =>
    have hd : n1 ≫ n2 = n1 / (2 ^ n2.toNat) := by
      rw [Z.shiftr_eq_div_pow n1 n2 hsc.1.1, Z.div]
      exact Int.fdiv_eq_ediv_of_nonneg n1 (Int.pow_nonneg (by decide))
    have hp : (0 : Int) < 2 ^ n2.toNat := Int.pow_pos (by decide)
    rw [hd]
    refine ⟨Int.le_trans (min_int_le_0 it) (Int.ediv_nonneg hsc.2 (by omega_loc)), ?_⟩
    exact Int.le_trans (Int.ediv_le_self _ hsc.2) h1.2

private theorem unsigned_in_range (n : Int) (it : int_type) (hn : n ∈ it) :
    (if it.it_signed then n else Z.modulo n (int_modulus it)) = n := by
  cases hs : it.it_signed with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    exact it_in_range_mod n it hn hs

variable {GF : BundledGFunctors} [RefinedCG GF]

theorem wp_int_arithop (Φ : val → IProp GF) (op : bin_op) (v1 v2 : val)
    (n1 n2 nr : Int) (it : int_type) (h1 : val_to_Z v1 it = some n1)
    (h2 : val_to_Z v2 it = some n2) (hr : int_arithop_result it n1 n2 op = some nr)
    (hsc : int_arithop_sidecond it n1 n2 nr op) :
    (∀ v, ⌜val_of_Z nr it none = some v⌝ -∗ ▷ Φ v) ⊢
      WP (to_rtexpr (BinOp op (IntOp it) (IntOp it) (Val v1) (Val v2))) {{ Φ }} := by
  have hn := int_arithop_result_in_range it n1 n2 nr op
    (val_to_Z_in_range v1 it n1 h1) (val_to_Z_in_range v2 it n2 h2) hr hsc
  obtain ⟨v, hv⟩ := val_of_Z_is_Some none it nr hn
  have heval : ∀ σ w, eval_bin_op op (IntOp it) (IntOp it) σ v1 v2 w ↔ w = v := by
    intro σ w
    constructor
    · intro hs
      cases hs with
      | RelOpII _ _ _ _ _ _ _ _ _ _ hm _ _ _ =>
        cases op <;> simp_all only [int_arithop_result, reduceCtorEq]
      | ArithOpII _ _ _ _ n1' n2' _ n' _ hg h1' h2' hw =>
        have he1 := Option.some.inj (h1'.symm.trans h1)
        have he2 := Option.some.inj (h2'.symm.trans h2)
        subst n1' n2'
        have he : n' = nr := by
          cases op <;> simp_all [int_arithop_result, int_arithop_sidecond]
        subst n'
        rw [unsigned_in_range nr it hn] at hw
        exact Option.some.inj (hw.symm.trans hv)
      | CommaOp => cases hr
    · intro hw
      subst w
      apply ArithOpII op v1 v2 σ n1 n2 it nr v
      · cases op <;> simp_all [int_arithop_result, int_arithop_sidecond]
      · exact h1
      · exact h2
      · rw [unsigned_in_range nr it hn]
        exact hv
  iintro H
  iapply wp_binop_det_pure v v1 v2 Φ op ⊤ (IntOp it) (IntOp it) heval
  iapply H $$ %v %hv

end RefinedC.Iris
