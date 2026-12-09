import RefinedC.Caesium.ExecSound

/-!
# The two rules of `eval_bin_op` that differ from upstream RefinedC

Kernel-checked statements about the relation `RefinedC.Caesium.eval_bin_op` itself (not the executable stepper),
pinning the two arms of `ArithOpII` that differ from upstream's `lang.v`:

* A1, unconditional: signed remainder also requires a representable quotient (`mod_iff`), so `INT_MIN % -1` has no
  result.
* B1, unconditional: right shift requires only the count bounds (`shr_iff`), so a negative left operand shifts
  arithmetically. Upstream's rule also requires a nonnegative left operand and has no result otherwise; every shift
  it defines has the same result here.

`mod_iff` and `shr_iff` state each arm's whole condition, so a change to either rule fails this module.
-/

namespace RefinedCTest.Caesium.BinOpDepartures
open RefinedC.Caesium

/-- The `ModOp` arm of `ArithOpII` (A1): defined exactly when the divisor is nonzero and the quotient is
representable. -/
theorem mod_iff (it : int_type) (σ : state) (v1 v2 v : val) (n1 n2 : Int)
    (h1 : val_to_Z v1 it = some n1) (h2 : val_to_Z v2 it = some n2) :
    eval_bin_op ModOp (IntOp it) (IntOp it) σ v1 v2 v ↔
      (n2 ≠ 0 ∧ Z.quot n1 n2 ∈ it) ∧
        val_of_Z (if it_signed it then Z.rem n1 n2 else Z.modulo (Z.rem n1 n2) (int_modulus it)) it none = some v := by
  constructor
  · intro he
    cases he with
    | RelOpII _ _ _ _ _ _ _ _ _ _ hm _ _ _ => cases hm
    | ArithOpII _ _ _ _ n1' n2' _ n _ hg h1' h2' hw =>
      cases Option.some.inj (h1'.symm.trans h1)
      cases Option.some.inj (h2'.symm.trans h2)
      by_cases hc : n2 ≠ 0 ∧ Z.quot n1 n2 ∈ it
      · rw [decide_eq_true hc] at hg
        cases hg
        exact ⟨hc, hw⟩
      · rw [decide_eq_false hc] at hg
        cases hg
  · intro ⟨hc, hw⟩
    refine ArithOpII ModOp v1 v2 σ n1 n2 it (Z.rem n1 n2) v ?_ h1 h2 hw
    simp only [decide_eq_true hc, ite_true]

/-- The `ShrOp` arm of `ArithOpII` (B1): defined exactly when the count is within bounds, whatever the left
operand's sign. -/
theorem shr_iff (it : int_type) (σ : state) (v1 v2 v : val) (n1 n2 : Int)
    (h1 : val_to_Z v1 it = some n1) (h2 : val_to_Z v2 it = some n2) :
    eval_bin_op ShrOp (IntOp it) (IntOp it) σ v1 v2 v ↔
      (0 ≤ n2 ∧ n2 < bits_per_int it) ∧
        val_of_Z (if it_signed it then n1 ≫ n2 else Z.modulo (n1 ≫ n2) (int_modulus it)) it none = some v := by
  constructor
  · intro he
    cases he with
    | RelOpII _ _ _ _ _ _ _ _ _ _ hm _ _ _ => cases hm
    | ArithOpII _ _ _ _ n1' n2' _ n _ hg h1' h2' hw =>
      cases Option.some.inj (h1'.symm.trans h1)
      cases Option.some.inj (h2'.symm.trans h2)
      by_cases hc : 0 ≤ n2 ∧ n2 < bits_per_int it
      · rw [decide_eq_true hc] at hg
        cases hg
        exact ⟨hc, hw⟩
      · rw [decide_eq_false hc] at hg
        cases hg
  · intro ⟨hc, hw⟩
    refine ArithOpII ShrOp v1 v2 σ n1 n2 it (n1 ≫ n2) v ?_ h1 h2 hw
    simp only [decide_eq_true hc, ite_true]

/-! ## A1: signed remainder -/

/-- `INT_MIN % -1` at `i32` has no result: the quotient `2147483648` is not representable. Upstream's rule gives 0. -/
example (σ : state) (v : val) :
    ¬ eval_bin_op ModOp (IntOp i32) (IntOp i32) σ (i2v (-2147483648) i32) (i2v (-1) i32) v := by
  intro he
  exact absurd ((mod_iff i32 σ _ _ v (-2147483648) (-1) rfl rfl).1 he).1 (by decide)

/-- An ordinary signed remainder has its C result, truncating towards zero: `-7 % 2 = -1`. -/
example (σ : state) :
    eval_bin_op ModOp (IntOp i32) (IntOp i32) σ (i2v (-7) i32) (i2v 2 i32) (i2v (-1) i32) :=
  (mod_iff i32 σ _ _ _ (-7) 2 rfl rfl).2 ⟨by decide, rfl⟩

/-- A zero divisor has no result, as upstream. -/
example (σ : state) (v : val) :
    ¬ eval_bin_op ModOp (IntOp i32) (IntOp i32) σ (i2v 7 i32) (i2v 0 i32) v := by
  intro he
  exact absurd ((mod_iff i32 σ _ _ v 7 0 rfl rfl).1 he).1 (by decide)

/-! ## B1: right shift -/

/-- `-7 >> 1 = -4`: the shift is arithmetic (it floors). Upstream's rule has no result here. -/
example (σ : state) :
    eval_bin_op ShrOp (IntOp i32) (IntOp i32) σ (i2v (-7) i32) (i2v 1 i32) (i2v (-4) i32) :=
  (shr_iff i32 σ _ _ _ (-7) 1 rfl rfl).2 ⟨by decide, rfl⟩

/-- `INT_MIN >> 31 = -1`. -/
example (σ : state) :
    eval_bin_op ShrOp (IntOp i32) (IntOp i32) σ (i2v (-2147483648) i32) (i2v 31 i32) (i2v (-1) i32) :=
  (shr_iff i32 σ _ _ _ (-2147483648) 31 rfl rfl).2 ⟨by decide, rfl⟩

/-- The executable stepper computes the same result. -/
example (σ : state) :
    Exec.eval_bin_op? ShrOp (IntOp i32) (IntOp i32) σ (i2v (-7) i32) (i2v 1 i32) = some (i2v (-4) i32) := rfl

/-- A negative shift count has no result, whatever the left operand's sign. -/
example (σ : state) (v : val) :
    ¬ eval_bin_op ShrOp (IntOp i32) (IntOp i32) σ (i2v (-7) i32) (i2v (-1) i32) v := by
  intro he
  exact absurd ((shr_iff i32 σ _ _ v (-7) (-1) rfl rfl).1 he).1 (by decide)

/-- A count of the operand's width has no result either. -/
example (σ : state) (v : val) :
    ¬ eval_bin_op ShrOp (IntOp i32) (IntOp i32) σ (i2v 7 i32) (i2v 32 i32) v := by
  intro he
  exact absurd ((shr_iff i32 σ _ _ v 7 32 rfl rfl).1 he).1 (by decide)

/-- A nonnegative left operand shifts as upstream: `7 >> 1 = 3`. -/
example (σ : state) :
    eval_bin_op ShrOp (IntOp i32) (IntOp i32) σ (i2v 7 i32) (i2v 1 i32) (i2v 3 i32) :=
  (shr_iff i32 σ _ _ _ 7 1 rfl rfl).2 ⟨by decide, rfl⟩

end RefinedCTest.Caesium.BinOpDepartures
