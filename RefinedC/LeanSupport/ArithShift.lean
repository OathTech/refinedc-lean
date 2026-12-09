import RefinedC.Typing.IntegerRules

/-! Extension: typing rule for the right shift of a possibly negative integer.

No upstream counterpart. Upstream RefinedC's Caesium gives `n1 >> n2` a result only when
`0 ≤ n1` (`theories/caesium/lang.v:329`), and its typing rule (`type_arithop_int_int` at
`ShrOp`, `theories/typing/int.v`) has that premise. This port's Caesium also gives a result
for a negative `n1`, the arithmetic shift `n1 ≫ n2` (floor division by `2 ^ n2`): a
behaviour-adding extension recorded in `RefinedC/Caesium/CORRESPONDENCE.md`. The rule here
is the typing rule for that semantics: it asks only for the count bounds
`0 ≤ n2 < bits_per_int it`.

The C clause: the result of `E1 >> E2` for a negative `E1` is implementation-defined
(C17 6.5.7p5). The arithmetic shift is what every mainstream target implements, and what
the pinned Cerberus driver computes. A negative or too-large count is undefined in C and
has no result here. -/

namespace RefinedC.LeanSupport.ArithShift
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode _root_.Iris.ProgramLogic

/-- Arithmetic right shift contracts the integer interval towards zero or -1,
so a representable input stays representable for any nonnegative count. -/
theorem shr_in_range (it : int_type) (x k : Int) (hx : x ∈ it) (hk : 0 ≤ k) :
    x ≫ k ∈ it := by
  have hd : x ≫ k = x / (2 ^ k.toNat) := by
    rw [Z.shiftr_eq_div_pow x k hk, Z.div]
    exact Int.fdiv_eq_ediv_of_nonneg x (Int.pow_nonneg (by decide))
  have hp : (0 : Int) < 2 ^ k.toNat := Int.pow_pos (by decide)
  have hpow : (1 : Int) ≤ 2 ^ k.toNat := by omega
  rw [hd]
  constructor
  · apply Int.le_ediv_of_mul_le hp
    have hm := Int.mul_le_mul_of_nonpos_left (min_int_le_0 it) hpow
    simp only [Int.mul_one] at hm
    exact Int.le_trans hm hx.1
  · apply Int.ediv_le_of_le_mul hp
    have hm := Int.mul_le_mul_of_nonneg_left hpow
      (show 0 ≤ max_int it from Int.le_trans (by decide) (max_int_ge_127 it))
    simp only [Int.mul_one] at hm
    exact Int.le_trans hx.2 hm

variable {GF : BundledGFunctors} [TypeG GF]

/-- The program-logic rule: `>>` at an integer type steps for every left operand when the count is within bounds. -/
theorem wp_shr_aligned (Φ : val → IProp GF) (v1 v2 : val) (x k : Int) (it : int_type)
    (h1 : val_to_Z v1 it = some x) (h2 : val_to_Z v2 it = some k)
    (hk : 0 ≤ k ∧ k < bits_per_int it) :
    (∀ v, ⌜val_of_Z (x ≫ k) it none = some v⌝ -∗ ▷ Φ v) ⊢
      WP (to_rtexpr (BinOp ShrOp (IntOp it) (IntOp it) (Val v1) (Val v2))) {{ Φ }} := by
  have hn := shr_in_range it x k (val_to_Z_in_range v1 it x h1) hk.1
  have hwrap : (if it.it_signed then x ≫ k else Z.modulo (x ≫ k) (int_modulus it)) = x ≫ k := by
    cases hs : it.it_signed with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      exact it_in_range_mod _ it hn hs
  obtain ⟨v, hv⟩ := val_of_Z_is_Some none it _ hn
  have heval : ∀ σ w, eval_bin_op ShrOp (IntOp it) (IntOp it) σ v1 v2 w ↔ w = v := by
    intro σ w
    constructor
    · intro he
      cases he with
      | RelOpII _ _ _ _ _ _ _ _ _ _ hm _ _ _ => cases hm
      | ArithOpII _ _ _ _ x' k' _ nr _ hg h1' h2' hw =>
        have he1 := Option.some.inj (h1'.symm.trans h1)
        have he2 := Option.some.inj (h2'.symm.trans h2)
        subst x' k'
        have hn' : nr = x ≫ k := by simpa [hk] using hg.symm
        subst nr
        rw [hwrap] at hw
        exact Option.some.inj (hw.symm.trans hv)
    · intro hw
      subst w
      apply ArithOpII ShrOp v1 v2 σ x k it (x ≫ k) v
      · simp only [decide_eq_true hk, ite_true]
      · exact h1
      · exact h2
      · rw [hwrap]
        exact hv
  iintro H
  iapply wp_binop_det_pure v v1 v2 Φ ShrOp ⊤ (IntOp it) (IntOp it) heval
  iapply H $$ %v %hv

/-- The typing rule. Upstream's `type_arithop_int_int` at `ShrOp` has the further premise `0 ≤ x`
(`int_arithop_sidecond`); the conclusion is the same. -/
theorem type_shr_aligned (x k : Int) (it : int_type) (v1 v2 : val)
    (T : val → RefinedType GF → IProp GF) :
    (⌜x ∈ it⌝ -∗ ⌜k ∈ it⌝ -∗ ⌜0 ≤ k ∧ k < bits_per_int it⌝ ∗
      T (i2v (x ≫ k) it) ((x ≫ k) @@ int it)) ⊢
    typed_bin_op v1 (v1 ◁ᵥ x @@ int it) v2 (v2 ◁ᵥ k @@ int it)
      ShrOp (IntOp it) (IntOp it) T := by
  unfold typed_bin_op typed_val_expr
  dsimp only [with_refinement_mk, int, int_inner_type]
  iintro HT %hv1 %hv2 %Φ HΦ
  icases HT $$ %(val_to_Z_in_range v1 it x hv1) %(val_to_Z_in_range v2 it k hv2) with ⟨%hk, HT⟩
  iapply wp_shr_aligned Φ v1 v2 x k it hv1 hv2 hk
  iintro %v %hv !>
  isimp only [i2v, hv, Option.getD_some] at HT
  iapply HΦ $$ [ ] HT
  exact pure_intro (val_to_of_Z _ _ _ _ hv)

/-- Registered one step ahead of upstream's `type_shr_int_int_inst` (cost 0), which stays registered: where this
module is loaded, `>>` on two `int it` operands is typed by the rule above. -/
@[reducible] def type_shr_aligned_inst (x k : Int) :=
  [instance type_shr_aligned (GF := GF) x k]
attribute [instance 1002, li_instance] type_shr_aligned_inst

end RefinedC.LeanSupport.ArithShift
