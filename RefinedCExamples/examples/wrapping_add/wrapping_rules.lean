import RefinedC.Typing
import RefinedCExamples.examples.wrapping_add.wrapping_def
/-!
The side file the Lean-annotated `examples/wrapping_add.c` imports (`//@rc::import wrapping_rules from
RefinedCExamples.examples.wrapping_add`): upstream's `examples/proofs/wrapping_add/wrapping_rules.v`
(RefinedC 2e89846b, BSD: docs/licenses/RefinedC-BSD.txt) in Lean — the typing rule `macro_wrapping_add` for
the macro `WrappingAdd`, the consumer-registered local extension rule: upstream's `[instance macro_wrapping_add]` with
`Global Existing Instance` is the port's `[instance …]` elaborator and Lean's `instance` attribute at upstream's
default priority (cost 0: no class premise), the extension point the engine's candidate tables read (`TypedMacroExpr`).
The lemma's proof is Lean's (not mirrored): the evaluation of the wrapping addition as an iff for `wp_binop_det_pure`,
as the port's own `rel_eval` states the relational operators'.
-/
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing Iris Iris.BI Iris.ProofMode
open RefinedCExamples.examples.wrapping_add.wrapping_def
-- L-namespace: a side file declares in the namespace of its module path, as the printed modules do
namespace RefinedCExamples.examples.wrapping_add.wrapping_rules

/-! `wrapping_def.v:13`: `Global Typeclasses Opaque WrappingAdd`. -/
hint_opaque WrappingAdd : typeclass_instances

section type
variable {GF : BundledGFunctors} [TypeG GF]

/-- The wrapping addition's evaluation: the one value the semantics computes (`ArithOpII` on an unsigned type stores
the sum modulo the type's modulus). -/
private theorem wrapping_eval (it : int_type) (n1 n2 : Int) (v1 v2 v : val) (hs : it_signed it = false)
    (h1 : val_to_Z v1 it = some n1) (h2 : val_to_Z v2 it = some n2)
    (hv : val_of_Z (Z.modulo (n1 + n2) (int_modulus it)) it none = some v) (σ : state) (w : val) :
    eval_bin_op AddOp (IntOp it) (IntOp it) σ v1 v2 w ↔ w = v := by
  constructor
  · intro he
    cases he with
    | RelOpII _ _ _ _ _ _ _ _ _ _ hm _ _ _ => cases hm
    | ArithOpII _ _ _ _ n1' n2' _ n' _ hg h1' h2' hw =>
      have he1 := Option.some.inj (h1'.symm.trans h1)
      have he2 := Option.some.inj (h2'.symm.trans h2)
      subst n1' n2'
      have hn : n1 + n2 = n' := Option.some.inj hg
      subst hn
      rw [hs] at hw
      simp only [Bool.false_eq_true, ↓reduceIte] at hw
      exact Option.some.inj (hw.symm.trans hv)
  · intro hw
    subst w
    exact ArithOpII AddOp v1 v2 σ n1 n2 it (n1 + n2) v rfl h1 h2 (by rw [hs]; simpa using hv)

/-- `wrapping_rules.v:8`: the typing rule of the macro — the two operands typed, their integers named, and the
continuation given the sum modulo the (unsigned) type's modulus. -/
theorem macro_wrapping_add (it1 it2 : int_type) (e1 e2 : expr) (T : val → RefinedType GF → IProp GF) :
    typed_val_expr e1 (fun v1 ty1 => typed_val_expr e2 (fun v2 ty2 => iprop(v1 ◁ᵥ ty1 -∗ v2 ◁ᵥ ty2 -∗
      ∃ n1 n2, v1 ◁ᵥ n1 @@ int it1 ∗ v2 ◁ᵥ n2 @@ int it2 ∗
        (⌜n1 ∈ it1⌝ -∗ ⌜n2 ∈ it2⌝ -∗ ⌜it1 = it2⌝ ∗ ⌜it_signed it1 = false⌝ ∗
          ∀ v, T v (Z.modulo (n1 + n2) (int_modulus it1) @@ int it1))))) ⊢
      typed_macro_expr (WrappingAdd it1 it2) [e1, e2] T := by
  unfold typed_macro_expr
  dsimp only [WrappingAdd]
  iintro HT
  iapply type_bin_op
  unfold typed_val_expr typed_bin_op
  iintro %Φ HΦ
  iapply HT
  iintro %v1 %ty1 Hv1 HT
  iapply HΦ $$ Hv1
  iintro %Φ2 HΦ2
  iapply HT
  iintro %v2 %ty2 Hv2 HT
  iapply HΦ2 $$ Hv2
  iintro Hv1 Hv2
  unfold typed_val_expr
  iintro %Φ3 HΦ3
  icases HT $$ Hv1 Hv2 with ⟨%n1, %n2, Hn1, Hn2, HT⟩
  dsimp only [with_refinement_mk, int, int_inner_type]
  icases Hn1 with %hv1
  icases Hn2 with %hv2
  icases HT $$ %(val_to_Z_in_range v1 it1 n1 hv1) %(val_to_Z_in_range v2 it2 n2 hv2) with ⟨%heq, %hs, HT⟩
  subst heq
  obtain ⟨v, hv⟩ := val_of_Z_is_Some none it1 (Z.modulo (n1 + n2) (int_modulus it1)) (int_modulus_mod_in_range _ _ hs)
  iapply wp_binop_det_pure v v1 v2 Φ3 AddOp ⊤ (IntOp it1) (IntOp it1) (wrapping_eval it1 n1 n2 v1 v2 v hs hv1 hv2 hv)
  iintro !>
  ihave HT := HT $$ %v
  iapply HΦ3 $$ [ ] HT
  exact pure_intro (val_to_of_Z _ _ _ _ hv)

/-- `wrapping_rules.v:34`: `[instance macro_wrapping_add]`, `Global Existing Instance`. -/
@[reducible] def macro_wrapping_add_inst := [instance macro_wrapping_add]
attribute [instance 1001 - 0, li_instance] macro_wrapping_add_inst
end type
end RefinedCExamples.examples.wrapping_add.wrapping_rules
