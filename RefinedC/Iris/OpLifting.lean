import RefinedC.Iris.Lifting

/-!
FOLLOWED: RefinedC 2e89846b, caesium/lifting.v:146–220 (BSD).
Unary and binary operations retain the source's general state-dependent
relation, deterministic specialization and pure specialization.
-/

namespace RefinedC.Iris
open RefinedC.Caesium _root_.Iris Iris.BI Iris.ProofMode Iris.ProgramLogic
variable {GF : BundledGFunctors} [RefinedCG GF]

theorem wp_binop (v1 v2 : val) (Φ : val → IProp GF) (op : bin_op) (E : CoPset) (ot1 ot2 : op_type) :
    (∀ σ, state_ctx σ ={E,∅}=∗
      ⌜∃ v', eval_bin_op op ot1 ot2 σ v1 v2 v'⌝ ∗
      ▷ ∀ v', ⌜eval_bin_op op ot1 ot2 σ v1 v2 v'⌝ ={∅,E}=∗ state_ctx σ ∗ Φ v') ⊢
      WP (to_rtexpr (BinOp op ot1 ot2 (Val v1) (Val v2))) @ E {{ Φ }} := by
  iintro H
  iapply wp_lift_expr_step_fupd E _ Φ (by simp only [to_rtexpr, to_val])
  iintro %σ Hσ
  imod H $$ %σ Hσ with ⟨%hred, H⟩
  obtain ⟨vr, hr⟩ := hred
  imodintro
  isplit
  · ipureintro
    exact ⟨[], _, σ, [], BinOpS op v1 v2 σ vr ot1 ot2 hr⟩
  iintro %obs %e' %σ' %forks %hs _ !> !>
  cases hs with
  | BinOpS _ _ _ _ vout _ _ hstep =>
    imod H $$ %_ %hstep with ⟨Hσ, Hv⟩
    imodintro
    isplit; exact pure_intro rfl
    iframe Hσ
    iapply wp_value (Expr := runtime_expr) (e := coerce_rtexpr (Val vout)) (v := vout)
      ⟨by change of_val vout = _; simp only [coerce_rtexpr, to_rtexpr, of_val]⟩
    iexact Hv

theorem wp_binop_det (v' : val) (v1 v2 : val) (Φ : val → IProp GF) (op : bin_op) (E : CoPset) (ot1 ot2 : op_type) :
    (∀ σ, state_ctx σ ={E,∅}=∗
      ⌜∀ v, eval_bin_op op ot1 ot2 σ v1 v2 v ↔ v = v'⌝ ∗
      ▷ |={∅,E}=> state_ctx σ ∗ Φ v') ⊢
      WP (to_rtexpr (BinOp op ot1 ot2 (Val v1) (Val v2))) @ E {{ Φ }} := by
  iintro H
  iapply wp_binop
  iintro %σ Hσ
  imod H $$ %σ Hσ with ⟨%hv, H⟩
  imodintro
  isplit
  · ipureintro; exact ⟨v', (hv v').mpr rfl⟩
  iintro !> %v %hstep
  have heq := (hv v).mp hstep
  subst v
  iexact H

theorem wp_binop_det_pure (v' : val) (v1 v2 : val) (Φ : val → IProp GF) (op : bin_op) (E : CoPset) (ot1 ot2 : op_type)
    (hv : ∀ σ v, eval_bin_op op ot1 ot2 σ v1 v2 v ↔ v = v') :
    ▷ Φ v' ⊢ WP (to_rtexpr (BinOp op ot1 ot2 (Val v1) (Val v2))) @ E {{ Φ }} := by
  iintro H
  iapply wp_binop_det
  iintro %σ Hσ
  iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
  iintro HE
  isplit; exact pure_intro (hv σ)
  iintro !>
  imod HE
  imodintro
  iframe Hσ H

theorem wp_unop (v1 : val) (Φ : val → IProp GF) (op : un_op) (E : CoPset) (ot : op_type) :
    (∀ σ, state_ctx σ ={E,∅}=∗
      ⌜∃ v', eval_un_op op ot σ v1 v'⌝ ∗
      ▷ ∀ v', ⌜eval_un_op op ot σ v1 v'⌝ ={∅,E}=∗ state_ctx σ ∗ Φ v') ⊢
      WP (to_rtexpr (UnOp op ot (Val v1))) @ E {{ Φ }} := by
  iintro H
  iapply wp_lift_expr_step_fupd E _ Φ (by simp only [to_rtexpr, to_val])
  iintro %σ Hσ
  imod H $$ %σ Hσ with ⟨%hred, H⟩
  obtain ⟨vr, hr⟩ := hred
  imodintro
  isplit
  · ipureintro
    exact ⟨[], _, σ, [], UnOpS op v1 σ vr ot hr⟩
  iintro %obs %e' %σ' %forks %hs _ !> !>
  cases hs with
  | UnOpS _ _ _ vout _ hstep =>
    imod H $$ %_ %hstep with ⟨Hσ, Hv⟩
    imodintro
    isplit; exact pure_intro rfl
    iframe Hσ
    iapply wp_value (Expr := runtime_expr) (e := coerce_rtexpr (Val vout)) (v := vout)
      ⟨by change of_val vout = _; simp only [coerce_rtexpr, to_rtexpr, of_val]⟩
    iexact Hv

theorem wp_unop_det (v' : val) (v1 : val) (Φ : val → IProp GF) (op : un_op) (E : CoPset) (ot : op_type) :
    (∀ σ, state_ctx σ ={E,∅}=∗
      ⌜∀ v, eval_un_op op ot σ v1 v ↔ v = v'⌝ ∗
      ▷ |={∅,E}=> state_ctx σ ∗ Φ v') ⊢
      WP (to_rtexpr (UnOp op ot (Val v1))) @ E {{ Φ }} := by
  iintro H
  iapply wp_unop
  iintro %σ Hσ
  imod H $$ %σ Hσ with ⟨%hv, H⟩
  imodintro
  isplit
  · ipureintro; exact ⟨v', (hv v').mpr rfl⟩
  iintro !> %v %hstep
  have heq := (hv v).mp hstep
  subst v
  iexact H

theorem wp_unop_det_pure (v' : val) (v1 : val) (Φ : val → IProp GF) (op : un_op) (E : CoPset) (ot : op_type)
    (hv : ∀ σ v, eval_un_op op ot σ v1 v ↔ v = v') :
    ▷ Φ v' ⊢ WP (to_rtexpr (UnOp op ot (Val v1))) @ E {{ Φ }} := by
  iintro H
  iapply wp_unop_det
  iintro %σ Hσ
  iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
  iintro HE
  isplit; exact pure_intro (hv σ)
  iintro !>
  imod HE
  imodintro
  iframe Hσ H

end RefinedC.Iris
