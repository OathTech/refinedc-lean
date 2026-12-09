import RefinedC.Typing.ProgramJudgements
import RefinedC.Iris.ByteType
import RefinedC.Iris.ExprBind

/-
FOLLOWED: RefinedC 2e89846b, theories/typing/bytes.v:207–224; programs.v:1091–1100,1233–1250.
General return-slot cleanup and expression/statement composition.
Private list helpers discharge the source vector-length obligations.
-/

namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode Iris.ProgramLogic
variable {GF : BundledGFunctors} [TypeG GF]

private theorem return_slots (ls : List loc) (ps : List (var_name × layout)) (T : IProp GF)
    (hlen : ls.length = ps.length) :
    ((ls.zip (ps.map Prod.snd)).foldr (fun p acc => iprop((uninit p.2).ty_own .Own p.1 ∗ acc)) T) ⊢
      ([∗list] l;p ∈ ls;ps, heap_mapsto_layout l 1 p.2) ∗ T := by
  induction ls generalizing ps with
  | nil =>
    cases ps with
    | nil => simp only [List.map_nil, List.zip_nil_left, List.foldr_nil, BigSepL2.bigSepL2_nil.to_eq]; exact emp_sep.mpr
    | cons p ps => simp only [List.length_nil, List.length_cons] at hlen; omega
  | cons l ls ih =>
    cases ps with
    | nil => simp only [List.length_nil, List.length_cons] at hlen; omega
    | cons p ps =>
      simp only [List.map_cons, List.zip_cons_cons, List.foldr_cons, BigSepL2.bigSepL2_cons.to_eq]
      iintro ⟨Hl, H⟩
      ihave ⟨Hls, HT⟩ := ih ps (Nat.succ.inj hlen) $$ H
      rw [(uninit_own_spec l p.2).to_eq]
      iframe Hl Hls HT

theorem type_return (Q : gmap label stmt) (e : expr) (fn : function) (ls : List loc)
    (R : val → RefinedType GF → IProp GF) :
    typed_val_expr e (fun v ty => (ls.zip ((fn.f_args ++ fn.f_local_vars).map Prod.snd)).foldr
      (fun p acc => iprop((uninit p.2).ty_own .Own p.1 ∗ acc)) (R v ty)) ⊢
      typed_stmt (Return e) fn ls R Q := by
  unfold typed_val_expr typed_stmt stmt_wp
  iintro He %hlen %Φ %rf _ Hret
  iapply wp_return_bind
  iapply He
  iintro %v %ty Hv HR
  ihave ⟨Hslots, HR⟩ := return_slots ls (fn.f_args ++ fn.f_local_vars) (R v ty) hlen $$ HR
  iapply Hret
  unfold typed_stmt_post_cond
  iexists ty; iframe Hv Hslots HR

theorem type_goto_precond (P : IProp GF) (Q : gmap label stmt) (b : label)
    (fn : function) (ls : List loc) (R : val → RefinedType GF → IProp GF) :
    typed_block P b fn ls R Q ∗ P ∗ True ⊢ typed_stmt (Goto b) fn ls R Q := by
  unfold typed_block stmt_block typed_stmt
  iintro ⟨#H, HP, _⟩ _
  iapply H $$ HP

private theorem wp_binop_bind_left (o : bin_op) (ot1 ot2 : op_type) (e1 e2 : expr) (Φ : val → IProp GF) :
    WP (to_rtexpr e1) {{ v, WP (to_rtexpr (BinOp o ot1 ot2 (Val v) e2)) {{ Φ }} }} ⊢
      WP (to_rtexpr (BinOp o ot1 ot2 e1 e2)) {{ Φ }} := by
  have h := wp_bind (EvContext.fill [ExprCtx (BinOpLCtx o ot1 ot2 (to_rtexpr e2))])
    (e := to_rtexpr e1) (Φ := Φ) (s := .NotStuck) (E := ⊤)
  simpa only [fill_agrees, RefinedC.Caesium.fill, List.foldl_cons, List.foldl_nil,
    lang_fill_item, expr_fill_item, to_rtexpr, ToVal.ofVal,
    EctxItemLanguage.instEctxLanguage, EctxLanguage.instLanguage, instLanguage, of_val, coerce_rtexpr] using h

private theorem wp_binop_bind_right (o : bin_op) (ot1 ot2 : op_type) (v1 : val) (e2 : expr) (Φ : val → IProp GF) :
    WP (to_rtexpr e2) {{ v, WP (to_rtexpr (BinOp o ot1 ot2 (Val v1) (Val v))) {{ Φ }} }} ⊢
      WP (to_rtexpr (BinOp o ot1 ot2 (Val v1) e2)) {{ Φ }} := by
  have h := wp_bind (EvContext.fill [ExprCtx (BinOpRCtx o ot1 ot2 v1)])
    (e := to_rtexpr e2) (Φ := Φ) (s := .NotStuck) (E := ⊤)
  simpa only [fill_agrees, RefinedC.Caesium.fill, List.foldl_cons, List.foldl_nil,
    lang_fill_item, expr_fill_item, to_rtexpr, ToVal.ofVal,
    EctxItemLanguage.instEctxLanguage, EctxLanguage.instLanguage, instLanguage, of_val, coerce_rtexpr] using h

theorem type_bin_op (o : bin_op) (e1 e2 : expr) (ot1 ot2 : op_type)
    (T : val → RefinedType GF → IProp GF) :
    typed_val_expr e1 (fun v1 ty1 => typed_val_expr e2 (fun v2 ty2 =>
      typed_bin_op v1 (ty1.ty_own_val v1) v2 (ty2.ty_own_val v2) o ot1 ot2 T)) ⊢
      typed_val_expr (BinOp o ot1 ot2 e1 e2) T := by
  unfold typed_bin_op typed_val_expr
  iintro He1 %Φ HΦ
  iapply wp_binop_bind_left
  iapply He1
  iintro %v1 %ty1 Hv1 He2
  iapply wp_binop_bind_right
  iapply He2
  iintro %v2 %ty2 Hv2 Hop
  iapply Hop $$ Hv1 Hv2 %Φ HΦ

theorem type_un_op (o : un_op) (e : expr) (ot : op_type)
    (T : val → RefinedType GF → IProp GF) :
    typed_val_expr e (fun v ty => typed_un_op v (ty.ty_own_val v) o ot T) ⊢
      typed_val_expr (UnOp o ot e) T := by
  unfold typed_un_op typed_val_expr
  iintro He %Φ HΦ
  have hb : WP (to_rtexpr e) {{ v, WP (to_rtexpr (UnOp o ot (Val v))) {{ Φ }} }} ⊢
      WP (to_rtexpr (UnOp o ot e)) {{ Φ }} := by
    have h := wp_bind (EvContext.fill [ExprCtx (UnOpCtx o ot)]) (e := to_rtexpr e)
      (s := .NotStuck) (E := ⊤) (Φ := Φ)
    simpa only [fill_agrees, RefinedC.Caesium.fill, List.foldl_cons, List.foldl_nil,
      lang_fill_item, expr_fill_item, to_rtexpr, ToVal.ofVal, of_val] using h
  iapply hb
  iapply He
  iintro %v %ty Hv Hop
  iapply Hop $$ Hv %Φ HΦ

end RefinedC.Typing
