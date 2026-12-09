import RefinedC.Iris.LiftingCore
import RefinedC.Caesium.notation

/-!
FOLLOWED: RefinedC 2e89846b, caesium/lifting.v:884–977 (BSD).
Expression evaluation order follows the port contexts. The named expr_list_wp
factors the source fold without changing its accumulated-value argument.
-/

namespace RefinedC.Iris
open RefinedC.Caesium _root_.Iris Iris.BI Iris.ProofMode Iris.ProgramLogic
variable {GF : BundledGFunctors} [RefinedCG GF]

theorem wp_skip (Φ : val → IProp GF) (v : val) (E : CoPset) :
    ▷ Φ v ⊢ WP (to_rtexpr (SkipE (Val v))) @ E {{ Φ }} := by
  iintro H
  iapply wp_lift_expr_step E _ Φ (by simp only [to_rtexpr, to_val])
  iintro %σ Hσ
  imodintro
  isplit
  · ipureintro; exact ⟨[], _, σ, [], SkipES v σ⟩
  iintro !> %obs %e' %σ' %forks %hs _
  cases hs
  imodintro
  isplit; exact pure_intro rfl
  iframe Hσ
  iapply wp_value (v := v) ⟨by simp only [ToVal.ofVal, of_val, coerce_rtexpr, to_rtexpr]⟩
  iexact H

private theorem vals_inj {xs ys : List val} (h : List.map Val xs = List.map Val ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      obtain ⟨hxy, htail⟩ := List.cons.inj h
      cases expr.Val.inj hxy
      rw [ih htail]

theorem wp_concat (E : CoPset) (Φ : val → IProp GF) (vs : List val) :
    Φ (mjoin vs) ⊢ WP (to_rtexpr (Concat (Val <$> vs))) @ E {{ Φ }} := by
  iintro H
  iapply wp_lift_expr_step E _ Φ (by simp only [to_rtexpr, to_val])
  iintro %σ Hσ
  imodintro
  isplit
  · ipureintro; exact ⟨[], _, σ, [], ConcatS vs σ⟩
  iintro !> %obs %e' %σ' %forks %hs _
  generalize he : Concat (Val <$> vs) = e at hs
  cases hs with
  | ConcatS vs' _ =>
    have hv := vals_inj (expr.Concat.inj he)
    subst vs'
    imodintro
    isplit; exact pure_intro rfl
    iframe Hσ
    iapply wp_value (v := mjoin vs) ⟨by simp only [ToVal.ofVal, of_val, coerce_rtexpr, to_rtexpr]⟩
    iexact H
  | _ => cases he

def expr_list_wp (E : CoPset) (es : List expr) (post : List val → IProp GF) : List val → IProp GF :=
  es.foldr (fun e cont vs => iprop(WP (to_rtexpr e) @ E {{ v, cont (vs ++ [v]) }})) post

private theorem concat_fill (vs : List val) (e : expr) (es : List expr) :
    to_rtexpr (Concat ((Val <$> vs) ++ e :: es)) =
      EvContext.fill [ExprCtx (ConcatCtx vs (to_rtexpr <$> es))] (to_rtexpr e) := by
  simp only [fill_agrees, RefinedC.Caesium.fill, List.foldl_cons, List.foldl_nil,
    lang_fill_item, expr_fill_item, to_rtexpr, Functor.map, List.map_append, List.map_cons,
    List.map_map, Function.comp_def]

private theorem concat_fill_value (vs : List val) (v : val) (es : List expr) :
    EvContext.fill [ExprCtx (ConcatCtx vs (to_rtexpr <$> es))] (of_val v) =
      to_rtexpr (Concat ((Val <$> (vs ++ [v])) ++ es)) := by
  simp only [fill_agrees, RefinedC.Caesium.fill, List.foldl_cons, List.foldl_nil,
    lang_fill_item, expr_fill_item, to_rtexpr, of_val, Functor.map, List.map_append,
    List.map_cons, List.map_nil, List.map_map, Function.comp_def, List.append_assoc,
    List.cons_append, List.nil_append]

private theorem concat_bind_acc (vs : List val) (E : CoPset) (Φ : val → IProp GF)
    (es : List expr) (acc : List val) :
    expr_list_wp E es (fun vl => iprop(WP (to_rtexpr (Concat (Val <$> (vs ++ vl)))) @ E {{ Φ }})) acc ⊢
      WP (to_rtexpr (Concat ((Val <$> (vs ++ acc)) ++ es))) @ E {{ Φ }} := by
  induction es generalizing acc with
  | nil => simp only [expr_list_wp, List.foldr_nil, List.append_nil]; exact .rfl
  | cons e es ih =>
    dsimp only [expr_list_wp, List.foldr_cons]
    rw [concat_fill]
    iintro H
    iapply wp_bind
    iapply wp_wand $$ H
    iintro %v H
    simp only [ToVal.ofVal]
    rw [concat_fill_value, List.append_assoc]
    have ih' := ih (acc ++ [v])
    dsimp only [expr_list_wp] at ih'
    iapply ih' $$ H

theorem wp_concat_bind_ind (vs : List val) (E : CoPset) (Φ : val → IProp GF) (es : List expr) :
    expr_list_wp E es (fun vl => iprop(WP (to_rtexpr (Concat (Val <$> (vs ++ vl)))) @ E {{ Φ }})) [] ⊢
      WP (to_rtexpr (Concat ((Val <$> vs) ++ es))) @ E {{ Φ }} := by
  simpa only [List.append_nil] using concat_bind_acc vs E Φ es []

theorem wp_concat_bind (E : CoPset) (Φ : val → IProp GF) (es : List expr) :
    expr_list_wp E es (fun vl => iprop(WP (to_rtexpr (Concat (Val <$> vl))) @ E {{ Φ }})) [] ⊢
      WP (to_rtexpr (Concat es)) @ E {{ Φ }} := by
  simpa only [List.nil_append, Functor.map, List.map_nil] using wp_concat_bind_ind [] E Φ es

private theorem call_fill (vf : val) (vs : List val) (e : expr) (es : List expr) :
    to_rtexpr (Call (Val vf) ((Val <$> vs) ++ e :: es)) =
      EvContext.fill [ExprCtx (CallRCtx vf vs (to_rtexpr <$> es))] (to_rtexpr e) := by
  simp only [fill_agrees, RefinedC.Caesium.fill, List.foldl_cons, List.foldl_nil,
    lang_fill_item, expr_fill_item, coerce_rtexpr, to_rtexpr, Functor.map, List.map_append, List.map_cons,
    List.map_map, Function.comp_def]

private theorem call_fill_value (vf : val) (vs : List val) (v : val) (es : List expr) :
    EvContext.fill [ExprCtx (CallRCtx vf vs (to_rtexpr <$> es))] (of_val v) =
      to_rtexpr (Call (Val vf) ((Val <$> (vs ++ [v])) ++ es)) := by
  simp only [fill_agrees, RefinedC.Caesium.fill, List.foldl_cons, List.foldl_nil,
    lang_fill_item, expr_fill_item, coerce_rtexpr, to_rtexpr, of_val, Functor.map, List.map_append,
    List.map_cons, List.map_nil, List.map_map, Function.comp_def, List.append_assoc,
    List.cons_append, List.nil_append]

private theorem call_bind_acc (vf : val) (vs : List val) (E : CoPset) (Φ : val → IProp GF)
    (es : List expr) (acc : List val) :
    expr_list_wp E es (fun vl => iprop(WP (to_rtexpr (Call (Val vf) (Val <$> (vs ++ vl)))) @ E {{ Φ }})) acc ⊢
      WP (to_rtexpr (Call (Val vf) ((Val <$> (vs ++ acc)) ++ es))) @ E {{ Φ }} := by
  induction es generalizing acc with
  | nil => simp only [expr_list_wp, List.foldr_nil, List.append_nil]; exact .rfl
  | cons e es ih =>
    dsimp only [expr_list_wp, List.foldr_cons]
    rw [call_fill]
    iintro H
    iapply wp_bind
    iapply wp_wand $$ H
    iintro %v H
    simp only [ToVal.ofVal]
    rw [call_fill_value, List.append_assoc]
    have ih' := ih (acc ++ [v])
    dsimp only [expr_list_wp] at ih'
    iapply ih' $$ H

theorem wp_call_bind_ind (vf : val) (vs : List val) (E : CoPset) (Φ : val → IProp GF) (es : List expr) :
    expr_list_wp E es (fun vl => iprop(WP (to_rtexpr (Call (Val vf) (Val <$> (vs ++ vl)))) @ E {{ Φ }})) [] ⊢
      WP (to_rtexpr (Call (Val vf) ((Val <$> vs) ++ es))) @ E {{ Φ }} := by
  simpa only [List.append_nil] using call_bind_acc vf vs E Φ es []

private theorem call_left_fill (e : expr) (es : List expr) :
    to_rtexpr (Call e es) = EvContext.fill [ExprCtx (CallLCtx (to_rtexpr <$> es))] (to_rtexpr e) := by
  simp only [fill_agrees, RefinedC.Caesium.fill, List.foldl_cons, List.foldl_nil,
    lang_fill_item, expr_fill_item, to_rtexpr, Functor.map]

private theorem call_left_value (vf : val) (es : List expr) :
    EvContext.fill [ExprCtx (CallLCtx (to_rtexpr <$> es))] (of_val vf) = to_rtexpr (Call (Val vf) es) := by
  simp only [fill_agrees, RefinedC.Caesium.fill, List.foldl_cons, List.foldl_nil,
    lang_fill_item, expr_fill_item, to_rtexpr, of_val, Functor.map]

theorem wp_call_bind (E : CoPset) (Φ : val → IProp GF) (es : List expr) (ef : expr) :
    WP (to_rtexpr ef) @ E {{ vf,
      expr_list_wp E es (fun vl => iprop(WP (to_rtexpr (Call (Val vf) (Val <$> vl))) @ E {{ Φ }})) [] }} ⊢
    WP (to_rtexpr (Call ef es)) @ E {{ Φ }} := by
  rw [call_left_fill]
  iintro H
  iapply wp_bind
  iapply wp_wand $$ H
  iintro %vf H
  simp only [ToVal.ofVal]
  rw [call_left_value]
  have h := wp_call_bind_ind vf [] E Φ es
  simp only [List.nil_append, Functor.map, List.map_nil] at h
  iapply h $$ H

theorem expr_list_wp_mono (E : CoPset) (es : List expr) (post1 post2 : List val → IProp GF)
    (h : ∀ vs, post1 vs ⊢ post2 vs) (vs : List val) :
    expr_list_wp E es post1 vs ⊢ expr_list_wp E es post2 vs := by
  induction es generalizing vs with
  | nil => exact h vs
  | cons e es ih =>
    dsimp only [expr_list_wp, List.foldr_cons]
    iintro H
    iapply wp_wand $$ H
    iintro %v H
    have hi := ih (vs ++ [v])
    dsimp only [expr_list_wp] at hi
    iapply hi $$ H

theorem wp_struct_init (E : CoPset) (Φ : val → IProp GF) (sl : struct_layout)
    (fs : List (String × expr)) :
    (sl.sl_members.foldr (fun p cont vs => iprop(
      WP (to_rtexpr ((p.1 >>= fun n => (list_to_map fs : gmap String expr) !! n).getD
        (Val (replicate (ly_size p.2) MPoison)))) @ E {{ v, cont (vs ++ [v]) }}))
      (fun vs => Φ (mjoin vs)) []) ⊢ WP (to_rtexpr (StructInit sl fs)) @ E {{ Φ }} := by
  unfold StructInit
  iintro H
  iapply wp_concat_bind
  iapply expr_list_wp_mono E _ _ _ (fun vs => wp_concat E Φ vs)
  simp only [expr_list_wp, List.foldr_map]
  iexact H

end RefinedC.Iris
