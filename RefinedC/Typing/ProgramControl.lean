import RefinedC.Typing.ProgramSubsumption
import RefinedC.Typing.ControlTyping
import RefinedC.Typing.CallSyntax
import RefinedC.Typing.Annotations
import RefinedC.Iris.OpLifting
/-!
FOLLOWED: RefinedC 2e89846b, typing/programs.v:952–961,1150–1163,1185–1213,1272–1380,1536–1605 (BSD).
Full expression/statement continuation rules, short-circuit evaluation and exact
annotation step counts. CopyAs/SimplifyHyp premise packages are explicit certificates.
The shared statement-binding helper is reused with unchanged proof.
-/
namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode Iris.ProgramLogic
variable {GF : BundledGFunctors} [TypeG GF]
private theorem expr_bind (K : expr_ectx) (plug : expr → expr)
    (hp : ∀ e,to_rtexpr (plug e) = Expr (expr_fill_item K (to_rtexpr e)))
    (e : expr) (Φ : val → IProp GF) :
    WP (to_rtexpr e) {{ v,WP (to_rtexpr (plug (Val v))) {{ Φ }} }} ⊢ WP (to_rtexpr (plug e)) {{ Φ }} := by
  have h := wp_bind (EvContext.fill [ExprCtx K]) (e := to_rtexpr e) (Φ := Φ) (s := .NotStuck) (E := ⊤)
  simpa only [hp,fill_agrees,RefinedC.Caesium.fill,List.foldl_cons,List.foldl_nil,lang_fill_item,
    ToVal.ofVal,of_val,to_rtexpr] using h

theorem type_assert (Q : gmap label stmt) (ot : op_type) (e : expr) (s : stmt)
    (fn : function) (ls : List loc) (R : val → RefinedType GF → IProp GF) :
    typed_val_expr e (fun v ty => typed_assert ot v (ty.ty_own_val v) s fn ls R Q) ⊢
      typed_stmt (Assert ot e s) fn ls R Q := by
  unfold typed_val_expr typed_stmt
  iintro He %hlen
  iapply stmt_bind_expr Q _ e (IfSCtx ot none s StuckS) (fun e => Assert ot e s) (fun _ _ => rfl)
  iapply He
  iintro %v %ty Hv Hs
  iapply fupd_stmt
  isimp only [typed_assert] at Hs
  imod Hs $$ Hv with Hs
  cases ot with
  | BoolOp =>
    icases Hs with ⟨%b,%hv,%hb,Hs⟩
    imodintro; iapply stmt_assert_bool Q _ v s b hv hb
    isimp only [typed_stmt] at Hs
    iapply Hs $$ %hlen
  | IntOp it =>
    icases Hs with ⟨%n,%hv,%hn,Hs⟩
    imodintro; iapply stmt_assert_int Q _ it v s n hv hn
    isimp only [typed_stmt] at Hs
    iapply Hs $$ %hlen
  | PtrOp =>
    icases Hs with ⟨%l,%hv,%hl,Hpre,Hs⟩
    imodintro; iapply stmt_assert_ptr Q _ v s l hv hl $$ Hpre
    isimp only [typed_stmt] at Hs
    iapply Hs $$ %hlen
  | StructOp _ _ => icases Hs with ⟨⟩
  | UntypedOp _ => icases Hs with ⟨⟩

theorem type_annot_stmt {A : Type} (p : expr) (a : A) (s : stmt) (fn : function)
    (ls : List loc) (Q : gmap label stmt) (R : val → RefinedType GF → IProp GF) :
    typed_addr_of p (fun l β ty => typed_annot_stmt a l (ty.ty_own β l) (typed_stmt s fn ls R Q)) ⊢
      typed_stmt (AnnotStmt 0 a (ExprS (AddrOf p) s)) fn ls R Q := by
  unfold typed_stmt
  iintro H %hlen
  dsimp only [AnnotStmt, Nat.repeat, AddrOf]
  iapply stmt_bind_expr Q _ p (ExprSCtx s) (fun e => ExprS e s) (fun _ _ => rfl)
  isimp only [typed_addr_of] at H
  iapply H
  iintro %l %β %ty Hl Ha
  iapply stmt_exprs
  isimp only [typed_annot_stmt] at Ha
  ihave Ha := Ha $$ Hl
  iapply step_fupd_wand $$ Ha
  iintro Hs; iapply Hs $$ %hlen

theorem type_annot_stmt_assert {A : Type} (P : A → IProp GF) (id : String) (s : stmt)
    (fn : function) (ls : List loc) (R : val → RefinedType GF → IProp GF) (Q : gmap label stmt) :
    iprop(∃ a,P a ∗ (P a -∗ typed_stmt s fn ls R Q)) ⊢
      typed_stmt (AnnotStmt 0 (assert_annot.AssertAnnot id) s) fn ls R Q := by
  dsimp only [AnnotStmt,Nat.repeat]
  iintro ⟨%a,HP,HT⟩; iapply HT $$ HP

theorem typed_block_rec (Ps : gmap label (IProp GF)) (M : LiModal GF) (Q : gmap label stmt)
    (fn : function) (ls : List loc) (R : val → RefinedType GF → IProp GF) (s : stmt) :
    iprop([∗map] b ↦ P ∈ Ps,∃ s,⌜Q !! b = some s⌝ ∗
      □ (([∗map] b ↦ P ∈ Ps,typed_block P b fn ls R Q) -∗ P -∗ typed_stmt s fn ls R Q)) -∗
    iprop(([∗map] b ↦ P ∈ Ps,typed_block P b fn ls R Q) -∗ typed_stmt s fn ls R Q) -∗
      M.li_modal (typed_stmt s fn ls R Q) := by
  iintro HQ Hs
  iapply M.li_modal_intro
  unfold typed_stmt
  iintro %hlen
  iapply Hs $$ [HQ] %hlen
  unfold typed_block
  iapply stmt_block_rec
  iapply BigSepM.bigSepM_impl $$ HQ
  iintro !> %b %P %_ ⟨%sb,%hb,#H⟩
  iexists sb; iframe %hb
  iintro !> Hblocks HP
  iapply H $$ Hblocks HP %hlen

theorem type_copy_alloc_id (e1 e2 : expr) (ot : op_type) (T : val → RefinedType GF → IProp GF) :
    typed_val_expr e1 (fun v1 ty1 => typed_val_expr e2 (fun v2 ty2 =>
      typed_copy_alloc_id v1 (ty1.ty_own_val v1) v2 (ty2.ty_own_val v2) ot T)) ⊢
      typed_val_expr (CopyAllocId ot e1 e2) T := by
  unfold typed_copy_alloc_id typed_val_expr
  iintro He1 %Φ HΦ
  iapply expr_bind (CopyAllocIdLCtx ot (to_rtexpr e2)) (fun e => CopyAllocId ot e e2) (fun _ => by simp only [to_rtexpr,expr_fill_item])
  iapply He1
  iintro %v1 %ty1 Hv1 He2
  iapply expr_bind (CopyAllocIdRCtx ot v1) (fun e => CopyAllocId ot (Val v1) e) (fun _ => by simp only [to_rtexpr,expr_fill_item,coerce_rtexpr])
  iapply He2
  iintro %v2 %ty2 Hv2 Hop
  iapply Hop $$ Hv1 Hv2 %Φ HΦ

theorem type_cas (ot : op_type) (e1 e2 e3 : expr) (T : val → RefinedType GF → IProp GF) :
    typed_val_expr e1 (fun v1 ty1 => typed_val_expr e2 (fun v2 ty2 => typed_val_expr e3 (fun v3 ty3 =>
      typed_cas ot v1 (ty1.ty_own_val v1) v2 (ty2.ty_own_val v2) v3 (ty3.ty_own_val v3) T))) ⊢
      typed_val_expr (CAS ot e1 e2 e3) T := by
  unfold typed_cas typed_val_expr
  iintro He1 %Φ HΦ
  iapply expr_bind (CASLCtx ot (to_rtexpr e2) (to_rtexpr e3)) (fun e => CAS ot e e2 e3) (fun _ => by simp only [to_rtexpr,expr_fill_item])
  iapply He1
  iintro %v1 %ty1 Hv1 He2
  iapply expr_bind (CASMCtx ot v1 (to_rtexpr e3)) (fun e => CAS ot (Val v1) e e3) (fun _ => by simp only [to_rtexpr,expr_fill_item,coerce_rtexpr])
  iapply He2
  iintro %v2 %ty2 Hv2 He3
  iapply expr_bind (CASRCtx ot v1 v2) (fun e => CAS ot (Val v1) (Val v2) e) (fun _ => by simp only [to_rtexpr,expr_fill_item,coerce_rtexpr])
  iapply He3
  iintro %v3 %ty3 Hv3 Hop
  iapply Hop $$ Hv1 Hv2 Hv3 %Φ HΦ

theorem type_ife (ot : op_type) (e1 e2 e3 : expr) (T : val → RefinedType GF → IProp GF) :
    typed_val_expr e1 (fun v ty => typed_if ot v (ty.ty_own_val v) (typed_val_expr e2 T) (typed_val_expr e3 T)) ⊢
      typed_val_expr (IfE ot e1 e2 e3) T := by
  unfold typed_val_expr
  iintro He %Φ HΦ
  iapply expr_bind (IfECtx ot e2 e3) (fun e => IfE ot e e2 e3) (fun _ => by simp only [to_rtexpr,expr_fill_item,coerce_rtexpr])
  iapply He
  iintro %v %ty Hv Hif
  iapply fupd_wp
  isimp only [typed_if] at Hif
  imod Hif $$ Hv with Hif
  imodintro
  cases ot with
  | BoolOp =>
    icases Hif with ⟨%b,%hv,H⟩
    iapply wp_if_bool Φ v e2 e3 b hv
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
    all_goals iapply H $$ %Φ HΦ
  | IntOp it =>
    icases Hif with ⟨%n,%hv,H⟩
    iapply wp_if_int Φ it v e2 e3 n hv
    by_cases hn : n ≠ 0
    · simp only [ite_eq_left hn]; iapply H $$ %Φ HΦ
    · simp only [ite_eq_right hn]; iapply H $$ %Φ HΦ
  | PtrOp =>
    icases Hif with ⟨%l,%hv,Hpre,H⟩
    iapply wp_if_ptr Φ v e2 e3 l hv $$ Hpre
    by_cases hl : l ≠ NULL_loc
    · simp only [ite_eq_left hl]; iapply H $$ %Φ HΦ
    · simp only [ite_eq_right hl]; iapply H $$ %Φ HΦ
  | StructOp _ _ => icases Hif with ⟨⟩
  | UntypedOp _ => icases Hif with ⟨⟩

theorem type_logical_and (ot1 ot2 : op_type) (e1 e2 : expr) (T : val → RefinedType GF → IProp GF) :
    typed_val_expr e1 (fun v1 ty1 => typed_if ot1 v1 (ty1.ty_own_val v1)
      (typed_val_expr e2 (fun v2 ty2 => typed_if ot2 v2 (ty2.ty_own_val v2)
        (typed_value (i2v 1 i32) (T (i2v 1 i32))) (typed_value (i2v 0 i32) (T (i2v 0 i32)))))
      (typed_value (i2v 0 i32) (T (i2v 0 i32)))) ⊢ typed_val_expr (LogicalAnd ot1 ot2 i32 e1 e2) T := by
  unfold LogicalAnd
  iintro H; iapply type_ife
  iapply typed_val_expr_wand $$ H
  iintro %v %ty H
  iapply typed_if_wand $$ H
  isplit
  · iintro H; iapply type_ife
    iapply typed_val_expr_wand $$ H
    iintro %v2 %ty2 H
    iapply typed_if_wand $$ H
    isplit <;> (iintro H; iapply type_val $$ H)
  · iintro H; iapply type_val $$ H

theorem type_logical_or (ot1 ot2 : op_type) (e1 e2 : expr) (T : val → RefinedType GF → IProp GF) :
    typed_val_expr e1 (fun v1 ty1 => typed_if ot1 v1 (ty1.ty_own_val v1)
      (typed_value (i2v 1 i32) (T (i2v 1 i32)))
      (typed_val_expr e2 (fun v2 ty2 => typed_if ot2 v2 (ty2.ty_own_val v2)
        (typed_value (i2v 1 i32) (T (i2v 1 i32))) (typed_value (i2v 0 i32) (T (i2v 0 i32)))))) ⊢
      typed_val_expr (LogicalOr ot1 ot2 i32 e1 e2) T := by
  unfold LogicalOr
  iintro H; iapply type_ife
  iapply typed_val_expr_wand $$ H
  iintro %v %ty H
  iapply typed_if_wand $$ H
  isplit
  · iintro H; iapply type_val $$ H
  · iintro H; iapply type_ife
    iapply typed_val_expr_wand $$ H
    iintro %v2 %ty2 H
    iapply typed_if_wand $$ H
    isplit <;> (iintro H; iapply type_val $$ H)

theorem type_skipe (e : expr) (T : val → RefinedType GF → IProp GF) :
    typed_val_expr e (fun v ty => iprop(|={⊤}[∅]▷=> T v ty)) ⊢ typed_val_expr (SkipE e) T := by
  unfold typed_val_expr
  iintro He %Φ HΦ
  iapply expr_bind SkipECtx SkipE (fun _ => by simp only [to_rtexpr,expr_fill_item])
  iapply He
  iintro %v %ty Hv HT
  iapply wp_step_fupd (by change RefinedC.Caesium.to_val _ = none; simp only [to_rtexpr,to_val]) Iris.Std.LawfulSet.empty_subset $$ HT
  iapply wp_skip
  inext
  iintro HT; imodintro
  iapply HΦ $$ Hv HT

theorem type_skipe' (e : expr) (T : val → RefinedType GF → IProp GF) :
    typed_val_expr e T ⊢ typed_val_expr (SkipE e) T := by
  unfold typed_val_expr
  iintro He %Φ HΦ
  iapply expr_bind SkipECtx SkipE (fun _ => by simp only [to_rtexpr,expr_fill_item])
  iapply He
  iintro %v %ty Hv HT
  iapply wp_skip; inext; iapply HΦ $$ Hv HT

theorem type_macro_expr (m : List expr → expr) (es : List expr) (T : val → RefinedType GF → IProp GF) :
    typed_macro_expr m es T ⊢ typed_val_expr (MacroE m es) T := .rfl


private theorem annot_fill (n : Nat) {A : Type} (a : A) (e : expr) :
    EvContext.fill (List.replicate n (ExprCtx SkipECtx)) (to_rtexpr e) = to_rtexpr (AnnotExpr n a e) := by
  induction n generalizing e with
  | zero => simp only [List.replicate_zero,fill_agrees,RefinedC.Caesium.fill,List.foldl_nil,AnnotExpr,Nat.repeat]
  | succ n ih =>
    rw [annot_expr_S_r]
    simp only [List.replicate_succ,fill_agrees,RefinedC.Caesium.fill,List.foldl_cons,lang_fill_item,expr_fill_item]
    simpa only [fill_agrees,RefinedC.Caesium.fill,to_rtexpr,lang_fill_item,expr_fill_item] using ih (SkipE e)

private theorem wp_annot_bind (n : Nat) {A : Type} (a : A) (e : expr) (Φ : val → IProp GF) :
    WP (to_rtexpr e) {{ v,WP (to_rtexpr (AnnotExpr n a (Val v))) {{ Φ }} }} ⊢
      WP (to_rtexpr (AnnotExpr n a e)) {{ Φ }} := by
  have h := wp_bind (EvContext.fill (List.replicate n (ExprCtx SkipECtx))) (e := to_rtexpr e)
    (Φ := Φ) (s := .NotStuck) (E := ⊤)
  have hv (v : val) : ToVal.ofVal v = to_rtexpr (Val v) := by simp only [ToVal.ofVal,of_val,to_rtexpr]
  simpa only [hv,annot_fill n a] using h

private theorem wp_annot_val (n : Nat) {A : Type} (a : A) (v : val) (Φ : val → IProp GF) :
    iprop(|={⊤}[∅]▷=>^[n] |={⊤}=> Φ v) ⊢ WP (to_rtexpr (AnnotExpr n a (Val v))) {{ Φ }} := by
  induction n with
  | zero =>
    -- iris-lean v4.35.0 defines `step_fupdN` by recursion (no longer `Nat.repeat`; `AnnotExpr`'s iteration still is)
    dsimp only [AnnotExpr,Nat.repeat,step_fupdN]
    iintro H; iapply fupd_wp; imod H; imodintro
    iapply wp_value (v := v) ⟨by simp only [ToVal.ofVal,of_val,to_rtexpr]⟩; iexact H
  | succ n ih =>
    rw [annot_expr_S_r]
    iintro H
    iapply wp_annot_bind
    isimp only [step_fupdN] at H
    iapply wp_step_fupd (E₁ := ⊤) (E₂ := ∅) (e := to_rtexpr (SkipE (Val v))) (by change RefinedC.Caesium.to_val _ = none; simp only [to_rtexpr,to_val])
      Iris.Std.LawfulSet.empty_subset $$ H
    iapply wp_skip
    inext; iintro H; imodintro; iapply ih $$ H

theorem type_annot_expr (n : Nat) {A : Type} (a : A) (e : expr) (T : val → RefinedType GF → IProp GF) :
    typed_val_expr e (fun v ty => typed_annot_expr n a v (ty.ty_own_val v)
      (find_in_context (FindVal v) (fun ty => T v ty))) ⊢ typed_val_expr (AnnotExpr n a e) T := by
  unfold typed_val_expr
  iintro He %Φ HΦ
  iapply wp_annot_bind
  iapply He
  iintro %v %ty Hv HT
  isimp only [typed_annot_expr] at HT
  ihave HT := HT $$ Hv
  iapply wp_annot_val
  iapply step_fupdN_wand $$ HT
  iintro H
  isimp only [find_in_context,FindVal] at H
  imod H with ⟨%ty,Hv,HT⟩
  imodintro; iapply HΦ $$ Hv HT

theorem copy_as_id (l : loc) (β : OwnState) (ty : RefinedType GF) [Copyable ty]
    (T : RefinedType GF → IProp GF) : T ty ⊢ copy_as l β ty T := by
  unfold copy_as
  iintro HT H; iexists ty; iframe H HT; exact pure_intro inferInstance

theorem copy_as_refinement {A : Type} (l : loc) (β : OwnState) (ty : RType GF A)
    [HC : ∀ x, CopyAs l β (x @@ ty)] (T : RefinedType GF → IProp GF) :
    iprop(∀ x,((HC x).copy_as_proof T).i2p_P) ⊢ copy_as l β (ty_of_rty ty) T := by
  dsimp only [copy_as,ty_of_rty]
  iintro HT ⟨%x,H⟩
  ihave HT := HT $$ %x
  ihave HT := ((HC x).copy_as_proof T).i2p_proof $$ HT
  isimp only [copy_as] at HT
  iapply HT $$ H

theorem subsume_share {A : Type} (l : loc) (ty1 : RefinedType GF) (ty2 : A → RefinedType GF) (T : A → IProp GF) :
    subsume (ty1.ty_own .Own l) (lm_fupd ⊤) (fun x => (ty2 x).ty_own .Own l) T ⊢
      subsume (ty1.ty_own .Own l) (lm_fupd ⊤) (fun x => (ty2 x).ty_own .Shr l) T := by
  dsimp only [subsume,lm_fupd]
  iintro Hsub H
  imod Hsub $$ H with ⟨%x,H,HT⟩
  imod (ty2 x).ty_share l ⊤ CoPset.subseteq_top $$ H with H
  imodintro; iexists x; iframe H HT

theorem annot_share (l : loc) (ty : RefinedType GF) (T : IProp GF) :
    iprop(ty.ty_own .Shr l -∗ T) ⊢ typed_annot_stmt share_annot.ShareAnnot l (ty.ty_own .Own l) T := by
  unfold typed_annot_stmt
  iintro HT H
  imod ty.ty_share l ⊤ CoPset.subseteq_top $$ H with H
  iapply step_fupd_intro Iris.Std.LawfulSet.empty_subset
  inext; iapply HT $$ H

def STOPPED : IProp GF := iprop(False)
theorem annot_stop (l : loc) (β : OwnState) (ty : RefinedType GF) (T : IProp GF) :
    iprop(ty.ty_own β l -∗ STOPPED) ⊢ typed_annot_stmt stop_annot.StopAnnot l (ty.ty_own β l) T := by
  unfold typed_annot_stmt STOPPED
  iintro HT H; icases HT $$ H with ⟨⟩

/-- programs.v:1577: `Some (Npos n)` is `some (n + 1)` (a `positive` as a `Nat` successor, the dictionary). -/
theorem annot_unfold_once (l : loc) (β : OwnState) (ty : RefinedType GF) (n : Nat)
    [SH : SimplifyHyp (ty.ty_own β l) (lm_fupd ⊤) (some (n + 1))] (T : IProp GF) :
    (SH.simplify_hyp_proof T).i2p_P ⊢ typed_annot_stmt unfold_once_annot.UnfoldOnceAnnot l (ty.ty_own β l) T := by
  unfold typed_annot_stmt
  iintro Hs H
  ihave Hs := (SH.simplify_hyp_proof T).i2p_proof $$ Hs
  isimp only [simplify_hyp,lm_fupd] at Hs
  imod Hs $$ H with HT
  iapply step_fupd_intro Iris.Std.LawfulSet.empty_subset
  inext; iexact HT

theorem annot_learn (l : loc) (β : OwnState) (ty : RefinedType GF) [L : Learnable (ty.ty_own β l)] (T : IProp GF) :
    iprop(L.learnable_data ∗ ty.ty_own β l -∗ T) ⊢
      typed_annot_stmt learn_annot.LearnAnnot l (ty.ty_own β l) T := by
  unfold typed_annot_stmt
  iintro HT H
  ihave #HD := L.learnable_learn $$ H
  iapply step_fupd_intro Iris.Std.LawfulSet.empty_subset
  inext; iapply HT; iframe HD H

theorem annot_learn_aligment (l : loc) (β : OwnState) (ty : RefinedType GF) (n : Nat)
    [LearnAlignment β ty (some n)] (T : IProp GF) :
    iprop(⌜aligned_to l n⌝ -∗ ty.ty_own β l -∗ T) ⊢
      typed_annot_stmt learn_alignment_annot.LearnAlignmentAnnot l (ty.ty_own β l) T := by
  unfold typed_annot_stmt
  iintro HT H
  ihave %ha := LearnAlignment.learnalign_learn (β := β) (ty := ty) (n := some n) l $$ H
  iapply step_fupd_intro Iris.Std.LawfulSet.empty_subset
  inext; iapply HT $$ %ha H

theorem typed_binop_comma (v1 v2 : val) (P : IProp GF) (ty : RefinedType GF)
    (ot1 ot2 : op_type) (T : val → RefinedType GF → IProp GF) :
    iprop(P -∗ T v2 ty) ⊢ typed_bin_op v1 P v2 (ty.ty_own_val v2) Comma ot1 ot2 T := by
  unfold typed_bin_op typed_val_expr
  iintro HT H1 H2 %Φ HΦ
  iapply wp_binop_det_pure v2 v1 v2 Φ Comma ⊤ ot1 ot2
    (by
      intro σ v
      constructor
      · intro h
        cases h <;> simp_all only [reduceCtorEq]
      · intro h; subst v; exact CommaOp ot1 ot2 σ v1 v2)
  inext
  ihave HT := HT $$ H1
  iapply HΦ $$ H2 HT

/-! programs.v:960, 1540–1606: the registrations of this module's rules, with their priorities. -/

@[reducible] def typed_binop_comma_inst := [instance typed_binop_comma]
attribute [instance 1001 - 0, li_instance] typed_binop_comma_inst
@[reducible] def copy_as_id_inst := [instance copy_as_id]
attribute [instance 1001 - 1000, li_instance] copy_as_id_inst
@[reducible] def copy_as_refinement_inst := [instance copy_as_refinement]
attribute [instance 1001 - 1, li_instance] copy_as_refinement_inst
@[reducible] def subsume_share_inst := [instance subsume_share]
attribute [instance 1001 - 200, li_instance] subsume_share_inst
@[reducible] def annot_share_inst := [instance annot_share]
attribute [instance 1001 - 0, li_instance] annot_share_inst
@[reducible] def annot_stop_inst := [instance annot_stop]
attribute [instance 1001 - 0, li_instance] annot_stop_inst
@[reducible] def annot_unfold_once_inst := [instance annot_unfold_once]
attribute [instance 1001 - 2, li_instance] annot_unfold_once_inst
@[reducible] def annot_learn_inst := [instance annot_learn]
attribute [instance 1001 - 1, li_instance] annot_learn_inst
@[reducible] def annot_learn_aligment_inst := [instance annot_learn_aligment]
attribute [instance 1001 - 2, li_instance] annot_learn_aligment_inst

end RefinedC.Typing
