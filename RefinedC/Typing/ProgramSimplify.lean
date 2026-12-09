import RefinedC.Typing.ProgramContext
/-!
FOLLOWED: RefinedC 2e89846b, typing/programs.v:931–950,963–1061,1063–1080 (BSD).
The simplification rules with upstream's class premises (`SimplifyHyp P (={⊤}=) o`, `TCOneIsSome`), the source
optional natural priorities, strict comparison and nested selection in the statements' `let`s as upstream writes
them, and their registrations at `| 1000`.
-/
namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode Iris.ProgramLogic
variable {GF : BundledGFunctors} [TypeG GF]

omit [TypeG GF] in
private theorem ranked2_elim (o1 o2 : Option Nat) (G1 G2 J : IProp GF) (h1 : G1 ⊢ J) (h2 : G2 ⊢ J) :
    (match o1, o2 with
      | some n1, some n2 => if n2 < n1 then G2 else G1
      | some _, _ => G1
      | _, _ => G2) ⊢ J := by
  cases o1 <;> cases o2 <;> dsimp only
  · exact h2
  · exact h2
  · exact h1
  · split <;> assumption

omit [TypeG GF] in
private theorem ranked_pair_elim (a b : Option Nat × IProp GF) (J : IProp GF) (ha : a.2 ⊢ J) (hb : b.2 ⊢ J) :
    (match a.1, b.1 with
      | some n1, some n2 => if n2 < n1 then b else a
      | some _, _ => a
      | _, _ => b).2 ⊢ J := by
  rcases a with ⟨oa,Pa⟩; rcases b with ⟨ob,Pb⟩
  cases oa <;> cases ob <;> dsimp only
  · exact hb
  · exact hb
  · exact ha
  · split <;> assumption

theorem typed_binop_simplify (v1 : val) (P1 : IProp GF) (v2 : val) (P2 : IProp GF) (ot1 ot2 : op_type)
    (o1 o2 : Option Nat) [SH1 : SimplifyHyp P1 (lm_fupd ⊤) o1] [SH2 : SimplifyHyp P2 (lm_fupd ⊤) o2]
    [TCOneIsSome o1 o2] (op : bin_op) (T : val → RefinedType GF → IProp GF) :
    let G1 := (SH1.simplify_hyp_proof (find_in_context (FindValP v1)
      (fun P => typed_bin_op v1 P v2 P2 op ot1 ot2 T))).i2p_P
    let G2 := (SH2.simplify_hyp_proof (find_in_context (FindValP v2)
      (fun P => typed_bin_op v1 P1 v2 P op ot1 ot2 T))).i2p_P
    let G := match o1, o2 with
      | some n1, some n2 => if n2 < n1 then G2 else G1
      | some _, _ => G1
      | _, _ => G2
    G ⊢ typed_bin_op v1 P1 v2 P2 op ot1 ot2 T := by
  dsimp only
  apply ranked2_elim
  · unfold typed_bin_op
    iintro Hs H1 H2
    ihave Hs := (SH1.simplify_hyp_proof _).i2p_proof $$ Hs
    isimp only [simplify_hyp,lm_fupd,find_in_context,FindValP,id] at Hs
    unfold typed_val_expr
    iintro %Φ HΦ; iapply fupd_wp
    imod Hs $$ H1 with ⟨%P,H,Hsub⟩
    imodintro
    iapply Hsub $$ H H2 %Φ HΦ
  · unfold typed_bin_op
    iintro Hs H1 H2
    ihave Hs := (SH2.simplify_hyp_proof _).i2p_proof $$ Hs
    isimp only [simplify_hyp,lm_fupd,find_in_context,FindValP,id] at Hs
    unfold typed_val_expr
    iintro %Φ HΦ; iapply fupd_wp
    imod Hs $$ H2 with ⟨%P,H,Hsub⟩
    imodintro
    iapply Hsub $$ H1 H %Φ HΦ
@[reducible] def typed_binop_simplify_inst := [instance typed_binop_simplify]
attribute [instance 1001 - 1000, li_instance] typed_binop_simplify_inst

theorem typed_unop_simplify (v : val) (P : IProp GF) (n : Nat) (ot : op_type)
    [SH : SimplifyHyp P (lm_fupd ⊤) (some n)] (op : un_op) (T : val → RefinedType GF → IProp GF) :
    (SH.simplify_hyp_proof (find_in_context (FindValP v) (fun P => typed_un_op v P op ot T))).i2p_P ⊢
      typed_un_op v P op ot T := by
  unfold typed_un_op
  iintro Hs H
  ihave Hs := (SH.simplify_hyp_proof _).i2p_proof $$ Hs
  isimp only [simplify_hyp,lm_fupd,find_in_context,FindValP,id] at Hs
  unfold typed_val_expr
  iintro %Φ HΦ; iapply fupd_wp
  imod Hs $$ H with ⟨%P,H,Hsub⟩
  imodintro
  iapply Hsub $$ H %Φ HΦ
@[reducible] def typed_unop_simplify_inst := [instance typed_unop_simplify]
attribute [instance 1001 - 1000, li_instance] typed_unop_simplify_inst

theorem typed_copy_alloc_id_simplify (v1 : val) (P1 : IProp GF) (v2 : val) (P2 : IProp GF) (ot : op_type)
    (o1 o2 : Option Nat) [SH1 : SimplifyHyp P1 (lm_fupd ⊤) o1] [SH2 : SimplifyHyp P2 (lm_fupd ⊤) o2]
    [TCOneIsSome o1 o2] (T : val → RefinedType GF → IProp GF) :
    let G1 := (SH1.simplify_hyp_proof (find_in_context (FindValP v1)
      (fun P => typed_copy_alloc_id v1 P v2 P2 ot T))).i2p_P
    let G2 := (SH2.simplify_hyp_proof (find_in_context (FindValP v2)
      (fun P => typed_copy_alloc_id v1 P1 v2 P ot T))).i2p_P
    let G := match o1, o2 with
      | some n1, some n2 => if n2 < n1 then G2 else G1
      | some _, _ => G1
      | _, _ => G2
    G ⊢ typed_copy_alloc_id v1 P1 v2 P2 ot T := by
  dsimp only
  apply ranked2_elim
  · unfold typed_copy_alloc_id
    iintro Hs H1 H2
    ihave Hs := (SH1.simplify_hyp_proof _).i2p_proof $$ Hs
    isimp only [simplify_hyp,lm_fupd,find_in_context,FindValP,id] at Hs
    unfold typed_val_expr
    iintro %Φ HΦ; iapply fupd_wp
    imod Hs $$ H1 with ⟨%P,H,Hsub⟩
    imodintro
    iapply Hsub $$ H H2 %Φ HΦ
  · unfold typed_copy_alloc_id
    iintro Hs H1 H2
    ihave Hs := (SH2.simplify_hyp_proof _).i2p_proof $$ Hs
    isimp only [simplify_hyp,lm_fupd,find_in_context,FindValP,id] at Hs
    unfold typed_val_expr
    iintro %Φ HΦ; iapply fupd_wp
    imod Hs $$ H2 with ⟨%P,H,Hsub⟩
    imodintro
    iapply Hsub $$ H1 H %Φ HΦ
@[reducible] def typed_copy_alloc_id_simplify_inst := [instance typed_copy_alloc_id_simplify]
attribute [instance 1001 - 1000, li_instance] typed_copy_alloc_id_simplify_inst

theorem typed_cas_simplify (v1 : val) (P1 : IProp GF) (v2 : val) (P2 : IProp GF) (v3 : val) (P3 : IProp GF)
    (ot : op_type) (o1 o2 o3 : Option Nat) [SH1 : SimplifyHyp P1 (lm_fupd ⊤) o1]
    [SH2 : SimplifyHyp P2 (lm_fupd ⊤) o2] [SH3 : SimplifyHyp P3 (lm_fupd ⊤) o3] [TCOneIsSome3 o1 o2 o3]
    (T : val → RefinedType GF → IProp GF) :
    let G1 := (SH1.simplify_hyp_proof (find_in_context (FindValP v1)
      (fun P => typed_cas ot v1 P v2 P2 v3 P3 T))).i2p_P
    let G2 := (SH2.simplify_hyp_proof (find_in_context (FindValP v2)
      (fun P => typed_cas ot v1 P1 v2 P v3 P3 T))).i2p_P
    let G3 := (SH3.simplify_hyp_proof (find_in_context (FindValP v3)
      (fun P => typed_cas ot v1 P1 v2 P2 v3 P T))).i2p_P
    let min := fun (o1 o2 : Option Nat × IProp GF) => match o1.1, o2.1 with
      | some n1, some n2 => if n2 < n1 then o2 else o1
      | some _, _ => o1
      | _, _ => o2
    let G := (min (o1, G1) (min (o2, G2) (o3, G3))).2
    G ⊢ typed_cas ot v1 P1 v2 P2 v3 P3 T := by
  have h1 : (SH1.simplify_hyp_proof (find_in_context (FindValP v1)
      (fun P => typed_cas ot v1 P v2 P2 v3 P3 T))).i2p_P ⊢ typed_cas ot v1 P1 v2 P2 v3 P3 T := by
    unfold typed_cas
    iintro Hs H1 H2 H3
    ihave Hs := (SH1.simplify_hyp_proof _).i2p_proof $$ Hs
    isimp only [simplify_hyp,lm_fupd,find_in_context,FindValP,id] at Hs
    unfold typed_val_expr
    iintro %Φ HΦ; iapply fupd_wp
    imod Hs $$ H1 with ⟨%P,H,Hsub⟩
    imodintro
    iapply Hsub $$ H H2 H3 %Φ HΦ
  have h2 : (SH2.simplify_hyp_proof (find_in_context (FindValP v2)
      (fun P => typed_cas ot v1 P1 v2 P v3 P3 T))).i2p_P ⊢ typed_cas ot v1 P1 v2 P2 v3 P3 T := by
    unfold typed_cas
    iintro Hs H1 H2 H3
    ihave Hs := (SH2.simplify_hyp_proof _).i2p_proof $$ Hs
    isimp only [simplify_hyp,lm_fupd,find_in_context,FindValP,id] at Hs
    unfold typed_val_expr
    iintro %Φ HΦ; iapply fupd_wp
    imod Hs $$ H2 with ⟨%P,H,Hsub⟩
    imodintro
    iapply Hsub $$ H1 H H3 %Φ HΦ
  have h3 : (SH3.simplify_hyp_proof (find_in_context (FindValP v3)
      (fun P => typed_cas ot v1 P1 v2 P2 v3 P T))).i2p_P ⊢ typed_cas ot v1 P1 v2 P2 v3 P3 T := by
    unfold typed_cas
    iintro Hs H1 H2 H3
    ihave Hs := (SH3.simplify_hyp_proof _).i2p_proof $$ Hs
    isimp only [simplify_hyp,lm_fupd,find_in_context,FindValP,id] at Hs
    unfold typed_val_expr
    iintro %Φ HΦ; iapply fupd_wp
    imod Hs $$ H3 with ⟨%P,H,Hsub⟩
    imodintro
    iapply Hsub $$ H1 H2 H %Φ HΦ
  intro G1 G2 G3 min G
  exact ranked_pair_elim (o1, G1) (min (o2, G2) (o3, G3)) _ h1 (ranked_pair_elim (o2, G2) (o3, G3) _ h2 h3)
@[reducible] def typed_cas_simplify_inst := [instance typed_cas_simplify]
attribute [instance 1001 - 1000, li_instance] typed_cas_simplify_inst

theorem typed_annot_stmt_simplify {A : Type} (a : A) (l : loc) (P : IProp GF) (n : Nat)
    [SH : SimplifyHyp P (lm_fupd ⊤) (some n)] (T : IProp GF) :
    (SH.simplify_hyp_proof (find_in_context (FindLoc l)
      (fun p => typed_annot_stmt a l (p.2.ty_own p.1 l) T))).i2p_P ⊢ typed_annot_stmt a l P T := by
  unfold typed_annot_stmt
  iintro Hs H
  ihave Hs := (SH.simplify_hyp_proof _).i2p_proof $$ Hs
  isimp only [simplify_hyp,lm_fupd,find_in_context,FindLoc] at Hs
  imod Hs $$ H with ⟨%p,H,Hsub⟩
  iapply Hsub $$ H
@[reducible] def typed_annot_stmt_simplify_inst := [instance typed_annot_stmt_simplify]
attribute [instance 1001 - 1000, li_instance] typed_annot_stmt_simplify_inst

theorem typed_annot_expr_simplify {A : Type} (m : Nat) (a : A) (v : val) (P : IProp GF) (n : Nat)
    [SH : SimplifyHyp P (lm_fupd ⊤) (some n)] (T : IProp GF) :
    (SH.simplify_hyp_proof (find_in_context (FindValP v) (fun Q => typed_annot_expr m a v Q T))).i2p_P ⊢
      typed_annot_expr m a v P T := by
  unfold typed_annot_expr
  iintro Hs H
  ihave Hs := (SH.simplify_hyp_proof _).i2p_proof $$ Hs
  isimp only [simplify_hyp,lm_fupd,find_in_context,FindValP,id] at Hs
  cases m with
  | zero =>
    dsimp only [step_fupdN] -- iris-lean v4.35.0: `step_fupdN` by recursion, no longer `Nat.repeat`
    imod Hs $$ H with ⟨%P,H,Hsub⟩
    iapply Hsub $$ H
  | succ m =>
    dsimp only [step_fupdN]
    imod Hs $$ H with ⟨%P,H,Hsub⟩
    iapply Hsub $$ H
@[reducible] def typed_annot_expr_simplify_inst := [instance typed_annot_expr_simplify]
attribute [instance 1001 - 1000, li_instance] typed_annot_expr_simplify_inst

theorem typed_if_simplify (ot : op_type) (v : val) (P : IProp GF) (n : Nat)
    [SH : SimplifyHyp P (lm_fupd ⊤) (some n)] (T1 T2 : IProp GF) :
    (SH.simplify_hyp_proof (find_in_context (FindValP v) (fun Q => typed_if ot v Q T1 T2))).i2p_P ⊢
      typed_if ot v P T1 T2 := by
  unfold typed_if
  iintro Hs H
  ihave Hs := (SH.simplify_hyp_proof _).i2p_proof $$ Hs
  isimp only [simplify_hyp,lm_fupd,find_in_context,FindValP,id] at Hs
  imod Hs $$ H with ⟨%P,H,Hsub⟩
  iapply Hsub $$ H
@[reducible] def typed_if_simplify_inst := [instance typed_if_simplify]
attribute [instance 1001 - 1000, li_instance] typed_if_simplify_inst

theorem typed_assert_simplify (ot : op_type) (v : val) (P : IProp GF) (n : Nat)
    [SH : SimplifyHyp P (lm_fupd ⊤) (some n)] (s : stmt) (fn : function) (ls : List loc)
    (R : val → RefinedType GF → IProp GF) (Q : gmap label stmt) :
    (SH.simplify_hyp_proof (find_in_context (FindValP v) (fun P' => typed_assert ot v P' s fn ls R Q))).i2p_P ⊢
      typed_assert ot v P s fn ls R Q := by
  unfold typed_assert
  iintro Hs H
  ihave Hs := (SH.simplify_hyp_proof _).i2p_proof $$ Hs
  isimp only [simplify_hyp,lm_fupd,find_in_context,FindValP,id] at Hs
  imod Hs $$ H with ⟨%P,H,Hsub⟩
  iapply Hsub $$ H
@[reducible] def typed_assert_simplify_inst := [instance typed_assert_simplify]
attribute [instance 1001 - 1000, li_instance] typed_assert_simplify_inst

/-! programs.v:1063–1080, "statements": the proof-mode's `iMod` against a statement weakest precondition and against
`typed_stmt` (the manual proof of `sl_init` runs `iMod
alloc_lock_token as (γ) "?"` on the block goal `typed_stmt …` between `split_blocks` and the automation). -/

/-- programs.v:1064: `elim_modal_li_fupd_wps` — Lithium's `‖={⊤}=‖ P` against `WPs s {{ Q, Ψ }}`; upstream's
`rewrite lm_fupd_eq. apply _.`: `‖={⊤}=‖ P` is `|={⊤}=> P` by the modality's definition (`lm_fupd`'s `li_modal :=
fupd E E`), so the Iris-side instance is the one found. -/
@[li_instance] instance (priority := 1001 - 0) elim_modal_li_fupd_wps (p : Bool) (io : InOut) (s : stmt) (Q : gmap label stmt)
    (Ψ : val → IProp GF) (P : IProp GF) :
    ElimModal True p io false (‖={⊤}=‖ P) P (stmt_wp ⊤ Q Ψ s) (stmt_wp ⊤ Q Ψ s) :=
  inferInstanceAs (ElimModal True p io false iprop(|={⊤}=> P) P (stmt_wp ⊤ Q Ψ s) (stmt_wp ⊤ Q Ψ s))

/-- programs.v:1068: `elim_modal_bupd_typed_stmt` — `typed_stmt s fn ls R Q` is `⌜…⌝ -∗ WPs s {{ Q, … }}`, so the
elimination is iris-lean's `elim_modal_wand` over `elim_modal_bupd_wps` (upstream proves it by hand through
`bupd_fupd`). -/
@[li_instance] instance (priority := 1001 - 0) elim_modal_bupd_typed_stmt (p : Bool) (io : InOut) (s : stmt) (fn : function)
    (ls : List loc) (R : val → RefinedType GF → IProp GF) (Q : gmap label stmt) (P : IProp GF) :
    ElimModal True p io false iprop(|==> P) P (typed_stmt s fn ls R Q) (typed_stmt s fn ls R Q) :=
  inferInstanceAs (ElimModal True p io false iprop(|==> P) P
    iprop(⌜ls.length = (fn.f_args ++ fn.f_local_vars).length⌝ -∗ stmt_wp ⊤ Q (typed_stmt_post_cond fn ls R) s)
    iprop(⌜ls.length = (fn.f_args ++ fn.f_local_vars).length⌝ -∗ stmt_wp ⊤ Q (typed_stmt_post_cond fn ls R) s))

/-- programs.v:1075: `elim_modal_fupd_typed_stmt`. -/
@[li_instance] instance (priority := 1001 - 0) elim_modal_fupd_typed_stmt (p : Bool) (io : InOut) (s : stmt) (fn : function)
    (ls : List loc) (R : val → RefinedType GF → IProp GF) (Q : gmap label stmt) (P : IProp GF) :
    ElimModal True p io false iprop(|={⊤}=> P) P (typed_stmt s fn ls R Q) (typed_stmt s fn ls R Q) :=
  inferInstanceAs (ElimModal True p io false iprop(|={⊤}=> P) P
    iprop(⌜ls.length = (fn.f_args ++ fn.f_local_vars).length⌝ -∗ stmt_wp ⊤ Q (typed_stmt_post_cond fn ls R) s)
    iprop(⌜ls.length = (fn.f_args ++ fn.f_local_vars).length⌝ -∗ stmt_wp ⊤ Q (typed_stmt_post_cond fn ls R) s))

end RefinedC.Typing
