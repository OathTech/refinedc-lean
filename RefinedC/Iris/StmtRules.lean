import RefinedC.Iris.LiftingCore
import RefinedC.Iris.HeapReadWrite
import RefinedC.Iris.HeapFree
import RefinedC.Iris.StmtLifting
import RefinedC.Caesium.LeanSupport.LithiumInstances

/-!
FOLLOWED: RefinedC 2e89846b, caesium/lifting.v:1023–1044,1123–1162,1171–1206,1306–1321 (BSD).
Statement rules use the source masks, cleanup and recursive-block invariant.
Names use stmt_ because the repository reserves the source tactic prefix.
-/

namespace RefinedC.Iris
open RefinedC.Caesium _root_.Iris Iris.BI Iris.ProofMode Iris.ProgramLogic
variable {GF : BundledGFunctors} [RefinedCG GF]

theorem fupd_stmt (s : stmt) (E : CoPset) (Q : gmap label stmt) (Ψ : val → IProp GF) :
    (|={E}=> stmt_wp E Q Ψ s) ⊢ stmt_wp E Q Ψ s := by
  unfold stmt_wp
  iintro H %Φ %rf %hQ Hret
  iapply fupd_wp
  imod H with H
  iapply H $$ %Φ %rf %hQ Hret

/-- lifting.v:1030: `elim_modal_bupd_wps` — the proof-mode's `iMod` of a `|==>` hypothesis against a statement
weakest precondition (the manual proof of `sl_init`
eliminates `alloc_lock_token`'s update against the block goal `typed_stmt …`, which is a wand into this `WPs`, through
`elim_modal_wand` and `elim_modal_bupd_typed_stmt`). The proof as iris-lean's `elimModal_bupd_fupd` with `fupd_stmt` at the end (upstream's `(bupd_fupd E)
fupd_frame_r wand_elim_r fupd_wps`). -/
@[li_instance] instance (priority := 1001 - 0) elim_modal_bupd_wps (p : Bool) (io : InOut) (s : stmt) (Q : gmap label stmt)
    (Ψ : val → IProp GF) (P : IProp GF) (E : CoPset) :
    ElimModal True p io false iprop(|==> P) P (stmt_wp E Q Ψ s) (stmt_wp E Q Ψ s) where
  elim_modal _ := calc
    _ ⊢ (|==> P) ∗ (P -∗ stmt_wp E Q Ψ s)   := sep_mono_left intuitionisticallyIf_elim
    _ ⊢ (|={E}=> P) ∗ (P -∗ stmt_wp E Q Ψ s) := sep_mono_left BIUpdateFUpdate.fupd_of_bupd
    _ ⊢ |={E}=> P ∗ (P -∗ stmt_wp E Q Ψ s)   := fupd_frame_right
    _ ⊢ |={E}=> stmt_wp E Q Ψ s              := BIFUpdate.mono wand_elim_right
    _ ⊢ stmt_wp E Q Ψ s                      := fupd_stmt s E Q Ψ

/-- lifting.v:1034: `elim_modal_fupd_wps`. -/
@[li_instance] instance (priority := 1001 - 0) elim_modal_fupd_wps (p : Bool) (io : InOut) (s : stmt) (Q : gmap label stmt)
    (Ψ : val → IProp GF) (P : IProp GF) (E : CoPset) :
    ElimModal True p io false iprop(|={E}=> P) P (stmt_wp E Q Ψ s) (stmt_wp E Q Ψ s) where
  elim_modal _ := calc
    _ ⊢ (|={E}=> P) ∗ (P -∗ stmt_wp E Q Ψ s) := sep_mono_left intuitionisticallyIf_elim
    _ ⊢ |={E}=> P ∗ (P -∗ stmt_wp E Q Ψ s)   := fupd_frame_right
    _ ⊢ |={E}=> stmt_wp E Q Ψ s              := BIFUpdate.mono wand_elim_right
    _ ⊢ stmt_wp E Q Ψ s                      := fupd_stmt s E Q Ψ

theorem stmt_wand (s : stmt) (E : CoPset) (Q : gmap label stmt) (Φ Ψ : val → IProp GF) :
    stmt_wp E Q Φ s -∗ (∀ v, Φ v -∗ Ψ v) -∗ stmt_wp E Q Ψ s := by
  unfold stmt_wp
  iintro H Hwand %Φ' %rf %hQ Hret
  iapply H $$ %Φ' %rf %hQ
  iintro %v Hv
  iapply Hret
  iapply Hwand $$ %v Hv

theorem stmt_free (Q : gmap label stmt) (Ψ : val → IProp GF) (s : stmt) (l : loc) (ly : layout) :
    heap_mapsto_layout l 1 ly -∗ freeable l ly.ly_size RefinedC.Caesium.HeapAlloc -∗
    ▷ stmt_wp ⊤ Q Ψ s -∗ stmt_wp ⊤ Q Ψ (Free ly (Val (val_of_loc l)) s) := by
  iintro Hl Hf H
  ihave %halign := heap_mapsto_layout_has_layout $$ Hl
  unfold stmt_wp
  iintro %Φ %rf %hQ Hret
  iapply wp_lift_stmt_step ⊤ _ rf Φ
  iintro %σ Hσ
  unfold state_ctx
  icases Hσ with ⟨Hheap, Hfn⟩
  imod heap_free_block_upd σ.st_heap l ly RefinedC.Caesium.HeapAlloc $$ Hl Hf Hheap with ⟨%hs, %hfree, Hheap⟩
  imodintro
  isplit
  · ipureintro
    exact ⟨[], _, _, [], FreeS ly (val_of_loc l) l s rf σ hs (val_to_of_loc l) halign hfree⟩
  iintro !> %obs %e' %σ' %forks %hstep _
  cases hstep with
  | FreeS _ _ l' _ _ _ hs' hl' _ hfree' =>
    have heql : l' = l := Option.some.inj (hl'.symm.trans (val_to_of_loc l))
    subst l'
    have heqh : hs' = hs := free_block_inj _ _ _ _ _ _ hfree' hfree
    subst hs'
    imodintro
    isplit; exact pure_intro rfl
    iframe Hheap Hfn
    iapply H $$ %Φ %rf %hQ Hret

theorem stmt_skip (Q : gmap label stmt) (Ψ : val → IProp GF) (s : stmt) :
    (|={⊤}[∅]▷=> stmt_wp ⊤ Q Ψ s) ⊢ stmt_wp ⊤ Q Ψ (SkipS s) := by
  unfold stmt_wp
  iintro H %Φ %rf %hQ Hret
  iapply wp_lift_stmt_step_fupd
  iintro %σ Hσ
  imod H with H
  imodintro
  isplit
  · ipureintro; exact ⟨[], _, σ, [], SkipSS rf σ s⟩
  iintro %obs %e' %σ' %forks %hs _ !> !>
  cases hs
  imod H with H
  imodintro
  isplit; exact pure_intro rfl
  iframe Hσ
  iapply H $$ %Φ %rf %hQ Hret

theorem stmt_exprs (Q : gmap label stmt) (Ψ : val → IProp GF) (s : stmt) (v : val) :
    (|={⊤}[∅]▷=> stmt_wp ⊤ Q Ψ s) ⊢ stmt_wp ⊤ Q Ψ (ExprS (Val v) s) := by
  unfold stmt_wp
  iintro H %Φ %rf %hQ Hret
  iapply wp_lift_stmt_step_fupd
  iintro %σ Hσ
  imod H with H
  imodintro
  isplit
  · ipureintro; exact ⟨[], _, σ, [], ExprSS rf σ s v⟩
  iintro %obs %e' %σ' %forks %hs _ !> !>
  cases hs
  imod H with H
  imodintro
  isplit; exact pure_intro rfl
  iframe Hσ
  iapply H $$ %Φ %rf %hQ Hret

def stmt_block (P : IProp GF) (b : label) (Q : gmap label stmt) (Ψ : val → IProp GF) : IProp GF := iprop%
  □ (P -∗ stmt_wp ⊤ Q Ψ (Goto b))

theorem stmt_block_rec (Ps : gmap label (IProp GF)) (Q : gmap label stmt) (Ψ : val → IProp GF) :
    ([∗map] b ↦ P ∈ Ps, ∃ s, ⌜Q !! b = some s⌝ ∗
      □ (([∗map] b ↦ P ∈ Ps, stmt_block P b Q Ψ) -∗ P -∗ stmt_wp ⊤ Q Ψ s)) ⊢
    [∗map] b ↦ P ∈ Ps, stmt_block P b Q Ψ := by
  iintro #HQ
  iloeb as IH
  iapply BigSepM.bigSepM_impl $$ HQ
  iintro !> %b %P %_ ⟨%s, %hQ, #Hs⟩
  unfold stmt_block
  iintro !> HP
  iapply stmt_goto Q Ψ b s hQ
  iintro !>
  iapply Hs $$ IH HP

theorem stmt_assign (Q : gmap label stmt) (Ψ : val → IProp GF) (vl : val) (ot : op_type)
    (vr : val) (s : stmt) (l : loc) (o : order)
    (ho : o = ScOrd ∨ o = Na1Ord) (hl : val_to_loc vl = some l) :
    (let E : CoPset := match o with | ScOrd => ∅ | _ => ⊤
     iprop(|={⊤,E}=> ⌜has_layout_val vr (ot_layout ot)⌝ ∗ heap_mapsto_layout l 1 (ot_layout ot) ∗
       ▷ (heap_mapsto l 1 vr ={E,⊤}=∗ stmt_wp ⊤ Q Ψ s))) ⊢
    stmt_wp ⊤ Q Ψ (Assign o ot (Val vl) (Val vr) s) := by
  rcases ho with rfl | rfl
  · dsimp only
    unfold stmt_wp
    iintro H %Φ %rf %hQ Hret
    iapply wp_lift_stmt_step_fupd
    iintro %σ Hσ
    unfold state_ctx heap_state_ctx heap_mapsto_layout
    icases Hσ with ⟨⟨_, Hh, Hmeta, Halive⟩, Hfn⟩
    imod H with ⟨%hvr, ⟨%v, %hv, %halign, Hv⟩, Hcont⟩
    ihave %hp := heap_mapsto_has_alloc_id $$ Hv
    ihave %hlookup := heap_mapsto_lookup_1 (fun st => st = RSt 0) l σ.st_heap.hs_heap v rfl $$ Hh Hv
    imodintro
    isplit
    · ipureintro
      exact ⟨[], _, _, [], AssignS ScOrd rf σ s vl vr l v ot hl hvr ⟨hp, halign, hv, hlookup⟩⟩
    iintro %obs %e' %σ' %forks %hs %hinv !> !>
    cases hs with
    | AssignS _ _ _ _ _ _ l' vo _ hl' _ hat =>
      have heql : l' = l := Option.some.inj (hl'.symm.trans hl)
      subst l'
      have heqv := heap_lookup_loc_inj_val l σ.st_heap.hs_heap v vo _ _ _ hv hlookup hat
      subst vo
      imod heap_write (fun _ => RSt 0) σ.st_heap.hs_heap l v vr (hv.trans hvr.symm) rfl $$ Hh Hv with ⟨Hh, Hv⟩
      imod Hcont $$ Hv with Hcont
      imodintro
      isplit; exact pure_intro rfl
      isplitl [Hh Hmeta Halive Hfn]
      · dsimp only [heap_fmap]
        iframe Hmeta Halive Hfn
        isplit; exact pure_intro hinv
        iexact Hh
      · iapply Hcont $$ %Φ %rf %hQ Hret
  · dsimp only
    unfold stmt_wp
    iintro H %Φ %rf %hQ Hret
    iapply wp_lift_stmt_step_fupd
    iintro %σ Hσ
    unfold state_ctx heap_state_ctx heap_mapsto_layout
    icases Hσ with ⟨⟨_, Hh, Hmeta, Halive⟩, Hfn⟩
    imod H with ⟨%hvr, ⟨%v, %hv, %halign, Hv⟩, Hcont⟩
    ihave %hp := heap_mapsto_has_alloc_id $$ Hv
    imod heap_write_na σ.st_heap.hs_heap l v vr (hv.trans hvr.symm) $$ Hh Hv with ⟨%hlookup, Hh, Hclose⟩
    iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
    iintro HE
    isplit
    · ipureintro
      exact ⟨[], _, _, [], AssignS Na1Ord rf σ s vl vr l v ot hl hvr ⟨hp, halign, hv, hlookup⟩⟩
    iintro %obs %e' %σ' %forks %hs %hinv !> !>
    cases hs with
    | AssignS _ _ _ _ _ _ l' vo _ hl' _ hat =>
      have heql : l' = l := Option.some.inj (hl'.symm.trans hl)
      subst l'
      have heqv := heap_lookup_loc_inj_val l σ.st_heap.hs_heap v vo _ _ _ hv hlookup hat
      subst vo
      imod HE
      imodintro
      isplit; exact pure_intro rfl
      isplitl [Hh Hmeta Halive Hfn]
      · dsimp only [heap_fmap]
        iframe Hh Hmeta Halive Hfn
        exact pure_intro hinv
      · iapply wp_lift_stmt_step ⊤ _ rf Φ
        iintro %σ2 Hσ2
        unfold state_ctx heap_state_ctx
        icases Hσ2 with ⟨⟨_, Hh, Hmeta, Halive⟩, Hfn⟩
        imod Hclose $$ %σ2.st_heap.hs_heap Hh with ⟨%hlookup2, Hh, Hv⟩
        imodintro
        isplit
        · ipureintro
          exact ⟨[], _, _, [], AssignS Na2Ord rf σ2 s vl vr l v ot hl hvr ⟨hp, halign, hv, hlookup2⟩⟩
        iintro !> %obs2 %e2 %σ3 %forks2 %hs2 %hinv2
        cases hs2 with
        | AssignS _ _ _ _ _ _ l' vo _ hl' _ hat =>
          have heql : l' = l := Option.some.inj (hl'.symm.trans hl)
          subst l'
          imod Hcont $$ Hv with Hcont
          imodintro
          isplit; exact pure_intro rfl
          isplitl [Hh Hmeta Halive Hfn]
          · dsimp only [heap_fmap]
            iframe Hh Hmeta Halive Hfn
            exact pure_intro hinv2
          · iapply Hcont $$ %Φ %rf %hQ Hret

end RefinedC.Iris
