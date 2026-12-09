import RefinedC.Iris.LiftingCore
import RefinedC.Iris.HeapFree

/-!
FOLLOWED: RefinedC 2e89846b, caesium/lifting.v:1046–1106 (BSD).
Calls allocate argument and poisoned-local slots, substitute their addresses,
and free exactly the installed frame slots at return. The allocation-failure
branch retains the port's safe self-loop.
-/

namespace RefinedC.Iris
open RefinedC.Caesium _root_.Iris Iris.BI Iris.ProofMode Iris.ProgramLogic
variable {GF : BundledGFunctors} [RefinedCG GF]

theorem wp_return_slots (E : CoPset) (rf : runtime_function) (v : val) (Φ : val → IProp GF) :
    ([∗list] p ∈ rf.rf_locs, heap_mapsto_layout p.1 1 p.2 ∗ freeable p.1 p.2.ly_size StackAlloc) -∗
    ▷ Φ v -∗ WP (to_rtstmt rf (Return (Val v))) @ E {{ Φ }} := by
  iintro Hslots HΦ
  iapply wp_lift_stmt_step E (Return (Val v)) rf Φ
  iintro %σ Hσ
  unfold state_ctx
  icases Hσ with ⟨Hheap, Hfn⟩
  imod heap_free_blocks_upd rf.rf_locs σ.st_heap StackAlloc $$ Hslots Hheap with ⟨%hs, %hfree, Hheap⟩
  imodintro
  isplit
  · ipureintro
    exact ⟨[], _, _, [], ReturnS rf σ hs v hfree⟩
  iintro !> %obs %e' %σ' %forks %hstep _
  cases hstep with
  | ReturnS _ _ hs' _ hfree' =>
    have heq : hs' = hs := free_blocks_inj _ _ _ _ _ hfree' hfree
    subst hs'
    imodintro
    isplit; exact pure_intro rfl
    iframe Hheap Hfn
    iapply wp_value (Expr := runtime_expr) (e := coerce_rtexpr (Val v)) (v := v)
      ⟨by change of_val v = _; simp only [coerce_rtexpr, to_rtexpr, of_val]⟩
    iexact HΦ

private theorem local_layout_resources (ls : List loc) (ps : List (var_name × layout))
    (halign : Forall2 has_layout_loc ls (ps.map Prod.snd)) :
    ([∗list] l;v ∈ ls;(ps.map (fun p => replicate p.2.ly_size MPoison)), heap_mapsto (GF := GF) l 1 v) ⊢
    [∗list] l;p ∈ ls;ps, heap_mapsto_layout l 1 p.2 := by
  induction ps generalizing ls with
  | nil =>
    cases halign
    exact .rfl
  | cons p ps ih =>
    cases halign with
    | @cons l ly ls lys hl hs =>
      simp only [List.map_cons, BigSepL2.bigSepL2_cons.to_eq]
      iintro ⟨Hl, Hls⟩
      isplitl [Hl]
      · unfold heap_mapsto_layout
        iexists replicate p.2.ly_size MPoison
        iframe Hl %hl
        ipureintro
        exact List.length_replicate ..
      · iapply ih ls hs $$ Hls

private theorem slot_free_resources (ls : List loc) (ps : List (var_name × layout))
    (vs : List val) (hly : Forall2 has_layout_val vs (ps.map Prod.snd)) :
    ([∗list] l;p ∈ ls;ps, heap_mapsto_layout (GF := GF) l 1 p.2) -∗
    ([∗list] l;v ∈ ls;vs, freeable l v.length StackAlloc) -∗
    [∗list] p ∈ (ls.zip (ps.map Prod.snd)), heap_mapsto_layout p.1 1 p.2 ∗ freeable p.1 p.2.ly_size StackAlloc := by
  induction ps generalizing ls vs with
  | nil =>
    cases hly
    simp only [List.map_nil, List.zip_nil_right, BigSepL.bigSepL_nil.to_eq]
    iintro _ _; itrivial
  | cons p ps ih =>
    cases hly with
    | @cons v ly vs lys hv hs =>
      cases ls with
      | nil => simp only [List.zip_nil_left, BigSepL.bigSepL_nil.to_eq]; iintro _ _; itrivial
      | cons l ls =>
        simp only [List.map_cons, List.zip_cons_cons, BigSepL.bigSepL_cons.to_eq,
          BigSepL2.bigSepL2_cons.to_eq]
        iintro ⟨Hl, Hls⟩ ⟨Hf, Hfs⟩
        isplitl [Hl Hf]
        · rw [← hv]; iframe Hl Hf
        · iapply ih ls vs hs $$ Hls Hfs

private theorem val_map_inj {xs ys : List val} (h : xs.map Val = ys.map Val) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => cases h
    | cons y ys =>
      obtain ⟨hxy, ht⟩ := List.cons.inj h
      cases expr.Val.inj hxy
      rw [ih ht]

private theorem poison_layouts (ps : List (var_name × layout)) :
    Forall2 has_layout_val (ps.map (fun p => replicate p.2.ly_size MPoison)) (ps.map Prod.snd) := by
  induction ps with
  | nil => exact .nil
  | cons p ps ih => exact .cons (List.length_replicate ..) ih

theorem wp_call (vf : val) (vl : List val) (f : loc) (fn : function) (Φ : val → IProp GF)
    (hf : val_to_loc vf = some f)
    (hly : Forall2 has_layout_val vl (fn.f_args.map Prod.snd)) :
    fntbl_entry f fn -∗
    ▷ (∀ lsa lsv,
      ⌜Forall2 has_layout_loc lsa (fn.f_args.map Prod.snd)⌝ -∗
      ([∗list] l;v ∈ lsa;vl, heap_mapsto l 1 v) -∗
      ([∗list] l;p ∈ lsv;fn.f_local_vars, heap_mapsto_layout l 1 p.2) -∗ ∃ Ψ',
        stmt_wp ⊤
          ((subst_stmt (zip (fn.f_args.*1 ++ fn.f_local_vars.*1)
            (val_of_loc <$> (lsa ++ lsv)))) <$> fn.f_code) Ψ' (Goto fn.f_init) ∗
        (∀ v, Ψ' v -∗
          ([∗list] l;p ∈ lsa;fn.f_args, heap_mapsto_layout l 1 p.2) ∗
          ([∗list] l;p ∈ lsv;fn.f_local_vars, heap_mapsto_layout l 1 p.2) ∗ Φ v)) -∗
    WP (to_rtexpr (Call (Val vf) (Val <$> vl))) {{ Φ }} := by
  iintro Hf Hwp
  iapply wp_lift_expr_step ⊤ _ Φ (by simp only [to_rtexpr, to_val])
  iintro %σ Hσ
  unfold state_ctx
  icases Hσ with ⟨Hheap, Hfn⟩
  ihave %hfn := fntbl_entry_lookup $$ Hfn Hf
  obtain ⟨a, rfl, hfn⟩ := hfn
  imodintro
  isplit
  · ipureintro
    exact ⟨[], _, σ, [], CallFailS σ vf vl (fn_loc a) fn a hf rfl hfn hly⟩
  iintro !> %obs %e' %σ' %forks %hs _
  generalize he : Call (Val vf) (Val <$> vl) = e at hs
  cases hs with
  | CallS lsa lsv _ hs' hs'' vf' vs f' rf fn0 fn' a' hf' hloc hfn0 hlsa hlsv hsubst hly0 hla hlv hallocv halloca hrf =>
    obtain ⟨hvf, hvs⟩ := expr.Call.inj he
    have hvs : vl = vs := val_map_inj hvs
    cases expr.Val.inj hvf
    subst vs
    have heqf : f' = fn_loc a := Option.some.inj (hf'.symm.trans hf)
    have heqa : a' = a := congrArg Prod.snd (hloc.symm.trans heqf)
    subst a'
    subst f'
    have heqfn : fn0 = fn := Option.some.inj (hfn0.symm.trans hfn)
    subst fn0
    subst fn'
    subst rf
    imod heap_alloc_new_blocks_upd _ _ _ _ _ hallocv $$ Hheap with ⟨Hheap, Hv⟩
    imod heap_alloc_new_blocks_upd _ _ _ _ _ halloca $$ Hheap with ⟨Hheap, Ha⟩
    simp only [BigSepL2.bigSepL2_sep_eqv.to_eq]
    icases Hv with ⟨Hv, Hfreev⟩
    icases Ha with ⟨Ha, Hfreea⟩
    ihave Hv := local_layout_resources lsv fn.f_local_vars hlv $$ Hv
    ihave Hbody := Hwp $$ %lsa %lsv %hla Ha Hv
    icases Hbody with ⟨%Ψ, Hbody, Hret⟩
    imodintro
    isplit; exact pure_intro True.intro
    isplitl [Hheap Hfn]
    · iframe Hheap Hfn
    · unfold stmt_wp
      dsimp only [subst_function]
      iapply Hbody $$ %Φ %_ %rfl
      iintro %v Hv
      ihave Hret := Hret $$ %v Hv
      icases Hret with ⟨Ha, Hv, HΦ⟩
      iapply wp_return_slots $$ [Ha Hfreea Hv Hfreev] [HΦ]
      · simp only [BigSepL.bigSepL_append.to_eq]
        isplitl [Ha Hfreea]
        · iapply slot_free_resources lsa fn.f_args vl hly $$ Ha Hfreea
        · iapply slot_free_resources lsv fn.f_local_vars _ (poison_layouts fn.f_local_vars) $$ Hv Hfreev
      · iintro !>; iexact HΦ
  | CallFailS σ vf' vs f' fn' a' hf' hloc hfn' hly' =>
    obtain ⟨hvf, hvs⟩ := expr.Call.inj he
    have hvs : vl = vs := val_map_inj hvs
    cases expr.Val.inj hvf
    subst vs
    imodintro
    iframe Hheap Hfn
    isplit; exact pure_intro rfl
    iapply wp_alloc_failed
  | _ => cases he

end RefinedC.Iris
