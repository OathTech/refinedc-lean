import RefinedC.Iris.Lifting
import RefinedC.Iris.ByteArray

/-!
FOLLOWED: RefinedC 2e89846b, caesium/lifting.v:1171–1205, the assignment rule's
non-atomic branch, and ghost_state.v:733–760 (BSD). This is its full-owned,
fixed-old-value specialization for an installed frame. Both AssignS steps
and the intervening write lock are retained.
-/

namespace RefinedC.Iris
open RefinedC.Caesium _root_.Iris Iris.BI Iris.ProofMode Iris.ProgramLogic
variable {GF : BundledGFunctors} [RefinedCG GF]

theorem wp_assign_na_full (rf : runtime_function) (s : stmt) (l : loc) (vl v vr : val)
    (ot : op_type) (Φ : val → IProp GF)
    (hl : val_to_loc vl = some l) (halign : has_layout_loc l (ot_layout ot))
    (hv : has_layout_val v (ot_layout ot)) (hvr : has_layout_val vr (ot_layout ot)) :
    heap_mapsto l 1 v -∗ ▷ (heap_mapsto l 1 vr -∗ WP (to_rtstmt rf s) {{ Φ }}) -∗
      WP (to_rtstmt rf (Assign Na1Ord ot (Val vl) (Val vr) s)) {{ Φ }} := by
  have hlen : v.length = vr.length := hv.trans hvr.symm
  rw [(heap_mapsto_byte_array l v).to_eq]
  iintro ⟨Hbounds, Hbytes⟩ Hcont
  ihave %hp := loc_in_bounds_has_id $$ Hbounds
  iapply wp_lift_stmt_step_fupd
  iintro %σ Hσ
  unfold state_ctx heap_state_ctx
  icases Hσ with ⟨⟨_, Hheap, Hmeta, Halive⟩, Hfn⟩
  ihave %hlookup := byte_array_lookup $$ Hheap Hbytes
  imod byte_array_update (RSt 0) WSt l v v σ.st_heap.hs_heap rfl $$ Hheap Hbytes with ⟨Hheap, Hbytes⟩
  iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
  iintro HE
  isplit
  · ipureintro
    exact ⟨[], _, _, [], AssignS Na1Ord rf σ s vl vr l v ot hl hvr ⟨hp, halign, hv, hlookup⟩⟩
  iintro %obs %e' %σ' %forks %hs %hinv
  cases hs with
  | AssignS _ _ _ _ _ _ l' vo _ hl' _ hat =>
    have heql : l' = l := Option.some.inj (hl'.symm.trans hl)
    subst l'
    have heqv := heap_lookup_loc_inj_val l σ.st_heap.hs_heap v vo _ _ _ hv hlookup hat
    subst vo
    iintro !> !>
    imod HE
    imodintro
    isplit; exact pure_intro rfl
    isplitl [Hheap Hmeta Halive Hfn]
    · dsimp only [heap_fmap]
      iframe
      exact pure_intro hinv
    · iapply wp_lift_stmt_step_fupd
      iintro %σ2 Hσ2
      unfold state_ctx heap_state_ctx
      icases Hσ2 with ⟨⟨_, Hheap2, Hmeta2, Halive2⟩, Hfn2⟩
      ihave %hlookup2 := byte_array_lookup $$ Hheap2 Hbytes
      imod byte_array_update WSt (RSt 0) l v vr σ2.st_heap.hs_heap hlen $$ Hheap2 Hbytes with ⟨Hheap2, Hbytes⟩
      iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
      iintro HE2
      isplit
      · ipureintro
        exact ⟨[], _, _, [], AssignS Na2Ord rf σ2 s vl vr l v ot hl hvr ⟨hp, halign, hv, hlookup2⟩⟩
      iintro %obs2 %e2 %σ3 %forks2 %hs2 %hinv2
      cases hs2 with
      | AssignS _ _ _ _ _ _ l' vo _ hl' _ hat =>
        have heql : l' = l := Option.some.inj (hl'.symm.trans hl)
        subst l'
        iintro !> !>
        imod HE2
        imodintro
        isplit; exact pure_intro rfl
        isplitl [Hheap2 Hmeta2 Halive2 Hfn2]
        · dsimp only [heap_fmap]
          iframe
          exact pure_intro hinv2
        · iapply Hcont
          rw [(heap_mapsto_byte_array l vr).to_eq, ← hlen]
          iframe

end RefinedC.Iris
