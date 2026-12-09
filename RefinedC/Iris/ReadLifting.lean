import RefinedC.Iris.Lifting
import RefinedC.Iris.ByteArray

/-!
FOLLOWED: RefinedC 2e89846b, caesium/lifting.v:222–261, wp_deref's
non-atomic branch, and ghost_state.v:672–702 (BSD). Full ownership is the
selected q=1 case; the read lock is raised and lowered by the actual DerefS
steps. The memcast-identity premise is supplied by the integer type.
-/

namespace RefinedC.Iris
open RefinedC.Caesium _root_.Iris Iris.BI Iris.ProofMode Iris.ProgramLogic
variable {GF : BundledGFunctors} [RefinedCG GF]

theorem wp_deref_na_full (l : loc) (vl v : val) (ot : op_type) (Φ : val → IProp GF)
    (hl : val_to_loc vl = some l) (halign : has_layout_loc l (ot_layout ot))
    (hv : has_layout_val v (ot_layout ot)) (hcast : mem_cast_id v ot) :
    heap_mapsto l 1 v -∗ ▷ (heap_mapsto l 1 v -∗ Φ v) -∗
      WP (to_rtexpr (Deref Na1Ord ot true (Val vl))) {{ Φ }} := by
  rw [(heap_mapsto_byte_array l v).to_eq]
  iintro ⟨Hbounds, Hbytes⟩ Hcont
  ihave %hp := loc_in_bounds_has_id $$ Hbounds
  iapply wp_lift_expr_step_fupd _ _ _ (by simp only [to_rtexpr, to_val])
  iintro %σ Hσ
  unfold state_ctx heap_state_ctx
  icases Hσ with ⟨⟨_, Hheap, Hmeta, Halive⟩, Hfn⟩
  ihave %hlookup := byte_array_lookup $$ Hheap Hbytes
  have hlookupR : heap_lookup_loc l v (fun st => ∃ n, st = RSt n) σ.st_heap.hs_heap :=
    heap_lookup_loc_lock_mono _ _ _ _ _ (fun _ h => ⟨0, h⟩) hlookup
  imod byte_array_update (RSt 0) (RSt 1) l v v σ.st_heap.hs_heap rfl $$ Hheap Hbytes with ⟨Hheap, Hbytes⟩
  iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
  iintro HE
  isplit
  · ipureintro
    exact ⟨[], _, _, [], DerefS Na1Ord vl l ot v σ true hl ⟨hp, halign, hv, hlookupR⟩⟩
  iintro %obs %e' %σ' %forks %hs %hinv
  cases hs with
  | DerefS _ _ l' _ vo _ _ hl' hat =>
    have heql : l' = l := Option.some.inj (hl'.symm.trans hl)
    subst l'
    have heqv := heap_lookup_loc_inj_val l σ.st_heap.hs_heap v vo _ _ _ hv hlookup hat
    subst vo
    have hu (f : Option lock_state → lock_state) (hf : f (some (RSt 0)) = RSt 1) :=
      heap_upd_lock_eq l v σ.st_heap.hs_heap (RSt 0) (RSt 1) f hlookup hf
    dsimp only [heap_fmap] at hinv ⊢
    simp only [hu] at hinv ⊢
    iintro !> !>
    imod HE
    imodintro
    isplit; exact pure_intro True.intro
    isplitl [Hheap Hmeta Halive Hfn]
    · iframe
      exact pure_intro hinv
    · unfold coerce_rtexpr
      iapply wp_lift_expr_step_fupd ⊤ (Deref Na2Ord ot true (Val vl)) Φ (by simp only [to_rtexpr, to_val])
      iintro %σ2 Hσ2
      unfold state_ctx heap_state_ctx
      icases Hσ2 with ⟨⟨_, Hheap2, Hmeta2, Halive2⟩, Hfn2⟩
      ihave %hlookup2 := byte_array_lookup $$ Hheap2 Hbytes
      have hlookupR2 : heap_lookup_loc l v (fun st => ∃ n, st = RSt (n + 1)) σ2.st_heap.hs_heap :=
        heap_lookup_loc_lock_mono _ _ _ _ _ (fun _ h => ⟨0, h⟩) hlookup2
      imod byte_array_update (RSt 1) (RSt 0) l v v σ2.st_heap.hs_heap rfl $$ Hheap2 Hbytes with ⟨Hheap2, Hbytes⟩
      iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
      iintro HE2
      isplit
      · ipureintro
        exact ⟨[], _, _, [], DerefS Na2Ord vl l ot v σ2 true hl ⟨hp, halign, hv, hlookupR2⟩⟩
      iintro %obs2 %e2 %σ3 %forks2 %hs2 %hinv2
      cases hs2 with
      | DerefS _ _ l' _ vo _ _ hl' hat =>
        have heql : l' = l := Option.some.inj (hl'.symm.trans hl)
        subst l'
        have heqv := heap_lookup_loc_inj_val l σ2.st_heap.hs_heap v vo _ _ _ hv hlookup2 hat
        subst vo
        have hu2 (f : Option lock_state → lock_state) (hf : f (some (RSt 1)) = RSt 0) :=
          heap_upd_lock_eq l v σ2.st_heap.hs_heap (RSt 1) (RSt 0) f hlookup2 hf
        dsimp only [heap_fmap] at hinv2 ⊢
        simp only [hu2] at hinv2 ⊢
        iintro !> !>
        imod HE2
        imodintro
        isplit; exact pure_intro True.intro
        isplitl [Hheap2 Hmeta2 Halive2 Hfn2]
        · iframe
          exact pure_intro hinv2
        · rw [hcast]
          simp only [ite_self]
          iapply wp_value (Expr := runtime_expr) (e := coerce_rtexpr (Val v)) (v := v)
            ⟨by change of_val v = _; simp only [coerce_rtexpr, to_rtexpr, of_val]⟩
          iapply Hcont
          iframe

end RefinedC.Iris
