import RefinedC.Iris.LiftingCore
import RefinedC.Iris.HeapReadWrite

/-!
FOLLOWED: RefinedC 2e89846b, caesium/lifting.v:275–335 (BSD).
Both CAS outcomes retain the source fractions and update the actual selected byte range.
-/

namespace RefinedC.Iris
open RefinedC.Caesium _root_.Iris Iris.BI Iris.ProofMode Iris.ProgramLogic
variable {GF : BundledGFunctors} [RefinedCG GF]

theorem wp_cas_fail (vl1 vl2 vd vo ve : val) (z1 z2 : Int) (Φ : val → IProp GF)
    (l1 l2 : loc) (ot : op_type) (q : Qp) (E : CoPset)
    (hl1 : val_to_loc vl1 = some l1) (hl2 : val_to_loc vl2 = some l2)
    (hly1 : has_layout_loc l1 (ot_layout ot)) (hly2 : has_layout_loc l2 (ot_layout ot))
    (hvo : val_to_Z_ot vo ot = some z1) (hve : val_to_Z_ot ve ot = some z2)
    (hvd : vd.length = (ot_layout ot).ly_size) (hsize : (ot_layout ot).ly_size ≤ bytes_per_addr)
    (hz : z1 ≠ z2) :
    heap_mapsto l1 q vo ⊢ heap_mapsto l2 1 ve -∗
      ▷ (heap_mapsto l1 q vo -∗ heap_mapsto l2 1 vo -∗ Φ (val_of_bool false)) -∗
      WP (to_rtexpr (CAS ot (Val vl1) (Val vl2) (Val vd))) @ E {{ Φ }} := by
  have hleno := val_to_Z_ot_length vo ot z1 hvo
  have hlene := val_to_Z_ot_length ve ot z2 hve
  iintro H1 H2 H
  iapply wp_lift_expr_step E _ Φ (by simp only [to_rtexpr, to_val])
  iintro %σ Hσ
  isimp only [state_ctx, heap_state_ctx] at Hσ
  icases Hσ with ⟨⟨%hi, Hh, Hmeta, Halive⟩, Hfn⟩
  ihave %hp1 := heap_mapsto_has_alloc_id $$ H1
  ihave %hp2 := heap_mapsto_has_alloc_id $$ H2
  ihave %hh1 := heap_mapsto_lookup_q (fun st => ∃ n, st = RSt n) l1 σ.st_heap.hs_heap q vo (fun n => ⟨n, rfl⟩) $$ Hh H1
  ihave %hh2 := heap_mapsto_lookup_1 (fun st => st = RSt 0) l2 σ.st_heap.hs_heap ve rfl $$ Hh H2
  have hat1 : heap_at l1 (ot_layout ot) vo (fun st => ∃ n, st = RSt n) σ.st_heap.hs_heap := ⟨hp1, hly1, hleno, hh1⟩
  have hat2 : heap_at l2 (ot_layout ot) ve (fun st => st = RSt 0) σ.st_heap.hs_heap := ⟨hp2, hly2, hlene, hh2⟩
  imodintro
  isplit
  · ipureintro
    exact ⟨[], _, _, [], CasFailS l1 l2 vo ve σ z1 z2 vl1 vl2 vd ot
      hl1 hat1 hl2 hat2 hvo hve hvd hsize hz⟩
  iintro !> %obs %e' %σ' %forks %hs %hi'
  cases hs with
  | CasFailS l1' l2' vo' ve' _ z1' z2' _ _ _ _ hl1' hat1' hl2' hat2' hvo' hve' _ _ hz' =>
    have he1 := Option.some.inj (hl1'.symm.trans hl1)
    have he2 := Option.some.inj (hl2'.symm.trans hl2)
    subst l1' l2'
    have heo := heap_at_inj_val l1 (ot_layout ot) σ.st_heap.hs_heap vo vo' _ _ hat1 hat1'
    have hee := heap_at_inj_val l2 (ot_layout ot) σ.st_heap.hs_heap ve ve' _ _ hat2 hat2'
    subst vo' ve'
    have hez1 := Option.some.inj (hvo'.symm.trans hvo)
    have hez2 := Option.some.inj (hve'.symm.trans hve)
    cases hez1
    cases hez2
    imod heap_write (fun _ => RSt 0) σ.st_heap.hs_heap l2 ve vo (hlene.trans hleno.symm) rfl $$ Hh H2 with ⟨Hh, H2⟩
    imodintro
    isplit; exact pure_intro rfl
    isplitl [Hh Hmeta Halive Hfn]
    · simp only [state_ctx, heap_state_ctx, heap_fmap]
      iframe Hh Hmeta Halive Hfn
      exact pure_intro hi'
    · iapply wp_value (v := val_of_bool false)
        ⟨by simp only [ToVal.ofVal, of_val, coerce_rtexpr, to_rtexpr]⟩
      iapply H $$ H1 H2
  | CasSucS l1' l2' _ vo' ve' _ z1' z2' _ _ _ hl1' hat1' hl2' hat2' hvo' hve' _ _ hz' =>
    have he1 := Option.some.inj (hl1'.symm.trans hl1)
    have he2 := Option.some.inj (hl2'.symm.trans hl2)
    subst l1' l2'
    have heo := heap_at_inj_val l1 (ot_layout ot) σ.st_heap.hs_heap vo vo' _ _ hat1 hat1'
    have hee := heap_at_inj_val l2 (ot_layout ot) σ.st_heap.hs_heap ve ve' _ _ hat2 hat2'
    subst vo' ve'
    have hez1 := Option.some.inj (hvo'.symm.trans hvo)
    have hez2 := Option.some.inj (hve'.symm.trans hve)
    cases hez1
    cases hez2
    exact False.elim (hz hz')

theorem wp_cas_suc (vl1 vl2 vd vo ve : val) (z1 z2 : Int) (Φ : val → IProp GF)
    (l1 l2 : loc) (ot : op_type) (q : Qp) (E : CoPset)
    (hl1 : val_to_loc vl1 = some l1) (hl2 : val_to_loc vl2 = some l2)
    (hly1 : has_layout_loc l1 (ot_layout ot)) (hly2 : has_layout_loc l2 (ot_layout ot))
    (hvo : val_to_Z_ot vo ot = some z1) (hve : val_to_Z_ot ve ot = some z2)
    (hvd : vd.length = (ot_layout ot).ly_size) (hsize : (ot_layout ot).ly_size ≤ bytes_per_addr)
    (hz : z1 = z2) :
    heap_mapsto l1 1 vo ⊢ heap_mapsto l2 q ve -∗
      ▷ (heap_mapsto l1 1 vd -∗ heap_mapsto l2 q ve -∗ Φ (val_of_bool true)) -∗
      WP (to_rtexpr (CAS ot (Val vl1) (Val vl2) (Val vd))) @ E {{ Φ }} := by
  have hleno := val_to_Z_ot_length vo ot z1 hvo
  have hlene := val_to_Z_ot_length ve ot z2 hve
  iintro H1 H2 H
  iapply wp_lift_expr_step E _ Φ (by simp only [to_rtexpr, to_val])
  iintro %σ Hσ
  isimp only [state_ctx, heap_state_ctx] at Hσ
  icases Hσ with ⟨⟨%hi, Hh, Hmeta, Halive⟩, Hfn⟩
  ihave %hp1 := heap_mapsto_has_alloc_id $$ H1
  ihave %hp2 := heap_mapsto_has_alloc_id $$ H2
  ihave %hh1 := heap_mapsto_lookup_1 (fun st => st = RSt 0) l1 σ.st_heap.hs_heap vo rfl $$ Hh H1
  ihave %hh2 := heap_mapsto_lookup_q (fun st => ∃ n, st = RSt n) l2 σ.st_heap.hs_heap q ve (fun n => ⟨n, rfl⟩) $$ Hh H2
  have hat1 : heap_at l1 (ot_layout ot) vo (fun st => st = RSt 0) σ.st_heap.hs_heap := ⟨hp1, hly1, hleno, hh1⟩
  have hat2 : heap_at l2 (ot_layout ot) ve (fun st => ∃ n, st = RSt n) σ.st_heap.hs_heap := ⟨hp2, hly2, hlene, hh2⟩
  imodintro
  isplit
  · ipureintro
    exact ⟨[], _, _, [], CasSucS l1 l2 ot vo ve σ z1 z2 vl1 vl2 vd
      hl1 hat1 hl2 hat2 hvo hve hvd hsize hz⟩
  iintro !> %obs %e' %σ' %forks %hs %hi'
  cases hs with
  | CasFailS l1' l2' vo' ve' _ z1' z2' _ _ _ _ hl1' hat1' hl2' hat2' hvo' hve' _ _ hz' =>
    have he1 := Option.some.inj (hl1'.symm.trans hl1)
    have he2 := Option.some.inj (hl2'.symm.trans hl2)
    subst l1' l2'
    have heo := heap_at_inj_val l1 (ot_layout ot) σ.st_heap.hs_heap vo vo' _ _ hat1 hat1'
    have hee := heap_at_inj_val l2 (ot_layout ot) σ.st_heap.hs_heap ve ve' _ _ hat2 hat2'
    subst vo' ve'
    have hez1 := Option.some.inj (hvo'.symm.trans hvo)
    have hez2 := Option.some.inj (hve'.symm.trans hve)
    cases hez1
    cases hez2
    exact False.elim (hz' hz)
  | CasSucS l1' l2' _ vo' ve' _ z1' z2' _ _ _ hl1' hat1' hl2' hat2' hvo' hve' _ _ hz' =>
    have he1 := Option.some.inj (hl1'.symm.trans hl1)
    have he2 := Option.some.inj (hl2'.symm.trans hl2)
    subst l1' l2'
    have heo := heap_at_inj_val l1 (ot_layout ot) σ.st_heap.hs_heap vo vo' _ _ hat1 hat1'
    have hee := heap_at_inj_val l2 (ot_layout ot) σ.st_heap.hs_heap ve ve' _ _ hat2 hat2'
    subst vo' ve'
    have hez1 := Option.some.inj (hvo'.symm.trans hvo)
    have hez2 := Option.some.inj (hve'.symm.trans hve)
    cases hez1
    cases hez2
    imod heap_write (fun _ => RSt 0) σ.st_heap.hs_heap l1 vo vd (hleno.trans hvd.symm) rfl $$ Hh H1 with ⟨Hh, H1⟩
    imodintro
    isplit; exact pure_intro rfl
    isplitl [Hh Hmeta Halive Hfn]
    · simp only [state_ctx, heap_state_ctx, heap_fmap]
      iframe Hh Hmeta Halive Hfn
      exact pure_intro hi'
    · iapply wp_value (v := val_of_bool true)
        ⟨by simp only [ToVal.ofVal, of_val, coerce_rtexpr, to_rtexpr]⟩
      iapply H $$ H1 H2

end RefinedC.Iris
