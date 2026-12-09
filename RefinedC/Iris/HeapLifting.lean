import RefinedC.Iris.LiftingCore
import RefinedC.Iris.HeapReadWrite

/-!
FOLLOWED: RefinedC 2e89846b, caesium/lifting.v:222–257,979–998 (BSD).
Dereference keeps arbitrary fractions, both supported access orders and the
memcast continuation. Extensional update helpers bridge generated match terms
without changing the port. Allocation omits the source's unused location binder.
-/

namespace RefinedC.Iris
open RefinedC.Caesium _root_.Iris Iris.BI Iris.ProofMode Iris.ProgramLogic
variable {GF : BundledGFunctors} [RefinedCG GF]

private theorem heap_ctx_update_ext (h : heap) (l : loc) (v : val)
    (f1 f2 : Option lock_state → lock_state) (heq : ∀ st, f1 st = f2 st) :
    heap_ctx (GF := GF) (heap_upd l v f1 h) ⊢ heap_ctx (heap_upd l v f2 h) := by
  rw [heap_upd_ext h l v f1 f2 heq]

private theorem heap_ctx_update_id (h : heap) (l : loc) (v : val)
    (f : Option lock_state → lock_state) (flk : lock_state → Prop)
    (hl : heap_lookup_loc l v flk h) (hf : ∀ st, f (some st) = st) :
    heap_ctx (GF := GF) h ⊢ heap_ctx (heap_upd l v f h) := by
  rw [heap_upd_heap_at_id l v f flk h hl hf]

theorem wp_deref (v : val) (Φ : val → IProp GF) (vl : val) (l : loc) (ot : op_type)
    (q : Qp) (E : CoPset) (o : order) (mc : Bool)
    (ho : o = ScOrd ∨ o = Na1Ord) (hl : val_to_loc vl = some l)
    (halign : has_layout_loc l (ot_layout ot)) (hv : has_layout_val v (ot_layout ot)) :
    heap_mapsto l q v -∗
    ▷ (∀ st, heap_mapsto l q v -∗ Φ (if mc then mem_cast v ot st else v)) -∗
    WP (to_rtexpr (Deref o ot mc (Val vl))) @ E {{ Φ }} := by
  iintro Hv Hcont
  ihave %hp := heap_mapsto_has_alloc_id $$ Hv
  rcases ho with rfl | rfl
  · iapply wp_lift_expr_step E _ Φ (by simp only [to_rtexpr, to_val])
    iintro %σ Hσ
    unfold state_ctx heap_state_ctx
    icases Hσ with ⟨⟨%hinv, Hh, Hmeta, Halive⟩, Hfn⟩
    ihave %hlookup := heap_mapsto_lookup_q (fun st => ∃ n, st = RSt n) l σ.st_heap.hs_heap q v
      (fun n => ⟨n, rfl⟩) $$ Hh Hv
    imodintro
    isplit
    · ipureintro
      exact ⟨[], _, _, [], DerefS ScOrd vl l ot v σ mc hl ⟨hp, halign, hv, hlookup⟩⟩
    iintro !> %obs %e' %σ' %forks %hs %hinv'
    cases hs with
    | DerefS _ _ l' _ vo _ _ hl' hat =>
      have heql : l' = l := Option.some.inj (hl'.symm.trans hl)
      subst l'
      have heqv := heap_lookup_loc_inj_val l σ.st_heap.hs_heap v vo _ _ _ hv hlookup hat
      subst vo
      imodintro
      isplit; exact pure_intro rfl
      isplitl [Hh Hmeta Halive Hfn]
      · dsimp only [heap_fmap]
        iframe Hmeta Halive Hfn
        isplit; exact pure_intro hinv'
        iapply heap_ctx_update_id (flk := fun st => ∃ n, st = RSt n) (hl := hlookup)
        · intro st; cases st <;> rfl
        · iexact Hh
      · iapply wp_value (Expr := runtime_expr)
          (e := coerce_rtexpr (Val (if mc then mem_cast v ot (dom σ.st_fntbl, σ.st_heap) else v)))
          (v := if mc then mem_cast v ot (dom σ.st_fntbl, σ.st_heap) else v)
          ⟨by change of_val _ = _; simp only [coerce_rtexpr, to_rtexpr, of_val]⟩
        iapply Hcont $$ %_ Hv
  · iapply wp_lift_expr_step E _ Φ (by simp only [to_rtexpr, to_val])
    iintro %σ Hσ
    unfold state_ctx heap_state_ctx
    icases Hσ with ⟨⟨_, Hh, Hmeta, Halive⟩, Hfn⟩
    imod heap_read_na σ.st_heap.hs_heap l q v $$ Hh Hv with ⟨%hlookup, Hh, Hclose⟩
    imodintro
    isplit
    · ipureintro
      exact ⟨[], _, _, [], DerefS Na1Ord vl l ot v σ mc hl ⟨hp, halign, hv, hlookup⟩⟩
    iintro !> %obs %e' %σ' %forks %hs %hinv
    cases hs with
    | DerefS _ _ l' _ vo _ _ hl' hat =>
      have heql : l' = l := Option.some.inj (hl'.symm.trans hl)
      subst l'
      have heqv := heap_lookup_loc_inj_val l σ.st_heap.hs_heap v vo _ _ _ hv hlookup hat
      subst vo
      imodintro
      isplit; exact pure_intro rfl
      isplitl [Hh Hmeta Halive Hfn]
      · dsimp only [heap_fmap]
        iframe Hmeta Halive Hfn
        isplit; exact pure_intro hinv
        iapply heap_ctx_update_ext (f1 := read_lock)
        · intro st; cases st with
          | none => rfl
          | some lk => cases lk <;> rfl
        · iexact Hh
      · unfold coerce_rtexpr
        iapply wp_lift_expr_step E (Deref Na2Ord ot mc (Val vl)) Φ (by simp only [to_rtexpr, to_val])
        iintro %σ2 Hσ2
        unfold state_ctx heap_state_ctx
        icases Hσ2 with ⟨⟨_, Hh, Hmeta, Halive⟩, Hfn⟩
        imod Hclose $$ %σ2.st_heap.hs_heap Hh with ⟨%hlookup2, Hh, Hv⟩
        imodintro
        isplit
        · ipureintro
          exact ⟨[], _, _, [], DerefS Na2Ord vl l ot v σ2 mc hl ⟨hp, halign, hv, hlookup2⟩⟩
        iintro !> %obs2 %e2 %σ3 %forks2 %hs2 %hinv2
        cases hs2 with
        | DerefS _ _ l' _ vo _ _ hl' hat =>
          have heql : l' = l := Option.some.inj (hl'.symm.trans hl)
          subst l'
          have heqv := heap_lookup_loc_inj_val l σ2.st_heap.hs_heap v vo _ _ _ hv hlookup2 hat
          subst vo
          imodintro
          isplit; exact pure_intro rfl
          isplitl [Hh Hmeta Halive Hfn]
          · dsimp only [heap_fmap]
            iframe Hmeta Halive Hfn
            isplit; exact pure_intro hinv2
            iapply heap_ctx_update_ext (f1 := read_unlock)
            · intro st; cases st with
              | none => rfl
              | some lk => cases lk with
                | WSt => rfl
                | RSt n => cases n <;> rfl
            · iexact Hh
          · iapply wp_value (Expr := runtime_expr)
              (e := coerce_rtexpr (Val (if mc then mem_cast v ot (dom σ2.st_fntbl, σ2.st_heap) else v)))
              (v := if mc then mem_cast v ot (dom σ2.st_fntbl, σ2.st_heap) else v)
              ⟨by change of_val _ = _; simp only [coerce_rtexpr, to_rtexpr, of_val]⟩
            iapply Hcont $$ %_ Hv

theorem wp_alloc (E : CoPset) (Φ : val → IProp GF) (ly : layout) (v : val)
    (hv : has_layout_val v ly) :
    ▷ (∀ l, heap_mapsto l 1 v -∗ freeable l v.length RefinedC.Caesium.HeapAlloc -∗
      ⌜has_layout_loc l ly⌝ -∗ Φ (val_of_loc l)) ⊢
    WP (to_rtexpr (Alloc ly (Val v))) @ E {{ Φ }} := by
  iintro H
  iapply wp_lift_expr_step E _ Φ (by simp only [to_rtexpr, to_val])
  iintro %σ Hσ
  unfold state_ctx
  icases Hσ with ⟨Hheap, Hfn⟩
  imodintro
  isplit
  · ipureintro; exact ⟨[], _, σ, [], AllocFailS v ly σ hv⟩
  iintro !> %obs %e' %σ' %forks %hs _
  cases hs with
  | AllocS _ l _ _ hs' _ hl ha =>
    imod heap_alloc_new_block_upd _ _ _ _ _ ha $$ Hheap with ⟨Hheap, Hv, Hfree⟩
    ihave H := H $$ %l Hv Hfree %hl
    imodintro
    isplit; exact pure_intro rfl
    iframe Hheap Hfn
    iapply wp_value (Expr := runtime_expr) (e := coerce_rtexpr (Val (val_of_loc l))) (v := val_of_loc l)
      ⟨by change of_val _ = _; simp only [coerce_rtexpr, to_rtexpr, of_val]⟩
    iexact H
  | AllocFailS =>
    imodintro
    isplit; exact pure_intro rfl
    iframe Hheap Hfn
    iapply wp_alloc_failed

end RefinedC.Iris
