import RefinedC.Iris.HeapFacts

/-!
FOLLOWED: RefinedC 2e89846b, caesium/ghost_state.v:598–616, 633–644 (BSD).
The arbitrary-fraction readout retains the possible framed reader count.
The match on the lock is factored into read_lock_extension so its reduction
does not depend on Lean's elaboration context for dependent matches.
-/

namespace RefinedC.Iris
open scoped RefinedC.Iris
open RefinedC.Caesium _root_.Iris Iris.Algebra Iris.CMRA Iris.BI Iris.ProofMode Iris.Std

def read_lock_extension (ls : lock_state) (n : Nat) : lock_state :=
  match ls with | RSt k => RSt (k + n) | WSt => WSt

private theorem cell_inclusion (hc : heap_cell) (ls : lock_state) (aid : alloc_id) (q : Qp) (b : mbyte)
    (hinc : some (((q, to_lock_stateR ls), toAgree ⟨(aid, b)⟩) : HeapCellR) ≼ some (to_heap_cellR hc)) :
    ∃ n : Nat, hc = HeapCell aid (read_lock_extension ls n) b := by
  obtain ⟨frame, hf⟩ := hinc
  have hd : (hc.hc_alloc_id, hc.hc_value) = (aid, b) := by
    cases frame with
    | none =>
      have heq := Option.some.inj hf
      exact congrArg DiscreteO.car (Agree.toAgree_inj (congrArg Prod.snd heq))
    | some z =>
      have heq := Option.some.inj hf
      have hdata : toAgree (⟨(aid, b)⟩ : DiscreteO (alloc_id × mbyte)) ≼
          toAgree ⟨(hc.hc_alloc_id, hc.hc_value)⟩ := ⟨z.2, congrArg Prod.snd heq⟩
      exact (congrArg DiscreteO.car (Agree.toAgree_included.mp hdata)).symm
  cases hc with
  | HeapCell id st b' =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hd
    cases frame with
    | none =>
      have heq := Option.some.inj hf
      have hl := to_lock_stateR_injective (congrArg (fun x : HeapCellR => x.1.2) heq)
      dsimp only at hl
      subst st
      exact ⟨0, by cases ls <;> rfl⟩
    | some z =>
      have heq := Option.some.inj hf
      have hl := congrArg (fun x : HeapCellR => x.1.2) heq
      rcases z with ⟨⟨r, lk⟩, ag⟩
      cases ls <;> cases st <;> cases lk <;>
        simp only [to_heap_cellR, to_lock_stateR, Op.op, Csum.op, Csum.inr.injEq] at hl
      all_goals try contradiction
      · cases Csum.inl.inj hl
      · rename_i k
        refine ⟨k, ?_⟩
        simp only [hl, read_lock_extension]
        rfl

theorem heap_byte_lookup_q (h : heap) (l : loc) (aid : alloc_id) (ls : lock_state) (q : Qp) (b : mbyte)
    (hv : ✓ ((Auth.auth (.own 1) (to_heapUR h) : Auth HeapUR) •
      Auth.frag (PartialMap.singleton l.2 (((q, to_lock_stateR ls), toAgree ⟨(aid, b)⟩) : HeapCellR)))) :
    ∃ n : Nat, h !! l.2 = some (HeapCell aid (read_lock_extension ls n) b) := by
  obtain ⟨hi, _⟩ := Auth.auth_both_valid_discrete.mp hv
  obtain ⟨y, hy, hinc⟩ := Heap.singleton_inc_iff.mp hi
  rw [to_heapUR, LawfulPartialMap.get?_map] at hy
  obtain ⟨hc, hh, rfl⟩ := Option.map_eq_some_iff.mp hy
  obtain ⟨n, rfl⟩ := cell_inclusion hc ls aid q b hinc
  exact ⟨n, hh⟩

variable {GF : BundledGFunctors} [HeapG GF]

theorem heap_mapsto_mbyte_lookup_q (ls : lock_state) (l : loc) (aid : alloc_id)
    (h : heap) (q : Qp) (b : mbyte) :
    ⊢@{IProp GF} heap_ctx h -∗ heap_mapsto_mbyte_st ls l aid q b -∗
      ⌜∃ n : Nat, h !! l.2 = some (HeapCell aid (read_lock_extension ls n) b)⌝ := by
  unfold heap_ctx heap_mapsto_mbyte_st byte_ctx byte_mapsto_st
  iintro Hh Hb
  ihave %hv := iOwn_cmraValid_op (E := ByteHeapG.heapElem) $$ [$Hh $Hb]
  ipureintro
  exact heap_byte_lookup_q h l aid ls q b hv

theorem heap_mapsto_lookup_q (flk : lock_state → Prop) (l : loc) (h : heap) (q : Qp) (v : val)
    (hlk : ∀ n, flk (RSt n)) :
    ⊢@{IProp GF} heap_ctx h -∗ heap_mapsto l q v -∗ ⌜heap_lookup_loc l v flk h⌝ := by
  induction v generalizing l with
  | nil => iintro _ _; ipureintro; trivial
  | cons b v ih =>
    rw [(heap_mapsto_cons_mbyte l b v q).to_eq]
    unfold heap_mapsto_mbyte
    iintro Hctx ⟨⟨%id, %hp, Hb⟩, _, Hv⟩
    ihave %hb := heap_mapsto_mbyte_lookup_q $$ Hctx Hb
    ihave %ht := ih (l +ₗ 1) $$ Hctx Hv
    ipureintro
    obtain ⟨n, hn⟩ := hb
    refine ⟨⟨id, RSt n, ?_, hp, hlk n⟩, ht⟩
    simpa only [read_lock_extension, Nat.zero_add] using hn

end RefinedC.Iris
