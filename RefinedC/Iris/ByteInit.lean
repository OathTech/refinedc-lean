import RefinedC.Iris.ByteHeap

/-!
FOLLOWED: RefinedC 2e89846b, caesium/ghost_state.v:222–223 (validity),
typing/adequacy.v:53–58 (authority/fragment allocation), BSD.
The initializer is new: allocate directly for an arbitrary supplied physical
heap and expose its byte fragments. It assumes no ownership or prior allocation.
-/

namespace RefinedC.Iris
open RefinedC.Caesium _root_.Iris Iris.Algebra Iris.CMRA Iris.BI Iris.ProofMode Iris.Std

theorem to_heapUR_valid (h : heap) : ✓ to_heapUR h := by
  intro a
  rw [to_heapUR, LawfulPartialMap.get?_map]
  cases hh : PartialMap.get? h a with
  | none => trivial
  | some hc =>
    change ✓ to_heap_cellR hc
    rcases hc with ⟨id, st, b⟩
    cases st <;> exact ⟨⟨Qp.valid_one, trivial⟩, Agree.toAgree_valid⟩

theorem to_heapUR_singletons (h : heap) :
    ([^ Op.op map] a ↦ hc ∈ h,
      (PartialMap.singleton a (to_heap_cellR hc) : HeapUR)) = to_heapUR h := by
  rw [← BigOpM.bigOpM_map_eq to_heap_cellR (fun a v => (PartialMap.singleton a v : HeapUR)) h]
  exact Heap.bigOpM_singletons _

theorem byte_heap_init {GF : BundledGFunctors} [ByteHeapG GF] (h : heap) :
    ⊢@{IProp GF} |==> ∃ γ,
      byte_ctx γ h ∗
      [∗map] a ↦ hc ∈ h,
        byte_mapsto_st γ hc.hc_lock_state (ProvAlloc (some hc.hc_alloc_id), a)
          hc.hc_alloc_id 1 hc.hc_value := by
  imod iOwn_alloc (E := ByteHeapG.heapElem)
    ((Auth.auth (.own 1) (to_heapUR h) : Auth HeapUR) • Auth.frag (to_heapUR h))
    (Auth.auth_both_valid_2 (to_heapUR_valid h) (ORA.inc_refl _)) with ⟨%γ, H⟩
  ihave ⟨Hauth, Hfrag⟩ := iOwn_op.mp $$ H
  imodintro
  iexists γ
  isplitl [Hauth]
  · unfold byte_ctx
    iexact Hauth
  · by_cases hempty : h = ∅
    · subst h
      iapply BigSepM.bigSepM_empty.mpr
      itrivial
    · unfold byte_mapsto_st
      iapply (bigOpM_iOwn (E := ByteHeapG.heapElem) γ _ h hempty).mp
      rw [← Auth.bigOpM_frag]
      have hs := to_heapUR_singletons h
      unfold to_heap_cellR at hs
      rw [hs]
      iexact Hfrag

end RefinedC.Iris
