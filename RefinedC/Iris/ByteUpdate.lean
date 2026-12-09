import RefinedC.Iris.ByteLookup

/-!
FOLLOWED: RefinedC 2e89846b, caesium/ghost_state.v:704–713 (BSD).
The full fraction permits the same exclusive local update of the authoritative
byte and its fragment. Other bytes and other owners remain framed.
-/

namespace RefinedC.Iris
open RefinedC.Caesium _root_.Iris Iris.Algebra Iris.CMRA Iris.BI Iris.ProofMode Iris.Std

theorem to_heapUR_insert (h : heap) (a : addr) (hc : heap_cell) :
    to_heapUR (PartialMap.insert h a hc) =
      PartialMap.insert (to_heapUR h) a (to_heap_cellR hc) :=
  LawfulPartialMap.map_insert

theorem heap_write_mbyte_vs {GF : BundledGFunctors} [HeapG GF]
    (h : heap) (st1 st2 : lock_state) (l : loc) (id : alloc_id) (b b' : mbyte)
    (hh : h !! l.2 = some (HeapCell id st1 b)) :
    heap_ctx (GF := GF) h -∗ heap_mapsto_mbyte_st st1 l id 1 b ==∗
      heap_ctx (PartialMap.insert h l.2 (HeapCell id st2 b')) ∗
      heap_mapsto_mbyte_st st2 l id 1 b' := by
  have hlookup : PartialMap.get? (to_heapUR h) l.2 = some (to_heap_cellR (HeapCell id st1 b)) := by
    rw [to_heapUR, LawfulPartialMap.get?_map]
    change (h !! l.2).map to_heap_cellR = _
    rw [hh]; rfl
  have hvalid : ✓ to_heap_cellR (HeapCell id st2 b') := by
    cases st2 <;> exact ⟨⟨Qp.valid_one, trivial⟩, Agree.toAgree_valid⟩
  have hex : ORA.Exclusive (to_heap_cellR (HeapCell id st1 b)) := by
    dsimp only [to_heap_cellR]; infer_instance
  letI := hex
  have hu := Auth.auth_update (Heap.singleton_local_update hlookup
    (LocalUpdate.exclusive (y := to_heap_cellR (HeapCell id st1 b)) hvalid))
  dsimp only [to_heap_cellR] at hu
  unfold heap_ctx heap_mapsto_mbyte_st byte_ctx byte_mapsto_st
  rw [to_heapUR_insert]
  dsimp only [to_heap_cellR]
  iintro Hh Hb
  imod iOwn_update_op (E := ByteHeapG.heapElem) hu $$ [Hh Hb] with H
  · iframe
  imodintro
  iapply iOwn_op.mp
  iexact H

end RefinedC.Iris
