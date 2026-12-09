import RefinedC.Iris.GhostState

/-! FOLLOWED: RefinedC 2e89846b, theories/caesium/ghost_state.v:618–633,
heap_mapsto_mbyte_lookup_1 (BSD, docs/licenses/RefinedC-BSD.txt).
This leaf contains the proof-mode readout so its elaboration and kernel replay
can be measured separately from the resource definitions. -/

namespace RefinedC.Iris
open RefinedC.Caesium _root_.Iris Iris.BI Iris.ProofMode

theorem heap_mapsto_mbyte_lookup_1 {GF : BundledGFunctors} [HeapG GF]
    (st : lock_state) (l : loc) (id : alloc_id) (h : heap) (b : mbyte) :
    ⊢@{IProp GF} heap_ctx h -∗ heap_mapsto_mbyte_st st l id 1 b -∗
      ⌜RefinedC.Caesium.Lookup.lookup l.2 h = some (HeapCell id st b)⌝ := by
  unfold heap_ctx heap_mapsto_mbyte_st byte_ctx byte_mapsto_st
  iintro Hauth Hfrag
  ihave %hv := iOwn_cmraValid_op (E := ByteHeapG.heapElem) $$ [$Hauth $Hfrag]
  ipureintro
  exact heap_byte_lookup h l id st b hv

end RefinedC.Iris
