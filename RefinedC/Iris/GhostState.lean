import RefinedC.Iris.ByteHeap
import Iris.Instances.Lib.GhostMap
import RefinedC.Caesium.LeanSupport.LithiumInstances

/-!
FOLLOWED: RefinedC 2e89846b, caesium/ghost_state.v:22–197, and the
resource-membership part of typing/adequacy.v:10–24 (BSD, docs/licenses/RefinedC-BSD.txt).
The pre-bundle contains functor membership; HeapG also contains the four names.
Definitions follow the Coq predicates. Sealing is omitted, as in the candidate's
ghost-map library; it is not an additional logical assumption.
-/

namespace RefinedC.Iris
open RefinedC.Caesium _root_.Iris Iris.Algebra Iris.BI Iris.ProofMode

abbrev AllocMeta := (Int × Nat) × alloc_kind

class HeapPreG (GF : BundledGFunctors) extends ByteHeapG GF where
  metaG : GhostMapG GF alloc_id AllocMeta (gmap alloc_id)
  aliveG : GhostMapG GF alloc_id Bool (gmap alloc_id)
  fntblG : GhostMapG GF addr function (gmap addr)

attribute [reducible, instance] HeapPreG.metaG HeapPreG.aliveG HeapPreG.fntblG

class HeapG (GF : BundledGFunctors) extends HeapPreG GF where
  heap_name : GName
  meta_name : GName
  alive_name : GName
  fntbl_name : GName

/-- A concrete functor collection for the memory initializer alone. The typing
adequacy collection may extend it with the invariant resources. -/
def heapGF : BundledGFunctors
  | 0 => ⟨constOF (Auth HeapUR)⟩
  | 1 => ⟨constOF (HeapView alloc_id (Agree (DiscreteO AllocMeta)) (gmap alloc_id))⟩
  | 2 => ⟨constOF (HeapView alloc_id (Agree (DiscreteO Bool)) (gmap alloc_id))⟩
  | 3 => ⟨constOF (HeapView addr (Agree (DiscreteO function)) (gmap addr))⟩
  | _ => ⟨constOF Unit⟩

instance heapGF_pre : HeapPreG heapGF where
  toByteHeapG := ⟨⟨0, rfl⟩⟩
  metaG := ⟨⟨1, rfl⟩⟩
  aliveG := ⟨⟨2, rfl⟩⟩
  fntblG := ⟨⟨3, rfl⟩⟩

def to_alloc_metaR (al : allocation) : AllocMeta := ((al.al_start, al.al_len), al.al_kind)
def to_alloc_meta_map (am : allocs) : gmap alloc_id AllocMeta :=
  Iris.Std.PartialMap.map to_alloc_metaR am
def to_alloc_alive_map (am : allocs) : gmap alloc_id Bool :=
  Iris.Std.PartialMap.map al_alive am

section
variable {GF : BundledGFunctors} [HeapG GF]

def alloc_meta (id : alloc_id) (al : allocation) : IProp GF := iprop%
  ghost_map_elem (HeapG.meta_name GF) .discard id (to_alloc_metaR al)

def loc_in_bounds (l : loc) (n : Nat) : IProp GF := iprop%
  ∃ id al, ⌜l.1 = ProvAlloc (some id)⌝ ∗ ⌜al.al_start ≤ l.2⌝ ∗
    ⌜l.2 + (n : Int) ≤ al_end al⌝ ∗ ⌜allocation_in_range al⌝ ∗ alloc_meta id al

def alloc_alive (id : alloc_id) (dq : DFrac) (a : Bool) : IProp GF := iprop%
  ghost_map_elem (HeapG.alive_name GF) dq id a

def fntbl_entry (l : loc) (fn : function) : IProp GF := iprop%
  ∃ a, ⌜l = fn_loc a⌝ ∗ ghost_map_elem (HeapG.fntbl_name GF) .discard a fn

def heap_ctx (h : heap) : IProp GF := byte_ctx (HeapG.heap_name GF) h

def heap_mapsto_mbyte_st (st : lock_state) (l : loc) (id : alloc_id) (q : Qp) (b : mbyte) : IProp GF := iprop%
  byte_mapsto_st (HeapG.heap_name GF) st l id q b

def heap_mapsto_mbyte (l : loc) (q : Qp) (b : mbyte) : IProp GF := iprop%
  ∃ id, ⌜l.1 = ProvAlloc (some id)⌝ ∗
    heap_mapsto_mbyte_st (RSt 0) l id q b

def heap_mapsto (l : loc) (q : Qp) (v : val) : IProp GF := iprop%
  loc_in_bounds l v.length ∗
    [∗list] i ↦ b ∈ v, heap_mapsto_mbyte (l +ₗ (i : Int)) q b

def alloc_meta_ctx (am : allocs) : IProp GF := iprop%
  ghost_map_auth (HeapG.meta_name GF) (.own 1) (to_alloc_meta_map am)

def alloc_alive_ctx (am : allocs) : IProp GF := iprop%
  ghost_map_auth (HeapG.alive_name GF) (.own 1) (to_alloc_alive_map am)

def fntbl_ctx (fns : gmap addr function) : IProp GF := iprop%
  ghost_map_auth (HeapG.fntbl_name GF) (.own 1) fns

def heap_state_ctx (st : heap_state) : IProp GF := iprop%
  ⌜heap_state_invariant st⌝ ∗ heap_ctx st.hs_heap ∗
    alloc_meta_ctx st.hs_allocs ∗ alloc_alive_ctx st.hs_allocs

def state_ctx (σ : state) : IProp GF := iprop%
  heap_state_ctx σ.st_heap ∗ fntbl_ctx σ.st_fntbl

@[li_instance] instance (priority := 1001 - 0) allocs_range_pers (id : alloc_id) (al : allocation) :
    Persistent (alloc_meta (GF := GF) id al) := by unfold alloc_meta; infer_instance

@[li_instance] instance (priority := 1001 - 0) fntbl_entry_pers (l : loc) (fn : function) :
    Persistent (fntbl_entry (GF := GF) l fn) := by unfold fntbl_entry; infer_instance

end
end RefinedC.Iris
