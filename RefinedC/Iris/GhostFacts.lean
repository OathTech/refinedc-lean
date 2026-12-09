import RefinedC.Iris.GhostState
import RefinedC.Caesium.LeanSupport.LithiumInstances

/-!
FOLLOWED: RefinedC 2e89846b, caesium/ghost_state.v:39–49, 68, 87, 99,
131 (BSD). The three extensional equalities relate the port's maps
to their resource algebras; the four Timeless instances retain the Coq assertions.
-/

namespace RefinedC.Iris
open RefinedC.Caesium _root_.Iris Iris.BI Iris.Std

theorem to_heapUR_fmap (h : heap) : to_heapUR h = to_heap_cellR <$> h := by
  apply Std.ExtTreeMap.ext_getElem?
  intro a
  change PartialMap.get? (to_heapUR h) a = _
  unfold to_heapUR
  rw [LawfulPartialMap.get?_map]
  simp only [Functor.map, Std.ExtTreeMap.getElem?_map]
  rfl

theorem to_alloc_meta_map_fmap (am : allocs) :
    to_alloc_meta_map am = to_alloc_metaR <$> am := by
  apply Std.ExtTreeMap.ext_getElem?
  intro id
  change PartialMap.get? (to_alloc_meta_map am) id = _
  unfold to_alloc_meta_map
  rw [LawfulPartialMap.get?_map]
  simp only [Functor.map, Std.ExtTreeMap.getElem?_map]
  rfl

theorem to_alloc_alive_map_fmap (am : allocs) :
    to_alloc_alive_map am = al_alive <$> am := by
  apply Std.ExtTreeMap.ext_getElem?
  intro id
  change PartialMap.get? (to_alloc_alive_map am) id = _
  unfold to_alloc_alive_map
  rw [LawfulPartialMap.get?_map]
  simp only [Functor.map, Std.ExtTreeMap.getElem?_map]
  rfl

variable {GF : BundledGFunctors} [HeapG GF]

@[li_instance] instance (priority := 1001 - 0) allocs_range_tl (id : alloc_id) (al : allocation) :
    Timeless (alloc_meta (GF := GF) id al) := by unfold alloc_meta; infer_instance

@[li_instance] instance (priority := 1001 - 0) loc_in_bounds_tl (l : loc) (n : Nat) :
    Timeless (loc_in_bounds (GF := GF) l n) := by unfold loc_in_bounds; infer_instance

@[li_instance] instance (priority := 1001 - 0) alloc_alive_tl (id : alloc_id) (dq : DFrac) (a : Bool) :
    Timeless (alloc_alive (GF := GF) id dq a) := by unfold alloc_alive; infer_instance

@[li_instance] instance (priority := 1001 - 0) fntbl_entry_tl (l : loc) (fn : function) :
    Timeless (fntbl_entry (GF := GF) l fn) := by unfold fntbl_entry; infer_instance

@[li_instance] instance (priority := 1001 - 0) loc_in_bounds_pers (l : loc) (n : Nat) : Persistent (loc_in_bounds (GF := GF) l n) := by
  unfold loc_in_bounds; infer_instance

end RefinedC.Iris
