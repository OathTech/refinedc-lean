import RefinedC.Iris.GhostState

/-! FOLLOWED: RefinedC 2e89846b, caesium/ghost_state.v:244–251,
294–303, 336–342 (BSD, docs/licenses/RefinedC-BSD.txt). These are the three separate
ghost-map lookup lemmas, with Coq's curried separating implications. -/

namespace RefinedC.Iris
open RefinedC.Caesium _root_.Iris Iris.BI Iris.ProofMode

section
variable {GF : BundledGFunctors} [HeapG GF]

theorem fntbl_entry_lookup (t : gmap addr function) (f : loc) (fn : function) :
    ⊢@{IProp GF} fntbl_ctx t -∗ fntbl_entry f fn -∗
      ⌜∃ a, f = fn_loc a ∧ t !! a = some fn⌝ := by
  unfold fntbl_ctx fntbl_entry
  iintro Hctx ⟨%a, %hf, Hentry⟩
  ihave %ht := ghost_map_lookup $$ Hctx Hentry
  ipureintro
  exact ⟨a, hf, ht⟩

theorem alloc_meta_lookup (am : allocs) (id : alloc_id) (al : allocation) :
    ⊢@{IProp GF} alloc_meta_ctx am -∗ alloc_meta id al -∗
      ⌜∃ al', am !! id = some al' ∧ alloc_same_range al al' ∧ al.al_kind = al'.al_kind⌝ := by
  unfold alloc_meta_ctx alloc_meta
  iintro Hctx Hentry
  ihave %ht := ghost_map_lookup $$ Hctx Hentry
  ipureintro
  rw [to_alloc_meta_map, Iris.Std.LawfulPartialMap.get?_map] at ht
  obtain ⟨al', hlookup, heq⟩ := Option.map_eq_some_iff.mp ht
  have heq' := Prod.mk.inj heq
  have hrange := Prod.mk.inj heq'.1
  exact ⟨al', hlookup, ⟨hrange.1.symm, hrange.2.symm⟩, heq'.2.symm⟩

theorem alloc_alive_lookup (am : allocs) (id : alloc_id) (q : DFrac) (a : Bool) :
    ⊢@{IProp GF} alloc_alive_ctx am -∗ alloc_alive id q a -∗
      ⌜∃ al, am !! id = some al ∧ al.al_alive = a⌝ := by
  unfold alloc_alive_ctx alloc_alive
  iintro Hctx Hentry
  ihave %ht := ghost_map_lookup $$ Hctx Hentry
  ipureintro
  rw [to_alloc_alive_map, Iris.Std.LawfulPartialMap.get?_map] at ht
  exact Option.map_eq_some_iff.mp ht

end
end RefinedC.Iris
