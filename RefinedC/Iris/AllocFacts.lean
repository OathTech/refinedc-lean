import RefinedC.Iris.GhostFacts
import RefinedC.Iris.GhostLookup
import RefinedC.Caesium.LeanSupport.LithiumInstances

/-!
FOLLOWED: RefinedC 2e89846b, caesium/ghost_state.v:102–114,165–173,
259–354 (BSD). Metadata agreement, fresh allocation and liveness updates
retain the Coq statements. Map equations bridge the port's insert to the
candidate's PartialMap insert; no dependency code is changed.
-/

namespace RefinedC.Iris
open RefinedC.Caesium _root_.Iris Iris.BI Iris.ProofMode Iris.Std

private theorem map_insert_bridge {V W : Type} (f : V → W)
    (m : gmap alloc_id V) (id : alloc_id) (v : V) :
    Iris.Std.PartialMap.map f (<[id := v]> m) =
      PartialMap.insert (Iris.Std.PartialMap.map f m) id (f v) := by
  apply Std.ExtTreeMap.ext_getElem?
  intro k
  change PartialMap.get? (Iris.Std.PartialMap.map f (<[id := v]> m)) k = _
  rw [LawfulPartialMap.get?_map]
  change Option.map f ((m.insert id v)[k]?) =
    PartialMap.get? (PartialMap.insert (Iris.Std.PartialMap.map f m) id (f v)) k
  rw [LawfulPartialMap.get?_insert]
  simp only [Std.ExtTreeMap.getElem?_insert]
  by_cases h : id = k
  · subst k; simp
  · simp only [Std.LawfulEqCmp.compare_eq_iff_eq, h, ↓reduceIte, LawfulPartialMap.get?_map]
    rfl

theorem to_alloc_meta_map_insert (am : allocs) (id : alloc_id) (al : allocation) :
    to_alloc_meta_map (<[id := al]> am) =
      PartialMap.insert (to_alloc_meta_map am) id (to_alloc_metaR al) :=
  map_insert_bridge _ _ _ _

theorem to_alloc_alive_map_insert (am : allocs) (id : alloc_id) (al : allocation) :
    to_alloc_alive_map (<[id := al]> am) =
      PartialMap.insert (to_alloc_alive_map am) id al.al_alive :=
  map_insert_bridge _ _ _ _

variable {GF : BundledGFunctors} [HeapG GF]

def alloc_global (l : loc) : IProp GF := iprop%
  ∃ id, ⌜l.1 = ProvAlloc (some id)⌝ ∗ alloc_alive id .discard true

@[li_instance] instance (priority := 1001 - 0) alloc_global_tl (l : loc) : Timeless (alloc_global (GF := GF) l) := by
  unfold alloc_global; infer_instance

@[li_instance] instance (priority := 1001 - 0) alloc_global_pers (l : loc) : Persistent (alloc_global (GF := GF) l) := by
  unfold alloc_global alloc_alive; infer_instance

def freeable (l : loc) (n : Nat) (k : alloc_kind) : IProp GF := iprop%
  ∃ id, ⌜l.1 = ProvAlloc (some id)⌝ ∗
    alloc_meta id ⟨l.2, n, true, k⟩ ∗ alloc_alive id (.own 1) true

theorem alloc_meta_mono (id : alloc_id) (a1 a2 : allocation)
    (hr : alloc_same_range a1 a2) (hk : a1.al_kind = a2.al_kind) :
    alloc_meta (GF := GF) id a1 ⊢ alloc_meta id a2 := by
  have h : to_alloc_metaR a1 = to_alloc_metaR a2 := by
    rcases hr with ⟨hs, hn⟩
    simp only [to_alloc_metaR, hs, hn, hk]
  unfold alloc_meta
  rw [h]

theorem alloc_meta_agree (id : alloc_id) (a1 a2 : allocation) :
    ⊢@{IProp GF} alloc_meta id a1 -∗ alloc_meta id a2 -∗ ⌜alloc_same_range a1 a2⌝ := by
  unfold alloc_meta
  iintro H1 H2
  ihave %h := ghost_map_elem_agree $$ [$H1 $H2]
  ipureintro
  have hp := Prod.mk.inj (Prod.mk.inj h).1
  exact hp

theorem alloc_meta_alloc (am : allocs) (id : alloc_id) (al : allocation)
    (hfresh : am !! id = none) :
    ⊢@{IProp GF} alloc_meta_ctx am ==∗
      alloc_meta_ctx (<[id := al]> am) ∗ alloc_meta id al := by
  unfold alloc_meta_ctx alloc_meta
  rw [to_alloc_meta_map_insert]
  apply ghost_map_insert_persist
  change PartialMap.get? (Iris.Std.PartialMap.map to_alloc_metaR am) id = none
  rw [LawfulPartialMap.get?_map]
  change Option.map to_alloc_metaR (am !! id) = none
  rw [hfresh]; rfl

theorem alloc_meta_to_loc_in_bounds (l : loc) (id : alloc_id) (n : Nat) (al : allocation)
    (hp : l.1 = ProvAlloc (some id))
    (hb : al.al_start ≤ l.2 ∧ l.2 + (n : Int) ≤ al_end al)
    (hr : allocation_in_range al) :
    alloc_meta (GF := GF) id al ⊢ loc_in_bounds l n := by
  unfold loc_in_bounds
  iintro H
  iexists id, al
  have hs := hb.1
  have he := hb.2
  iframe H %hp %hs %he %hr

theorem alloc_meta_ctx_same_range (am : allocs) (id : alloc_id) (a1 a2 : allocation)
    (hl : am !! id = some a1) (hr : alloc_same_range a1 a2)
    (hk : a1.al_kind = a2.al_kind) :
    alloc_meta_ctx (GF := GF) am = alloc_meta_ctx (<[id := a2]> am) := by
  have hm : to_alloc_meta_map am = to_alloc_meta_map (<[id := a2]> am) := by
    rw [to_alloc_meta_map_insert]
    apply Std.ExtTreeMap.ext_getElem?
    intro k
    change PartialMap.get? (to_alloc_meta_map am) k =
      PartialMap.get? (PartialMap.insert (to_alloc_meta_map am) id (to_alloc_metaR a2)) k
    rw [LawfulPartialMap.get?_insert]
    by_cases h : id = k
    · subst k
      simp only [↓reduceIte, to_alloc_meta_map, LawfulPartialMap.get?_map]
      change Option.map to_alloc_metaR (am !! id) = some (to_alloc_metaR a2)
      rw [hl]
      rcases hr with ⟨hs, hn⟩
      simp only [Option.map_some, to_alloc_metaR, hs, hn, hk]
    · simp only [h, ↓reduceIte]
  unfold alloc_meta_ctx
  rw [hm]

theorem alloc_meta_ctx_killed (am : allocs) (id : alloc_id) (al : allocation)
    (hl : am !! id = some al) :
    alloc_meta_ctx (GF := GF) am = alloc_meta_ctx (<[id := killed al]> am) :=
  alloc_meta_ctx_same_range am id al (killed al) hl ⟨rfl, rfl⟩ rfl

theorem alloc_alive_alloc (am : allocs) (id : alloc_id) (al : allocation)
    (hfresh : am !! id = none) :
    ⊢@{IProp GF} alloc_alive_ctx am ==∗
      alloc_alive_ctx (<[id := al]> am) ∗ alloc_alive id (.own 1) al.al_alive := by
  unfold alloc_alive_ctx alloc_alive
  rw [to_alloc_alive_map_insert]
  apply ghost_map_insert
  change PartialMap.get? (Iris.Std.PartialMap.map al_alive am) id = none
  rw [LawfulPartialMap.get?_map]
  change Option.map al_alive (am !! id) = none
  rw [hfresh]; rfl

theorem alloc_alive_kill (am : allocs) (id : alloc_id) (al : allocation) (a : Bool) :
    ⊢@{IProp GF} alloc_alive_ctx am -∗ alloc_alive id (.own 1) a ==∗
      alloc_alive_ctx (<[id := killed al]> am) ∗ alloc_alive id (.own 1) false := by
  unfold alloc_alive_ctx alloc_alive
  rw [to_alloc_alive_map_insert]
  exact ghost_map_update false

end RefinedC.Iris
