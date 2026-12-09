import RefinedC.Iris.ScalarInit
import RefinedC.Iris.HeapAlloc
import RefinedC.Iris.RegionsPhysical

/-!
New generalization of the memory initializer. FOLLOWED: RefinedC 2e89846b,
caesium/ghost_state.v:58–149 (byte, bounds and freeable predicates) and
179–197 (fresh authorities), via the transcribed state_init.
Full map fragments are partitioned by the physical entry's uniqueness and
snapshot-exclusion proofs. Metadata and function fragments are persistent;
byte and liveness ownership are each consumed exactly once.
-/
namespace RefinedC.Iris
open RefinedC.Caesium _root_.Iris Iris.BI Iris.ProofMode Iris.Std

theorem map_to_list_resources {GF : BundledGFunctors} {K V : Type}
    [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K] [DecidableEq K]
    (m : gmap K V) (xs : List (K × V)) (Φ : K → V → IProp GF)
    (hlook : ∀ p ∈ xs, PartialMap.get? m p.1 = some p.2)
    (hdup : (xs.map Prod.fst).Nodup) :
    ([∗map] k ↦ v ∈ m, Φ k v) ⊢ [∗list] p ∈ xs, Φ p.1 p.2 := by
  induction xs generalizing m with
  | nil => simp only [BigSepL.bigSepL_nil.to_eq]; iintro _; itrivial
  | cons p ps ih =>
    have hp := hlook p (by simp)
    have hn := List.nodup_cons.mp hdup
    simp only [BigSepL.bigSepL_cons.to_eq]
    iintro H
    icases BigSepM.bigSepM_delete hp $$ H with ⟨Hp, H⟩
    iframe Hp
    iapply ih (PartialMap.delete m p.1) (fun q hq => ?_) hn.2 $$ H
    have hne : q.1 ≠ p.1 := by
      intro he
      apply hn.1
      exact List.mem_map.mpr ⟨q, hq, he⟩
    rw [LawfulPartialMap.get?_delete]
    simpa only [Ne.symm hne, ite_false] using hlook q (by simp [hq])

private theorem bigSepL_mapIdx {GF : BundledGFunctors} {A B : Type}
    (f : Nat → A → B) (Φ : B → IProp GF) (xs : List A) :
    ([∗list] y ∈ xs.mapIdx f, Φ y) = [∗list] i ↦ x ∈ xs, Φ (f i x) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mapIdx_cons, BigSepL.bigSepL_cons.to_eq, ih]

variable {GF : BundledGFunctors} [HeapG GF]

private theorem region_own (σ : state) (r : ByteRegion) (hv : r.valid σ) :
    MetaFragments (GF := GF) σ.st_heap.hs_allocs ⊢
    ([∗list] p ∈ r.entries, byte_at (HeapG.heap_name GF) p.1 p.2) -∗
    heap_mapsto r.base 1 r.bytes := by
  iintro #Hmeta Hbytes
  unfold heap_mapsto
  isplit
  · obtain ⟨id, al, hp, hal, hr, hs, he⟩ := hv.2.1
    unfold MetaFragments
    ihave Hm := BigSepM.bigSepM_lookup hal $$ Hmeta
    iapply alloc_meta_to_loc_in_bounds r.base id r.bytes.length al hp ⟨hs, he⟩ hr $$ Hm
  · unfold ByteRegion.entries
    rw [bigSepL_mapIdx]
    iapply BigSepL.bigSepL_impl $$ Hbytes
    iintro !> %i %b %_ H
    unfold heap_mapsto_mbyte heap_mapsto_mbyte_st byte_at
    iexists r.aid
    isplit
    · exact pure_intro hv.1
    · simp only [shift_loc, hv.1]
      iexact H


private theorem snapshot_partition (σ : state) (S : Snapshot) (hs : SnapshotHolds S σ) :
    MetaFragments (GF := GF) σ.st_heap.hs_allocs -∗ FunctionFragments σ.st_fntbl -∗
    AliveFragments σ.st_heap.hs_allocs -∗
    ([∗map] a ↦ hc ∈ σ.st_heap.hs_heap, byte_at (HeapG.heap_name GF) a hc) -∗
    SnapshotOwn S ∗
    ([∗map] id ↦ al ∈ PartialMap.filter (fun id _ => (PartialMap.get? S.allocs id).isNone) σ.st_heap.hs_allocs,
      alloc_alive id (.own 1) al.al_alive) ∗
    ([∗map] a ↦ hc ∈ PartialMap.filter (fun a _ => (PartialMap.get? S.bytes a).isNone) σ.st_heap.hs_heap,
      byte_at (HeapG.heap_name GF) a hc) := by
  iintro #Hmeta #Hfn Halive Hbytes
  unfold AliveFragments
  ihave ⟨Halive, Harest⟩ := extract_map σ.st_heap.hs_allocs S.allocs
    (fun id al => alloc_alive id (.own 1) al.al_alive)
    (fun id al => alloc_alive id (.own 1) al.al_alive)
    (fun id al h => ⟨al, hs.2.1 id al h, .rfl⟩) $$ Halive
  ihave ⟨Hbytes, Hbrest⟩ := extract_map σ.st_heap.hs_heap S.bytes
    (byte_at (HeapG.heap_name GF))
    (fun a ib => heap_mapsto_mbyte_st (RSt 0) (ProvAlloc (some ib.1), a) ib.1 1 ib.2)
    (fun a ib h => ⟨HeapCell ib.1 (RSt 0) ib.2, hs.1 a ib.1 ib.2 h, .rfl⟩) $$ Hbytes
  iframe Harest Hbrest
  unfold SnapshotOwn
  iframe Hbytes
  isplitl [Halive]
  · iapply BigSepM.bigSepM_impl $$ Halive
    iintro !> %id %al %h H
    iframe H
    unfold MetaFragments
    iapply BigSepM.bigSepM_lookup (hs.2.1 id al h) $$ Hmeta
  · unfold FunctionFragments
    iapply BigSepM.bigSepM_forall.mpr
    iintro %a %fn %h
    iapply BigSepM.bigSepM_lookup (hs.2.2 a fn h) $$ Hfn

private theorem regions_own (σ : state) (rs : List ByteRegion) (S : Snapshot)
    (hv : ∀ r ∈ rs, r.valid σ)
    (hn : ((rs.flatMap ByteRegion.entries).map Prod.fst).Nodup)
    (hd : ∀ p ∈ rs.flatMap ByteRegion.entries, S.bytes !! p.1 = none) :
    MetaFragments (GF := GF) σ.st_heap.hs_allocs -∗
    ([∗map] a ↦ hc ∈ PartialMap.filter (fun a _ => (PartialMap.get? S.bytes a).isNone) σ.st_heap.hs_heap,
      byte_at (HeapG.heap_name GF) a hc) -∗
    [∗list] r ∈ rs, heap_mapsto r.base 1 r.bytes := by
  iintro #Hmeta Hbytes
  have hlook : ∀ p ∈ rs.flatMap ByteRegion.entries,
      PartialMap.get? (PartialMap.filter (fun a _ => (PartialMap.get? S.bytes a).isNone) σ.st_heap.hs_heap) p.1 = some p.2 := by
    intro p hp
    obtain ⟨r, hr, hp'⟩ := List.mem_flatMap.mp hp
    have hb := (hv r hr).2.2 p hp'
    have hd' := hd p hp
    rw [LawfulPartialMap.get?_filter]
    change PartialMap.get? σ.st_heap.hs_heap p.1 = some p.2 at hb
    change PartialMap.get? S.bytes p.1 = none at hd'
    rw [hb, hd']; rfl
  ihave Hbytes := map_to_list_resources _ _ (byte_at (HeapG.heap_name GF)) hlook hn $$ Hbytes
  isimp only [BigSepL.bigSepL_flatMap] at Hbytes
  iapply BigSepL.bigSepL_impl $$ Hbytes
  iintro !> %i %r %hr H
  iapply region_own σ r (hv r (List.mem_iff_getElem?.mpr ⟨i, hr⟩)) $$ Hmeta H

private theorem slots_own (σ : state) (ss : List FreeSlot) (S : Snapshot)
    (hv : ∀ s ∈ ss, s.valid σ)
    (hn : ((ss.map FreeSlot.entry).map Prod.fst).Nodup)
    (hd : ∀ s ∈ ss, S.allocs !! s.aid = none) :
    MetaFragments (GF := GF) σ.st_heap.hs_allocs -∗
    ([∗map] id ↦ al ∈ PartialMap.filter (fun id _ => (PartialMap.get? S.allocs id).isNone) σ.st_heap.hs_allocs,
      alloc_alive id (.own 1) al.al_alive) -∗
    [∗list] s ∈ ss, freeable s.base s.size s.kind := by
  iintro #Hmeta Halive
  have hlook : ∀ p ∈ ss.map FreeSlot.entry,
      PartialMap.get? (PartialMap.filter (fun id _ => (PartialMap.get? S.allocs id).isNone) σ.st_heap.hs_allocs) p.1 = some p.2 := by
    intro p hp
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hp
    rw [LawfulPartialMap.get?_filter]
    have hb : PartialMap.get? σ.st_heap.hs_allocs s.aid = some s.entry.2 := (hv s hs).2
    have hd' : PartialMap.get? S.allocs s.aid = none := hd s hs
    change ((PartialMap.get? σ.st_heap.hs_allocs s.aid).bind fun v =>
      if (PartialMap.get? S.allocs s.aid).isNone then some v else none) = some s.entry.2
    rw [hb, hd']; rfl
  ihave Halive := map_to_list_resources _ _ (fun id al => alloc_alive id (.own 1) al.al_alive) hlook hn $$ Halive
  isimp only [BigSepL.bigSepL_map] at Halive
  iapply BigSepL.bigSepL_impl $$ Halive
  iintro !> %i %s %hs H
  have hs' := List.mem_iff_getElem?.mpr ⟨i, hs⟩
  isimp only [FreeSlot.entry] at H
  unfold freeable
  iexists s.aid
  iframe H
  isplit
  · exact pure_intro (hv s hs').1
  · unfold MetaFragments
    iapply BigSepM.bigSepM_lookup (hv s hs').2 $$ Hmeta

theorem regions_init_with_metadata {GF : BundledGFunctors} [HeapPreG GF]
    (σ : state) (rs : List ByteRegion) (ss : List FreeSlot) (S : Snapshot)
    (he : RegionsEntry σ rs ss S) :
    ⊢@{IProp GF} |==> ∃ G : HeapG GF,
      @state_ctx GF G σ ∗
      ([∗list] r ∈ rs, @heap_mapsto GF G r.base 1 r.bytes) ∗
      ([∗list] s ∈ ss, @freeable GF G s.base s.size s.kind) ∗
      @SnapshotOwn GF G S ∗ @FunctionFragments GF G σ.st_fntbl ∗
      @MetaFragments GF G σ.st_heap.hs_allocs := by
  obtain ⟨hinv, hsnap, hr, hs, hnr, hns, hdr, hds⟩ := he
  imod state_init σ hinv with ⟨%G, Hstate, Hbytes, #Hmeta, Halive, #Hfn⟩
  letI : HeapG GF := G
  letI : HeapPreG GF := G.toHeapPreG
  ihave ⟨Hsnap, Halive, Hbytes⟩ := snapshot_partition σ S hsnap $$ Hmeta Hfn Halive Hbytes
  ihave Hbytes := regions_own σ rs S hr hnr hdr $$ Hmeta Hbytes
  ihave Hslots := slots_own σ ss S hs hns hds $$ Hmeta Halive
  imodintro
  iexists G
  iframe Hstate Hbytes Hslots Hsnap Hfn Hmeta

/-- The original interface, obtained by discarding persistent metadata. -/
theorem regions_init {GF : BundledGFunctors} [HeapPreG GF]
    (σ : state) (rs : List ByteRegion) (ss : List FreeSlot) (S : Snapshot)
    (he : RegionsEntry σ rs ss S) :
    ⊢@{IProp GF} |==> ∃ G : HeapG GF,
      @state_ctx GF G σ ∗
      ([∗list] r ∈ rs, @heap_mapsto GF G r.base 1 r.bytes) ∗
      ([∗list] s ∈ ss, @freeable GF G s.base s.size s.kind) ∗
      @SnapshotOwn GF G S ∗ @FunctionFragments GF G σ.st_fntbl := by
  imod regions_init_with_metadata σ rs ss S he with ⟨%G, Hσ, Hr, Hs, HS, Hf, _⟩
  imodintro
  iexists G
  iframe Hσ Hr Hs HS Hf

end RefinedC.Iris
