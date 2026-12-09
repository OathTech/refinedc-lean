import RefinedC.Iris.StateInit
import RefinedC.Iris.ScalarResources

/-!
FOLLOWED: RefinedC 2e89846b, caesium/ghost_state.v:58–149 and
typing/int.v:10–14 (BSD). New assembly of the scalar and selected
disjoint snapshot from arbitrary physical entry, using state_init's fresh
authorities. The function fragment comes from the actual physical table.
-/

namespace RefinedC.Iris
open RefinedC.Caesium _root_.Iris Iris.BI Iris.ProofMode Iris.Std

section
variable {GF : BundledGFunctors} [HeapG GF]

theorem int_own_from_bytes (g : loc) (n : Int) (id : alloc_id) (al : allocation) (bs : val)
    (hp : g.1 = ProvAlloc (some id)) (hs : al.al_start ≤ g.2)
    (he : g.2 + (bs.length : Int) ≤ al_end al) (hr : allocation_in_range al)
    (hd : val_to_Z bs i32 = some n) (ha : has_layout_loc g (it_layout i32)) :
    ⊢@{IProp GF} alloc_meta id al -∗
      ([∗list] i ↦ b ∈ bs, byte_mapsto_st (HeapG.heap_name GF) (RSt 0) (g +ₗ (i : Int)) id 1 b) -∗
      IntOwn g n := by
  iintro Hmeta Hbytes
  unfold IntOwn heap_mapsto loc_in_bounds
  iexists bs
  iframe %hd %ha
  isplitl [Hmeta]
  · iexists id, al
    iframe Hmeta
    iframe %hp %hs %he %hr
  · iapply BigSepL.bigSepL_impl $$ Hbytes
    iintro !> %i %b %_ H
    unfold heap_mapsto_mbyte heap_mapsto_mbyte_st
    iexists id
    iframe H
    ipureintro
    exact hp

theorem snapshot_own_from_fragments (σ : state) (S : Snapshot) (hs : SnapshotHolds S σ) :
    ⊢@{IProp GF} MetaFragments σ.st_heap.hs_allocs -∗
      FunctionFragments σ.st_fntbl -∗ AliveFragments σ.st_heap.hs_allocs -∗
      ([∗map] a ↦ ib ∈ S.bytes,
        byte_mapsto_st (HeapG.heap_name GF) (RSt 0) (ProvAlloc (some ib.1), a) ib.1 1 ib.2) -∗
      SnapshotOwn S := by
  iintro #Hmeta #Hfn Halive Hbytes
  unfold SnapshotOwn heap_mapsto_mbyte_st
  iframe Hbytes
  isplitl [Halive]
  · have hsub : ∀ id al, PartialMap.get? S.allocs id = some al →
        ∃ al', PartialMap.get? σ.st_heap.hs_allocs id = some al' ∧
          (alloc_alive (GF := GF) id (.own 1) al'.al_alive ⊢ alloc_alive id (.own 1) al.al_alive) :=
      fun id al h => ⟨al, hs.2.1 id al h, .rfl⟩
    unfold AliveFragments
    ihave ⟨Hs, _⟩ := extract_map σ.st_heap.hs_allocs S.allocs
      (fun id al => alloc_alive id (.own 1) al.al_alive)
      (fun id al => alloc_alive id (.own 1) al.al_alive) hsub $$ Halive
    iapply BigSepM.bigSepM_impl $$ Hs
    iintro !> %id %al %h H
    iframe H
    unfold MetaFragments
    iapply BigSepM.bigSepM_lookup (hs.2.1 id al h) $$ Hmeta
  · unfold FunctionFragments
    iapply BigSepM.bigSepM_forall.mpr
    iintro %a %fn %h
    iapply BigSepM.bigSepM_lookup (hs.2.2 a fn h) $$ Hfn

end

theorem scalar_init {GF : BundledGFunctors} [HeapPreG GF]
    (σ : state) (g : loc) (n : Int) (S : Snapshot) (f : loc) (fn : function)
    (hentry : ScalarMemoryEntry σ g n S)
    (hfn : ∃ a, f = fn_loc a ∧ σ.st_fntbl !! a = some fn) :
    ⊢@{IProp GF} |==> ∃ G : HeapG GF,
      @state_ctx GF G σ ∗ @IntOwn GF G g n ∗ @SnapshotOwn GF G S ∗ @fntbl_entry GF G f fn := by
  obtain ⟨hinv, _, ⟨id, al, bs, hp, hal, _, hr, hs, he, ha, hlen, hd, hb⟩, hsnap, hadm⟩ := hentry
  have he' : g.2 + (bs.length : Int) ≤ al_end al := by simpa only [hlen] using he
  imod state_init σ hinv with ⟨%G, Hstate, Hbytes, #Hmeta, Halive, #Hfn⟩
  letI : HeapG GF := G
  letI : HeapPreG GF := G.toHeapPreG
  ihave ⟨Hscalar, Hsnap⟩ := byte_slice (HeapG.heap_name GF) σ g id al bs S hp hal hs he' hb hsnap hadm $$ Hbytes
  imodintro
  iexists G
  iframe Hstate
  isplitl [Hscalar]
  · unfold MetaFragments
    ihave Hbound := BigSepM.bigSepM_lookup hal $$ Hmeta
    iapply int_own_from_bytes g n id al bs hp hs he' hr hd ha $$ Hbound Hscalar
  isplitl [Halive Hsnap]
  · iapply snapshot_own_from_fragments σ S hsnap $$ Hmeta Hfn Halive Hsnap
  · obtain ⟨a, rfl, ht⟩ := hfn
    unfold FunctionFragments
    iapply BigSepM.bigSepM_lookup ht $$ Hfn

end RefinedC.Iris
