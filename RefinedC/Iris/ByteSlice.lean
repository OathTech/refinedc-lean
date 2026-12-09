import RefinedC.Iris.ByteInit
import RefinedC.Iris.Physical
import RefinedC.Iris.MapResources

/-! New initializer factor for the scalar-and-snapshot footprint (`Physical.lean`). It partitions full byte
ownership into the scalar's list and the disjoint snapshot's finite map. The
byte predicate is RefinedC ghost_state.v:136–138, not a replacement heap algebra.
-/

namespace RefinedC.Iris
open RefinedC.Caesium _root_.Iris Iris.BI Iris.ProofMode Iris.Std

def byte_at {GF : BundledGFunctors} [ByteHeapG GF] (γ : GName) (a : addr) (hc : heap_cell) : IProp GF :=
  byte_mapsto_st γ hc.hc_lock_state (ProvAlloc (some hc.hc_alloc_id), a) hc.hc_alloc_id 1 hc.hc_value

theorem byte_slice {GF : BundledGFunctors} [ByteHeapG GF]
    (γ : GName) (σ : state) (g : loc) (id : alloc_id) (al : allocation) (bs : val) (S : Snapshot)
    (hprov : g.1 = ProvAlloc (some id)) (hal : σ.st_heap.hs_allocs !! id = some al)
    (hstart : al.al_start ≤ g.2) (hend : g.2 + (bs.length : Int) ≤ al_end al)
    (hbytes : ∀ (i : Nat) b, bs[i]? = some b →
      σ.st_heap.hs_heap !! (g.2 + (i : Int)) = some (HeapCell id (RSt 0) b))
    (hsnap : SnapshotHolds S σ) (hadm : SnapshotAdmissible S σ g) :
    ([∗map] a ↦ hc ∈ σ.st_heap.hs_heap, byte_at (GF := GF) γ a hc) ⊢
      ([∗list] i ↦ b ∈ bs, byte_mapsto_st γ (RSt 0) (g +ₗ (i : Int)) id 1 b) ∗
      [∗map] a ↦ ib ∈ S.bytes,
        byte_mapsto_st γ (RSt 0) (ProvAlloc (some ib.1), a) ib.1 1 ib.2 := by
  let cells : gmap addr mbyte := FiniteMap.map_seqZ g.2 bs
  let scalar : addr → mbyte → IProp GF := fun a b => byte_mapsto_st γ (RSt 0) (g.1, a) id 1 b
  have hscalar : ∀ a b, PartialMap.get? cells a = some b →
      ∃ hc, PartialMap.get? σ.st_heap.hs_heap a = some hc ∧ (byte_at γ a hc ⊢ scalar a b) := by
    intro a b hb
    obtain ⟨i, hi, rfl⟩ := (map_seqZ_lookup_iff g.2 a bs b).mp hb
    exact ⟨HeapCell id (RSt 0) b, hbytes i b hi, .rfl⟩
  iintro Hbytes
  ihave ⟨Hscalar, Hrest⟩ := extract_map σ.st_heap.hs_heap cells (byte_at γ) scalar hscalar $$ Hbytes
  isplitl [Hscalar]
  · simp only [shift_loc]
    iapply (BigSepM.bigSepM_map_seqZ (M' := gmap addr) (Φ := scalar) (start := g.2) (l := bs)).mp
    iexact Hscalar
  · let rest := PartialMap.filter (fun a _ => (PartialMap.get? cells a).isNone) σ.st_heap.hs_heap
    have hrest : ∀ a ib, PartialMap.get? S.bytes a = some ib →
        ∃ hc, PartialMap.get? rest a = some hc ∧
          (byte_at (GF := GF) γ a hc ⊢ byte_mapsto_st γ (RSt 0) (ProvAlloc (some ib.1), a) ib.1 1 ib.2) := by
      intro a ib hb
      refine ⟨HeapCell ib.1 (RSt 0) ib.2, ?_, .rfl⟩
      have hnone : PartialMap.get? cells a = none := by
        cases hc : PartialMap.get? cells a with
        | none => rfl
        | some b =>
          obtain ⟨i, hi, ha⟩ := (map_seqZ_lookup_iff g.2 a bs b).mp hc
          exact False.elim ((snapshot_byte_ne_scalar S σ g id al bs.length hprov hal hstart hend
            hadm a ib.1 ib.2 hb i (List.getElem?_eq_some_iff.mp hi).1) ha)
      have hh : PartialMap.get? σ.st_heap.hs_heap a = some (HeapCell ib.1 (RSt 0) ib.2) :=
        hsnap.1 a ib.1 ib.2 hb
      rw [LawfulPartialMap.get?_filter, hh, hnone]
      rfl
    ihave ⟨Hsnap, _⟩ := extract_map rest S.bytes (byte_at γ)
      (fun a ib => byte_mapsto_st γ (RSt 0) (ProvAlloc (some ib.1), a) ib.1 1 ib.2) hrest $$ Hrest
    iexact Hsnap

end RefinedC.Iris
