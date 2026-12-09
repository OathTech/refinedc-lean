import RefinedC.Iris.Physical

/-!
New physical entry description for arbitrary disjoint byte ranges and freeable
slots. Byte and allocation identities are checked against the actual state;
byte addresses and slot identifiers are unique and excluded from the snapshot.
Bounds include empty regions. No ownership proposition occurs in this module.
-/
namespace RefinedC.Iris
open RefinedC.Caesium

structure ByteRegion where
  base : loc
  aid : alloc_id
  bytes : val

def ByteRegion.entries (r : ByteRegion) : List (addr × heap_cell) :=
  r.bytes.mapIdx (fun i b => (r.base.2 + (i : Int), HeapCell r.aid (RSt 0) b))

def ByteRegion.valid (r : ByteRegion) (σ : state) : Prop :=
  r.base.1 = ProvAlloc (some r.aid) ∧
  heap_state_loc_in_bounds r.base r.bytes.length σ.st_heap ∧
  ∀ p ∈ r.entries, σ.st_heap.hs_heap !! p.1 = some p.2

structure FreeSlot where
  base : loc
  aid : alloc_id
  size : Nat
  kind : alloc_kind

def FreeSlot.entry (s : FreeSlot) : alloc_id × allocation :=
  (s.aid, ⟨s.base.2, s.size, true, s.kind⟩)

def FreeSlot.valid (s : FreeSlot) (σ : state) : Prop :=
  s.base.1 = ProvAlloc (some s.aid) ∧ σ.st_heap.hs_allocs !! s.aid = some s.entry.2

def RegionsEntry (σ : state) (rs : List ByteRegion) (ss : List FreeSlot) (S : Snapshot) : Prop :=
  heap_state_invariant σ.st_heap ∧ SnapshotHolds S σ ∧
  (∀ r ∈ rs, r.valid σ) ∧ (∀ s ∈ ss, s.valid σ) ∧
  ((rs.flatMap ByteRegion.entries).map Prod.fst).Nodup ∧
  ((ss.map FreeSlot.entry).map Prod.fst).Nodup ∧
  (∀ p ∈ rs.flatMap ByteRegion.entries, S.bytes !! p.1 = none) ∧
  (∀ s ∈ ss, S.allocs !! s.aid = none)

end RefinedC.Iris
