import RefinedC.Caesium.lang

/-!
The physical scalar and
snapshot contract. These predicates mention only the port's records.
The physical heap invariant is RefinedC caesium/heap.v's, already transcribed
by RefinedC.Caesium.heap; no ghost ownership or initializer premise is built into them.
-/

namespace RefinedC.Iris
open RefinedC.Caesium

def PhysicalInt (σ : state) (g : loc) (n : Int) : Prop :=
  ∃ id al bs,
    g.1 = ProvAlloc (some id) ∧ σ.st_heap.hs_allocs !! id = some al ∧
    al.al_alive = true ∧ allocation_in_range al ∧
    al.al_start ≤ g.2 ∧ g.2 + (bytes_per_int i32 : Int) ≤ al_end al ∧
    has_layout_loc g (it_layout i32) ∧ bs.length = bytes_per_int i32 ∧
    val_to_Z bs i32 = some n ∧
    ∀ (i : Nat) b, bs[i]? = some b →
      σ.st_heap.hs_heap !! (g.2 + (i : Int)) = some (HeapCell id (RSt 0) b)

structure Snapshot where
  bytes : gmap addr (alloc_id × mbyte)
  allocs : gmap alloc_id allocation
  funcs : gmap addr function

def SnapshotHolds (S : Snapshot) (σ : state) : Prop :=
  (∀ (a : addr) (id : alloc_id) (b : mbyte), S.bytes !! a = some (id, b) →
    σ.st_heap.hs_heap !! a = some (HeapCell id (RSt 0) b)) ∧
  (∀ (id : alloc_id) (al : allocation), S.allocs !! id = some al → σ.st_heap.hs_allocs !! id = some al) ∧
  (∀ (a : addr) (fn : function), S.funcs !! a = some fn → σ.st_fntbl !! a = some fn)

def SnapshotEq (S : Snapshot) (σ₀ σ : state) : Prop :=
  SnapshotHolds S σ₀ ∧ SnapshotHolds S σ

/-- The selected frame contains live allocations and unlocked bytes in those
allocations; its allocations are disjoint from the scalar allocation. The
no-slot scalar has no callee-slot allocation to exclude. -/
def SnapshotAdmissible (S : Snapshot) (σ : state) (g : loc) : Prop :=
  (∀ (a : addr) (id : alloc_id) (b : mbyte), S.bytes !! a = some (id, b) →
    ∃ al, S.allocs !! id = some al ∧ a ∈ al) ∧
  (∀ (id : alloc_id) (al : allocation), S.allocs !! id = some al → al.al_alive = true ∧
    ∀ (gid : alloc_id) (ga : allocation), g.1 = ProvAlloc (some gid) → σ.st_heap.hs_allocs !! gid = some ga → al ## ga)

/-- The memory part of the no-slot ScalarEntry. Function installation
is supplied separately to the initializer; typing is not assumed here. -/
def ScalarMemoryEntry (σ : state) (g : loc) (n : Int) (S : Snapshot) : Prop :=
  heap_state_invariant σ.st_heap ∧ n ∈ i32 ∧ PhysicalInt σ g n ∧
  SnapshotHolds S σ ∧ SnapshotAdmissible S σ g

theorem snapshot_byte_ne_scalar (S : Snapshot) (σ : state) (g : loc)
    (id : alloc_id) (al : allocation) (len : Nat)
    (hprov : g.1 = ProvAlloc (some id)) (hal : σ.st_heap.hs_allocs !! id = some al)
    (hstart : al.al_start ≤ g.2) (hend : g.2 + (len : Int) ≤ al_end al)
    (hadm : SnapshotAdmissible S σ g)
    (a : addr) (sid : alloc_id) (b : mbyte) (hb : S.bytes !! a = some (sid, b))
    (i : Nat) (hi : i < len) : a ≠ g.2 + (i : Int) := by
  obtain ⟨sal, hsal, hmem⟩ := hadm.1 a sid b hb
  have hdisj := (hadm.2 sid sal hsal).2 id al hprov hal
  intro ha
  apply hdisj a hmem
  change al.al_start ≤ a ∧ a < al_end al
  rw [ha]
  constructor
  · omega
  · have hi' : (i : Int) < (len : Int) := by omega
    exact Int.lt_of_lt_of_le (Int.add_lt_add_left hi' g.2) hend

end RefinedC.Iris
