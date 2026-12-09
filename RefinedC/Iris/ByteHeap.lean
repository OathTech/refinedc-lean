import RefinedC.Iris.Maps
import Iris.Algebra.Auth
import Iris.Algebra.Csum
import Iris.Algebra.Excl
import Iris.Algebra.Heap
import Iris.Algebra.Numbers
import Iris.Instances.IProp

/-!
FOLLOWED: RefinedC 2e89846b, theories/caesium/ghost_state.v:13–40,
136–138, 177–178, 618–631 (BSD, docs/licenses/RefinedC-BSD.txt).
This is the byte-authority slice of heapG, including the actual fractional
lock-state algebra. GhostState adds metadata, liveness and function-table ownership.

DESIGN SOURCE CONSULTED: cerberus-sl spike/T3-levelC@057038c2,
CerberusIris/CerberusIris/HeapReadout.lean, conc_cell_readout. Only the design
pattern (authority and fragment give a fact about the same physical heap) is
followed; its Cerberus heap and proofs are not imported or copied.
-/

namespace RefinedC.Iris
open RefinedC.Caesium _root_.Iris Iris.Algebra Iris.CMRA Iris.BI Iris.ProofMode

/- RefinedC's natR: additive naturals with constant zero core. Instances are
scoped to this port so other choices of algebra on Nat remain available. -/
scoped instance : COFE Nat := COFE.ofDiscrete _
scoped instance : OFE.Discrete Nat := ⟨fun h => h⟩
scoped instance : CMRA Nat := CommMonoidLike.instCMRA
scoped instance : ORA.Discrete Nat := CommMonoidLike.instDiscrete
scoped instance : UCMRA Nat := CommMonoidLike.instUCMRA

abbrev LockStateR := Csum (Excl Unit) Nat
abbrev HeapCellR := (Qp × LockStateR) × Agree (DiscreteO (alloc_id × mbyte))
abbrev HeapUR := gmap addr HeapCellR

def to_lock_stateR : lock_state → LockStateR
  | WSt => .inl (.excl ())
  | RSt n => .inr n

def to_heap_cellR (hc : heap_cell) : HeapCellR :=
  ((1, to_lock_stateR hc.hc_lock_state), toAgree ⟨(hc.hc_alloc_id, hc.hc_value)⟩)

def to_heapUR (h : heap) : HeapUR := Iris.Std.PartialMap.map to_heap_cellR h

theorem to_lock_stateR_injective : Function.Injective to_lock_stateR := by
  intro x y h
  cases x <;> cases y <;> simp_all [to_lock_stateR]

theorem to_heap_cellR_injective : Function.Injective to_heap_cellR := by
  intro x y h
  have hl := to_lock_stateR_injective (congrArg (fun c : HeapCellR => c.1.2) h)
  have hv := Agree.toAgree_inj (congrArg (fun c : HeapCellR => c.2) h)
  cases x; cases y
  cases hl
  cases hv
  rfl

/-- The byte component of RefinedC's heapG; no other ghost resource is assumed. -/
class ByteHeapG (GF : BundledGFunctors) where
  heapElem : ElemG GF (constOF (Auth HeapUR))

attribute [reducible, instance] ByteHeapG.heapElem

def byte_ctx {GF : BundledGFunctors} [ByteHeapG GF] (γ : GName) (h : heap) : IProp GF :=
  iOwn (E := ByteHeapG.heapElem) γ (Auth.auth (.own 1) (to_heapUR h))

def byte_mapsto_st {GF : BundledGFunctors} [ByteHeapG GF]
    (γ : GName) (st : lock_state) (l : loc) (id : alloc_id) (q : Qp) (b : mbyte) : IProp GF :=
  iOwn (E := ByteHeapG.heapElem) γ
    (Auth.frag (Iris.Std.PartialMap.singleton l.2 ((q, to_lock_stateR st), toAgree ⟨(id, b)⟩)))

/-- Pure algebra step of RefinedC's full-byte readout. -/
theorem heap_byte_lookup (h : heap) (l : loc) (id : alloc_id) (st : lock_state) (b : mbyte)
    (valid : ✓ ((Auth.auth (.own 1) (to_heapUR h) : Auth HeapUR) •
      Auth.frag (Iris.Std.PartialMap.singleton l.2 (to_heap_cellR (HeapCell id st b))))) :
    RefinedC.Caesium.Lookup.lookup l.2 h = some (HeapCell id st b) := by
  obtain ⟨hincl, hvalid⟩ := Auth.auth_both_valid_discrete.mp valid
  have hlookup := (Heap.exclusive_singleton_inc_iff
    (by dsimp only [to_heap_cellR]; infer_instance) hvalid).mp hincl
  rw [to_heapUR, Iris.Std.LawfulPartialMap.get?_map] at hlookup
  cases hx : Iris.Std.PartialMap.get? h l.2 with
  | none => simp only [hx, Option.map_none] at hlookup; cases hlookup
  | some hc =>
    have heq : to_heap_cellR hc = to_heap_cellR (HeapCell id st b) := by
      simpa only [hx, Option.map_some, Option.some.injEq] using hlookup
    rw [to_heap_cellR_injective heq] at hx
    exact hx

end RefinedC.Iris
