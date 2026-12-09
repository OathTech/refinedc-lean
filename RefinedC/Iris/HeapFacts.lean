import RefinedC.Iris.BoundsFacts
import RefinedC.Caesium.LeanSupport.LithiumInstances

/-!
FOLLOWED: RefinedC 2e89846b, caesium/ghost_state.v:212–213,440–543 (BSD).
Fractional byte ownership and list splitting use the original byte/lock algebra.
The provenance witness must agree before fractional fragments can be combined.
-/

namespace RefinedC.Iris
open scoped RefinedC.Iris
open RefinedC.Caesium _root_.Iris Iris.Algebra Iris.CMRA Iris.BI Iris.ProofMode
variable {GF : BundledGFunctors} [HeapG GF]

def heap_mapsto_layout (l : loc) (q : Qp) (ly : layout) : IProp GF := iprop%
  ∃ v, ⌜has_layout_val v ly⌝ ∗ ⌜has_layout_loc l ly⌝ ∗ heap_mapsto l q v

instance heap_mapsto_mbyte_st_timeless (st : lock_state) (l : loc) (id : alloc_id)
    (q : Qp) (b : mbyte) : Timeless (heap_mapsto_mbyte_st (GF := GF) st l id q b) := by
  unfold heap_mapsto_mbyte_st byte_mapsto_st
  infer_instance

@[li_instance] instance (priority := 1001 - 0) heap_mapsto_mbyte_tl (l : loc) (q : Qp) (b : mbyte) :
    Timeless (heap_mapsto_mbyte (GF := GF) l q b) := by
  unfold heap_mapsto_mbyte
  infer_instance

private theorem read_byte_split (l : loc) (id : alloc_id) (b : mbyte) (p q : Qp) :
    heap_mapsto_mbyte_st (GF := GF) (RSt 0) l id (p + q) b ⊣⊢
      heap_mapsto_mbyte_st (RSt 0) l id p b ∗ heap_mapsto_mbyte_st (RSt 0) l id q b := by
  unfold heap_mapsto_mbyte_st byte_mapsto_st
  rw [← iOwn_op.to_eq, ← Auth.frag_op, Heap.singleton_op_singleton]
  have h : (((p, to_lock_stateR (RSt 0)), toAgree (⟨(id, b)⟩ : DiscreteO (alloc_id × mbyte))) : HeapCellR) •
      (((q, to_lock_stateR (RSt 0)), toAgree (⟨(id, b)⟩ : DiscreteO (alloc_id × mbyte))) : HeapCellR) =
      (((p + q, to_lock_stateR (RSt 0)), toAgree (⟨(id, b)⟩ : DiscreteO (alloc_id × mbyte))) : HeapCellR) := by
    change ((p + q, Csum.inr ((0 : Nat) + 0)),
      toAgree (⟨(id, b)⟩ : DiscreteO (alloc_id × mbyte)) • toAgree (⟨(id, b)⟩ : DiscreteO (alloc_id × mbyte))) = _
    rw [Agree.idemp]
    rfl
  rw [h]
  exact .rfl

@[li_instance] instance (priority := 1001 - 0) heap_mapsto_mbyte_frac (l : loc) (b : mbyte) :
    Fractional (fun q => heap_mapsto_mbyte (GF := GF) l q b) where
  fractional p q := by
    unfold heap_mapsto_mbyte
    constructor
    · iintro ⟨%id, %hp, H⟩
      rw [(read_byte_split l id b p q).to_eq]
      icases H with ⟨H1, H2⟩
      isplitl [H1]
      · iexists id; iframe H1 %hp
      · iexists id; iframe H2 %hp
    · iintro ⟨⟨%id, %hp, H1⟩, ⟨%id2, %hp2, H2⟩⟩
      have hi : id2 = id := by
        rw [hp] at hp2
        exact (Option.some.inj (prov.ProvAlloc.inj hp2)).symm
      subst id2
      iexists id
      iframe %hp
      rw [(read_byte_split l id b p q).to_eq]
      iframe

@[li_instance] instance (priority := 1001 - 0) heap_mapsto_mbyte_as_fractional (l : loc) (q : Qp) (b : mbyte) :
    AsFractional (heap_mapsto_mbyte (GF := GF) l q b) .in
      (fun q => heap_mapsto_mbyte l q b) .in q where
  as_fractional := .rfl
  as_fractional_fractional := inferInstance

@[li_instance] instance (priority := 1001 - 0) heap_mapsto_timeless (l : loc) (q : Qp) (v : val) :
    Timeless (heap_mapsto (GF := GF) l q v) := by
  unfold heap_mapsto; infer_instance

@[li_instance] instance (priority := 1001 - 0) heap_mapsto_fractional (l : loc) (v : val) :
    Fractional (fun q => heap_mapsto (GF := GF) l q v) := by
  unfold heap_mapsto; infer_instance

@[li_instance] instance (priority := 1001 - 0) heap_mapsto_as_fractional (l : loc) (q : Qp) (v : val) :
    AsFractional (heap_mapsto (GF := GF) l q v) .in
      (fun q => heap_mapsto l q v) .in q where
  as_fractional := .rfl
  as_fractional_fractional := inferInstance

theorem heap_mapsto_loc_in_bounds (l : loc) (q : Qp) (v : val) :
    heap_mapsto (GF := GF) l q v ⊢ loc_in_bounds l v.length := by
  unfold heap_mapsto
  iintro ⟨H, _⟩; iexact H

theorem heap_mapsto_has_alloc_id (l : loc) (q : Qp) (v : val) :
    heap_mapsto (GF := GF) l q v ⊢ ⌜∃ id, l.1 = ProvAlloc (some id)⌝ :=
  (heap_mapsto_loc_in_bounds l q v).trans (loc_in_bounds_has_alloc_id l v.length)

theorem heap_mapsto_loc_in_bounds_0 (l : loc) (q : Qp) (v : val) :
    heap_mapsto (GF := GF) l q v ⊢ loc_in_bounds l 0 :=
  (heap_mapsto_loc_in_bounds l q v).trans (loc_in_bounds_shorten l v.length 0 (Nat.zero_le _))

theorem heap_mapsto_nil (l : loc) (q : Qp) :
    heap_mapsto (GF := GF) l q [] ⊣⊢ loc_in_bounds l 0 := by
  unfold heap_mapsto
  rw [BigSepL.bigSepL_nil.to_eq]
  exact sep_emp

theorem heap_mapsto_cons_mbyte (l : loc) (b : mbyte) (v : val) (q : Qp) :
    heap_mapsto (GF := GF) l q (b :: v) ⊣⊢
      heap_mapsto_mbyte l q b ∗ loc_in_bounds l 1 ∗ heap_mapsto (l +ₗ 1) q v := by
  unfold heap_mapsto
  rw [BigSepL.bigSepL_cons.to_eq]
  simp only [List.length_cons, Int.natCast_zero, shift_loc_0, Int.natCast_add,
    Int.natCast_one, shift_loc_assoc, Int.add_comm (1 : Int)]
  rw [Nat.add_comm v.length 1, ← (loc_in_bounds_split l 1 v.length).to_eq]
  constructor
  · iintro ⟨⟨#H1, #H2⟩, Hb, Hv⟩
    iframe Hb Hv H1 H2
  · iintro ⟨Hb, #H1, #H2, Hv⟩
    iframe Hb Hv H1 H2

theorem heap_mapsto_cons (l : loc) (b : mbyte) (v : val) (q : Qp) :
    heap_mapsto (GF := GF) l q (b :: v) ⊣⊢
      heap_mapsto l q [b] ∗ heap_mapsto (l +ₗ 1) q v := by
  rw [(heap_mapsto_cons_mbyte l b v q).to_eq]
  unfold heap_mapsto
  rw [BigSepL.bigSepL_singleton.to_eq]
  simp only [Int.natCast_zero, shift_loc_0, List.length_singleton]
  constructor
  · iintro ⟨Hb, #H1, #H2, Hv⟩; iframe Hb Hv H1 H2
  · iintro ⟨⟨#H1, Hb⟩, #H2, Hv⟩; iframe Hb Hv H1 H2

theorem heap_mapsto_app (l : loc) (v1 v2 : val) (q : Qp) :
    heap_mapsto (GF := GF) l q (v1 ++ v2) ⊣⊢
      heap_mapsto l q v1 ∗ heap_mapsto (l +ₗ (v1.length : Int)) q v2 := by
  unfold heap_mapsto
  rw [BigSepL.bigSepL_append.to_eq]
  simp only [List.length_append, Int.natCast_add, shift_loc_assoc, Int.add_comm (v1.length : Int)]
  rw [← (loc_in_bounds_split l v1.length v2.length).to_eq]
  constructor
  · iintro ⟨⟨#H1, #H2⟩, Hv1, Hv2⟩; iframe Hv1 Hv2 H1 H2
  · iintro ⟨⟨#H1, Hv1⟩, #H2, Hv2⟩; iframe Hv1 Hv2 H1 H2

theorem heap_mapsto_mbyte_agree (l : loc) (q1 q2 : Qp) (b1 b2 : mbyte) :
    heap_mapsto_mbyte (GF := GF) l q1 b1 ∗ heap_mapsto_mbyte l q2 b2 ⊢ ⌜b1 = b2⌝ := by
  unfold heap_mapsto_mbyte heap_mapsto_mbyte_st byte_mapsto_st
  iintro ⟨⟨%id1, %hp1, H1⟩, ⟨%id2, %hp2, H2⟩⟩
  ihave %hv := iOwn_cmraValid_op (E := ByteHeapG.heapElem) $$ [$H1 $H2]
  ipureintro
  rw [Auth.frag_op_valid, Heap.singleton_op_singleton, Heap.singleton_valid_iff] at hv
  have heq := toAgree_op_valid_iff_eq.mp hv.2
  exact congrArg (fun a : DiscreteO (alloc_id × mbyte) => a.car.2) heq

theorem heap_mapsto_agree (l : loc) (q1 q2 : Qp) (v1 v2 : val)
    (hlen : v1.length = v2.length) :
    ⊢@{IProp GF} heap_mapsto l q1 v1 -∗ heap_mapsto l q2 v2 -∗ ⌜v1 = v2⌝ := by
  induction v1 generalizing v2 l with
  | nil =>
    have h : v2 = [] := List.length_eq_zero_iff.mp hlen.symm
    subst v2
    iintro _ _; ipureintro; rfl
  | cons b v ih =>
    cases v2 with
    | nil => simp at hlen
    | cons b' v' =>
      rw [(heap_mapsto_cons_mbyte l b v q1).to_eq,
        (heap_mapsto_cons_mbyte l b' v' q2).to_eq]
      iintro ⟨Hb, _, Hv⟩ ⟨Hb', _, Hv'⟩
      ihave %hb := heap_mapsto_mbyte_agree $$ [$Hb $Hb']
      ihave %ht := ih (l +ₗ 1) v' (Nat.succ.inj hlen) $$ Hv Hv'
      ipureintro; rw [hb, ht]

theorem heap_mapsto_layout_has_layout (l : loc) (ly : layout) :
    heap_mapsto_layout (GF := GF) l 1 ly ⊢ ⌜has_layout_loc l ly⌝ := by
  unfold heap_mapsto_layout
  iintro ⟨%v, _, H, _⟩; iexact H

end RefinedC.Iris
