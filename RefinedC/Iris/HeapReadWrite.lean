import RefinedC.Iris.HeapAlloc
import RefinedC.Iris.ByteLookupQ
import RefinedC.Iris.ByteArray

/-!
FOLLOWED: RefinedC 2e89846b, caesium/ghost_state.v:225–227,659–702,
715–758 (BSD). The read lock/unlock matches are named helpers. The candidate's
natural-number local update uses a declaration-local cancellation instance.
The write proofs reuse the full-byte array update, retaining the source's
arbitrary closing heap and same-length premise.
-/

namespace RefinedC.Iris
open scoped RefinedC.Iris
open RefinedC.Caesium _root_.Iris Iris.Algebra Iris.CMRA Iris.BI Iris.ProofMode Iris.Std

theorem lookup_to_heapUR_None (h : heap) (a : addr) (hh : h !! a = none) :
    PartialMap.get? (to_heapUR h) a = none := by
  rw [to_heapUR, LawfulPartialMap.get?_map]
  change (h !! a).map to_heap_cellR = none
  rw [hh]; rfl

/-- The map counterpart policy preserves the port's insertion, not merely lookup
at a selected physical byte. -/
theorem clone_heap_insert_eq {V : Type} (h : gmap addr V) (a : addr) (v : V) :
    (<[a := v]> h) = PartialMap.insert h a v := by
  apply Std.ExtTreeMap.ext_getElem?
  intro k
  change (h.insert a v)[k]? = PartialMap.get? (PartialMap.insert h a v) k
  rw [LawfulPartialMap.get?_insert]
  simp only [Std.ExtTreeMap.getElem?_insert, Std.LawfulEqCmp.compare_eq_iff_eq]
  by_cases ha : a = k
  · subst k; simp
  · simp only [ha, ↓reduceIte]; rfl

theorem clone_heap_delete_eq {V : Type} (h : gmap addr V) (a : addr) :
    RefinedC.Caesium.delete a h = PartialMap.delete h a := by
  apply Std.ExtTreeMap.ext_getElem?
  intro k
  change (h.erase a)[k]? = PartialMap.get? (PartialMap.delete h a) k
  rw [LawfulPartialMap.get?_delete]
  simp only [Std.ExtTreeMap.getElem?_erase, Std.LawfulEqCmp.compare_eq_iff_eq]
  by_cases ha : a = k
  · subst k; simp
  · simp only [ha, ↓reduceIte]; rfl

theorem to_heapUR_clone_insert (h : heap) (a : addr) (hc : heap_cell) :
    to_heapUR (<[a := hc]> h) = <[a := to_heap_cellR hc]> (to_heapUR h) := by
  rw [clone_heap_insert_eq, clone_heap_insert_eq, to_heapUR_insert]

theorem to_heapUR_clone_delete (h : heap) (a : addr) :
    to_heapUR (RefinedC.Caesium.delete a h) = RefinedC.Caesium.delete a (to_heapUR h) := by
  rw [to_heapUR_delete, clone_heap_delete_eq]

variable {GF : BundledGFunctors} [HeapG GF]

theorem heap_read_mbyte_vs (h : heap) (n1 n2 nf : Nat) (l : loc) (aid : alloc_id) (q : Qp) (b : mbyte)
    (hh : h !! l.2 = some (HeapCell aid (RSt (n1 + nf)) b)) :
    ⊢@{IProp GF} heap_ctx h -∗ heap_mapsto_mbyte_st (RSt n1) l aid q b ==∗
      heap_ctx (PartialMap.insert h l.2 (HeapCell aid (RSt (n2 + nf)) b)) ∗
      heap_mapsto_mbyte_st (RSt n2) l aid q b := by
  have hlookup : PartialMap.get? (to_heapUR h) l.2 =
      some (to_heap_cellR (HeapCell aid (RSt (n1 + nf)) b)) := by
    rw [to_heapUR, LawfulPartialMap.get?_map]
    change (h !! l.2).map to_heap_cellR = _
    rw [hh]; rfl
  letI : LeftCancelAdd Nat := ⟨Nat.add_left_cancel⟩
  have hlu : (to_heap_cellR (HeapCell aid (RSt (n1 + nf)) b),
      ((q, to_lock_stateR (RSt n1)), toAgree ⟨(aid, b)⟩)) ~l~>
      (to_heap_cellR (HeapCell aid (RSt (n2 + nf)) b),
      ((q, to_lock_stateR (RSt n2)), toAgree ⟨(aid, b)⟩)) := by
    apply LocalUpdate.prod_1
    apply LocalUpdate.prod_2
    apply Csum.local_update_r
    apply CommMonoidLike.leftCancelAdd_local_update
    change n1 + nf + n2 = n2 + nf + n1
    omega
  have hu := Auth.auth_update (Heap.singleton_local_update hlookup hlu)
  dsimp only [to_heap_cellR] at hu
  unfold heap_ctx heap_mapsto_mbyte_st byte_ctx byte_mapsto_st
  rw [to_heapUR_insert]
  dsimp only [to_heap_cellR]
  iintro Hh Hb
  imod iOwn_update_op (E := ByteHeapG.heapElem) hu $$ [$Hh $Hb] with H
  imodintro
  iapply iOwn_op.mp $$ H

def read_lock (st : Option lock_state) : lock_state :=
  match st with | some (RSt n) => RSt (n + 1) | _ => WSt

def read_unlock (st : Option lock_state) : lock_state :=
  match st with | some (RSt (n + 1)) => RSt n | _ => WSt

theorem heap_read_na (h : heap) (l : loc) (q : Qp) (v : val) :
    ⊢@{IProp GF} heap_ctx h -∗ heap_mapsto l q v ==∗
      ⌜heap_lookup_loc l v (fun st => ∃ n, st = RSt n) h⌝ ∗
      heap_ctx (heap_upd l v read_lock h) ∗
      ∀ h2, heap_ctx h2 ==∗
        ⌜heap_lookup_loc l v (fun st => ∃ n, st = RSt (n + 1)) h2⌝ ∗
        heap_ctx (heap_upd l v read_unlock h2) ∗ heap_mapsto l q v := by
  induction v generalizing h l with
  | nil =>
    simp only [heap_upd, heap_update]
    iintro Hh Hl
    imodintro
    isplit; { ipureintro; trivial }
    iframe Hh
    iintro %h2 Hh
    imodintro
    iframe Hh Hl
    ipureintro; trivial
  | cons b v ih =>
    iintro Hh Hl
    ihave %hread := heap_mapsto_lookup_q (fun st => ∃ n, st = RSt n) l h q (b :: v)
      (fun n => ⟨n, rfl⟩) $$ Hh Hl
    rw [(heap_mapsto_cons_mbyte l b v q).to_eq]
    icases Hl with ⟨Hb, #Hbnd, Hv⟩
    unfold heap_mapsto_mbyte
    icases Hb with ⟨%id, %hp, Hb⟩
    ihave %hh := heap_mapsto_mbyte_lookup_q $$ Hh Hb
    obtain ⟨nf, hh⟩ := hh
    simp only [read_lock_extension, Nat.zero_add] at hh
    imod ih h (l +ₗ 1) $$ Hh Hv with ⟨_, Hh, Hclose⟩
    have ht : heap_upd (l +ₗ 1) v read_lock h !! l.2 = some (HeapCell id (RSt (0 + nf)) b) := by
      rw [heap_upd, heap_update_lookup_not_in_range]
      · simpa only [Nat.zero_add] using hh
      · left; change l.2 < l.2 + 1; omega_loc
    imod heap_read_mbyte_vs _ 0 1 nf l id q b ht $$ Hh Hb with ⟨Hh, Hb⟩
    imodintro
    iframe %hread
    isplitl [Hh]
    · rw [heap_upd_cons_fun h l id (RSt nf) read_lock b b v hh]
      simp only [read_lock, Nat.add_comm 1]
      iexact Hh
    · iintro %h2 Hh
      ihave %hh2 := heap_mapsto_mbyte_lookup_q $$ Hh Hb
      obtain ⟨nf2, hh2⟩ := hh2
      dsimp only [read_lock_extension] at hh2
      imod Hclose $$ %h2 Hh with ⟨%hread2, Hh, Hv⟩
      have ht2 : heap_upd (l +ₗ 1) v read_unlock h2 !! l.2 =
          some (HeapCell id (RSt (1 + nf2)) b) := by
        rw [heap_upd, heap_update_lookup_not_in_range]
        · exact hh2
        · left; change l.2 < l.2 + 1; omega_loc
      imod heap_read_mbyte_vs _ 1 0 nf2 l id q b ht2 $$ Hh Hb with ⟨Hh, Hb⟩
      imodintro
      isplit
      · ipureintro
        exact ⟨⟨id, RSt (1 + nf2), hh2, hp, nf2, congrArg RSt (Nat.add_comm 1 nf2)⟩, hread2⟩
      · isplitl [Hh]
        · rw [heap_upd_cons_fun h2 l id (RSt (1 + nf2)) read_unlock b b v hh2]
          simp only [Nat.add_comm 1, read_unlock, Nat.zero_add]
          iexact Hh
        · iframe Hbnd Hv
          iexists id
          iframe Hb %hp

/-- The updated byte sequence may differ from the physically read sequence;
only its length controls which old locks the update consults. -/
theorem heap_upd_lock_eq_of_length (l : loc) (v v' : val) (h : heap) (st st' : lock_state)
    (f : Option lock_state → lock_state) (hlen : v.length = v'.length)
    (hl : heap_lookup_loc l v (fun s => s = st) h) (hf : f (some st) = st') :
    heap_upd l v' f h = heap_upd l v' (fun _ => st') h := by
  induction v generalizing l v' with
  | nil =>
    have he : v' = [] := List.length_eq_zero_iff.mp hlen.symm
    subst v'; rfl
  | cons b v ih =>
    cases v' with
    | nil => simp only [List.length_cons, List.length_nil] at hlen; omega
    | cons b' v' =>
      have htlen : v.length = v'.length := by simpa only [List.length_cons, Nat.add_right_cancel_iff] using hlen
      obtain ⟨⟨id, lk, hb, _, heq⟩, ht⟩ := hl
      subst lk
      rw [heap_upd_cons_fun h l id st f b b' v' hb,
        heap_upd_cons h l id st st' b b' v' hb, hf, ih (l +ₗ 1) v' htlen ht]

theorem heap_write (f : Option lock_state → lock_state) (h : heap) (l : loc) (v v' : val)
    (hlen : v.length = v'.length) (hf : f (some (RSt 0)) = RSt 0) :
    ⊢@{IProp GF} heap_ctx h -∗ heap_mapsto l 1 v ==∗
      heap_ctx (heap_upd l v' f h) ∗ heap_mapsto l 1 v' := by
  rw [(heap_mapsto_byte_array l v).to_eq, (heap_mapsto_byte_array l v').to_eq]
  iintro Hh ⟨#Hbnd, Hv⟩
  ihave %hh := byte_array_lookup $$ Hh Hv
  rw [heap_upd_lock_eq_of_length l v v' h (RSt 0) (RSt 0) f hlen hh hf]
  imod byte_array_update (RSt 0) (RSt 0) l v v' h hlen $$ Hh Hv with ⟨Hh, Hv⟩
  imodintro
  rw [← hlen]
  iframe Hh Hv Hbnd

theorem heap_write_na (h : heap) (l : loc) (v v' : val) (hlen : v.length = v'.length) :
    ⊢@{IProp GF} heap_ctx h -∗ heap_mapsto l 1 v ==∗
      ⌜heap_lookup_loc l v (fun st => st = RSt 0) h⌝ ∗
      heap_ctx (heap_upd l v (fun _ => WSt) h) ∗
      ∀ h2, heap_ctx h2 ==∗ ⌜heap_lookup_loc l v (fun st => st = WSt) h2⌝ ∗
        heap_ctx (heap_upd l v' (fun _ => RSt 0) h2) ∗ heap_mapsto l 1 v' := by
  rw [(heap_mapsto_byte_array l v).to_eq, (heap_mapsto_byte_array l v').to_eq]
  iintro Hh ⟨#Hbnd, Hv⟩
  ihave %hh := byte_array_lookup $$ Hh Hv
  imod byte_array_update (RSt 0) WSt l v v h rfl $$ Hh Hv with ⟨Hh, Hv⟩
  imodintro
  iframe %hh Hh
  iintro %h2 Hh
  ihave %hh2 := byte_array_lookup $$ Hh Hv
  imod byte_array_update WSt (RSt 0) l v v' h2 hlen $$ Hh Hv with ⟨Hh, Hv⟩
  imodintro
  rw [← hlen]
  iframe %hh2 Hh Hv Hbnd

end RefinedC.Iris
