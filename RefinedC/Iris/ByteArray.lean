import RefinedC.Iris.ByteUpdate

/-!
FOLLOWED: RefinedC 2e89846b, caesium/ghost_state.v:618–758 (BSD).
byte_array is a proof helper for the full-fraction byte component, parameterized
by the current lock. At RSt 0 it is exactly heap_mapsto's byte component.
The bounds resource remains separate and is unchanged by a same-length update.
-/

namespace RefinedC.Iris
open RefinedC.Caesium _root_.Iris Iris.BI Iris.ProofMode

variable {GF : BundledGFunctors} [HeapG GF]

theorem heap_lookup_loc_lock_mono (l : loc) (v : val) (h : heap)
    (P Q : lock_state → Prop) (hpq : ∀ st, P st → Q st)
    (hl : heap_lookup_loc l v P h) : heap_lookup_loc l v Q h := by
  induction v generalizing l with
  | nil => trivial
  | cons b v ih =>
    obtain ⟨⟨id, lk, hb, hp, hlk⟩, ht⟩ := hl
    exact ⟨⟨id, lk, hb, hp, hpq lk hlk⟩, ih (l +ₗ 1) ht⟩

def byte_array (st : lock_state) (l : loc) (v : val) : IProp GF := iprop%
  [∗list] i ↦ b ∈ v, ∃ id, ⌜l.1 = ProvAlloc (some id)⌝ ∗
    heap_mapsto_mbyte_st st (l +ₗ (i : Int)) id 1 b

theorem heap_mapsto_byte_array (l : loc) (v : val) :
    heap_mapsto (GF := GF) l 1 v ⊣⊢ loc_in_bounds l v.length ∗ byte_array (RSt 0) l v := by
  unfold heap_mapsto heap_mapsto_mbyte byte_array
  exact .rfl

theorem loc_in_bounds_has_id (l : loc) (n : Nat) :
    loc_in_bounds (GF := GF) l n ⊢ ⌜∃ id, l.1 = ProvAlloc (some id)⌝ := by
  unfold loc_in_bounds
  iintro ⟨%id, %al, %hp, _⟩
  exact pure_intro ⟨id, hp⟩

theorem byte_array_cons (st : lock_state) (l : loc) (b : mbyte) (v : val) :
    byte_array (GF := GF) st l (b :: v) ⊣⊢
      (∃ id, ⌜l.1 = ProvAlloc (some id)⌝ ∗ heap_mapsto_mbyte_st st l id 1 b) ∗
      byte_array st (l +ₗ 1) v := by
  unfold byte_array
  rw [BigSepL.bigSepL_cons.to_eq]
  simp only [Int.natCast_zero, shift_loc_0, Int.natCast_add, Int.natCast_one,
    shift_loc_assoc, Int.add_comm (1 : Int)]
  exact .rfl

theorem byte_array_lookup (st : lock_state) (l : loc) (v : val) (h : heap) :
    heap_ctx (GF := GF) h -∗ byte_array st l v -∗
      ⌜heap_lookup_loc l v (fun s => s = st) h⌝ := by
  induction v generalizing l with
  | nil =>
    iintro _ _
    ipureintro; trivial
  | cons b v ih =>
    rw [(byte_array_cons st l b v).to_eq]
    iintro Hh ⟨⟨%id, %hp, Hb⟩, Hv⟩
    ihave %hb := heap_mapsto_mbyte_lookup_1 $$ Hh Hb
    ihave %hv := ih $$ Hh Hv
    ipureintro
    exact ⟨⟨id, st, hb, hp, rfl⟩, hv⟩

/-- The first cell is outside the tail update, so the port's partial alteration
is an insertion of the updated existing cell (Coq's partial_alter_to_insert). -/
theorem heap_upd_cons_fun (h : heap) (l : loc) (id : alloc_id) (st : lock_state)
    (f : Option lock_state → lock_state)
    (b b' : mbyte) (v : val) (hh : h !! l.2 = some (HeapCell id st b)) :
    heap_upd l (b' :: v) f h =
      Iris.Std.PartialMap.insert (heap_upd (l +ₗ 1) v f h)
        l.2 (HeapCell id (f (some st)) b') := by
  have htail : heap_upd (l +ₗ 1) v f h !! l.2 = some (HeapCell id st b) := by
    rw [heap_upd, heap_update_lookup_not_in_range]
    · exact hh
    · left; change l.2 < l.2 + 1; omega_loc
  unfold heap_upd
  rw [heap_update]
  simp only [Z.succ, shift_loc]
  apply Std.ExtTreeMap.ext_getElem?
  intro a
  change ((heap_upd (l +ₗ 1) v f h).alter l.2 _)[a]? =
    ((heap_upd (l +ₗ 1) v f h).alter l.2 (fun _ => some (HeapCell id (f (some st)) b')))[a]?
  rw [Std.ExtTreeMap.getElem?_alter, Std.ExtTreeMap.getElem?_alter]
  split
  · rename_i heq
    have heq := Std.LawfulEqCmp.eq_of_compare heq
    subst a
    simp only [Lookup.lookup] at htail
    rw [htail]
    rfl
  · rfl

theorem heap_upd_cons (h : heap) (l : loc) (id : alloc_id) (st st' : lock_state)
    (b b' : mbyte) (v : val) (hh : h !! l.2 = some (HeapCell id st b)) :
    heap_upd l (b' :: v) (fun _ => st') h =
      Iris.Std.PartialMap.insert (heap_upd (l +ₗ 1) v (fun _ => st') h)
        l.2 (HeapCell id st' b') := heap_upd_cons_fun h l id st (fun _ => st') b b' v hh

theorem heap_upd_lock_eq (l : loc) (v : val) (h : heap) (st st' : lock_state)
    (f : Option lock_state → lock_state)
    (hl : heap_lookup_loc l v (fun s => s = st) h) (hf : f (some st) = st') :
    heap_upd l v f h = heap_upd l v (fun _ => st') h := by
  induction v generalizing l with
  | nil => rfl
  | cons b v ih =>
    obtain ⟨⟨id, lk, hb, _, heq⟩, ht⟩ := hl
    subst lk
    rw [heap_upd_cons_fun h l id st f b b v hb,
      heap_upd_cons h l id st st' b b v hb, hf, ih (l +ₗ 1) ht]

theorem byte_array_update (st st' : lock_state) (l : loc) (v v' : val) (h : heap)
    (hlen : v.length = v'.length) :
    heap_ctx (GF := GF) h -∗ byte_array st l v ==∗
      heap_ctx (heap_upd l v' (fun _ => st') h) ∗ byte_array st' l v' := by
  induction v generalizing l h v' with
  | nil =>
    have hv' : v' = [] := List.length_eq_zero_iff.mp hlen.symm
    subst v'
    unfold byte_array heap_upd heap_update
    iintro Hh _
    imodintro
    iframe
    iapply BigSepL.bigSepL_nil.mpr; itrivial
  | cons b v ih =>
    cases v' with
    | nil => simp only [List.length_cons, List.length_nil] at hlen; omega
    | cons b' v' =>
      have hlen' : v.length = v'.length := by simpa only [List.length_cons, Nat.add_right_cancel_iff] using hlen
      rw [(byte_array_cons st l b v).to_eq, (byte_array_cons st' l b' v').to_eq]
      iintro Hh ⟨⟨%id, %hp, Hb⟩, Hv⟩
      ihave %hb := heap_mapsto_mbyte_lookup_1 $$ Hh Hb
      imod ih (l +ₗ 1) v' h hlen' $$ Hh Hv with ⟨Hh, Hv⟩
      have ht : heap_upd (l +ₗ 1) v' (fun _ => st') h !! l.2 = some (HeapCell id st b) := by
        rw [heap_upd, heap_update_lookup_not_in_range]
        · exact hb
        · left; change l.2 < l.2 + 1; omega_loc
      imod heap_write_mbyte_vs _ st st' l id b b' ht $$ Hh Hb with ⟨Hh, Hb⟩
      rw [heap_upd_cons h l id st st' b b' v' hb]
      imodintro
      iframe
      exact pure_intro hp

end RefinedC.Iris
