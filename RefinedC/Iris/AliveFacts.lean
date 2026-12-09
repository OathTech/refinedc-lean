import RefinedC.Iris.ByteLookupQ

/-!
FOLLOWED: RefinedC 2e89846b, caesium/ghost_state.v:157–162, 807–861 (BSD).
The candidate's abstract BI fancy-update interface suffices for these laws;
concrete uses instantiate it with the invariant ghost state.
-/

namespace RefinedC.Iris
open RefinedC.Caesium _root_.Iris Iris.BI Iris.ProofMode

variable {GF : BundledGFunctors} [HeapG GF]

def alloc_alive_loc [FUpd (IProp GF)] (l : loc) : IProp GF := iprop%
  |={⊤,∅}=> (∃ id dq, ⌜l.1 = ProvAlloc (some id)⌝ ∗ alloc_alive id dq true) ∨
    (∃ a q v, ⌜v ≠ []⌝ ∗ heap_mapsto (l.1, a) q v)

variable [BIFUpdate (IProp GF)]

theorem alloc_alive_loc_mono (l1 l2 : loc) (hp : l1.1 = l2.1) :
    alloc_alive_loc (GF := GF) l1 ⊢ alloc_alive_loc l2 := by
  unfold alloc_alive_loc
  rw [hp]

theorem heap_mapsto_alive_strong (l : loc) :
    (|={⊤,∅}=> ∃ q v, ⌜v.length ≠ 0⌝ ∗ heap_mapsto (GF := GF) l q v) ⊢ alloc_alive_loc l := by
  unfold alloc_alive_loc
  iintro H
  imod H with ⟨%q, %v, %hv, H⟩
  imodintro
  iright
  iexists l.2, q, v
  iframe H
  ipureintro
  intro heq
  subst v
  exact hv rfl

theorem heap_mapsto_alive (l : loc) (q : Qp) (v : val) (hv : v.length ≠ 0) :
    heap_mapsto (GF := GF) l q v ⊢ alloc_alive_loc l := by
  iintro H
  iapply heap_mapsto_alive_strong l
  iapply fupd_mask_intro (E1 := ⊤) (E2 := ∅) Iris.Std.LawfulSet.empty_subset
  iintro _
  iexists q, v
  iframe H %hv

theorem alloc_global_alive (l : loc) :
    alloc_global (GF := GF) l ⊢ alloc_alive_loc l := by
  unfold alloc_global alloc_alive_loc
  iintro ⟨%id, %hp, H⟩
  iapply fupd_mask_intro (E1 := ⊤) (E2 := ∅) Iris.Std.LawfulSet.empty_subset
  iintro _
  ileft
  iexists id, DFrac.discard
  iframe H %hp

theorem alloc_alive_loc_to_block_alive (l : loc) (σ : state) :
    ⊢@{IProp GF} alloc_alive_loc l -∗ state_ctx σ -∗ |={⊤,∅}=> ⌜block_alive l σ.st_heap⌝ := by
  unfold alloc_alive_loc state_ctx heap_state_ctx
  iintro H ⟨⟨%hinv, Hheap, _, Halive⟩, _⟩
  imod H with (⟨%id, %dq, %hp, H⟩ | ⟨%a, %q, %v, %hv, H⟩)
  · ihave %hl := alloc_alive_lookup $$ Halive H
    imodintro; ipureintro
    exact ⟨id, hp, hl⟩
  · ihave %hl := heap_mapsto_lookup_q (fun _ => True) (l.1, a) σ.st_heap.hs_heap q v (fun _ => True.intro) $$ Hheap H
    imodintro; ipureintro
    cases v with
    | nil => exact (hv rfl).elim
    | cons b bs =>
      obtain ⟨⟨id, lk, hh, hp, _⟩, _⟩ := hl
      exact ⟨id, hp, hinv.2.1 a (HeapCell id lk b) hh⟩

theorem alloc_alive_loc_to_valid_ptr (l : loc) (σ : state) :
    ⊢@{IProp GF} loc_in_bounds l 0 -∗ alloc_alive_loc l -∗ state_ctx σ -∗
      |={⊤,∅}=> ⌜valid_ptr l σ.st_heap⌝ := by
  iintro Hb Ha Hσ
  ihave %hb := loc_in_bounds_to_heap_loc_in_bounds $$ Hb Hσ
  imod alloc_alive_loc_to_block_alive l σ $$ Ha Hσ with %ha
  imodintro; ipureintro
  exact ⟨ha, hb⟩

end RefinedC.Iris
