/-
RefinedC/Caesium/heap.lean — the transcription of RefinedC `theories/caesium/heap.v` (upstream at 2e89846b, BSD:
docs/licenses/RefinedC-BSD.txt); each item's status is recorded in
RefinedC/Caesium/CORRESPONDENCE.md.
-/
import RefinedC.Caesium.base
import RefinedC.Caesium.byte
import RefinedC.Caesium.layout
import RefinedC.Caesium.int_type
import RefinedC.Caesium.loc
import RefinedC.Caesium.val
import RefinedC.Caesium.struct
set_option autoImplicit false

namespace RefinedC.Caesium

/-! * Heap and allocations. -/

/-! ** Representation of the heap. -/

inductive lock_state
  | WSt
  | RSt (n : Nat)
export lock_state (WSt RSt)

structure heap_cell where
  HeapCell ::
  hc_alloc_id   : alloc_id   -- Allocation owning the cell.
  hc_lock_state : lock_state -- Datarace detection stuff.
  hc_value      : mbyte      -- Byte value.
export heap_cell (HeapCell hc_alloc_id hc_lock_state hc_value)

abbrev heap := gmap addr heap_cell

/-! ** Functions and predicates for manipulating the heap. -/

/-- Predicate stating that the heap [h] contains value [v] at address [a],
and that every cell involved has an allocation identifier and a lock state
that satisfy [Paid] and [Plk] respectively. -/
def heap_lookup : addr → val → (alloc_id → Prop) → (lock_state → Prop) → heap → Prop
  | _, [], _, _, _ => True
  | a, b :: v, Paid, Plk, h => (∃ aid lk, h !! a = some (HeapCell aid lk b) ∧ Paid aid ∧ Plk lk) ∧
              heap_lookup (Z.succ a) v Paid Plk h

/-- Function writing value [v] at address [a] in heap [h]. For all involved
cells in the resulting heap, an allocation id and lock state is built using
functions [faid] and [flk] respectively. These functions receive as input
the previous value of the field (if the cell previously existed in [h]). -/
def heap_update : addr → val → (Option alloc_id → alloc_id) → (Option lock_state → lock_state) → heap → heap
  | _, [], _, _, h => h
  | a, b :: v, faid, flk, h =>
    let update := fun m =>
      some {
        hc_alloc_id   := faid (hc_alloc_id <$> m),
        hc_lock_state := flk (hc_lock_state <$> m),
        hc_value      := b
      }
    partial_alter update a (heap_update (Z.succ a) v faid flk h)

def heap_lookup_loc (l : loc) (v : val) (Plk : lock_state → Prop) (h : heap) : Prop :=
  heap_lookup l.2 v (fun aid => l.1 = ProvAlloc (some aid)) Plk h

def heap_alloc (a : addr) (v : val) (aid : alloc_id) (h : heap) : heap :=
  heap_update a v (fun _ => aid) (fun _ => RSt 0) h

def heap_at (l : loc) (ly : layout) (v : val) (Plk : lock_state → Prop) (h : heap) : Prop :=
  (∃ aid, l.1 = ProvAlloc (some aid)) ∧ has_layout_loc l ly ∧ has_layout_val v ly ∧
  heap_lookup_loc l v Plk h

def heap_upd (l : loc) (v : val) (flk : Option lock_state → lock_state) (h : heap) : heap :=
  heap_update l.2 v (fun o => o.getD ((prov_alloc_id l.1).getD dummy_alloc_id)) flk h

/-- Predicate stating that the [n] first bytes from address [a] in [h] have
not been allocated. -/
def heap_range_free (h : heap) (a : addr) (n : Nat) : Prop :=
  ∀ a', a ≤ a' ∧ a' < a + n → h !! a' = none

/-- Free [n] cells starting at [a] in [h]. -/
def heap_free : addr → Nat → heap → heap
  | _, 0, h => h
  | a, n+1, h => delete a (heap_free (Z.succ a) n h)

/-! ** Lemmas about the heap and related operations. -/

theorem heap_lookup_inj_val (a : addr) (h : heap) (v1 v2 : val) (Paid1 Paid2 : alloc_id → Prop) (Plk1 Plk2 : lock_state → Prop) :
    v1.length = v2.length →
    heap_lookup a v1 Paid1 Plk1 h → heap_lookup a v2 Paid2 Plk2 h → v1 = v2 := by
  induction v1 generalizing v2 a with
  | nil => intro hl _ _; cases v2 with | nil => rfl | cons _ _ => simp at hl
  | cons b1 v1 ih =>
    intro hl h1 h2
    cases v2 with
    | nil => simp at hl
    | cons b2 v2 =>
      obtain ⟨⟨aid1, lk1, hc1, _, _⟩, h1'⟩ := h1
      obtain ⟨⟨aid2, lk2, hc2, _, _⟩, h2'⟩ := h2
      rw [hc1] at hc2
      cases hc2
      simp at hl
      rw [ih _ _ hl h1' h2']

theorem heap_lookup_is_Some (a p : addr) (v : val) (Paid : alloc_id → Prop) (Plk : lock_state → Prop) (h : heap) :
    heap_lookup a v Paid Plk h →
    a ≤ p ∧ p < a + v.length →
    is_Some (h !! p) := by
  induction v generalizing a with
  | nil => intro _ hp; simp at hp; omega_loc
  | cons b v ih =>
    intro ⟨⟨aid, lk, ha, _, _⟩, hrest⟩ hp
    by_cases hpa : p = a
    · subst hpa; exact ⟨_, ha⟩
    · apply ih (Z.succ a) hrest
      simp at hp
      unfold Z.succ
      omega_loc

theorem heap_update_ext (h : heap) (a : addr) (v : val) (faid1 faid2 : Option alloc_id → alloc_id) (flk1 flk2 : Option lock_state → lock_state) :
    (∀ x, faid1 x = faid2 x) → (∀ x, flk1 x = flk2 x) →
    heap_update a v faid1 flk1 h = heap_update a v faid2 flk2 h := by
  intro hext1 hext2
  induction v generalizing a with
  | nil => rfl
  | cons b v ih =>
    simp only [heap_update]
    rw [ih]
    congr 1
    funext m
    rw [hext1, hext2]

theorem heap_update_lookup_not_in_range (a1 a2 : addr) (v : val) (faid : Option alloc_id → alloc_id) (flk : Option lock_state → lock_state) (h : heap) :
    a1 < a2 ∨ a2 + v.length ≤ a1 →
    heap_update a2 v faid flk h !! a1 = h !! a1 := by
  induction v generalizing a2 with
  | nil => intro _; rfl
  | cons b v ih =>
    intro hp
    simp only [heap_update, MapPartialAlter.partial_alter, Lookup.lookup, Std.ExtTreeMap.getElem?_alter]
    split
    · rename_i heq
      exfalso
      have : a2 = a1 := Std.LawfulEqCmp.eq_of_compare heq
      subst this
      simp at hp
      omega_loc
    · exact ih (Z.succ a2) (by unfold Z.succ; simp at hp ⊢; omega_loc)

theorem heap_update_lookup_in_range (a1 a2 : addr) (v : val) (faid : Option alloc_id → alloc_id) (flk : Option lock_state → lock_state) (h : heap) :
    a2 ≤ a1 ∧ a1 < a2 + v.length →
    heap_update a2 v faid flk h !! a1 = some {
      hc_alloc_id := faid (hc_alloc_id <$> (h !! a1)),
      hc_lock_state := flk (hc_lock_state <$> (h !! a1)),
      hc_value := (v !! Z.to_nat (a1 - a2)).getD MPoison
    } := by
  induction v generalizing a1 a2 with
  | nil => intro hp; simp at hp; omega_loc
  | cons b v ih =>
    intro hp
    simp only [heap_update, MapPartialAlter.partial_alter, Lookup.lookup, Std.ExtTreeMap.getElem?_alter]
    split
    · rename_i heq
      have : a2 = a1 := Std.LawfulEqCmp.eq_of_compare heq
      subst this
      have hnr := heap_update_lookup_not_in_range a2 (Z.succ a2) v faid flk h (Or.inl (by unfold Z.succ; omega_loc))
      simp only [Lookup.lookup] at hnr
      rw [hnr]
      simp [Z.to_nat]
    · rename_i hne
      have hne' : a2 ≠ a1 := fun e => hne (by rw [e]; exact Std.LawfulEqCmp.compare_eq_iff_eq.mpr rfl)
      have hih := ih a1 (Z.succ a2) (by unfold Z.succ; simp at hp; omega_loc)
      simp only [Lookup.lookup] at hih
      rw [hih]
      have : Z.to_nat (a1 - a2) = Z.to_nat (a1 - Z.succ a2) + 1 := by unfold Z.succ Z.to_nat; omega_loc
      rw [this]
      rfl

theorem heap_free_delete (h : heap) (a1 a2 : addr) (n : Nat) :
    delete a1 (heap_free a2 n h) = heap_free a2 n (delete a1 h) := by
  induction n generalizing a2 with
  | zero => rfl
  | succ n ih =>
    simp only [heap_free]
    rw [← ih]
    apply Std.ExtTreeMap.ext_getElem?
    intro k
    simp only [MapDelete.delete, Std.ExtTreeMap.getElem?_erase]
    split <;> split <;> rfl

theorem heap_upd_ext (h : heap) (l : loc) (v : val) (f1 f2 : Option lock_state → lock_state) :
    (∀ x, f1 x = f2 x) → heap_upd l v f1 h = heap_upd l v f2 h := by
  intro hext; apply heap_update_ext _ _ _ _ _ _ _ (fun _ => rfl) hext

theorem heap_at_inj_val (l : loc) (ly : layout) (h : heap) (v1 v2 : val) (Plk1 Plk2 : lock_state → Prop) :
    heap_at l ly v1 Plk1 h → heap_at l ly v2 Plk2 h → v1 = v2 := by
  intro ⟨_, _, hv1, hl1⟩ ⟨_, _, hv2, hl2⟩
  apply heap_lookup_inj_val _ _ _ _ _ _ _ _ _ hl1 hl2
  unfold has_layout_val at hv1 hv2
  rw [hv1, hv2]

theorem heap_lookup_loc_inj_val (l : loc) (h : heap) (v v' : val) (flk1 flk2 : lock_state → Prop) (ly : layout) :
    has_layout_val v ly →
    heap_lookup_loc l v flk1 h → heap_at l ly v' flk2 h → v = v' := by
  intro hv hl ⟨_, _, hv', hl'⟩
  apply heap_lookup_inj_val _ _ _ _ _ _ _ _ _ hl hl'
  unfold has_layout_val at hv hv'
  rw [hv, hv']

theorem heap_upd_heap_at_id (l : loc) (v : val) (flk : Option lock_state → lock_state) (flk' : lock_state → Prop) (h : heap) :
    heap_lookup_loc l v flk' h →
    (∀ st, flk (some st) = st) →
    heap_upd l v flk h = h := by
  intro hl hflk
  unfold heap_upd
  unfold heap_lookup_loc at hl
  generalize l.2 = a at hl ⊢
  induction v generalizing a with
  | nil => rfl
  | cons b v ih =>
    obtain ⟨⟨aid, lk, hc, haid, _⟩, hrest⟩ := hl
    simp only [heap_update]
    rw [ih _ hrest]
    apply Std.ExtTreeMap.ext_getElem?
    intro k
    simp only [MapPartialAlter.partial_alter, Std.ExtTreeMap.getElem?_alter]
    split
    · rename_i heq
      have : a = k := Std.LawfulEqCmp.eq_of_compare heq
      subst this
      simp only [Lookup.lookup] at hc
      rw [hc]
      simp [hflk, haid, prov_alloc_id]
    · rfl

theorem heap_free_lookup_in_range (a p : addr) (n : Nat) (h : heap) :
    a ≤ p ∧ p < a + n →
    heap_free a n h !! p = none := by
  induction n generalizing a with
  | zero => intro hp; simp at hp; omega_loc
  | succ n ih =>
    intro hp
    simp only [heap_free, MapDelete.delete, Lookup.lookup, Std.ExtTreeMap.getElem?_erase]
    split
    · rfl
    · rename_i hne
      have : a ≠ p := fun e => hne (by rw [e]; exact Std.LawfulEqCmp.compare_eq_iff_eq.mpr rfl)
      have := ih (Z.succ a) (by unfold Z.succ; simp at hp; omega_loc)
      exact this

theorem heap_free_lookup_not_in_range (a p : addr) (n : Nat) (h : heap) :
    ¬ (a ≤ p ∧ p < a + n) →
    heap_free a n h !! p = h !! p := by
  induction n generalizing a with
  | zero => intro _; rfl
  | succ n ih =>
    intro hp
    simp only [heap_free, MapDelete.delete, Lookup.lookup, Std.ExtTreeMap.getElem?_erase]
    split
    · rename_i heq
      exfalso
      have : a = p := Std.LawfulEqCmp.eq_of_compare heq
      subst this
      apply hp; simp; omega_loc
    · exact ih (Z.succ a) (by unfold Z.succ; simp at hp ⊢; omega_loc)

/-! ** Representation of allocations. -/

/-- An allocation can either be a stack allocation or a heap allocation. -/
inductive alloc_kind : Type
  | HeapAlloc
  | StackAlloc
  | GlobalAlloc
export alloc_kind (HeapAlloc StackAlloc GlobalAlloc)

structure allocation where
  Allocation ::
  al_start : Int        -- First valid address.
  al_len   : Nat        -- Number of allocated byte.
  al_alive : Bool       -- Is the allocation still alive.
  al_kind : alloc_kind  -- On the heap or on the stack?
export allocation (Allocation al_start al_len al_alive al_kind)

def al_end (al : allocation) : Int :=
  al_start al + al_len al

abbrev allocs := gmap alloc_id allocation

def alloc_same_range (al1 al2 : allocation) : Prop :=
  al1.al_start = al2.al_start ∧ al1.al_len = al2.al_len

def killed (al : allocation) : allocation :=
  { al_start := al.al_start, al_len := al.al_len, al_alive := false, al_kind := al.al_kind }

/-- Smallest allocatable address (we reserve 0 for NULL). -/
def min_alloc_start : Int := 1

/-- Largest allocatable address (we never allocate the last byte to always
have valid one-past pointers. -/
def max_alloc_end : Int := Z.pow 2 ((bytes_per_addr : Int) * bits_per_byte) - 2

/-- Predicate asserting that allocation [a] is in range of the allocatable
memory (e.g., does not contain NULL). -/
def allocation_in_range (al : allocation) : Prop :=
  min_alloc_start ≤ al.al_start ∧ al_end al ≤ max_alloc_end

instance elem_of_alloc : Membership addr allocation :=
  ⟨fun al a => al.al_start ≤ a ∧ a < al_end al⟩

/-- Proof tooling (not an item): Coq's typeclass search unfolds `allocation_in_range`; Lean's does not. -/
instance (al : allocation) : Decidable (allocation_in_range al) :=
  inferInstanceAs (Decidable (min_alloc_start ≤ al.al_start ∧ al_end al ≤ max_alloc_end))

/-! ** Representation of the state of the heap and allocation operations. -/

structure heap_state where
  hs_heap   : heap
  hs_allocs : allocs
export heap_state (hs_heap hs_allocs)

def alloc_id_alive (aid : alloc_id) (st : heap_state) : Prop :=
  ∃ alloc, st.hs_allocs !! aid = some alloc ∧ alloc.al_alive = true

def block_alive (l : loc) (st : heap_state) : Prop :=
  ∃ aid, l.1 = ProvAlloc (some aid) ∧ alloc_id_alive aid st

/-- The address range between [l] and [l +ₗ n] (included) is in range of the
    allocation that contains [l]. Note that we consider the 1-past-the-end
    pointer to be in range of an allocation. -/
def heap_state_loc_in_bounds (l : loc) (n : Nat) (st : heap_state) : Prop :=
  ∃ alloc_id al,
    l.1 = ProvAlloc (some alloc_id) ∧
    st.hs_allocs !! alloc_id = some al ∧
    allocation_in_range al ∧
    al.al_start ≤ l.2 ∧
    l.2 + n ≤ al_end al

theorem heap_state_loc_in_bounds_has_alloc_id (l : loc) (n : Nat) (σ : heap_state) :
    heap_state_loc_in_bounds l n σ → ∃ aid, l.1 = ProvAlloc (some aid) := by
  intro ⟨aid, _, h, _⟩; exact ⟨aid, h⟩

/-- Checks that the location [l] is inbounds of its allocation
(one-past-the-end is allowed) and this allocation is still alive -/
def valid_ptr (l : loc) (st : heap_state) : Prop :=
  block_alive l st ∧ heap_state_loc_in_bounds l 0 st

theorem valid_ptr_in_allocation_range (l : loc) (σ : heap_state) :
    valid_ptr l σ → min_alloc_start ≤ l.2 ∧ l.2 ≤ max_alloc_end := by
  intro ⟨_, _, al, _, _, ⟨h1, h2⟩, h3, h4⟩
  unfold al_end at *
  simp at h4
  omega_loc

theorem valid_ptr_has_alloc_id (l : loc) (σ : heap_state) :
    valid_ptr l σ → ∃ aid, l.1 = ProvAlloc (some aid) := by
  intro ⟨_, h⟩; exact heap_state_loc_in_bounds_has_alloc_id _ _ _ h

def addr_in_range_alloc (a : addr) (aid : alloc_id) (st : heap_state) : Prop :=
  ∃ alloc, st.hs_allocs !! aid = some alloc ∧ a ∈ alloc

deriving instance DecidableEq for alloc_kind
abbrev alloc_kind_eq_dec : DecidableEq alloc_kind := inferInstance
deriving instance DecidableEq for allocation
abbrev allocation_eq_dec : DecidableEq allocation := inferInstance

instance alloc_id_alive_dec (aid : alloc_id) (st : heap_state) : Decidable (alloc_id_alive aid st) :=
  match h : st.hs_allocs !! aid with
  | none => isFalse (fun ⟨_, h', _⟩ => by rw [h] at h'; cases h')
  | some al =>
    if ha : al.al_alive = true then isTrue ⟨al, h, ha⟩
    else isFalse (fun ⟨_, h', ha'⟩ => by rw [h] at h'; cases h'; exact ha ha')

instance block_alive_dec (l : loc) (st : heap_state) : Decidable (block_alive l st) :=
  match h : l.1 with
  | ProvAlloc (some aid) =>
    if ha : alloc_id_alive aid st then isTrue ⟨aid, h, ha⟩
    else isFalse (fun ⟨_, h', ha'⟩ => by rw [h] at h'; cases h'; exact ha ha')
  | ProvAlloc none => isFalse (fun ⟨_, h', _⟩ => by rw [h] at h'; cases h')
  | ProvNull => isFalse (fun ⟨_, h', _⟩ => by rw [h] at h'; cases h')
  | ProvFnPtr => isFalse (fun ⟨_, h', _⟩ => by rw [h] at h'; cases h')

instance heap_state_loc_in_bounds_dec (l : loc) (n : Nat) (st : heap_state) : Decidable (heap_state_loc_in_bounds l n st) :=
  match h : l.1 with
  | ProvAlloc (some aid) =>
    match hal : st.hs_allocs !! aid with
    | some al =>
      if hc : allocation_in_range al ∧ al.al_start ≤ l.2 ∧ l.2 + n ≤ al_end al then
        isTrue ⟨aid, al, h, hal, hc.1, hc.2.1, hc.2.2⟩
      else isFalse (fun ⟨_, _, h', hal', h1, h2, h3⟩ => by
        rw [h] at h'; cases h'; rw [hal] at hal'; cases hal'; exact hc ⟨h1, h2, h3⟩)
    | none => isFalse (fun ⟨_, _, h', hal', _⟩ => by rw [h] at h'; cases h'; rw [hal] at hal'; cases hal')
  | ProvAlloc none => isFalse (fun ⟨_, _, h', _⟩ => by rw [h] at h'; cases h')
  | ProvNull => isFalse (fun ⟨_, _, h', _⟩ => by rw [h] at h'; cases h')
  | ProvFnPtr => isFalse (fun ⟨_, _, h', _⟩ => by rw [h] at h'; cases h')

/-- Proof tooling (not an item): Coq's typeclass search unfolds `valid_ptr` to find `and_dec`; Lean's does not. -/
instance (l : loc) (st : heap_state) : Decidable (valid_ptr l st) :=
  inferInstanceAs (Decidable (block_alive l st ∧ heap_state_loc_in_bounds l 0 st))

/-! ** Comparing pointers
  [heap_loc_eq l1 l2] returns whether two pointers compare equal.
  None means that the comparison is undefined. -/
def heap_loc_eq (l1 l2 : loc) (st : heap_state) : Option Bool :=
    -- null pointers are equal
  if decide (l1 = NULL_loc ∧ l2 = NULL_loc) then
    some true
  -- function pointers are different from NULL pointers
  --  TODO: Check that the address of the function pointer is not 0?
  else if decide ((l1 = NULL_loc ∧ l2.1 = ProvFnPtr) ∨ (l1.1 = ProvFnPtr ∧ l2 = NULL_loc)) then
    some false
  -- Allocations are different from NULL pointers. But the comparison
  -- is only defined if the location is in bounds of its allocation.
  else if decide (l1 = NULL_loc) then
    guard (heap_state_loc_in_bounds l2 0 st) *>
    some false
  else if decide (l2 = NULL_loc) then
    guard (heap_state_loc_in_bounds l1 0 st) *>
    some false
  -- Two function pointers compare equal if their address is equal.
  else if decide (l1.1 = ProvFnPtr ∧ l2.1 = ProvFnPtr) then
    some (decide (l1.2 = l2.2))
  else
  -- Two allocations can be compared if they are both alive and in
  -- bounds (it is ok if they have different provenances). Comparison
  -- compares the addresses.
    guard (valid_ptr l1 st) *>
    (guard (valid_ptr l2 st) *>
    some (decide (l1.2 = l2.2)))

/-- Proof tooling (not an item): `option_guard_True'` (a stdpp/list fact the proofs below use). -/
private theorem option_guard_True' {A : Type} (p : Prop) [Decidable p] (x : Option A) :
    p → (guard p *> x) = x := by
  intro hp; simp [guard, hp]; rfl

/-- Proof tooling (not an item): `option_guard_False'` (a stdpp/list fact the proofs below use). -/
private theorem option_guard_False' {A : Type} (p : Prop) [Decidable p] (x : Option A) :
    ¬ p → (guard p *> x) = none := by
  intro hp; simp [guard, hp]; rfl

theorem heap_loc_eq_symmetric (l1 l2 : loc) (st : heap_state) :
    heap_loc_eq l1 l2 st = heap_loc_eq l2 l1 st := by
  have hd : decide (l2.2 = l1.2) = decide (l1.2 = l2.2) := decide_eq_decide.mpr eq_comm
  have hg : ∀ (p q : Prop) [Decidable p] [Decidable q] (x : Option Bool),
      (guard q *> (guard p *> x)) = (guard p *> (guard q *> x)) := by
    intro p q _ _ x
    by_cases hp : p <;> by_cases hq : q <;> simp [guard, hp, hq] <;> rfl
  unfold heap_loc_eq
  rw [hd, hg (valid_ptr l1 st) (valid_ptr l2 st)]
  by_cases h1 : l1 = NULL_loc <;> by_cases h2 : l2 = NULL_loc <;>
    by_cases h3 : l1.1 = ProvFnPtr <;> by_cases h4 : l2.1 = ProvFnPtr <;>
    simp [h1, h2, h3, h4]

theorem heap_loc_eq_NULL_NULL (st : heap_state) :
    heap_loc_eq NULL_loc NULL_loc st = some true := by
  simp [heap_loc_eq]

theorem heap_loc_eq_alloc_NULL (l : loc) (st : heap_state) :
    heap_state_loc_in_bounds l 0 st →
    heap_loc_eq l NULL_loc st = some false := by
  intro hlib
  obtain ⟨aid, haid⟩ := heap_state_loc_in_bounds_has_alloc_id _ _ _ hlib
  have hne : l ≠ NULL_loc := fun e => by rw [e] at haid; cases haid
  have hfn : l.1 ≠ ProvFnPtr := fun e => by rw [e] at haid; cases haid
  simp [heap_loc_eq, hne, hfn, option_guard_True', hlib]

theorem heap_loc_eq_fnptr_NULL (l : loc) (st : heap_state) :
    l.1 = ProvFnPtr →
    heap_loc_eq l NULL_loc st = some false := by
  intro h
  have hne : l ≠ NULL_loc := fun e => by rw [e] at h; cases h
  simp [heap_loc_eq, h, hne]

theorem heap_loc_eq_alloc_alloc (l1 l2 : loc) (st : heap_state) :
    valid_ptr l1 st →
    valid_ptr l2 st →
    heap_loc_eq l1 l2 st = some (decide (l1.2 = l2.2)) := by
  intro hv1 hv2
  obtain ⟨aid1, haid1⟩ := valid_ptr_has_alloc_id _ _ hv1
  obtain ⟨aid2, haid2⟩ := valid_ptr_has_alloc_id _ _ hv2
  have hne1 : l1 ≠ NULL_loc := fun e => by rw [e] at haid1; cases haid1
  have hne2 : l2 ≠ NULL_loc := fun e => by rw [e] at haid2; cases haid2
  have hfn1 : l1.1 ≠ ProvFnPtr := fun e => by rw [e] at haid1; cases haid1
  have hfn2 : l2.1 ≠ ProvFnPtr := fun e => by rw [e] at haid2; cases haid2
  simp [heap_loc_eq, hne1, hne2, hfn1, hfn2, option_guard_True', hv1, hv2]

/-! ** Converting a value to a boolean (for conditionals). -/

def cast_to_bool (ot : op_type) (v : val) (st : heap_state) : Option Bool :=
  match ot with
  | BoolOp   => val_to_bool v
  | IntOp it => val_to_Z v it >>= fun n => some (decide (n ≠ 0))
  | PtrOp    => val_to_loc v >>= fun l => heap_loc_eq l NULL_loc st >>= fun b => some (!b)
  | _        => none

/-! ** MemCast: Transforming bytes read from memory.
  [mem_cast] is corresponds to the [abst] function in the VIP paper.

  [mem_cast] should only be called with length of [v] matching [ot] -/

def mem_cast (v : val) (ot : op_type) (st : (gset addr × heap_state)) : val :=
  (match ot with
  | PtrOp =>
    if let some _ := val_to_loc v then some v else
      -- The following reimplements integer to pointer casts as described in the VIP paper.
      val_to_bytes v >>= fun v' =>
      val_to_Z v' size_t >>= fun a =>
      -- Technically, this clause is redundant since val_to_loc already converts 0 to NULL.
      if decide (a = 0) then
        some (val_of_loc (ProvNull, a))
      else if decide (a ∈ st.1) then
        some (val_of_loc (ProvFnPtr, a))
      else
        let l' := (ProvAlloc (head (provs_in_bytes v)), a)
        if decide (valid_ptr l' st.2) then
          some (val_of_loc l')
        else
          some (val_of_loc (ProvAlloc none, a))
  | IntOp _it => val_to_bytes v
  | BoolOp => if let some _ := val_to_bool v then val_to_bytes v else none
  -- The resize technically should not be necessary since mem_cast
  -- should only be called if the size is equal to the length of the
  -- value. But adding it makes proving mem_cast_length a lot easier.
  | StructOp sl ots => some <| resize v.length MPoison <| mjoin <| zip_with (fun (f : val → val) (x : val) => f x)
      (pad_struct sl.sl_members
                  ((List.map (fun ot => fun v => mem_cast v ot st) ots))
                  (fun ly _ => (replicate (ly_size ly) MPoison)))
      (reshape (List.map ly_size sl.sl_members.*2) v)
  | UntypedOp _ => some v
  ).getD (replicate v.length MPoison)

def mem_cast_id (v : val) (ot : op_type) : Prop :=
  ∀ st, mem_cast v ot st = v

/-- Proof tooling (not an item): `resize_length` (a stdpp/list fact the proofs below use). -/
private theorem resize_length {A : Type} (n : Nat) (y : A) (l : List A) : (resize n y l).length = n := by
  induction l generalizing n with
  | nil => simp [resize]
  | cons x l ih =>
    cases n with
    | zero => rfl
    | succ n => simp [resize, ih]

/-- Proof tooling (not an item): `mapM_length'` (a stdpp/list fact the proofs below use). -/
private theorem mapM_length' {A B : Type} (f : A → Option B) (l : List A) (l' : List B) :
    mapM f l = some l' → l'.length = l.length := by
  induction l generalizing l' with
  | nil => intro h; simp at h; subst h; rfl
  | cons x l ih =>
    intro h
    simp only [mapM, List.mapM_cons] at h
    obtain ⟨y, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ys, hys, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    simp [ih ys hys]

theorem mem_cast_length (v : val) (ot : op_type) (st : gset addr × heap_state) :
    (mem_cast v ot st).length = v.length := by
  cases ot with
  | BoolOp =>
    rw [mem_cast]
    cases val_to_bool v with
    | none => simp
    | some b =>
      cases hv : val_to_bytes v with
      | none => simp
      | some v' => simp; exact mapM_length' _ _ _ hv
  | IntOp it =>
    rw [mem_cast]
    cases hv : val_to_bytes v with
    | none => simp
    | some v' => simp; exact mapM_length' _ _ _ hv
  | PtrOp =>
    rw [mem_cast]
    cases val_to_loc v with
    | some l => rfl
    | none =>
      cases hv : val_to_bytes v with
      | none => simp
      | some v' =>
        have hlen := mapM_length' _ _ _ hv
        simp only [Option.bind_eq_bind, Option.bind_some]
        cases hz : val_to_Z v' size_t with
        | none => simp
        | some a =>
          have hlen' := val_to_Z_length _ _ _ hz
          have hb : bytes_per_int size_t = bytes_per_addr := rfl
          simp only [Option.bind_some]
          split
          · simp [val_of_loc, val_of_loc_n_length]; omega
          · split
            · simp [val_of_loc, val_of_loc_n_length]; omega
            · split
              · simp [val_of_loc, val_of_loc_n_length]; omega
              · simp [val_of_loc, val_of_loc_n_length]; omega
  | StructOp sl ots =>
    rw [mem_cast]
    simp only [Option.getD_some]
    exact resize_length _ _ _
  | UntypedOp ly => rw [mem_cast]; rfl

theorem mem_cast_id_loc (l : loc) :
    mem_cast_id (val_of_loc l) PtrOp := by
  intro st
  simp [mem_cast, val_to_of_loc]

theorem mem_cast_id_int (it : int_type) (v : val) (n : Int) :
    val_to_Z v it = some n →
    mem_cast_id v (IntOp it) := by
  intro hi st
  rw [mem_cast, val_to_bytes_id v it n hi]
  rfl

theorem mem_cast_id_bool (v : val) (b : Bool) :
    val_to_bool v = some b →
    mem_cast_id v BoolOp := by
  intro hb st
  simp [mem_cast, hb, val_to_bytes_id_bool v b hb]

/-- Proof tooling (not an item): `resize_all'` (a stdpp/list fact the proofs below use). -/
private theorem resize_all' {A : Type} (n : Nat) (y : A) (l : List A) :
    n = l.length → resize n y l = l := by
  intro h; subst h
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.length_cons, resize, List.takeD_succ, List.head?_cons, Option.getD_some, List.tail_cons]
    exact congrArg (x :: ·) ih

/-- Proof tooling (not an item): `reshape_join'` (a stdpp/list fact the proofs below use). -/
private theorem reshape_join' {A : Type} (ls : List (List A)) (szs : List Nat) :
    Forall2 (fun (l : List A) (sz : Nat) => l.length = sz) ls szs →
    reshape szs (mjoin ls) = ls := by
  intro h
  induction h with
  | nil => rfl
  | @cons l sz ls szs hl _ ih =>
    show reshape (sz :: szs) (l ++ mjoin ls) = l :: ls
    simp only [reshape]
    rw [List.take_left' hl, List.drop_left' hl, ih]

/-- Proof tooling (not an item): `join_length'` (a stdpp/list fact the proofs below use). -/
private theorem join_length' {A : Type} (ls : List (List A)) (szs : List Nat) :
    Forall2 (fun (l : List A) (sz : Nat) => l.length = sz) ls szs →
    (mjoin ls).length = sum_list szs := by
  intro h
  induction h with
  | nil => rfl
  | @cons l sz ls szs hl _ ih =>
    show (l ++ mjoin ls).length = sz + sum_list szs
    rw [List.length_append, hl, ih]

/-- Proof tooling (not an item): `pad_struct_reshape_lengths` (a stdpp/list fact the proofs below use). -/
private theorem pad_struct_reshape_lengths (s : field_list) (fs : List (val → val)) (v : val) :
    fs.length = (field_names s).length →
    (∀ f, f ∈ fs → ∀ w : val, (f w).length = w.length) →
    (∀ (i : Nat) (v' : val) (n : var_name) (ly : layout),
        reshape (List.map ly_size s.*2) v !! i = some v' → s !! i = some (some n, ly) → v'.length = ly_size ly) →
    Forall2 (fun (l : val) (sz : Nat) => l.length = sz)
      (zip_with (fun (f : val → val) (x : val) => f x)
        (pad_struct s fs (fun ly _ => replicate (ly_size ly) MPoison))
        (reshape (List.map ly_size s.*2) v))
      (List.map ly_size s.*2) := by
  induction s generalizing fs v with
  | nil => intros; exact List.Forall₂.nil
  | cons x s ih =>
    obtain ⟨n, ly⟩ := x
    intro hlen hfs hly
    simp only [List.map_cons, reshape, pad_struct, zip_with, List.zipWith_cons_cons]
    cases n with
    | none =>
      apply List.Forall₂.cons
      · exact List.length_replicate
      · apply ih fs (drop (ly_size ly) v)
        · simpa [field_names, omap] using hlen
        · exact hfs
        · intro i v' n' ly' h1 h2
          exact hly (i+1) v' n' ly' h1 h2
    | some n =>
      cases fs with
      | nil => simp [field_names, omap] at hlen
      | cons f fs =>
        simp only [head, tail, List.head?_cons, Option.getD_some, List.tail_cons]
        apply List.Forall₂.cons
        · rw [hfs f List.mem_cons_self]
          exact hly 0 _ n ly rfl rfl
        · apply ih fs (drop (ly_size ly) v)
          · simpa [field_names, omap] using hlen
          · intro f' hf' w; exact hfs f' (List.mem_cons_of_mem _ hf') w
          · intro i v' n' ly' h1 h2
            exact hly (i+1) v' n' ly' h1 h2

theorem mem_cast_struct_reshape (sl : struct_layout) (v : val) (st : gset addr × heap_state) (ots : List op_type) :
    ots.length = (field_names (sl_members sl)).length →
    has_layout_val v sl →
    (∀ (i : Nat) (v' : val) (n : var_name) (ly : layout),
        reshape (List.map ly_size (sl_members sl).*2) v !! i = some v' →
        sl_members sl !! i = some (some n, ly) →
        has_layout_val v' ly) →
    reshape (List.map ly_size (sl_members sl).*2) (mem_cast v (StructOp sl ots) st) =
    (zip_with (fun (f : val → val) (x : val) => f x)
              (pad_struct (sl_members sl) (List.map (fun ot v => mem_cast v ot st) ots) (fun ly _ => replicate (ly_size ly) MPoison))
              (reshape (List.map ly_size (sl_members sl).*2) v)) := by
  intro hlen hv hly
  have hF := pad_struct_reshape_lengths (sl_members sl) (List.map (fun ot v => mem_cast v ot st) ots) v
    (by rw [List.length_map]; exact hlen)
    (by intro f hf w; obtain ⟨ot, _, rfl⟩ := List.mem_map.mp hf; exact mem_cast_length _ _ _)
    hly
  rw [mem_cast]
  simp only [Option.getD_some]
  rw [resize_all' _ _ _ (by rw [join_length' _ _ hF]; exact hv)]
  exact reshape_join' _ _ hF

/-! ** Allocation and deallocation. -/

inductive alloc_new_block : heap_state → alloc_kind → loc → val → heap_state → Prop
  -- Coq: `let alloc := Allocation l.2 (length v) true kind in …` (a `let` in a constructor type is inlined here; recorded)
  | AllocNewBlock (σ : heap_state) (l : loc) (aid : alloc_id) (kind : alloc_kind) (v : val) :
    l.1 = ProvAlloc (some aid) →
    σ.hs_allocs !! aid = none →
    allocation_in_range (Allocation l.2 v.length true kind) →
    heap_range_free σ.hs_heap l.2 v.length →
    alloc_new_block σ kind l v {
      hs_heap   := heap_alloc l.2 v aid σ.hs_heap,
      hs_allocs := <[aid := Allocation l.2 v.length true kind]> σ.hs_allocs
    }
export alloc_new_block (AllocNewBlock)

inductive alloc_new_blocks : heap_state → alloc_kind → List loc → List val → heap_state → Prop
  | AllocNewBlock_nil (σ : heap_state) (kind : alloc_kind) :
    alloc_new_blocks σ kind [] [] σ
  | AllocNewBlock_cons (σ σ' σ'' : heap_state) (l : loc) (v : val) (ls : List loc) (kind : alloc_kind) (vs : List val) :
    alloc_new_block σ kind l v σ' →
    alloc_new_blocks σ' kind ls vs σ'' →
    alloc_new_blocks σ kind (l :: ls) (v :: vs) σ''
export alloc_new_blocks (AllocNewBlock_nil AllocNewBlock_cons)

inductive free_block : heap_state → alloc_kind → loc → layout → heap_state → Prop
  -- Coq: `let al_alive := Allocation l.2 ly.(ly_size) true kind in let al_dead := … in …` (inlined here; recorded)
  | FreeBlock (σ : heap_state) (l : loc) (aid : alloc_id) (ly : layout) (kind : alloc_kind) (v : val) :
    l.1 = ProvAlloc (some aid) →
    σ.hs_allocs !! aid = some (Allocation l.2 ly.ly_size true kind) →
    v.length = ly.ly_size →
    heap_lookup_loc l v (fun st => st = RSt 0) σ.hs_heap →
    free_block σ kind l ly {
      hs_heap   := heap_free l.2 ly.ly_size σ.hs_heap,
      hs_allocs := <[aid := Allocation l.2 ly.ly_size false kind]> σ.hs_allocs
    }
export free_block (FreeBlock)

inductive free_blocks : heap_state → alloc_kind → List (loc × layout) → heap_state → Prop
  | FreeBlocks_nil (σ : heap_state) (kind : alloc_kind) :
    free_blocks σ kind [] σ
  | FreeBlocks_cons (σ σ' σ'' : heap_state) (l : loc) (ly : layout) (kind : alloc_kind) (ls : List (loc × layout)) :
    free_block σ kind l ly σ' →
    free_blocks σ' kind ls σ'' →
    free_blocks σ kind ((l, ly) :: ls) σ''
export free_blocks (FreeBlocks_nil FreeBlocks_cons)

theorem free_block_inj (hs : heap_state) (l : loc) (ly : layout) (kind : alloc_kind) (hs1 hs2 : heap_state) :
    free_block hs kind l ly hs1 → free_block hs kind l ly hs2 → hs1 = hs2 := by
  intro h1 h2
  cases h1 with
  | FreeBlock _ _ _ _ _ hp1 _ _ _ =>
    cases h2 with
    | FreeBlock _ _ _ _ _ hp2 _ _ _ =>
      rw [hp1] at hp2
      cases hp2
      rfl

theorem free_blocks_inj (hs1 hs2 hs : heap_state) (kind : alloc_kind) (ls : List (loc × layout)) :
    free_blocks hs kind ls hs1 → free_blocks hs kind ls hs2 → hs1 = hs2 := by
  intro h1
  induction h1 generalizing hs2 with
  | FreeBlocks_nil => intro h2; cases h2; rfl
  | FreeBlocks_cons σ σ' σ'' l ly kind ls hb hbs ih =>
    intro h2
    cases h2 with
    | FreeBlocks_cons _ σ2' _ _ _ _ _ hb2 hbs2 =>
      have := free_block_inj _ _ _ _ _ _ hb hb2
      subst this
      exact ih _ hbs2

/-! ** Heap state invariant definition. -/

/-- Predicate stating that every address [a] mapped by the heap of [st] has
a corresponding allocation that encompasses [a] itself. -/
def heap_state_heap_cell_in_range_alloc (st : heap_state) :=
  ∀ a hc,
    st.hs_heap !! a = some hc →
    addr_in_range_alloc a hc.hc_alloc_id st

/-- Predicate stating that every address [a] mapped by the heap of [st] has
a corresponding alive allocation. -/
def heap_state_heap_cell_alloc_alive (st : heap_state) :=
  ∀ (a : addr) (hc : heap_cell),
    st.hs_heap !! a = some hc →
    alloc_id_alive hc.hc_alloc_id st

/-- Predicate stating that all allocations in [st] are in range of memory
that can be allocated. -/
def heap_state_alloc_in_range (st : heap_state) :=
  ∀ (id : alloc_id) (a : allocation),
    st.hs_allocs !! id = some a →
    allocation_in_range a

/-- Predicate stating that alive allocations of [st] are disjoint. -/
def heap_state_alloc_disjoint (st : heap_state) :=
  ∀ id1 id2 a1 a2,
    id1 ≠ id2 →
    st.hs_allocs !! id1 = some a1 →
    st.hs_allocs !! id2 = some a2 →
    alloc_id_alive id1 st →
    alloc_id_alive id2 st →
    a1 ## a2

/-- Predicate stating that every alive allocations in [st] has all of its
addresses mapped in the heap. -/
def heap_state_alloc_alive_in_heap (st : heap_state) :=
  ∀ id alloc,
    st.hs_allocs !! id = some alloc →
    alloc_id_alive id st →
    ∀ a, a ∈ alloc → is_Some (st.hs_heap !! a)

/-- Invariant on the [heap_state] maintained during evaluation. -/
def heap_state_invariant (st : heap_state) : Prop :=
  heap_state_heap_cell_in_range_alloc st ∧
  heap_state_heap_cell_alloc_alive st ∧
  heap_state_alloc_in_range st ∧
  heap_state_alloc_disjoint st ∧
  heap_state_alloc_alive_in_heap st

/-! ** Lemmas about the heap state invariant. -/

theorem heap_state_alloc_alive_free_disjoint (σ : heap_state) (id : alloc_id) (a : addr) (n : Nat) (b : Bool) (kind : alloc_kind) (alloc : allocation) :
    heap_state_alloc_alive_in_heap σ →
    alloc_id_alive id σ →
    heap_range_free σ.hs_heap a n →
    σ.hs_allocs !! id = some alloc →
    Allocation a n b kind ## alloc := by
  intro hin_heap halive hfree hal p hp1 hp2
  obtain ⟨_, hp2'⟩ := hin_heap _ _ hal halive p hp2
  rw [hfree p hp1] at hp2'
  cases hp2'

/-- Proof tooling (not an item): `allocs_lookup_insert_eq` (a stdpp/list fact the proofs below use). -/
private theorem allocs_lookup_insert_eq (m : allocs) (id : alloc_id) (al : allocation) :
    <[id := al]> m !! id = some al := by
  simp [MapInsert.insert, Lookup.lookup]

/-- Proof tooling (not an item): `allocs_lookup_insert_ne` (a stdpp/list fact the proofs below use). -/
private theorem allocs_lookup_insert_ne (m : allocs) (id id' : alloc_id) (al : allocation) :
    id ≠ id' → <[id := al]> m !! id' = m !! id' := by
  intro h
  simp only [MapInsert.insert, Lookup.lookup, Std.ExtTreeMap.insert_eq_insert, Std.ExtTreeMap.getElem?_insert]
  rw [ite_eq_right]
  intro heq; exact h (Std.LawfulEqCmp.eq_of_compare heq)

theorem alloc_new_block_invariant (σ1 σ2 : heap_state) (l : loc) (v : val) (kind : alloc_kind) :
    alloc_new_block σ1 kind l v σ2 →
    heap_state_invariant σ1 →
    heap_state_invariant σ2 := by
  intro hb hinv
  cases hb with
  | AllocNewBlock l aid kind v haid hfresh halloc hrange =>
    obtain ⟨hi1, hi2, hi3, hi4, hi5⟩ := hinv
    -- the allocation ids of the old heap's cells are not `aid`
    have hold : ∀ (a : addr) (hc : heap_cell), σ1.hs_heap !! a = some hc → hc.hc_alloc_id ≠ aid := by
      intro a hc ha heq
      obtain ⟨_, hal, _⟩ := hi1 a hc ha
      rw [heq, hfresh] at hal
      cases hal
    have halive : ∀ id, id ≠ aid →
        (alloc_id_alive id { hs_heap := heap_alloc l.2 v aid σ1.hs_heap, hs_allocs := <[aid := Allocation l.2 v.length true kind]> σ1.hs_allocs } ↔ alloc_id_alive id σ1) := by
      intro id hne
      unfold alloc_id_alive
      simp only [allocs_lookup_insert_ne _ _ _ _ (Ne.symm hne)]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a hc ha
      simp only [heap_alloc] at ha
      by_cases hin : l.2 ≤ a ∧ a < l.2 + v.length
      · rw [heap_update_lookup_in_range _ _ _ _ _ _ hin] at ha
        cases ha
        refine ⟨_, allocs_lookup_insert_eq _ _ _, ?_⟩
        show l.2 ≤ a ∧ a < al_end (Allocation l.2 v.length true kind)
        unfold al_end; exact hin
      · rw [heap_update_lookup_not_in_range _ _ _ _ _ _ (by omega_loc)] at ha
        obtain ⟨al, hal, hain⟩ := hi1 a hc ha
        exact ⟨al, by rw [allocs_lookup_insert_ne _ _ _ _ (Ne.symm (hold a hc ha))]; exact hal, hain⟩
    · intro a hc ha
      simp only [heap_alloc] at ha
      by_cases hin : l.2 ≤ a ∧ a < l.2 + v.length
      · rw [heap_update_lookup_in_range _ _ _ _ _ _ hin] at ha
        cases ha
        exact ⟨_, allocs_lookup_insert_eq _ _ _, rfl⟩
      · rw [heap_update_lookup_not_in_range _ _ _ _ _ _ (by omega_loc)] at ha
        exact (halive _ (hold a hc ha)).mpr (hi2 a hc ha)
    · intro id al hal
      by_cases hid : id = aid
      · subst hid
        rw [allocs_lookup_insert_eq] at hal
        cases hal
        exact halloc
      · rw [allocs_lookup_insert_ne _ _ _ _ (Ne.symm hid)] at hal
        exact hi3 id al hal
    · intro id1 id2 a1 a2 hne hal1 hal2 halive1 halive2
      by_cases hid1 : id1 = aid
      · subst hid1
        rw [allocs_lookup_insert_eq] at hal1
        cases hal1
        rw [allocs_lookup_insert_ne _ _ _ _ hne] at hal2
        exact heap_state_alloc_alive_free_disjoint σ1 id2 l.2 v.length true kind a2 hi5 ((halive id2 (Ne.symm hne)).mp halive2) hrange hal2
      · by_cases hid2 : id2 = aid
        · subst hid2
          rw [allocs_lookup_insert_eq] at hal2
          cases hal2
          rw [allocs_lookup_insert_ne _ _ _ _ (Ne.symm hid1)] at hal1
          have := heap_state_alloc_alive_free_disjoint σ1 id1 l.2 v.length true kind a1 hi5 ((halive id1 hid1).mp halive1) hrange hal1
          exact fun x h1 h2 => this x h2 h1
        · rw [allocs_lookup_insert_ne _ _ _ _ (Ne.symm hid1)] at hal1
          rw [allocs_lookup_insert_ne _ _ _ _ (Ne.symm hid2)] at hal2
          exact hi4 id1 id2 a1 a2 hne hal1 hal2 ((halive id1 hid1).mp halive1) ((halive id2 hid2).mp halive2)
    · intro id al hal halive' a ha
      show is_Some (heap_alloc l.2 v aid σ1.hs_heap !! a)
      simp only [heap_alloc]
      by_cases hin : l.2 ≤ a ∧ a < l.2 + v.length
      · exact ⟨_, heap_update_lookup_in_range _ _ _ _ _ _ hin⟩
      · rw [heap_update_lookup_not_in_range _ _ _ _ _ _ (by omega_loc)]
        by_cases hid : id = aid
        · subst hid
          rw [allocs_lookup_insert_eq] at hal
          cases hal
          exfalso
          apply hin
          exact ha
        · rw [allocs_lookup_insert_ne _ _ _ _ (Ne.symm hid)] at hal
          exact hi5 id al hal ((halive id hid).mp halive') a ha

theorem alloc_new_blocks_invariant (σ1 σ2 : heap_state) (ls : List loc) (vs : List val) (kind : alloc_kind) :
    alloc_new_blocks σ1 kind ls vs σ2 →
    heap_state_invariant σ1 →
    heap_state_invariant σ2 := by
  intro h
  induction h with
  | AllocNewBlock_nil => exact id
  | AllocNewBlock_cons σ σ' σ'' l v ls kind vs hb _ ih =>
    intro hinv; exact ih (alloc_new_block_invariant _ _ _ _ _ hb hinv)

theorem free_block_invariant (σ1 σ2 : heap_state) (l : loc) (ly : layout) (kind : alloc_kind) :
    free_block σ1 kind l ly σ2 →
    heap_state_invariant σ1 →
    heap_state_invariant σ2 := by
  intro hb hinv
  cases hb with
  | FreeBlock l aid ly kind v haid hal hlen hlookup =>
    obtain ⟨hi1, hi2, hi3, hi4, hi5⟩ := hinv
    have halive_a : alloc_id_alive aid σ1 := ⟨_, hal, rfl⟩
    have halive : ∀ id, id ≠ aid →
        (alloc_id_alive id { hs_heap := heap_free l.2 ly.ly_size σ1.hs_heap, hs_allocs := <[aid := Allocation l.2 ly.ly_size false kind]> σ1.hs_allocs } ↔ alloc_id_alive id σ1) := by
      intro id hne
      unfold alloc_id_alive
      simp only [allocs_lookup_insert_ne _ _ _ _ (Ne.symm hne)]
    have hdead : ¬ alloc_id_alive aid { hs_heap := heap_free l.2 ly.ly_size σ1.hs_heap, hs_allocs := <[aid := Allocation l.2 ly.ly_size false kind]> σ1.hs_allocs } := by
      intro ⟨al, hal', halive'⟩
      rw [allocs_lookup_insert_eq] at hal'
      cases hal'
      cases halive'
    -- a cell surviving the free is outside the freed range, and its allocation is not `aid`
    have hcell : ∀ (a : addr) (hc : heap_cell), heap_free l.2 ly.ly_size σ1.hs_heap !! a = some hc →
        σ1.hs_heap !! a = some hc ∧ hc.hc_alloc_id ≠ aid := by
      intro a hc hhc
      by_cases hin : l.2 ≤ a ∧ a < l.2 + ly.ly_size
      · rw [heap_free_lookup_in_range _ _ _ _ hin] at hhc; cases hhc
      · rw [heap_free_lookup_not_in_range _ _ _ _ hin] at hhc
        refine ⟨hhc, ?_⟩
        intro heq
        obtain ⟨al, hal', hain⟩ := hi1 a hc hhc
        rw [heq, hal] at hal'
        cases hal'
        exact hin hain
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a hc hhc
      obtain ⟨hhc', hne⟩ := hcell a hc hhc
      obtain ⟨al, hal', hain⟩ := hi1 a hc hhc'
      exact ⟨al, by rw [allocs_lookup_insert_ne _ _ _ _ (Ne.symm hne)]; exact hal', hain⟩
    · intro a hc hhc
      obtain ⟨hhc', hne⟩ := hcell a hc hhc
      exact (halive _ hne).mpr (hi2 a hc hhc')
    · intro id al hal'
      by_cases hid : id = aid
      · subst hid
        rw [allocs_lookup_insert_eq] at hal'
        cases hal'
        exact hi3 _ (Allocation l.2 ly.ly_size true kind) hal
      · rw [allocs_lookup_insert_ne _ _ _ _ (Ne.symm hid)] at hal'
        exact hi3 id al hal'
    · intro id1 id2 a1 a2 hne hal1 hal2 halive1 halive2
      by_cases hid1 : id1 = aid
      · subst hid1; exact absurd halive1 hdead
      · by_cases hid2 : id2 = aid
        · subst hid2; exact absurd halive2 hdead
        · rw [allocs_lookup_insert_ne _ _ _ _ (Ne.symm hid1)] at hal1
          rw [allocs_lookup_insert_ne _ _ _ _ (Ne.symm hid2)] at hal2
          exact hi4 id1 id2 a1 a2 hne hal1 hal2 ((halive id1 hid1).mp halive1) ((halive id2 hid2).mp halive2)
    · intro id al hal' halive' a ha
      by_cases hid : id = aid
      · subst hid; exact absurd halive' hdead
      · rw [allocs_lookup_insert_ne _ _ _ _ (Ne.symm hid)] at hal'
        have halive'' := (halive id hid).mp halive'
        show is_Some (heap_free l.2 ly.ly_size σ1.hs_heap !! a)
        by_cases hin : l.2 ≤ a ∧ a < l.2 + ly.ly_size
        · exfalso
          exact hi4 id aid al _ hid hal' hal halive'' halive_a a ha hin
        · rw [heap_free_lookup_not_in_range _ _ _ _ hin]
          exact hi5 id al hal' halive'' a ha

theorem free_blocks_invariant (σ1 σ2 : heap_state) (ls : List (loc × layout)) (kind : alloc_kind) :
    free_blocks σ1 kind ls σ2 →
    heap_state_invariant σ1 →
    heap_state_invariant σ2 := by
  intro h
  induction h with
  | FreeBlocks_nil => exact id
  | FreeBlocks_cons σ σ' σ'' l ly kind ls hb _ ih =>
    intro hinv; exact ih (free_block_invariant _ _ _ _ _ hb hinv)

theorem heap_update_heap_cell_in_range_alloc (σ : heap_state) (a : addr) (v1 v2 : val) (Paid : alloc_id → Prop) (Plk : lock_state → Prop) (faid : Option alloc_id → alloc_id) (flk : Option lock_state → lock_state) :
    heap_state_heap_cell_in_range_alloc σ →
    heap_lookup a v1 Paid Plk σ.hs_heap →
    (∀ aid, faid (some aid) = aid) →
    v1.length = v2.length →
    heap_state_heap_cell_in_range_alloc {
      hs_heap := heap_update a v2 faid flk σ.hs_heap,
      hs_allocs := σ.hs_allocs
    } := by
  intro hσ hcontains hfaid hlen a2 hc hh
  by_cases hin : a ≤ a2 ∧ a2 < a + v2.length
  · rw [heap_update_lookup_in_range _ _ _ _ _ _ hin] at hh
    cases hh
    obtain ⟨hc', hhc'⟩ := heap_lookup_is_Some a a2 v1 Paid Plk σ.hs_heap hcontains (by rw [hlen]; exact hin)
    show addr_in_range_alloc a2 (faid (hc_alloc_id <$> (σ.hs_heap !! a2))) _
    rw [hhc']
    simp only [Option.map_eq_map, Option.map_some, hfaid]
    exact hσ a2 hc' hhc'
  · rw [heap_update_lookup_not_in_range _ _ _ _ _ _ (by omega_loc)] at hh
    exact hσ a2 hc hh

theorem heap_update_heap_cell_alloc_alive (σ : heap_state) (a : addr) (v1 v2 : val) (Paid : alloc_id → Prop) (Plk : lock_state → Prop) (faid : Option alloc_id → alloc_id) (flk : Option lock_state → lock_state) :
    heap_state_heap_cell_alloc_alive σ →
    heap_lookup a v1 Paid Plk σ.hs_heap →
    (∀ aid, faid (some aid) = aid) →
    v1.length = v2.length →
    heap_state_heap_cell_alloc_alive {
      hs_heap := heap_update a v2 faid flk σ.hs_heap,
      hs_allocs := σ.hs_allocs
    } := by
  intro hσ hcontains hfaid hlen a2 hc hh
  by_cases hin : a ≤ a2 ∧ a2 < a + v2.length
  · rw [heap_update_lookup_in_range _ _ _ _ _ _ hin] at hh
    cases hh
    obtain ⟨hc', hhc'⟩ := heap_lookup_is_Some a a2 v1 Paid Plk σ.hs_heap hcontains (by rw [hlen]; exact hin)
    show alloc_id_alive (faid (hc_alloc_id <$> (σ.hs_heap !! a2))) _
    rw [hhc']
    simp only [Option.map_eq_map, Option.map_some, hfaid]
    exact hσ a2 hc' hhc'
  · rw [heap_update_lookup_not_in_range _ _ _ _ _ _ (by omega_loc)] at hh
    exact hσ a2 hc hh

theorem heap_update_alloc_alive_in_heap (σ : heap_state) (a : addr) (v1 v2 : val) (Paid : alloc_id → Prop) (Plk : lock_state → Prop) (faid : Option alloc_id → alloc_id) (flk : Option lock_state → lock_state) :
    heap_state_alloc_alive_in_heap σ →
    heap_lookup a v1 Paid Plk σ.hs_heap →
    (∀ aid, faid (some aid) = aid) →
    v1.length = v2.length →
    heap_state_alloc_alive_in_heap {
      hs_heap := heap_update a v2 faid flk σ.hs_heap,
      hs_allocs := σ.hs_allocs
    } := by
  intro hσ _ _ _ id al hal halive p hp
  by_cases hin : a ≤ p ∧ p < a + v2.length
  · exact ⟨_, heap_update_lookup_in_range _ _ _ _ _ _ hin⟩
  · show is_Some (heap_update a v2 faid flk σ.hs_heap !! p)
    rw [heap_update_lookup_not_in_range _ _ _ _ _ _ (by omega_loc)]
    exact hσ id al hal halive p hp

theorem heap_update_heap_state_invariant (σ : heap_state) (a : addr) (v1 v2 : val) (Paid : alloc_id → Prop) (Plk : lock_state → Prop) (faid : Option alloc_id → alloc_id) (flk : Option lock_state → lock_state) :
    heap_state_invariant σ →
    heap_lookup a v1 Paid Plk σ.hs_heap →
    (∀ aid, faid (some aid) = aid) →
    v1.length = v2.length →
    heap_state_invariant {
      hs_heap := heap_update a v2 faid flk σ.hs_heap,
      hs_allocs := σ.hs_allocs
    } := by
  intro ⟨h1, h2, h3, h4, h5⟩ hl hfaid hlen
  exact ⟨heap_update_heap_cell_in_range_alloc _ _ _ _ _ _ _ _ h1 hl hfaid hlen,
         heap_update_heap_cell_alloc_alive _ _ _ _ _ _ _ _ h2 hl hfaid hlen,
         h3, h4,
         heap_update_alloc_alive_in_heap _ _ _ _ _ _ _ _ h5 hl hfaid hlen⟩

end RefinedC.Caesium
