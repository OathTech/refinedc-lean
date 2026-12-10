import RefinedC.Typing
/-!
The side file the Lean-annotated `examples/mutable_map.c` imports (`//@rc::import mutable_map_extra from
RefinedCExamples.examples.mutable_map`): upstream's `examples/proofs/mutable_map/mutable_map_extra.v`
(RefinedC 2e89846b, BSD: docs/licenses/RefinedC-BSD.txt) in Lean.
The definitions are upstream's over the port's counterparts (`gmap`,
`list_find`, `rotate_nat_add`, `List.rotateLeft` for `rotate`, `list_to_map`; stdpp's `rotate_nat_sub` and `rotate_take`,
which the probe lemmas' statements name and the dictionary has no row for, are defined here as what upstream's are, as
`btree_extra.lean` defines `StronglySorted`); the instances are upstream's at upstream's cost; the lemmas' statements
are upstream's, their proofs Lean's where ported. PORTED (the
proofs through the probe's positions, `probe_ref_pos_iff`, instead of stdpp's `rotate_take` theory and `naive_solver`):
`probe_ref_lookup` with the `Local Instance` `simpl_both_probe_ref_Some` and its `_sym`, `probe_ref_Empty_inv_upd`,
`fsm_invariant_init`, `fsm_invariant_partial_alter`, `fsm_invariant_insert`, `fsm_invariant_alter`,
`fsm_invariant_delete`, `simpl_and_fsm_invariant_alter` (stdpp's `alter (λ _, ty)` read as the port's `partial_alter
(Option.map fun _ => ty)`, the source's holes' spelling). NOT PORTED: `probe_ref_go_next_take`,
`probe_ref_take_Some`, `probe_ref_find_entry`, `fsm_copy_entries_id`, `fsm_copy_entries_not_add`, `fsm_copy_entries_add`
(`:284`, `:294`). THE HOLES THAT NAME THEM:
`mutable_map.c`'s `rc::lemmas`/`rc::tactics` holes naming an unported lemma — `probe_ref_take_Some` (`:127`),
`probe_ref_go_next_take` (`:129`), `fsm_copy_entries_not_add`/`_add`/`_id` (`:234–238`) — are kept as upstream's script,
each marked a stand-in in the source: on the port's fronts an unknown name is class 3, so such a hole STOPS the proof
with `Unknown identifier` when reached (the fail-closed rule), where the host's `try` would absorb it silently.
The four `lithium/base.v` lemmas the holes also name (`list_subequiv_split`,
`length_filter_replicate_True`, `length_filter_insert`; `keep_factor2_leq` in `tutorial/t04_alloc.c:20`), are
the port's (`RefinedC/Lithium/base.lean`, ported by use; `length_filter_insert` at the
insert spelling). PORTED by the dictionary:
stdpp's `lookup_lt_is_Some_2` (`list_basics.v`), the lemma `rc::lemmas` names at `:125`, as `lookup_lt_is_Some_2` below
over the port's `is_Some` (`RefinedC/Caesium/base.lean`). PORTED (`fsm_remove` needs it:
upstream applies `simpl_lookup_fsm_map_and` there): `fsm_invariant_lookup`
with a Lean proof through `list_find_Some_iff`, and on it `simpl_lookup_fsm_map_and` and its `_sym`, as upstream states
them. REGISTERED: `Ltac can_solve_hook ::= naive_solve`
(`:5`) — `typing/naive_simpl.v` ported as `RefinedC/Typing/NaiveSimpl.lean`, the override set on the port's hook ref at
the end of this file as the consumer's side file sets its own (`RefinedCExamples/extra/t01_side/t01_side_extra.lean`),
holding for every module that imports this one (the hooks' caveat, `RefinedC/Lithium/hooks.lean`). The `Local` registrations
(`Local Typeclasses Opaque fsm_invariant`/`probe_ref`, the `Local Instance`/`Local Existing Instance` of the `list_find`
and `probe_ref` simplifications) are the section's own and unobservable from an importer; here those instances are
`local` likewise. `Global Opaque fsm_copy_entries slot_for_key_ref` seals nothing (`Opaque` is a strategy hint: plain defs).
-/
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing Iris
-- L-namespace: a side file declares in the namespace of its module path, as the printed modules do
namespace RefinedCExamples.examples.mutable_map.mutable_map_extra

section defs
variable {GF : BundledGFunctors} [TypeG GF]

/-- `mutable_map_extra.v:10`. -/
inductive item_ref (GF : BundledGFunctors) [TypeG GF] : Type where
  | Empty
  | Entry (key : Int) (ty : RefinedType GF)
  | Tombstone (key : Int)

/-- `:15`: `Decision (x = Empty)` (the dictionary's `Decidable`). -/
instance item_ref_empty_dec (x : item_ref GF) : Decidable (x = .Empty) :=
  match x with
  | .Empty => isTrue rfl
  | .Entry _ _ => isFalse (by intro h; cases h)
  | .Tombstone _ => isFalse (by intro h; cases h)

/-- `:18`. -/
def slot_for_key_ref (key : Int) (len : Nat) : Nat := (Z.modulo key len).toNat

/-- `:21`. -/
def probe_ref_found (key : Int) (x : item_ref GF) : Prop :=
  match x with
  | .Empty => True
  | .Entry k _ => key = k
  | .Tombstone k => key = k

/-- `:28`. -/
instance probe_ref_found_decision (key : Int) (x : item_ref GF) : Decidable (probe_ref_found key x) :=
  match x with
  | .Empty => isTrue trivial
  | .Entry k _ => inferInstanceAs (Decidable (key = k))
  | .Tombstone k => inferInstanceAs (Decidable (key = k))

/-- `:32`–`:38`. -/
def item_ref_to_ty (x : item_ref GF) : Option (RefinedType GF) :=
  match x with | .Entry _ ty => some ty | _ => none
def item_ref_set_ty (x : item_ref GF) (ty : RefinedType GF) : item_ref GF :=
  match x with | .Entry key _ => .Entry key ty | _ => x
def item_ref_to_key (x : item_ref GF) : Option Int :=
  match x with | .Entry key _ => some key | .Tombstone key => some key | _ => none

/-- `:40`. -/
def probe_ref_go (key : Int) (items : List (item_ref GF)) : Option (Nat × item_ref GF) :=
  list_find (probe_ref_found key) items
/-- `:42`: `prod_map (λ idx, rotate_nat_add hash idx (length items)) id <$> probe_ref_go key (rotate hash items)`. -/
def probe_ref (key : Int) (items : List (item_ref GF)) : Option (Nat × item_ref GF) :=
  let hash := slot_for_key_ref key items.length
  (fun p : Nat × item_ref GF => (rotate_nat_add hash p.1 items.length, p.2)) <$> probe_ref_go key (items.rotateLeft hash)

/-- `:47`. -/
def probe_ref_Empty_inv (key : Int) (items : List (item_ref GF)) : Prop :=
  ∀ i ir, items[i]? = some ir → item_ref_to_key ir = some key → probe_ref key items = some (i, ir)

/-- `:50`. -/
def fsm_invariant (mp : gmap Int (RefinedType GF)) (items : List (item_ref GF)) : Prop :=
  (∀ key ty, mp[key]? = some ty ↔ ∃ i, probe_ref key items = some (i, .Entry key ty)) ∧
  (∀ key, probe_ref_Empty_inv key items)

/-- stdpp's `lookup_lt_is_Some_2 : i < length l → is_Some (l !! i)` (`list_basics.v`), the lemma the source's `rc::lemmas` at `:126`
names, under the dictionary (`l !! i` ↦ `l[i]?`, `is_Some` the port's); the proof Lean's. -/
theorem lookup_lt_is_Some_2 {A : Type} (l : List A) (i : Nat) : i < l.length → is_Some l[i]? :=
  fun h => ⟨l[i], List.getElem?_eq_getElem h⟩

/-- `:56`: `key `rem` len = slot_for_key_ref key len` for `0 ≤ key`, `0 < len`. -/
theorem slot_for_key_ref_unfold_rem (key : Int) (len : Nat) (hk : 0 ≤ key) (hl : 0 < len) :
    Z.rem key len = (slot_for_key_ref key len : Int) := by
  unfold slot_for_key_ref
  have hb := Z.modulo_pos_bound key len (by omega)
  have : Z.rem key len = Z.modulo key len := by
    show Int.tmod key len = Int.fmod key len
    rw [Int.tmod_eq_emod_of_nonneg hk, Int.fmod_eq_emod_of_nonneg key (by omega)]
  omega

/-- `:61`. -/
theorem slot_for_key_ref_length (key : Int) (n : Nat) (h : 0 < n) : slot_for_key_ref key n < n := by
  unfold slot_for_key_ref
  have := Z.modulo_pos_bound key n (by omega)
  omega

/-- `:65`: `Global Instance … SimplBoth (slot_for_key_ref key n < n) (0 < n)` (cost 0). -/
@[li_instance] instance (priority := 1001 - 0) simpl_both_slot_for_key_ref_length (key : Int) (n : Nat) :
    SimplBoth (slot_for_key_ref key n < n) (0 < n) :=
  fun _ => ⟨⟨fun h => by unfold slot_for_key_ref at h; omega, fun h => slot_for_key_ref_length key n h⟩⟩

/-- `:74`–`:86` (a `Local Instance` and its `_sym`, `Local Existing Instance`): stdpp's `list_find_Some'`/`list_find_None`
over the port's `list_find`, proved here. -/
theorem list_find_Some_iff {A : Type} (P : A → Prop) [DecidablePred P] (l : List A) (x : Nat × A) :
    list_find P l = some x ↔ l[x.1]? = some x.2 ∧ P x.2 ∧ ∀ y ∈ l.take x.1, ¬ P y := by
  induction l generalizing x with
  | nil => simp [list_find]
  | cons a l ih =>
    obtain ⟨i, y⟩ := x
    simp only [list_find]
    split
    · rename_i hp
      constructor
      · intro h; cases h; exact ⟨rfl, hp, by simp⟩
      · rintro ⟨hl, _, hn⟩
        cases i with
        | zero => simp at hl; subst hl; rfl
        | succ i => exact absurd hp (hn a (by simp))
    · rename_i hp
      constructor
      · intro h
        cases hfind : list_find P l with
        | none => simp [hfind] at h
        | some p =>
          rw [hfind] at h
          have h' : some (p.1 + 1, p.2) = some (i, y) := h
          cases h'
          obtain ⟨h1, h2, h3⟩ := (ih p).mp hfind
          refine ⟨by simpa using h1, h2, ?_⟩
          intro y hy
          simp only [List.take_succ_cons, List.mem_cons] at hy
          rcases hy with rfl | hy
          · exact hp
          · exact h3 y hy
      · rintro ⟨hl, hpy, hn⟩
        cases i with
        | zero => simp at hl; subst hl; exact absurd hpy hp
        | succ i =>
          have := (ih (i, y)).mpr ⟨by simpa using hl, hpy, fun z hz => hn z (by simp [hz])⟩
          simp [this]

theorem list_find_None_iff {A : Type} (P : A → Prop) [DecidablePred P] (l : List A) :
    list_find P l = none ↔ ∀ y ∈ l, ¬ P y := by
  induction l with
  | nil => simp [list_find]
  | cons a l ih =>
    simp only [list_find]
    split
    · rename_i hp
      constructor
      · intro h; cases h
      · intro h; exact absurd hp (h a (by simp))
    · rename_i hp
      constructor
      · intro h y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hp
        · cases hfind : list_find P l with
          | none => exact (ih.mp hfind) y hy
          | some p => simp [hfind] at h
      · intro h
        have : list_find P l = none := ih.mpr fun y hy => h y (by simp [hy])
        simp [this]

local instance simpl_both_list_find_Some {A : Type} (P : A → Prop) [DecidablePred P] (x : Nat × A) (l : List A) :
    SimplBoth (list_find P l = some x) (l[x.1]? = some x.2 ∧ P x.2 ∧ ∀ y ∈ l.take x.1, ¬ P y) :=
  fun _ => ⟨⟨(list_find_Some_iff P l x).mp, (list_find_Some_iff P l x).mpr⟩⟩
local instance simpl_both_list_find_None {A : Type} (P : A → Prop) [DecidablePred P] (l : List A) :
    SimplBoth (list_find P l = none) (∀ y ∈ l, ¬ P y) :=
  fun _ => ⟨⟨(list_find_None_iff P l).mp, (list_find_None_iff P l).mpr⟩⟩


/-! stdpp's `rotate_nat_sub` and `rotate_take` (no dictionary row: upstream's dependency, defined here as what it is), then
proof tooling (not items) — the rotation arithmetic in natural numbers, the lookup of a rotation, the membership of a
`rotate_take`, and the probe read off its positions (`probe_ref_pos_iff`), the one lemma every probe proof below goes
through. -/

/-- stdpp `numbers.v`: `rotate_nat_sub base offset len := Z.to_nat ((Z.of_nat len + Z.of_nat offset - Z.of_nat base) `mod`
Z.of_nat len)`, over the port's `Z.modulo` as `rotate_nat_add` is (`RefinedC/Lithium/base.lean`). -/
def rotate_nat_sub (base offset len : Nat) : Nat :=
  (Z.modulo ((len : Int) + (offset : Int) - (base : Int)) (len : Int)).toNat

/-- stdpp `list.v`: `rotate_take s e l := take (rotate_nat_sub s e (length l)) (rotate s l)`. -/
def rotate_take {A : Type} (s e : Nat) (l : List A) : List A :=
  (l.rotateLeft s).take (rotate_nat_sub s e l.length)

theorem rotate_nat_add_eq (b o len : Nat) : rotate_nat_add b o len = (b + o) % len := by
  unfold rotate_nat_add RefinedC.Caesium.Z.modulo
  rw [Int.fmod_eq_emod, ite_eq_left (Or.inl (Int.natCast_nonneg len)), Int.add_zero, ← Int.natCast_add,
    ← Int.natCast_emod, Int.toNat_natCast]

theorem rotate_nat_sub_eq (b o len : Nat) (hb : b ≤ len + o) : rotate_nat_sub b o len = (len + o - b) % len := by
  unfold rotate_nat_sub RefinedC.Caesium.Z.modulo
  have : (len : Int) + o - b = ((len + o - b : Nat) : Int) := by omega
  rw [this, Int.fmod_eq_emod, ite_eq_left (Or.inl (Int.natCast_nonneg len)), Int.add_zero,
    ← Int.natCast_emod, Int.toNat_natCast]

theorem mod_two_cases (x len : Nat) (h : x < 2 * len) :
    (x < len ∧ x % len = x) ∨ (len ≤ x ∧ x % len = x - len) := by
  rcases Nat.lt_or_ge x len with h1 | h1
  · exact Or.inl ⟨h1, Nat.mod_eq_of_lt h1⟩
  · exact Or.inr ⟨h1, by rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]⟩

theorem rotate_nat_sub_lt (s e len : Nat) (hl : 0 < len) : rotate_nat_sub s e len < len := by
  unfold rotate_nat_sub
  have := Z.modulo_pos_bound ((len : Int) + e - s) len (by omega)
  omega

theorem rotate_nat_add_lt (s o len : Nat) (hl : 0 < len) : rotate_nat_add s o len < len := by
  rw [rotate_nat_add_eq]; exact Nat.mod_lt _ hl

/-- `(s + j) % len = n ↔ j = rotate_nat_sub s n len` for `s`, `j`, `n` below `len`. -/
theorem rotate_pos_eq_iff (s j n len : Nat) (hs : s < len) (hj : j < len) (hn : n < len) :
    (s + j) % len = n ↔ j = rotate_nat_sub s n len := by
  rw [rotate_nat_sub_eq _ _ _ (by omega)]
  rcases mod_two_cases (s + j) len (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  rcases mod_two_cases (len + n - s) len (by omega) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega

theorem rotate_nat_add_sub (s o len : Nat) (hs : s < len) (ho : o < len) :
    rotate_nat_sub s (rotate_nat_add s o len) len = o := by
  have := (rotate_pos_eq_iff s o (rotate_nat_add s o len) len hs ho (rotate_nat_add_lt s o len (by omega))).mp
    (rotate_nat_add_eq s o len).symm
  exact this.symm

theorem rotate_nat_sub_add (s o len : Nat) (hs : s < len) (ho : o < len) :
    rotate_nat_add s (rotate_nat_sub s o len) len = o := by
  rw [rotate_nat_add_eq]
  exact (rotate_pos_eq_iff s (rotate_nat_sub s o len) o len hs (rotate_nat_sub_lt s o len (by omega)) ho).mpr rfl

/-- stdpp's `lookup_rotate_l` over Lean core's `rotateLeft`: `(rotate n l) !! i = l !! ((n + i) mod length l)` for `i <
length l`. -/
theorem lookup_rotateLeft {A : Type} (b : Nat) (l : List A) (i : Nat) (hi : i < l.length) :
    (l.rotateLeft b)[i]? = l[(b + i) % l.length]? := by
  unfold List.rotateLeft
  simp only []
  split
  · rename_i hle
    rcases l with _ | ⟨a, _ | ⟨c, l⟩⟩
    · simp at hi
    · simp only [List.length_singleton, Nat.mod_one] at hi ⊢
      have : i = 0 := by omega
      subst this; rfl
    · simp at hle
  · rename_i hgt
    have hpos : 0 < l.length := by omega
    have hk : b % l.length < l.length := Nat.mod_lt _ hpos
    rw [List.getElem?_append]
    simp only [List.length_drop, List.getElem?_drop, List.getElem?_take]
    by_cases h1 : i < l.length - b % l.length
    · rw [ite_eq_left h1]
      have : (b + i) % l.length = b % l.length + i := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (a := i) (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [this]
    · rw [ite_eq_right h1, ite_eq_left (by omega)]
      have : (b + i) % l.length = i - (l.length - b % l.length) := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (a := i) hi, Nat.mod_eq_sub_mod (by omega),
          Nat.mod_eq_of_lt (by omega)]
        omega
      rw [this]

theorem length_rotateLeft' {A : Type} (n : Nat) (l : List A) : (l.rotateLeft n).length = l.length := by
  unfold List.rotateLeft
  simp only []
  split
  · rfl
  · simp only [List.length_append, List.length_drop, List.length_take]
    have := Nat.mod_lt n (by omega : 0 < l.length)
    omega

/-- Membership in `rotate_take s e l`: the elements at the positions `(s + j) % length l` for `j` before
`rotate_nat_sub s e (length l)`. -/
theorem mem_rotate_take_iff {A : Type} (s e : Nat) (l : List A) (y : A) (hl : 0 < l.length) :
    y ∈ rotate_take s e l ↔ ∃ j, j < rotate_nat_sub s e l.length ∧ l[(s + j) % l.length]? = some y := by
  unfold rotate_take
  rw [List.mem_iff_getElem?]
  constructor
  · rintro ⟨j, hj⟩
    rw [List.getElem?_take] at hj
    split at hj
    · rename_i hlt
      refine ⟨j, hlt, ?_⟩
      rw [← lookup_rotateLeft s l j (by have := rotate_nat_sub_lt s e l.length hl; omega)]
      exact hj
    · cases hj
  · rintro ⟨j, hj, hy⟩
    refine ⟨j, ?_⟩
    rw [List.getElem?_take, ite_eq_left hj, lookup_rotateLeft s l j (by have := rotate_nat_sub_lt s e l.length hl; omega)]
    exact hy

/-- `probe_ref` read off its positions: the probe for `key` stops at `n` holding `ir` iff `ir` is found for `key` at `n`
and no position before `n` in the probe order (the `j`-th visited position is `(hash + j) % length l`) holds an item found
for `key`. -/
theorem probe_ref_pos_iff (key : Int) (l : List (item_ref GF)) (n : Nat) (ir : item_ref GF) :
    probe_ref key l = some (n, ir) ↔
    l[n]? = some ir ∧ probe_ref_found key ir ∧ n < l.length ∧
      ∀ j, j < rotate_nat_sub (slot_for_key_ref key l.length) n l.length →
        ∀ y, l[(slot_for_key_ref key l.length + j) % l.length]? = some y → ¬ probe_ref_found key y := by
  rcases Nat.eq_zero_or_pos l.length with hl | hl
  · -- the empty list: the probe is `none` and `l[n]?` is `none`
    rw [List.length_eq_zero_iff] at hl; subst hl
    simp [probe_ref, probe_ref_go, list_find, List.rotateLeft]
  have hhash := slot_for_key_ref_length key l.length hl
  change Option.map (fun p : Nat × item_ref GF => (rotate_nat_add (slot_for_key_ref key l.length) p.1 l.length, p.2))
    (probe_ref_go key (l.rotateLeft (slot_for_key_ref key l.length))) = some (n, ir) ↔ _
  generalize slot_for_key_ref key l.length = hash at hhash ⊢
  have hlen := length_rotateLeft' hash l
  constructor
  · intro h
    rw [Option.map_eq_some_iff] at h
    obtain ⟨⟨j, ir'⟩, hfind, heq⟩ := h
    simp only [Prod.mk.injEq] at heq
    obtain ⟨hn, hir⟩ := heq
    subst hn; subst hir
    obtain ⟨hget, hfound, hbefore⟩ := (list_find_Some_iff _ _ _).mp hfind
    simp only at hget hfound hbefore
    have hj : j < l.length := by
      obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hget
      omega
    rw [lookup_rotateLeft hash l j hj, ← rotate_nat_add_eq] at hget
    refine ⟨hget, hfound, rotate_nat_add_lt hash j l.length hl, ?_⟩
    rw [rotate_nat_add_sub hash j l.length hhash hj]
    intro j' hj' y hy
    apply hbefore y
    rw [List.mem_iff_getElem?]
    refine ⟨j', ?_⟩
    rw [List.getElem?_take, ite_eq_left hj', lookup_rotateLeft hash l j' (by omega)]
    exact hy
  · rintro ⟨hget, hfound, hn, hbefore⟩
    rw [Option.map_eq_some_iff]
    refine ⟨(rotate_nat_sub hash n l.length, ir), ?_, ?_⟩
    · apply (list_find_Some_iff _ _ _).mpr
      have hsub := rotate_nat_sub_lt hash n l.length hl
      refine ⟨?_, hfound, ?_⟩
      · simp only
        rw [lookup_rotateLeft hash l _ hsub, ← rotate_nat_add_eq, rotate_nat_sub_add hash n l.length hhash hn]
        exact hget
      · intro y hy
        rw [List.mem_iff_getElem?] at hy
        obtain ⟨j', hj'⟩ := hy
        rw [List.getElem?_take] at hj'
        split at hj'
        · rename_i hlt
          rw [lookup_rotateLeft hash l j' (by omega)] at hj'
          exact hbefore j' hlt y hj'
        · cases hj'
    · show (rotate_nat_add hash (rotate_nat_sub hash n l.length) l.length, ir) = (n, ir)
      rw [rotate_nat_sub_add hash n l.length hhash hn]

/-- `mutable_map_extra.v:113`: `probe_ref key l = Some x ↔ l !! x.1 = Some x.2 ∧ probe_ref_found key x.2 ∧ (x.1 <
length l)%nat ∧ ∀ y, y ∈ rotate_take (slot_for_key_ref key (length l)) x.1 l → ¬ probe_ref_found key y` — the statement
upstream's; the proof Lean's, through the probe's positions (`probe_ref_pos_iff`). -/
theorem probe_ref_lookup (key : Int) (l : List (item_ref GF)) (x : Nat × item_ref GF) :
    probe_ref key l = some x ↔
    l[x.1]? = some x.2 ∧ probe_ref_found key x.2 ∧ x.1 < l.length ∧
      ∀ y, y ∈ rotate_take (slot_for_key_ref key l.length) x.1 l → ¬ probe_ref_found key y := by
  obtain ⟨n, ir⟩ := x
  rw [probe_ref_pos_iff]
  simp only
  rcases Nat.eq_zero_or_pos l.length with hl | hl
  · constructor
    · rintro ⟨h, -, -, -⟩; obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp h; omega
    · rintro ⟨h, -, -, -⟩; obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp h; omega
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, h3, fun y hy => ?_⟩
    obtain ⟨j, hj, hy⟩ := (mem_rotate_take_iff _ _ _ _ hl).mp hy
    exact h4 j hj y hy
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, h3, fun j hj y hy => ?_⟩
    exact h4 y ((mem_rotate_take_iff _ _ _ _ hl).mpr ⟨j, hj, hy⟩)

/-- `:113`: `Local Instance simpl_both_probe_ref_Some key x l` (cost 0) and its `_sym` (`Local Existing Instance`). -/
@[local li_instance] local instance simpl_both_probe_ref_Some (key : Int) (x : Nat × item_ref GF) (l : List (item_ref GF)) :
    SimplBoth (probe_ref key l = some x) (l[x.1]? = some x.2 ∧ probe_ref_found key x.2 ∧ x.1 < l.length ∧
      ∀ y, y ∈ rotate_take (slot_for_key_ref key l.length) x.1 l → ¬ probe_ref_found key y) :=
  fun _ => ⟨⟨(probe_ref_lookup key l x).mp, (probe_ref_lookup key l x).mpr⟩⟩
@[local li_instance] local instance simpl_both_probe_ref_Some_sym (key : Int) (x : Nat × item_ref GF) (l : List (item_ref GF)) :
    SimplBoth (some x = probe_ref key l) (l[x.1]? = some x.2 ∧ probe_ref_found key x.2 ∧ x.1 < l.length ∧
      ∀ y, y ∈ rotate_take (slot_for_key_ref key l.length) x.1 l → ¬ probe_ref_found key y) :=
  simpl_both_sym Eq (simpl_both_probe_ref_Some key x l)

/-! Proof tooling (not items): the items' keys, the list insert, the map operations. -/

theorem found_of_key (k : Int) (ir : item_ref GF) (h : item_ref_to_key ir = some k) : probe_ref_found k ir := by
  cases ir with
  | Empty => cases h
  | Entry k' ty => exact (Option.some.inj h).symm
  | Tombstone k' => exact (Option.some.inj h).symm

theorem key_of_found (k : Int) (ir : item_ref GF) (hne : ir ≠ .Empty) (h : probe_ref_found k ir) :
    item_ref_to_key ir = some k := by
  cases ir with
  | Empty => exact absurd rfl hne
  | Entry k' ty => exact congrArg some (h : k = k').symm
  | Tombstone k' => exact congrArg some (h : k = k').symm

theorem list_insert_eq_set {A : Type} (l : List A) (i : Nat) (x : A) : (<[i:=x]> l) = l.set i x := rfl

/-- stdpp's `insert` and `delete` on a finite map are `partial_alter`s (`fin_maps.v`: `map_insert`, `map_delete`); over the
port's counterpart (`Std.ExtTreeMap`), by extensionality. -/
theorem insert_eq_partial_alter (k : Int) (v : RefinedType GF) (m : gmap Int (RefinedType GF)) :
    (<[k:=v]> m) = partial_alter (fun _ => some v) k m := by
  apply Std.ExtTreeMap.ext_getElem?
  intro k'
  show (m.insert k v)[k']? = (m.alter k fun _ => some v)[k']?
  rw [Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getElem?_alter]

theorem delete_eq_partial_alter (k : Int) (m : gmap Int (RefinedType GF)) :
    delete k m = partial_alter (fun _ => none) k m := by
  apply Std.ExtTreeMap.ext_getElem?
  intro k'
  show (m.erase k)[k']? = (m.alter k fun _ => none)[k']?
  rw [Std.ExtTreeMap.getElem?_erase, Std.ExtTreeMap.getElem?_alter]

theorem lookup_partial_alter (f : Option (RefinedType GF) → Option (RefinedType GF)) (k k' : Int)
    (m : gmap Int (RefinedType GF)) :
    (partial_alter f k m)[k']? = if k = k' then f m[k]? else m[k']? := by
  show (m.alter k f)[k']? = _
  rw [Std.ExtTreeMap.getElem?_alter]
  simp only [Std.LawfulEqOrd.compare_eq_iff_eq]

/-- `mutable_map_extra.v:134`: the `Empty` invariant survives the insertion of an item with key `key` at the position the
probe for `key` stops at — the statement upstream's, the proof Lean's through the probe's positions. -/
theorem probe_ref_Empty_inv_upd (n : Nat) (key key' : Int) (items : List (item_ref GF)) (ir' ir : item_ref GF) :
    probe_ref_Empty_inv key' items →
    probe_ref key items = some (n, ir') →
    item_ref_to_key ir = some key →
    probe_ref_Empty_inv key' (<[n:=ir]> items) := by
  intro Hinv Hprobe Hkey i ir0 Hl Hk
  rw [list_insert_eq_set] at Hl ⊢
  obtain ⟨hn_get, hn_found, hn_lt, hn_before⟩ := (probe_ref_pos_iff _ _ _ _).mp Hprobe
  have hlen : (items.set n ir).length = items.length := List.length_set ..
  have hl : 0 < items.length := by omega
  have hhash := slot_for_key_ref_length key items.length hl
  rw [probe_ref_pos_iff, hlen]
  by_cases hi : i = n
  · rw [hi] at Hl ⊢
    rw [List.getElem?_set_self hn_lt] at Hl
    have hir : ir = ir0 := Option.some.inj Hl
    subst hir
    have hkk : key = key' := Option.some.inj (Hkey.symm.trans Hk)
    subst hkk
    refine ⟨List.getElem?_set_self hn_lt, found_of_key _ _ Hk, hn_lt, fun j hj y hy => ?_⟩
    have hpos : (slot_for_key_ref key items.length + j) % items.length ≠ n := by
      intro h
      have := (rotate_pos_eq_iff _ _ _ _ hhash
        (by have := rotate_nat_sub_lt (slot_for_key_ref key items.length) n items.length hl; omega) hn_lt).mp h
      omega
    rw [List.getElem?_set_ne (Ne.symm hpos)] at hy
    exact hn_before j hj y hy
  · rw [List.getElem?_set_ne (Ne.symm hi)] at Hl
    have Hp := Hinv i ir0 Hl Hk
    obtain ⟨hi_get, hi_found, hi_lt, hi_before⟩ := (probe_ref_pos_iff _ _ _ _).mp Hp
    refine ⟨by rw [List.getElem?_set_ne (Ne.symm hi)]; exact Hl, hi_found, hi_lt, fun j hj y hy => ?_⟩
    by_cases hpos : (slot_for_key_ref key' items.length + j) % items.length = n
    · rw [hpos, List.getElem?_set_self hn_lt] at hy
      have hy' : ir = y := Option.some.inj hy
      subst hy'
      intro hfound
      have hne : ir ≠ .Empty := by intro h; subst h; cases Hkey
      have hk' := key_of_found key' ir hne hfound
      have hkk : key = key' := Option.some.inj (Hkey.symm.trans hk')
      subst hkk
      have := (Prod.mk.inj (Option.some.inj (Hprobe.symm.trans Hp))).1
      exact hi this.symm
    · rw [List.getElem?_set_ne (Ne.symm hpos)] at hy
      exact hi_before j hj y hy

/-- `:161`: `fsm_invariant mp items → probe_ref key items = Some (n, ir) → o = item_ref_to_ty ir → mp !! key = o` — the
statement upstream's; the proof Lean's: the invariant's first conjunct and the probe's hit (`probe_ref_found key ir`,
read off `probe_ref_go`'s `list_find` through `list_find_Some_iff`), where upstream's goes through `probe_ref_lookup`. -/
theorem fsm_invariant_lookup (mp : gmap Int (RefinedType GF)) (items : List (item_ref GF)) (key : Int) (n : Nat)
    (ir : item_ref GF) (o : Option (RefinedType GF)) :
    fsm_invariant mp items → probe_ref key items = some (n, ir) → o = item_ref_to_ty ir → mp[key]? = o := by
  intro hinv hp ho
  subst ho
  have hfound : probe_ref_found key ir := by
    change Option.map (fun p : Nat × item_ref GF => (rotate_nat_add (slot_for_key_ref key items.length) p.1 items.length, p.2))
      (probe_ref_go key (items.rotateLeft (slot_for_key_ref key items.length))) = some (n, ir) at hp
    cases hgo : probe_ref_go key (items.rotateLeft (slot_for_key_ref key items.length)) with
    | none => rw [hgo] at hp; change none = some (n, ir) at hp; cases hp
    | some q =>
      rw [hgo] at hp
      have hq : q.2 = ir := congrArg Prod.snd (Option.some.inj hp)
      rw [← hq]
      exact ((list_find_Some_iff _ _ q).mp hgo).2.1
  obtain ⟨hinv1, -⟩ := hinv
  cases ir with
  | Entry k ty =>
    have hk : key = k := hfound
    subst hk
    exact (hinv1 key ty).mpr ⟨n, hp⟩
  | Empty =>
    cases h : mp[key]? with
    | none => rfl
    | some ty =>
      obtain ⟨i, hi⟩ := (hinv1 key ty).mp h
      rw [hp] at hi
      cases (Prod.mk.inj (Option.some.inj hi)).2
  | Tombstone k =>
    cases h : mp[key]? with
    | none => rfl
    | some ty =>
      obtain ⟨i, hi⟩ := (hinv1 key ty).mp h
      rw [hp] at hi
      cases (Prod.mk.inj (Option.some.inj hi)).2

/-- `mutable_map_extra.v:171`: `fsm_invariant_init`. -/
theorem fsm_invariant_init (items : List (item_ref GF)) :
    0 < items.length → (∀ i ∈ items, i = .Empty) → fsm_invariant ∅ items := by
  intro _ hall
  refine ⟨fun key ty => ?_, fun key i ir hi hk => ?_⟩
  · constructor
    · intro h
      rw [Std.ExtTreeMap.getElem?_empty] at h
      cases h
    · rintro ⟨i, hi⟩
      obtain ⟨hget, -, -, -⟩ := (probe_ref_pos_iff _ _ _ _).mp hi
      cases hall _ (List.mem_iff_getElem?.mpr ⟨i, hget⟩)
  · have := hall ir (List.mem_iff_getElem?.mpr ⟨i, hi⟩)
    subst this
    cases hk

/-- `mutable_map_extra.v:180`: `fsm_invariant_partial_alter` — the statement upstream's, the proof Lean's. -/
theorem fsm_invariant_partial_alter (key : Int) (mp : gmap Int (RefinedType GF)) (n : Nat) (items : List (item_ref GF))
    (ir ir' : item_ref GF) (f : Option (RefinedType GF) → Option (RefinedType GF)) :
    fsm_invariant mp items →
    probe_ref key items = some (n, ir) →
    (ir' = .Empty → ir = .Empty) →
    probe_ref_found key ir' →
    f (item_ref_to_ty ir) = item_ref_to_ty ir' →
    fsm_invariant (partial_alter f key mp) (<[n:=ir']> items) := by
  intro Hinv Hprobe Hempty Hkey Hf
  have Hmp : mp[key]? = item_ref_to_ty ir := fsm_invariant_lookup mp items key n ir _ Hinv Hprobe rfl
  obtain ⟨hn_get, hn_found, hn_lt, hn_before⟩ := (probe_ref_pos_iff _ _ _ _).mp Hprobe
  have hl : 0 < items.length := by omega
  have hhash := slot_for_key_ref_length key items.length hl
  rw [list_insert_eq_set]
  have hlen : (items.set n ir').length = items.length := List.length_set ..
  by_cases hE : ir' = .Empty
  · -- `ir'` is `Empty`, so `ir` is: the list and the map's lookups are unchanged
    have hirE := Hempty hE
    subst hE; subst hirE
    have hitems : items.set n .Empty = items := by
      apply List.ext_getElem?
      intro i
      by_cases hi : n = i
      · subst hi; rw [List.getElem?_set_self hn_lt]; exact hn_get.symm
      · rw [List.getElem?_set_ne hi]
    have hmap : ∀ k : Int, (partial_alter f key mp)[k]? = mp[k]? := by
      intro k; rw [lookup_partial_alter]
      split
      · rename_i h; subst h; rw [Hmp, Hf]
      · rfl
    rw [hitems]
    obtain ⟨Hinv1, Hinv2⟩ := Hinv
    exact ⟨fun k ty => by rw [hmap k]; exact Hinv1 k ty, Hinv2⟩
  · have Hkey' : item_ref_to_key ir' = some key := key_of_found key ir' hE Hkey
    obtain ⟨Hinv1, Hinv2⟩ := Hinv
    refine ⟨fun key' ty => ?_, fun key' => ?_⟩
    · rw [lookup_partial_alter]
      by_cases hk : key = key'
      · subst hk
        rw [ite_eq_left rfl, Hmp, Hf]
        -- the probe for `key` in the new list stops at `n`, holding `ir'`
        have hprobe' : probe_ref key (items.set n ir') = some (n, ir') := by
          rw [probe_ref_pos_iff, hlen]
          refine ⟨List.getElem?_set_self hn_lt, Hkey, hn_lt, fun j hj y hy => ?_⟩
          have hpos : (slot_for_key_ref key items.length + j) % items.length ≠ n := by
            intro h
            have := (rotate_pos_eq_iff _ _ _ _ hhash
              (by have := rotate_nat_sub_lt (slot_for_key_ref key items.length) n items.length hl; omega) hn_lt).mp h
            omega
          rw [List.getElem?_set_ne (Ne.symm hpos)] at hy
          exact hn_before j hj y hy
        constructor
        · intro h
          refine ⟨n, ?_⟩
          rw [hprobe']
          cases ir' with
          | Empty => cases h
          | Entry k ty' =>
            have h1 : ty' = ty := Option.some.inj h
            have h2 : key = k := Hkey
            subst h1; subst h2; rfl
          | Tombstone k => cases h
        · rintro ⟨i, hi⟩
          rw [hprobe'] at hi
          rw [(Prod.mk.inj (Option.some.inj hi)).2]; rfl
      · rw [ite_eq_right hk, Hinv1 key' ty]
        -- the probe for `key'` stops at the same position in both lists
        apply exists_congr; intro i
        rw [probe_ref_pos_iff, probe_ref_pos_iff, hlen]
        constructor
        · rintro ⟨hi_get, hi_found, hi_lt, hi_before⟩
          have hin : i ≠ n := by
            intro h; subst h
            rw [hn_get] at hi_get
            have := Option.some.inj hi_get
            subst this
            exact hk hn_found
          refine ⟨by rw [List.getElem?_set_ne (Ne.symm hin)]; exact hi_get, hi_found, hi_lt, fun j hj y hy => ?_⟩
          by_cases hpos : (slot_for_key_ref key' items.length + j) % items.length = n
          · rw [hpos, List.getElem?_set_self hn_lt] at hy
            have hy' : ir' = y := Option.some.inj hy
            subst hy'
            intro hfound
            exact hk (Option.some.inj (Hkey'.symm.trans (key_of_found key' ir' hE hfound)))
          · rw [List.getElem?_set_ne (Ne.symm hpos)] at hy
            exact hi_before j hj y hy
        · rintro ⟨hi_get, hi_found, hi_lt, hi_before⟩
          have hin : i ≠ n := by
            intro h; subst h
            rw [List.getElem?_set_self hn_lt] at hi_get
            have := Option.some.inj hi_get
            subst this
            exact hk Hkey
          rw [List.getElem?_set_ne (Ne.symm hin)] at hi_get
          refine ⟨hi_get, hi_found, hi_lt, fun j hj y hy => ?_⟩
          by_cases hpos : (slot_for_key_ref key' items.length + j) % items.length = n
          · rw [hpos, hn_get] at hy
            have hy' : ir = y := Option.some.inj hy
            subst hy'
            intro hfound
            by_cases hirE : ir = .Empty
            · -- `Empty` at `n`, visited before `i` by the probe for `key'`: against the `Empty` invariant of `items`
              have Hp := Hinv2 key' i (.Entry key' ty) hi_get rfl
              obtain ⟨-, -, -, hp_before⟩ := (probe_ref_pos_iff _ _ _ _).mp Hp
              exact hp_before j hj ir (by rw [hpos]; exact hn_get) hfound
            · exact hk (Option.some.inj ((key_of_found key ir hirE hn_found).symm.trans
                (key_of_found key' ir hirE hfound)))
          · exact hi_before j hj y (by rw [List.getElem?_set_ne (Ne.symm hpos)]; exact hy)
    · exact probe_ref_Empty_inv_upd n key key' items ir ir' (Hinv2 key') Hprobe Hkey'

/-- `mutable_map_extra.v:215`: `fsm_invariant_insert`. -/
theorem fsm_invariant_insert (key : Int) (ty : RefinedType GF) (mp : gmap Int (RefinedType GF)) (n : Nat)
    (items : List (item_ref GF)) (ir : item_ref GF) :
    fsm_invariant mp items → probe_ref key items = some (n, ir) →
    fsm_invariant (<[key:=ty]> mp) (<[n:=.Entry key ty]> items) := by
  intro Hinv Hprobe
  rw [insert_eq_partial_alter]
  exact fsm_invariant_partial_alter key mp n items ir (.Entry key ty) (fun _ => some ty) Hinv Hprobe
    (fun h => by cases h) rfl rfl

/-- `mutable_map_extra.v:222`: `fsm_invariant_alter` (stdpp's `alter (λ _, ty) key mp` as the port's `partial_alter
(Option.map fun _ => ty) key mp`, the dictionary's reading the source's holes use). -/
theorem fsm_invariant_alter (key : Int) (ty : RefinedType GF) (mp : gmap Int (RefinedType GF)) (n : Nat)
    (items : List (item_ref GF)) (ir ir' : item_ref GF) :
    fsm_invariant mp items → probe_ref key items = some (n, ir) → ir' = item_ref_set_ty ir ty →
    fsm_invariant (partial_alter (Option.map fun _ => ty) key mp) (<[n:=ir']> items) := by
  intro Hinv Hprobe hir'
  subst hir'
  obtain ⟨-, hfound, -, -⟩ := (probe_ref_pos_iff _ _ _ _).mp Hprobe
  apply fsm_invariant_partial_alter key mp n items ir _ _ Hinv Hprobe
  · cases ir with
    | Empty => intro _; rfl
    | Entry k t => intro h; cases h
    | Tombstone k => intro h; cases h
  · cases ir <;> exact hfound
  · cases ir <;> rfl

/-- `mutable_map_extra.v:233`: `fsm_invariant_delete`. -/
theorem fsm_invariant_delete (key : Int) (mp : gmap Int (RefinedType GF)) (n : Nat) (items : List (item_ref GF))
    (ir ir' : item_ref GF) :
    fsm_invariant mp items → probe_ref key items = some (n, ir) → item_ref_to_ty ir' = none →
    item_ref_to_key ir' = some key ∨ item_ref_to_key ir' = item_ref_to_key ir →
    fsm_invariant (delete key mp) (<[n:=ir']> items) := by
  intro Hinv Hprobe hty hkey
  rw [delete_eq_partial_alter]
  obtain ⟨-, hfound, -, -⟩ := (probe_ref_pos_iff _ _ _ _).mp Hprobe
  apply fsm_invariant_partial_alter key mp n items ir ir' (fun _ => none) Hinv Hprobe
  · intro h; subst h
    rcases hkey with h | h
    · cases h
    · cases ir with
      | Empty => rfl
      | Entry k t => cases h
      | Tombstone k => cases h
  · cases ir' with
    | Empty => trivial
    | Entry k t => cases hty
    | Tombstone k =>
      show key = k
      rcases hkey with h | h
      · exact (Option.some.inj h).symm
      · cases ir with
        | Empty => cases h
        | Entry k' t => exact (hfound : key = k').trans (Option.some.inj h).symm
        | Tombstone k' => exact (hfound : key = k').trans (Option.some.inj h).symm
  · exact hty.symm

-- `items` and `n` are determined by the `TCFastDone` premises (upstream's `fast_done` instantiates them from the context).
/-- `:244`: `Global Instance simpl_lookup_fsm_map_and mp key items n ir o `{!TCFastDone (fsm_invariant mp items)}
`{!TCFastDone (probe_ref key items = Some (n, ir))} : SimplBoth (mp !! key = o) (item_ref_to_ty ir = o)` — no cost stated:
two premises and two missing binders (`items`, `n`: mentioned by the premises' types, not the conclusion), cost 4 by the
engine's reading of Coq's computed cost (a specification note of the original development, "the number of premises plus the
number of missing binders"). -/
@[li_instance] instance (priority := 1001 - 4) simpl_lookup_fsm_map_and (mp : gmap Int (RefinedType GF)) (key : Int)
    (items : List (item_ref GF)) (n : Nat) (ir : item_ref GF) (o : Option (RefinedType GF))
    [h1 : TCFastDone (fsm_invariant mp items)] [h2 : TCFastDone (probe_ref key items = some (n, ir))] :
    SimplBoth (mp[key]? = o) (item_ref_to_ty ir = o) :=
  fun _ =>
    have hl := congrArg (fun x => x = o) (fsm_invariant_lookup mp items key n ir (item_ref_to_ty ir) h1.tc_fast_done h2.tc_fast_done rfl)
    ⟨⟨hl.mp, hl.mpr⟩⟩
/-- `:247`–`:249`: `simpl_both_sym (=) (simpl_lookup_fsm_map_and mp key items n ir o)`, `Global Existing Instance` — the
same binders, cost 4 likewise. -/
@[li_instance] instance (priority := 1001 - 4) simpl_lookup_fsm_map_and_sym (mp : gmap Int (RefinedType GF)) (key : Int)
    (items : List (item_ref GF)) (n : Nat) (ir : item_ref GF) (o : Option (RefinedType GF))
    [TCFastDone (fsm_invariant mp items)] [TCFastDone (probe_ref key items = some (n, ir))] :
    SimplBoth (o = mp[key]?) (item_ref_to_ty ir = o) :=
  simpl_both_sym Eq (simpl_lookup_fsm_map_and mp key items n ir o)

-- `mp2` is determined by the `TCFastDone` premise (upstream's `fast_done` instantiates it from the context).
/-- `:251`: `SimplAndUnsafe (fsm_invariant mp1 items) (mp1 = mp2) | 50` under `IsEx mp1` and `TCFastDone (fsm_invariant mp2
items)` (an explicit cost 50). -/
@[li_instance] instance (priority := 1001 - 50) simpl_fsm_invariant_and (mp1 mp2 : gmap Int (RefinedType GF)) (items : List (item_ref GF))
    [IsEx mp1] [h : TCFastDone (fsm_invariant mp2 items)] : SimplAndUnsafe (fsm_invariant mp1 items) (mp1 = mp2) :=
  ⟨fun he => he ▸ h.tc_fast_done⟩

/-- `:255`: `Global Instance simpl_and_fsm_invariant_alter key ty mp n items ir ir' : TCFastDone (probe_ref key items = Some
(n, ir)) → SimplAndUnsafe (fsm_invariant (alter (λ _, ty) key mp) (<[n:=ir']> items)) (fsm_invariant mp items ∧ ir' =
item_ref_set_ty ir ty)` — no cost stated: one premise and one missing binder (`ir`), cost 2 by the engine's reading. -/
@[li_instance] instance (priority := 1001 - 2) simpl_and_fsm_invariant_alter (key : Int) (ty : RefinedType GF)
    (mp : gmap Int (RefinedType GF)) (n : Nat) (items : List (item_ref GF)) (ir ir' : item_ref GF)
    [h : TCFastDone (probe_ref key items = some (n, ir))] :
    SimplAndUnsafe (fsm_invariant (partial_alter (Option.map fun _ => ty) key mp) (<[n:=ir']> items))
      (fsm_invariant mp items ∧ ir' = item_ref_set_ty ir ty) :=
  ⟨fun ⟨hinv, hir⟩ => fsm_invariant_alter key ty mp n items ir ir' hinv h.tc_fast_done hir⟩


/-- `:263`: `fsm_copy_entries items i`. -/
def fsm_copy_entries (items : List (item_ref GF)) (i : Nat) : gmap Int (RefinedType GF) :=
  list_to_map ((items.take i).reverse.flatMap fun im => match im with | .Entry key ty => [(key, ty)] | _ => [])

end defs

-- `:304`: `Global Typeclasses Opaque probe_ref_go fsm_invariant probe_ref fsm_copy_entries`.
hint_opaque probe_ref_go : typeclass_instances
hint_opaque fsm_invariant : typeclass_instances
hint_opaque probe_ref : typeclass_instances
hint_opaque fsm_copy_entries : typeclass_instances

/-- `:5`: `Ltac can_solve_hook ::= naive_solve` — upstream's override of the solver hook (hooks.v:7) by
`typing/naive_simpl.v`'s `naive_solve` (`RefinedC.Typing.naive_solve`: `naive_simpl; solve_goal`), set on the port's hook
ref from this side file, as upstream's side file sets it: every proof module importing this file runs it at each
`can_solve` (`liCase`'s pruning, the `using can_solve` rewrites, the `CanSolve` hint). -/
initialize RefinedC.Lithium.can_solve_hook_ref.set RefinedC.Typing.naive_solve
end RefinedCExamples.examples.mutable_map.mutable_map_extra
