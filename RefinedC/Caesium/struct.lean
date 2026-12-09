/-
RefinedC/Caesium/struct.lean — the transcription of RefinedC `theories/caesium/struct.v` (upstream at 2e89846b, BSD:
docs/licenses/RefinedC-BSD.txt); each item's status is recorded in
RefinedC/Caesium/CORRESPONDENCE.md.
-/
import RefinedC.Caesium.base
import RefinedC.Caesium.layout
import RefinedC.Caesium.int_type
import RefinedC.Caesium.loc
set_option autoImplicit false

namespace RefinedC.Caesium

abbrev var_name := String

abbrev field_list := List (Option var_name × layout)

def field_members (s : field_list) : List (var_name × layout) :=
  (omap (fun (n, ly) => (fun n' => (n', ly)) <$> n) s)
def field_names (s : field_list) : List var_name := omap Prod.fst s
def offset_of_idx (s : field_list) (i : Nat) : Nat :=
  sum_list (take i (List.map ly_size s.*2))
def index_of (s : field_list) (n : var_name) : Option Nat :=
  Prod.fst <$> list_find (fun x => x.1 = some n) s
def offset_of (s : field_list) (n : var_name) : Option Nat :=
  (fun idx => offset_of_idx s idx) <$> index_of s n
def field_idx_of_idx (s : field_list) (i : Nat) : Nat :=
  (field_names (take i s)).length
def field_index_of : field_list → var_name → Option Nat
  | [], _ => none
  | (n', _ly) :: s', n => if decide (n' = some n) then some 0 else
                        (if let some _ := n' then Nat.succ else id) <$> field_index_of s' n
def pad_struct {A : Type} : field_list → List A → (layout → A) → List A
  | [], _, _ => []
  | (n, ly) :: s', l, f => (if let some _ := n then (head l).getD (f ly) else f ly) :: pad_struct s' (if let some _ := n then tail l else l) f
def check_fields_aligned : field_list → Nat → Bool
  | [], _ => true
  | (_, ly) :: s', pos => decide (Z.modulo (pos : Int) (ly_align ly : Int) = 0) && check_fields_aligned s' (pos + ly.ly_size)

structure struct_layout where
   sl_members : field_list
   sl_nodup : decide (NoDup (field_names sl_members)) = true
   sl_size : (sum_list (List.map ly_size sl_members.*2) : Int) < max_int size_t + 1
   sl_fields_aligned : check_fields_aligned sl_members 0 = true
export struct_layout (sl_members sl_nodup sl_size sl_fields_aligned)

def layout_of (s : struct_layout) : layout := {
  ly_size := sum_list (List.map ly_size s.sl_members.*2),
  ly_align_log := max_list (List.map ly_align_log s.sl_members.*2)
}

/-- `Coercion layout_of : struct_layout >-> layout`. -/
instance : Coe struct_layout layout := ⟨layout_of⟩

theorem struct_layout_eq (sl1 sl2 : struct_layout) :
    sl1.sl_members = sl2.sl_members →
    sl1 = sl2 := by
  intro h; cases sl1; cases sl2; cases h; rfl

theorem field_members_length (s : field_list) :
    (field_members s).length = (field_names s).length := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    obtain ⟨n, ly⟩ := x
    cases n <;> simp [field_members, field_names, omap] at * <;> simp [ih]

theorem field_members_idx_lookup (s : field_list) (i : Nat) (n : var_name) (ly : layout) :
    s !! i = some (some n, ly) →
    field_members s !! field_idx_of_idx s i = some (n, ly) := by
  induction s generalizing i with
  | nil => intro h; cases i <;> simp [Lookup.lookup] at h
  | cons x s ih =>
    obtain ⟨n', ly'⟩ := x
    intro h
    cases i with
    | zero =>
      simp [Lookup.lookup] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [field_members, field_idx_of_idx, field_names, take, omap, Lookup.lookup]
    | succ i =>
      simp [Lookup.lookup] at h
      have := ih i (by simpa [Lookup.lookup] using h)
      cases n' <;> simp [field_members, field_idx_of_idx, field_names, take, omap, Lookup.lookup] at this ⊢ <;> exact this

theorem field_idx_of_idx_bound (sl : struct_layout) (i : Nat) (n : var_name) (ly : layout) :
    sl_members sl !! i = some (some n, ly) →
    (field_idx_of_idx (sl_members sl) i < (field_names (sl_members sl)).length) := by
  intro h
  have := field_members_idx_lookup _ _ _ _ h
  rw [← field_members_length]
  simp only [Lookup.lookup] at this
  exact List.getElem?_eq_some_iff.mp this |>.1

theorem index_of_cons (n : var_name) (n' : Option var_name) (ly : layout) (s : field_list) :
    index_of ((n',ly)::s) n = (if n' = some n then some 0 else Nat.succ <$> index_of s n) := by
  unfold index_of
  simp only [list_find]
  split
  · rfl
  · cases list_find (fun x => x.1 = some n) s <;> rfl

theorem field_index_of_leq (s : field_list) (n : var_name) (i : Nat) :
    field_index_of s n = some i →
    (i < (field_names s).length) := by
  induction s generalizing i with
  | nil => intro h; simp [field_index_of] at h
  | cons x s ih =>
    obtain ⟨n', ly⟩ := x
    intro h
    simp only [field_index_of] at h
    split at h
    · simp at h; subst h
      rename_i hn; simp at hn; subst hn
      simp [field_names, omap]
    · cases hf : field_index_of s n with
      | none => rw [hf] at h; simp at h
      | some j =>
        rw [hf] at h
        have := ih j hf
        cases n' <;> simp [field_names, omap] at h this ⊢ <;> omega

theorem field_index_of_to_index_of (n : var_name) (s : field_list) (i : Nat) :
    field_index_of s n = some i →
    is_Some (index_of s n) := by
  induction s generalizing i with
  | nil => intro h; simp [field_index_of] at h
  | cons x s ih =>
    obtain ⟨n', ly⟩ := x
    intro h
    rw [index_of_cons]
    simp only [field_index_of] at h
    split at h
    · rename_i hn; simp at hn; subst hn; exact ⟨0, by simp⟩
    · rename_i hn; simp at hn
      cases hf : field_index_of s n with
      | none => rw [hf] at h; simp at h
      | some j =>
        obtain ⟨k, hk⟩ := ih j hf
        rw [ite_eq_right hn, hk]
        exact ⟨k + 1, rfl⟩

theorem pad_struct_length {A : Type} (s : field_list) (l : List A) (f : layout → A) :
    (pad_struct s l f).length = s.length := by
  induction s generalizing l with
  | nil => rfl
  | cons x s ih => obtain ⟨n, ly⟩ := x; cases n <;> simp [pad_struct, ih]

theorem pad_struct_lookup_Some {A : Type} (s : field_list) (l : List A) (f : layout → A) (k : Nat) (x : A) :
    l.length = (field_names s).length →
    (pad_struct s l f !! k = some x ↔
      ∃ n ly, s !! k = some (n, ly) ∧ ((n ≠ none ∧ l !! field_idx_of_idx s k = some x) ∨ (n = none ∧ x = f ly))) := by
  induction s generalizing k l with
  | nil => intro _; simp [pad_struct, Lookup.lookup]
  | cons y s ih =>
    obtain ⟨n, ly⟩ := y
    intro hl
    cases n with
    | some m =>
      cases l with
      | nil => simp [field_names, omap] at hl
      | cons a l =>
        simp [field_names, omap] at hl
        cases k with
        | zero => simp [pad_struct, Lookup.lookup, field_idx_of_idx, field_names, take, omap, head, and_assoc]
        | succ k =>
          have := ih l k hl
          simp [pad_struct, Lookup.lookup, field_idx_of_idx, field_names, take, omap, tail] at this ⊢
          exact this
    | none =>
      simp [field_names, omap] at hl
      cases k with
      | zero =>
        simp [pad_struct, Lookup.lookup, field_idx_of_idx, field_names, take, omap, and_assoc]
        exact ⟨Eq.symm, Eq.symm⟩
      | succ k =>
        have := ih l k hl
        simp [pad_struct, Lookup.lookup, field_idx_of_idx, field_names, take, omap] at this ⊢
        exact this

theorem pad_struct_lookup_field {A : Type} (s : field_list) (l : List A) (f : layout → A) (i j : Nat) (n : var_name) (x : A) :
    index_of s n = some j →
    field_index_of s n = some i →
    l !! i = some x →
    pad_struct s l f !! j = some x := by
  induction s generalizing l i j with
  | nil => intro h; simp [index_of, list_find] at h
  | cons y s ih =>
    obtain ⟨n', ly⟩ := y
    intro hin hf hl
    rw [index_of_cons] at hin
    simp only [field_index_of] at hf
    split at hin
    · rename_i hn
      simp at hin; subst hin
      simp [hn] at hf; subst hf
      subst hn
      cases l with
      | nil => simp [Lookup.lookup] at hl
      | cons a l =>
        simp [Lookup.lookup] at hl; subst hl
        simp [pad_struct, Lookup.lookup, head]
    · rename_i hn
      simp [hn] at hf
      cases hi : index_of s n with
      | none => rw [hi] at hin; simp at hin
      | some j' =>
        rw [hi] at hin; simp at hin; subst hin
        cases hf' : field_index_of s n with
        | none => rw [hf'] at hf; simp at hf
        | some i' =>
          rw [hf'] at hf
          cases n' with
          | none =>
            simp at hf; subst hf
            simp only [pad_struct, Lookup.lookup, List.getElem?_cons_succ]
            exact ih l i' j' hi hf' hl
          | some m =>
            simp at hf; subst hf
            cases l with
            | nil => simp [Lookup.lookup] at hl
            | cons a l =>
              simp only [pad_struct, Lookup.lookup, List.getElem?_cons_succ, tail, List.tail_cons]
              exact ih l i' j' hi hf' (by simpa [Lookup.lookup] using hl)

theorem pad_struct_insert_field {A : Type} (s : field_list) (l : List A) (f : layout → A) (i j : Nat) (n : var_name) (x : A) :
    index_of s n = some j →
    field_index_of s n = some i →
    i < l.length →
    <[j := x]> (pad_struct s l f) = pad_struct s (<[i := x]> l) f := by
  induction s generalizing l i j with
  | nil => intro h; simp [index_of, list_find] at h
  | cons y s ih =>
    obtain ⟨n', ly⟩ := y
    intro hin hf hl
    rw [index_of_cons] at hin
    simp only [field_index_of] at hf
    split at hin
    · rename_i hn
      simp at hin; subst hin
      simp [hn] at hf; subst hf
      subst hn
      cases l with
      | nil => simp at hl
      | cons a l => simp [pad_struct, MapInsert.insert, Insert.insert, head, tail]
    · rename_i hn
      simp [hn] at hf
      cases hi : index_of s n with
      | none => rw [hi] at hin; simp at hin
      | some j' =>
        rw [hi] at hin; simp at hin; subst hin
        cases hf' : field_index_of s n with
        | none => rw [hf'] at hf; simp at hf
        | some i' =>
          rw [hf'] at hf
          cases n' with
          | none =>
            simp at hf; subst hf
            simp only [pad_struct, MapInsert.insert, Insert.insert, List.set_cons_succ]
            have := ih l i' j' hi hf' hl
            simp only [MapInsert.insert, Insert.insert] at this
            rw [this]
          | some m =>
            simp at hf; subst hf
            cases l with
            | nil => simp at hl
            | cons a l =>
              simp only [pad_struct, MapInsert.insert, Insert.insert, List.set_cons_succ, head, tail, List.head?_cons,
                List.tail_cons, Option.getD_some]
              have := ih l i' j' hi hf' (by simp at hl; omega)
              simp only [MapInsert.insert, Insert.insert] at this
              rw [this]

theorem pad_struct_snoc_Some {A : Type} (s : field_list) (n : var_name) (ly : layout) (ls : List A) (l : A) (f : layout → A) :
    (field_names s).length = ls.length →
    pad_struct (s ++ [(some n, ly)]) (ls ++ [l]) f = pad_struct s ls f ++ [l] := by
  induction s generalizing ls with
  | nil =>
    intro h; cases ls with
    | nil => rfl
    | cons _ _ => simp [field_names, omap] at h
  | cons x s ih =>
    obtain ⟨n', ly'⟩ := x
    intro h
    cases n' with
    | none => simp [field_names, omap] at h; simp [pad_struct, ih ls h]
    | some _ =>
      cases ls with
      | nil => simp [field_names, omap] at h
      | cons y ls =>
        simp [field_names, omap] at h
        simp [pad_struct, head, tail, ih ls h]

theorem pad_struct_snoc_None {A : Type} (s : field_list) (ly : layout) (ls : List A) (f : layout → A) :
    pad_struct (s ++ [(none, ly)]) ls f = pad_struct s ls f ++ [f ly] := by
  induction s generalizing ls with
  | nil => rfl
  | cons x s ih => obtain ⟨n, ly'⟩ := x; cases n <;> simp [pad_struct, ih]

theorem offset_of_cons' (n : var_name) (n' : Option var_name) (ly : layout) (s : field_list) :
    offset_of ((n', ly)::s) n = (if n' = some n then some 0 else (fun m => ly_size ly + m) <$> (offset_of s n)) := by
  unfold offset_of
  rw [index_of_cons]
  split
  · simp [offset_of_idx, take]
  · cases index_of s n <;> simp [offset_of_idx, take]

/-- Proof tooling (not an item): a name among the field names is found by `index_of`. -/
private theorem index_of_is_Some_of_mem (n : var_name) (s : field_list) :
    n ∈ field_names s → ∃ k, index_of s n = some k := by
  induction s with
  | nil => intro h; simp [field_names, omap] at h
  | cons x s ih =>
    obtain ⟨n', ly⟩ := x
    intro h
    rw [index_of_cons]
    split
    · exact ⟨0, rfl⟩
    · rename_i hn
      have hin : n ∈ field_names s := by
        cases n' with
        | none => exact h
        | some m =>
          have h' : n ∈ m :: field_names s := h
          rcases List.mem_cons.mp h' with rfl | h'
          · exact absurd rfl hn
          · exact h'
      obtain ⟨k, hk⟩ := ih hin
      exact ⟨k + 1, by rw [hk]; rfl⟩

theorem offset_of_cons (n : var_name) (n' : Option var_name) (ly : layout) (s : field_list) :
    n' = some n ∨ n ∈ field_names s →
    (offset_of ((n', ly)::s) n).getD 0 = (if n' = some n then 0 else ly_size ly + ((offset_of s n).getD 0)) := by
  intro h
  rw [offset_of_cons']
  split
  · rfl
  · rename_i hn
    have hin : n ∈ field_names s := by cases h with | inl h => exact absurd h hn | inr h => exact h
    obtain ⟨k, hk⟩ := index_of_is_Some_of_mem n s hin
    simp [offset_of, hk]

theorem offset_of_from_in (m : var_name) (s : field_list) :
    some m ∈ s.*1 → ∃ n, offset_of s m = some n := by
  induction s with
  | nil => intro h; simp at h
  | cons x s ih =>
    obtain ⟨n', ly⟩ := x
    intro h
    rw [offset_of_cons']
    split
    · exact ⟨0, rfl⟩
    · rename_i hn
      have h' : some m ∈ n' :: s.*1 := h
      rcases List.mem_cons.mp h' with h' | h'
      · exact absurd h'.symm hn
      · obtain ⟨k, hk⟩ := ih h'
        exact ⟨ly_size ly + k, by rw [hk]; rfl⟩

/-- Proof tooling (not an item): `sum_list_take_le`. -/
private theorem sum_list_take_le (l : List Nat) (i : Nat) : sum_list (take i l) ≤ sum_list l := by
  induction l generalizing i with
  | nil => simp [take]
  | cons x l ih =>
    cases i with
    | zero => simp [take]
    | succ i =>
      have := ih i
      simp only [take, List.take_succ_cons, sum_list, List.sum_cons] at this ⊢
      omega

theorem offset_of_idx_le_size (sl : struct_layout) (i : Nat) :
    (offset_of_idx (sl_members sl) i ≤ ly_size sl) := by
  unfold offset_of_idx layout_of
  exact sum_list_take_le _ _

theorem offset_of_bound (i : Nat) (sl : struct_layout) :
    (offset_of_idx sl.sl_members i : Int) ≤ max_int size_t := by
  have h1 := sl_size sl
  have h2 := sum_list_take_le (List.map ly_size sl.sl_members.*2) i
  unfold offset_of_idx
  omega

def check_fields_aligned_alt : field_list → loc → Prop
  | [], _ => True
  | (_, ly) :: s', l => has_layout_loc l ly ∧ check_fields_aligned_alt s' (l +ₗ (ly.ly_size : Int))

/-- Proof tooling (not an item): the induction behind `check_fields_aligned_alt_correct` (upstream's `elim`), over a
suffix of the members placed at offset `off`, for a location laid out at the suffix's maximal alignment (any size);
configuration-generic through `has_layout_loc_trans` and `aligned_to_offset`, as upstream's proof. -/
private theorem check_fields_aligned_alt_of_aligned (l : loc) (s : field_list) (off sz : Nat) :
    check_fields_aligned s off = true →
    has_layout_loc l (Layout sz (max_list (List.map ly_align_log s.*2))) →
    check_fields_aligned_alt s (l +ₗ (off : Int)) := by
  induction s generalizing off with
  | nil => intros; trivial
  | cons y s ih =>
    obtain ⟨n, ly⟩ := y
    intro hc hl
    simp only [check_fields_aligned, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨hmod, hc⟩ := hc
    simp only [List.map_cons, max_list, List.foldr_cons] at hl
    constructor
    · apply aligned_to_offset
      · exact has_layout_loc_trans l ly _ hl (Nat.le_max_left _ _)
      · rw [Z.modulo, Int.fmod_eq_emod_of_nonneg _ (Int.natCast_nonneg _)] at hmod
        exact Int.dvd_of_emod_eq_zero hmod
    · rw [shift_loc_assoc_nat]
      apply ih (off + ly.ly_size) hc
      exact has_layout_loc_trans l _ _ hl (Nat.le_max_right _ _)

theorem check_fields_aligned_alt_correct (sl : struct_layout) (l : loc) :
    has_layout_loc l (layout_of sl) →
    check_fields_aligned_alt sl.sl_members l := by
  intro hl
  have := check_fields_aligned_alt_of_aligned l sl.sl_members 0 _ (sl_fields_aligned sl) hl
  rwa [shift_loc_0_nat] at this

def GetMemberLoc (l : loc) (s : struct_layout) (m : var_name) : loc :=
  (l +ₗ (((offset_of s.sl_members m).getD 0 : Nat) : Int))
/-- Coq `Notation "l 'at{' s }ₗ m" := (GetMemberLoc l s m) (at level 10)` (a scoped notation, P-5). -/
scoped notation:100 l:100 " at{" s "}ₗ " m:max => GetMemberLoc l s m

/-! ** Unions -/
structure union_layout where
   ul_members : List (var_name × layout)
   ul_nodup : decide (NoDup ul_members.*1) = true
   ul_size : (max_list (List.map ly_size ul_members.*2) : Int) < max_int size_t + 1
export union_layout (ul_members ul_nodup ul_size)

def ul_layout (ul : union_layout) : layout := {
  ly_size := max_list (List.map ly_size ul.ul_members.*2),
  ly_align_log := max_list (List.map ly_align_log ul.ul_members.*2)
}
/-- `Coercion ul_layout : union_layout >-> layout`. -/
instance : Coe union_layout layout := ⟨ul_layout⟩

def index_of_union (n : var_name) (ul : union_layout) : Option Nat :=
  Prod.fst <$> list_find (fun x => x.1 = n) ul.ul_members

def layout_of_union_member (n : var_name) (ul : union_layout) : Option layout :=
  index_of_union n ul >>= fun i => (Prod.snd <$> (ul.ul_members !! i))

theorem union_layout_eq (ul1 ul2 : union_layout) :
    ul1.ul_members = ul2.ul_members →
    ul1 = ul2 := by
  intro h; cases ul1; cases ul2; cases h; rfl

theorem layout_of_union_member_in_ul (n : var_name) (ul : union_layout) (ly : layout) :
    layout_of_union_member n ul = some ly →
    ly ∈ ul.ul_members.*2 := by
  unfold layout_of_union_member
  cases index_of_union n ul with
  | none => simp
  | some i =>
    intro h
    cases hl : ul.ul_members[i]? with
    | none => simp [Lookup.lookup, hl] at h
    | some x =>
      simp [Lookup.lookup, hl] at h; subst h
      exact List.mem_map.mpr ⟨x, List.mem_of_getElem? hl, rfl⟩

/-- Proof tooling (not an item): in a member list without duplicate names, `list_find` on a name finds exactly the member
at that name's index. -/
private theorem list_find_name_of_lookup (L : List (var_name × layout)) (i : Nat) (n : var_name) (ly : layout) :
    NoDup L.*1 → L[i]? = some (n, ly) → list_find (fun x => x.1 = n) L = some (i, (n, ly)) := by
  induction L generalizing i with
  | nil => intro _ h; simp at h
  | cons y L ih =>
    obtain ⟨n', ly'⟩ := y
    intro hnd h
    simp only [List.map_cons] at hnd
    have hnd' := List.nodup_cons.mp hnd
    simp only [list_find]
    split
    · rename_i hn
      subst hn
      cases i with
      | zero => simp at h; obtain ⟨-, rfl⟩ := h; rfl
      | succ i =>
        exfalso
        apply hnd'.1
        simp at h
        exact List.mem_map.mpr ⟨(n', ly), List.mem_of_getElem? h, rfl⟩
    · rename_i hn
      cases i with
      | zero => simp at h; exact absurd h.1 hn
      | succ i =>
        simp at h
        rw [ih i hnd'.2 h]
        rfl

theorem index_of_union_lookup (ul : union_layout) (i : Nat) (n : var_name) (ly : layout) :
    ul.ul_members !! i = some (n, ly) →
    index_of_union n ul = some i := by
  intro h
  unfold index_of_union
  rw [list_find_name_of_lookup ul.ul_members i n ly (of_decide_eq_true (ul_nodup ul)) h]
  rfl

def GetMemberUnionLoc (l : loc) (_ul : union_layout) (_m : var_name) : loc := (l)
/-- Coq `Notation "l 'at_union{' ul }ₗ m" := (GetMemberUnionLoc l ul m) (at level 10)` (a scoped notation, P-5). -/
scoped notation:100 l:100 " at_union{" ul "}ₗ " m:max => GetMemberUnionLoc l ul m

/-! ** op_type -/
inductive op_type : Type
  | BoolOp
  | IntOp (i : int_type)
  | PtrOp
  | StructOp (sl : struct_layout) (ots : List op_type)
  | UntypedOp (ly : layout)
export op_type (BoolOp IntOp PtrOp StructOp UntypedOp)

def ot_layout (ot : op_type) : layout :=
  match ot with
  | BoolOp => bool_layout
  | PtrOp => void*
  | IntOp it => it_layout it
  | StructOp sl _ots => sl
  | UntypedOp ly => ly

end RefinedC.Caesium
