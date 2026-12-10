import RefinedC.Typing
/-!
The side file the Lean-annotated copy `RefinedCExamples/examples/VerifyThis2021/challenge2.c` imports
(`//@rc::import defs from RefinedCExamples.examples.VerifyThis2021.challenge2`): upstream's
`examples/VerifyThis2021/proofs/challenge2/defs.v` (RefinedC 2e89846b, BSD: docs/licenses/RefinedC-BSD.txt) transcribed
into Lean by hand. The
upstream's file repeats `tutorial/proofs/t08_tree/t08_tree_extra.v` up to its constructors' names and two proofs — `Leaf`/`Node` with
`Arguments Leaf {_}` and `inhabited_tree := populate Leaf` where the tutorial's are `leaf`/`node`; this port keeps the tutorial's
names, which no annotation of `challenge2.c` names (unobservable here) — (`defs.v:5–147`: the `tree` inductive,
`node_data` and its `SimplBoth` instances, the four functions, `tree_rel` and its lemmas), so that part is
`RefinedCExamples/tutorial/t08_tree/t08_tree_extra.lean`'s text, with its NOT PORTED list (`tree_rel_tree_max`, `defs.v:115–131`,
and `tree_rel_remove`, `:133–155`, named by no annotation of this source); then upstream's own items — `Arguments Nat.div :
simpl never` as the port's `simpl_never` registration, the `list_tree_eq_aux` inductive (`n / 2` is core's `Nat` division, the
dictionary's `` `div` ``), `list_tree_eq`, `tree_to_list`, the lemmas `list_tree_eq_aux_tree_to_list`, `tree_list_eq_annoying`,
`tree_list_eq_full_length`, `list_tree_eq_aux_Node`, `list_tree_eq_aux_Node_Z` (`Z.to_nat (n `quot` 2)` is the dictionary's
`(Z.quot ↑n 2).toNat`), `list_tree_eq_aux_is_Some` (stdpp's `is_Some (maybe2 cons rest)` the dictionary's `is_Some
(maybe2_cons rest)`) and `list_tree_eq_aux_le` — the `rc::lemmas` of `dll_to_bst_rec` and `dll_to_bst` — and the `SimplAnd`
instance `simpl_tree_list_eq_aux_0_and` at upstream's cost; the statements upstream's, the proofs Lean's (a proof of the
identical statement is not mirrored). Upstream's commented-out `list_tree_eq_aux_tree_member` (with its `Admitted`) and
`list_tree_eq_sorted` (`defs.v:259–304`) are outside its build and not here; nothing is admitted.
-/

-- L-namespace: a side file declares in the namespace of its module path, as the printed modules do
namespace RefinedCExamples.examples.VerifyThis2021.challenge2.defs
open RefinedC.Caesium RefinedC.Lithium

/-! `defs.v:3`: `Arguments Nat.div : simpl never`. -/
simpl_never Nat.div

inductive tree (A : Type) : Type
  | leaf : tree A
  | node : tree A → A → tree A → tree A
export tree (leaf node)

instance inhabited_tree (A : Type) : Inhabited (tree A) := ⟨leaf⟩

def node_data {A : Type} (t : tree A) : Option (tree A × A × tree A) :=
  match t with
  | leaf => none
  | node l v r => some (l, v, r)

@[li_instance] instance simpl_node_data_None (A : Type) (t : tree A) :
    SimplBoth (node_data t = none) (t = leaf) := by
  intro _; constructor; cases t <;> simp [node_data]
@[li_instance] instance simpl_node_data_None_sym (A : Type) (t : tree A) :
    SimplBoth (none = node_data t) (t = leaf) :=
  simpl_both_sym Eq (simpl_node_data_None A t)

@[li_instance] instance simpl_node_data_Some (A : Type) (t : tree A) (x : tree A) (y : A) (z : tree A) :
    SimplBoth (node_data t = some (x, y, z)) (t = node x y z) := by
  intro _; constructor; cases t <;> simp [node_data]
@[li_instance] instance simpl_node_data_Some_sym (A : Type) (t : tree A) (x : tree A) (y : A) (z : tree A) :
    SimplBoth (some (x, y, z) = node_data t) (t = node x y z) :=
  simpl_both_sym Eq (simpl_node_data_Some A t x y z)

def tree_member (key : Int) : tree Int → Bool
  | leaf => false
  | node l k r => bif decide (k = key) then true
                  else bif decide (key < k) then tree_member key l
                  else tree_member key r

def tree_insert (key : Int) : tree Int → tree Int
  | leaf => node leaf key leaf
  | node l k r => bif decide (k = key) then node l k r
                  else bif decide (key < k) then node (tree_insert key l) k r
                  else node l k (tree_insert key r)

def tree_max_node (_l : tree Int) (k : Int) : tree Int → Int
  | leaf => k
  | node l k r => tree_max_node l k r

def tree_max (t : tree Int) : Option Int :=
  match t with
  | leaf => none
  | node l k r => some (tree_max_node l k r)

def tree_remove (key : Int) : tree Int → tree Int
  | leaf => leaf
  | node l k r => bif decide (k = key) then
                    (if let some m := tree_max l then node (tree_remove m l) m r else r)
                  else bif decide (key < k) then node (tree_remove key l) k r
                  else node l k (tree_remove key r)

inductive tree_rel : gset Int → tree Int → Prop
  | LeafRel : tree_rel ∅ leaf
  | NodeRel (l r : tree Int) (sl sr : gset Int) (k : Int) (s : gset Int) :
      tree_rel sl l → tree_rel sr r →
      s = sl ∪ {k} ∪ sr →
      set_Forall (fun i => i < k) sl →
      set_Forall (fun i => k < i) sr →
      tree_rel s (node l k r)
export tree_rel (LeafRel NodeRel)

theorem tree_rel_trans (s1 s2 : gset Int) (t : tree Int) : tree_rel s1 t → s1 = s2 → tree_rel s2 t := by
  intro h e; exact e ▸ h

/-! Proof tooling of this file (upstream's `set_solver` steps): membership in the dictionary's `gset` counterparts. -/
private theorem mem_singleton_iff (a k : Int) : a ∈ ({k} : gset Int) ↔ a = k := by
  show a ∈ (∅ : gset Int).insert k ↔ a = k
  rw [Std.ExtTreeSet.mem_insert, Std.LawfulEqCmp.compare_eq_iff_eq]
  simp [Std.ExtTreeSet.not_mem_empty, eq_comm]

private theorem mem_node_set (a : Int) (sl sr : gset Int) (k : Int) :
    a ∈ sl ∪ {k} ∪ sr ↔ a ∈ sl ∨ a = k ∨ a ∈ sr := by
  rw [Std.ExtTreeSet.mem_union_iff, Std.ExtTreeSet.mem_union_iff, mem_singleton_iff]; simp [or_assoc]

theorem tree_rel_member (k : Int) (s : gset Int) (t : tree Int) :
    tree_rel s t → (k ∈ s ↔ tree_member k t = true) := by
  intro h
  induction t generalizing s with
  | leaf => cases h; simp [tree_member, Std.ExtTreeSet.not_mem_empty]
  | node tl m tr ihl ihr =>
    cases h with
    | NodeRel _ _ sl sr _ _ hl hr hs hfl hfr =>
    subst hs
    rw [mem_node_set]
    simp only [tree_member]
    by_cases hmk : m = k
    · subst hmk; simp
    · simp only [hmk, decide_false, Bool.cond_false]
      by_cases hlt : k < m
      · simp only [hlt, decide_true, Bool.cond_true, ← ihl sl hl]
        constructor
        · rintro (h | h | h)
          · exact h
          · exact absurd h.symm hmk
          · exact absurd (hfr k h) (Int.not_lt.mpr (Int.le_of_lt hlt))
        · exact fun h => Or.inl h
      · simp only [hlt, decide_false, Bool.cond_false, ← ihr sr hr]
        constructor
        · rintro (h | h | h)
          · exact absurd (hfl k h) hlt
          · exact absurd h.symm hmk
          · exact h
        · exact fun h => Or.inr (Or.inr h)

theorem tree_rel_insert (k : Int) (s : gset Int) (t : tree Int) :
    tree_rel s t → tree_rel ({k} ∪ s) (tree_insert k t) := by
  intro h
  induction t generalizing s with
  | leaf =>
    cases h
    refine NodeRel leaf leaf ∅ ∅ k _ LeafRel LeafRel ?_ ?_ ?_
    · apply Std.ExtTreeSet.ext_mem; intro a
      rw [mem_node_set, Std.ExtTreeSet.mem_union_iff, mem_singleton_iff]; simp [Std.ExtTreeSet.not_mem_empty]
    · intro i hi; exact absurd hi Std.ExtTreeSet.not_mem_empty
    · intro i hi; exact absurd hi Std.ExtTreeSet.not_mem_empty
  | node tl m tr ihl ihr =>
    cases h with
    | NodeRel _ _ sl sr _ _ hl hr hs hfl hfr =>
    subst hs
    simp only [tree_insert]
    by_cases hmk : m = k
    · subst hmk
      simp only [decide_true, Bool.cond_true]
      refine NodeRel tl tr sl sr m _ hl hr ?_ hfl hfr
      apply Std.ExtTreeSet.ext_mem; intro a
      rw [Std.ExtTreeSet.mem_union_iff, mem_singleton_iff, mem_node_set]
      constructor
      · intro h
        rcases h with h | h
        · exact Or.inr (Or.inl h)
        · exact h
      · intro h; exact Or.inr h
    · simp only [hmk, decide_false, Bool.cond_false]
      by_cases hlt : k < m
      · simp only [hlt, decide_true, Bool.cond_true]
        refine NodeRel _ tr ({k} ∪ sl) sr m _ (ihl sl hl) hr ?_ ?_ hfr
        · apply Std.ExtTreeSet.ext_mem; intro a
          rw [Std.ExtTreeSet.mem_union_iff, mem_singleton_iff, mem_node_set, mem_node_set,
            Std.ExtTreeSet.mem_union_iff, mem_singleton_iff]
          simp only [or_assoc]
        · intro i hi
          rw [Std.ExtTreeSet.mem_union_iff, mem_singleton_iff] at hi
          rcases hi with rfl | hi
          · exact hlt
          · exact hfl i hi
      · simp only [hlt, decide_false, Bool.cond_false]
        have hgt : m < k := by omega
        refine NodeRel tl _ sl ({k} ∪ sr) m _ hl (ihr sr hr) ?_ hfl ?_
        · apply Std.ExtTreeSet.ext_mem; intro a
          rw [Std.ExtTreeSet.mem_union_iff, mem_singleton_iff, mem_node_set, mem_node_set,
            Std.ExtTreeSet.mem_union_iff, mem_singleton_iff]
          constructor
          · intro h
            rcases h with h | h | h | h
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inr h))
          · intro h
            rcases h with h | h | h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inl h
            · exact Or.inr (Or.inr (Or.inr h))
        · intro i hi
          rw [Std.ExtTreeSet.mem_union_iff, mem_singleton_iff] at hi
          rcases hi with rfl | hi
          · exact hgt
          · exact hfr i hi


/-! `defs.v:148–257`: the list-to-tree relation and its lemmas. -/

inductive list_tree_eq_aux {A : Type} : Nat → List A → tree A → List A → Prop
  | LT_zero (l : List A) : list_tree_eq_aux 0 l leaf l
  | LT_other (n : Nat) (l_l : List A) (v : A) (l_r rest : List A) (tr_l tr_r : tree A) :
      n ≠ 0 →
      list_tree_eq_aux (n / 2) (l_l ++ [v] ++ l_r ++ rest) tr_l ([v] ++ l_r ++ rest) →
      list_tree_eq_aux (n - n / 2 - 1) (l_r ++ rest) tr_r rest →
      list_tree_eq_aux n (l_l ++ [v] ++ l_r ++ rest) (node tr_l v tr_r) rest
export list_tree_eq_aux (LT_zero LT_other)

def list_tree_eq {A : Type} (l : List A) (t : tree A) : Prop := list_tree_eq_aux l.length l t []

def tree_to_list {A : Type} : tree A → List A
  | leaf => []
  | node tr_l v tr_r => tree_to_list tr_l ++ [v] ++ tree_to_list tr_r

theorem list_tree_eq_aux_tree_to_list {A : Type} (n : Nat) (l rest : List A) (t : tree A) :
    list_tree_eq_aux n l t rest → l = tree_to_list t ++ rest := by
  intro h
  induction h with
  | LT_zero l => rfl
  | LT_other n l_l v l_r rest tr_l tr_r _ _ _ ih1 ih2 =>
    simp only [tree_to_list, List.append_assoc]
    have h1 : l_l = tree_to_list tr_l := by
      have := ih1; rw [List.append_assoc, List.append_assoc] at this
      exact List.append_cancel_right (this.trans (by simp only [List.append_assoc]))
    have h2 : l_r = tree_to_list tr_r := List.append_cancel_right ih2
    rw [h1, h2]

theorem tree_list_eq_annoying {A : Type} (n : Nat) (l l_rest : List A) (t : tree A) :
    list_tree_eq_aux n l t l_rest → n ≤ l.length → l_rest.length = l.length - n := by
  intro h
  induction h with
  | LT_zero l => intro _; omega
  | LT_other n0 l_l v l_r rest tr_l tr_r hnz h1 h2 ih1 ih2 =>
    intro _
    have hdiv : n0 / 2 < n0 := Nat.div_lt_self (Nat.pos_of_ne_zero hnz) (by decide)
    simp only [List.length_append, List.length_cons, List.length_nil] at *
    omega

theorem tree_list_eq_full_length {A : Type} (l l_rest : List A) (t : tree A) :
    list_tree_eq_aux l.length l t l_rest → list_tree_eq l t := by
  intro h
  unfold list_tree_eq
  have hrest := tree_list_eq_annoying _ _ _ _ h (Nat.le_refl _)
  rw [Nat.sub_self] at hrest
  cases l_rest with
  | nil => exact h
  | cons x xs => simp at hrest

/-- `defs.v:195` (cost 0). -/
@[li_instance] instance (priority := 1001 - 0) simpl_tree_list_eq_aux_0_and {A : Type} (l l_rest : List A) (t : tree A) :
    SimplAnd (list_tree_eq_aux 0 l t l_rest) (t = leaf ∧ l_rest = l) :=
  ⟨⟨fun h => by cases h with
      | LT_zero => exact ⟨rfl, rfl⟩
      | LT_other _ _ _ _ _ _ _ hnz => exact absurd rfl hnz,
    fun ⟨h1, h2⟩ => by subst h1; subst h2; exact LT_zero _⟩⟩

theorem list_tree_eq_aux_Node {A : Type} (n : Nat) (l l' l_rest : List A) (tr_l tr_r : tree A) (v : A) :
    n ≠ 0 →
    list_tree_eq_aux (n / 2) l tr_l (v :: l') →
    list_tree_eq_aux (n - n / 2 - 1) l' tr_r l_rest →
    list_tree_eq_aux n l (node tr_l v tr_r) l_rest := by
  intro hnz hl hr
  have h1 := list_tree_eq_aux_tree_to_list _ _ _ _ hl
  have h2 := list_tree_eq_aux_tree_to_list _ _ _ _ hr
  subst h2; subst h1
  have key := LT_other n (tree_to_list tr_l) v (tree_to_list tr_r) l_rest tr_l tr_r hnz
    (by simpa only [List.singleton_append, List.append_assoc, List.cons_append, List.nil_append] using hl) hr
  simpa only [List.singleton_append, List.append_assoc, List.cons_append, List.nil_append] using key

theorem list_tree_eq_aux_Node_Z {A : Type} (n : Nat) (l l' l_rest : List A) (tr_l tr_r : tree A) (v : A) :
    n ≠ 0 →
    list_tree_eq_aux (Z.quot (n : Int) 2).toNat l tr_l (v :: l') →
    list_tree_eq_aux (n - (Z.quot (n : Int) 2).toNat - (1 : Int).toNat) l' tr_r l_rest →
    list_tree_eq_aux n l (node tr_l v tr_r) l_rest := by
  have e1 : (Z.quot (n : Int) 2).toNat = n / 2 := rfl
  have e2 : (1 : Int).toNat = 1 := rfl
  rw [e1, e2]
  exact list_tree_eq_aux_Node n l l' l_rest tr_l tr_r v

theorem list_tree_eq_aux_is_Some {A : Type} (n : Nat) (l rest : List A) (t : tree A) :
    list_tree_eq_aux (Z.quot (n : Int) 2).toNat l t rest →
    n ≠ 0 →
    n ≤ l.length →
    is_Some (maybe2_cons rest) := by
  have e1 : (Z.quot (n : Int) 2).toNat = n / 2 := rfl
  rw [e1]
  intro h hnz hle
  have hlediv2 : n / 2 ≤ l.length := Nat.le_trans (Nat.div_le_self n 2) hle
  have hlen := tree_list_eq_annoying _ _ _ _ h hlediv2
  have hdiv : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hnz) (by decide)
  cases rest with
  | nil => simp at hlen; omega
  | cons x xs => exact ⟨(x, xs), rfl⟩

theorem list_tree_eq_aux_le {A : Type} (n : Nat) (l rest : List A) (v : A) (t : tree A) :
    list_tree_eq_aux (Z.quot (n : Int) 2).toNat l t (v :: rest) →
    n ≠ 0 →
    n ≤ l.length →
    n - (Z.quot (n : Int) 2).toNat - (1 : Int).toNat ≤ rest.length := by
  have e1 : (Z.quot (n : Int) 2).toNat = n / 2 := rfl
  rw [e1]
  intro h hnz hle
  have hlediv2 : n / 2 ≤ l.length := Nat.le_trans (Nat.div_le_self n 2) hle
  have hlen := tree_list_eq_annoying _ _ _ _ h hlediv2
  simp only [List.length_cons] at hlen
  show n - n / 2 - 1 ≤ rest.length
  omega

end RefinedCExamples.examples.VerifyThis2021.challenge2.defs
