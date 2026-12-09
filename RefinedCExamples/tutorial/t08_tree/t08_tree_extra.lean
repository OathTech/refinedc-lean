import RefinedC.Typing
/-!
The side file the Lean-annotated copy `RefinedCExamples/tutorial/t08_tree.c` imports (`//@rc::import
t08_tree_extra from RefinedCExamples.tutorial.t08_tree`): upstream's `tutorial/proofs/t08_tree/t08_tree_extra.v`
(RefinedC 2e89846b, BSD: docs/licenses/RefinedC-BSD.txt) transcribed into Lean by hand
— the `tree` inductive with its `Inhabited` instance (`export`ed constructors, as Coq's `Arguments leaf {_}` makes them global),
`node_data` and its two `SimplBoth` instances with their `simpl_both_sym` mirrors (`Global Existing Instance` as `instance`),
the four functions over `tree Int` (`bool_decide` as the dictionary's `bif decide …`, `if … is Some m then` as `if let some m :=
…`), the `tree_rel` inductive over the dictionary's `gset Int` and `set_Forall`, and the lemmas `tree_rel_trans`,
`tree_rel_insert` and `tree_rel_member` (`rc::lemmas`/`rc::tactics` of `sinsert`, `sempty`, `sinit`, `smember`), their proofs
Lean's (a proof of the identical statement is not mirrored: upstream's `set_solver` steps are `Std.ExtTreeSet.ext_mem` with
the membership lemmas of `∪`, `{k}` and `∅`). NOT PORTED:
`tree_rel_tree_max` (`t08_tree_extra.v:118–134`) and `tree_rel_remove` (`:136–158`), the lemmas `sremove`'s `rc::lemmas`
names — that proof module stops at the unknown name; the statements are stated nowhere here, so nothing is admitted.
-/

-- L-namespace: a side file declares in the namespace of its module path, as the printed modules do
namespace RefinedCExamples.tutorial.t08_tree.t08_tree_extra
open RefinedC.Caesium RefinedC.Lithium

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

end RefinedCExamples.tutorial.t08_tree.t08_tree_extra
