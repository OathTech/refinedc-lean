import RefinedC.Lithium
/-!
The side file the Lean-annotated copy `RefinedCExamples/tutorial/t00_intro.c` imports (`//@rc::import
binary_search_defs from RefinedCExamples.tutorial.t00_intro`): upstream's `tutorial/proofs/t00_intro/binary_search_defs.v`
(RefinedC 2e89846b, BSD: docs/licenses/RefinedC-BSD.txt) transcribed into Lean by hand
— `must_be_in_range` over any list with Lean's `l[i]?` for stdpp's `l !! i`, Coq's `StronglySorted R l` the dictionary's
`List.Pairwise R l`, `S m` is `m + 1`, and the four lemmas the source's `rc::lemmas` name, their proofs Lean's (a proof of the
identical statement is not mirrored). Upstream's `Opaque must_be_in_range` seals nothing (`Opaque` is a strategy hint),
so the definition is a plain `def` here; its `Global Typeclasses Opaque must_be_in_range` is the port's `hint_opaque`
registration at the end (the command is the Lithium port's, hence the import).
-/

-- L-namespace: a side file declares in the namespace of its module path, as the printed modules do
namespace RefinedCExamples.tutorial.t00_intro.binary_search_defs

/-- `must_be_in_range l s e x`: every occurrence of `x` in `l` has an occurrence within `[s, e)`. -/
def must_be_in_range {A : Type} (l : List A) (s e : Nat) (x : A) : Prop :=
  ∀ i : Nat, l[i]? = some x → ∃ i' : Nat, l[i']? = some x ∧ (s ≤ i' ∧ i' < e)

theorem must_be_in_range_full (A : Type) (l : List A) (x : A) : must_be_in_range l 0 l.length x := by
  intro i hi
  exact ⟨i, hi, Nat.zero_le i, (List.getElem?_eq_some_iff.mp hi).1⟩

theorem must_be_in_range_not_in (A : Type) (l : List A) (s e : Nat) (x : A) :
    must_be_in_range l s e x → e ≤ s → x ∉ l := by
  intro h hes hx
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hx
  obtain ⟨i', _, hs, he⟩ := h i hi
  omega

theorem must_be_in_range_sorted_l {A : Type} (R : A → A → Prop) (l : List A) (x y : A) (s m e : Nat) :
    List.Pairwise R l → l[m]? = some y → ¬ R y x → x ≠ y → must_be_in_range l s e x → must_be_in_range l s m x := by
  intro hs hl hR hneq hr i hi
  obtain ⟨i', hi', hsi, _⟩ := hr i hi
  refine ⟨i', hi', hsi, ?_⟩
  -- `i' < m`: by `StronglySorted_lookup_lt` — were `m ≤ i'`, sortedness would give `R y x` (or `x = y` at `m = i'`)
  rcases Nat.lt_or_ge i' m with hlt | hge
  · exact hlt
  · exfalso
    rcases Nat.lt_or_eq_of_le hge with hlt | heq
    · obtain ⟨hm, rfl⟩ := List.getElem?_eq_some_iff.mp hl
      obtain ⟨hi'l, rfl⟩ := List.getElem?_eq_some_iff.mp hi'
      exact hR (List.pairwise_iff_getElem.mp hs m i' hm hi'l hlt)
    · subst heq
      rw [hl] at hi'
      exact hneq (Option.some.inj hi').symm

theorem must_be_in_range_sorted_r {A : Type} (R : A → A → Prop) (l : List A) (x y : A) (s m e m' : Nat) :
    List.Pairwise R l → l[m]? = some y → m' = m + 1 → ¬ R x y → x ≠ y → must_be_in_range l s e x →
    must_be_in_range l m' e x := by
  intro hs hl hm' hR hneq hr i hi
  subst hm'
  obtain ⟨i', hi', _, hie⟩ := hr i hi
  refine ⟨i', hi', ?_, hie⟩
  -- `m < i'`: were `i' ≤ m`, sortedness would give `R x y` (or `x = y` at `i' = m`)
  rcases Nat.lt_or_ge m i' with hlt | hge
  · exact hlt
  · exfalso
    rcases Nat.lt_or_eq_of_le hge with hlt' | heq
    · obtain ⟨hm, rfl⟩ := List.getElem?_eq_some_iff.mp hl
      obtain ⟨hi'l, rfl⟩ := List.getElem?_eq_some_iff.mp hi'
      exact hR (List.pairwise_iff_getElem.mp hs i' m hi'l hm hlt')
    · subst heq
      rw [hl] at hi'
      exact hneq (Option.some.inj hi').symm

/-! `binary_search_defs.v:26`: `Global Typeclasses Opaque must_be_in_range` (line 27's `Opaque` seals nothing, above). -/
hint_opaque must_be_in_range : typeclass_instances
end RefinedCExamples.tutorial.t00_intro.binary_search_defs
