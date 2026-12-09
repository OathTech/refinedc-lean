import RefinedC.Typing
/-!
The side file the Lean-annotated copy `RefinedCExamples/tutorial/quicksort_solution.c` imports (`//@rc::import
list_proofs from RefinedCExamples.tutorial.quicksort_solution`): upstream's
`tutorial/proofs/quicksort_solution/list_proofs.v` (RefinedC 2e89846b, BSD: docs/licenses/RefinedC-BSD.txt) transcribed
into Lean by hand — the three lemmas over the dictionary's counterparts (stdpp's
`filter P xs` on a decidable `P` is core's `xs.filter (fun x => decide (P x))`, Coq's `Permutation` is `List.Perm`, `Forall` the
dictionary's `Forall`, `Sorted` the dictionary's `List.IsChain` and `Transitive` its local definition), the sections' `Context` as Lean `variable`s,
the proofs Lean's (a proof of the corresponding statement is not mirrored).
The separate `permutation_transport` section provides Lean adapters for upstream's
`list_perm_subst` reasoning: transport filter properties using `List.Perm.mem_iff`
and the ported `Forall_filter` lemma. The source annotations compose permutations
with `List.Perm.trans`/`append`; they do not treat permutation as equality or
transport sortedness through it.
The exact filter-property adapter lets the annotation infer the pivot before
proving the weaker bound, preserving upstream's ordering of those obligations.
-/

-- L-namespace: a side file declares in the namespace of its module path, as the printed modules do
namespace RefinedCExamples.tutorial.quicksort_solution.list_proofs
open RefinedC.Caesium

section filter_proof
variable {A : Type}

theorem filter_permutation (xs : List A) (P P' : A → Prop) [∀ x, Decidable (P' x)] [∀ x, Decidable (P x)] :
    (∀ x, ¬ P x ↔ P' x) → List.Perm xs (xs.filter (fun x => decide (P x)) ++ xs.filter (fun x => decide (P' x))) := by
  intro hPP'
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.filter_cons, List.filter_cons]
    by_cases hP : P a
    · have hP' : ¬ P' a := fun h => (hPP' a).mpr h hP
      simp only [hP, decide_true, hP', decide_false]
      exact ih.cons a
    · have hP' : P' a := (hPP' a).mp hP
      simp only [hP, decide_false, hP', decide_true]
      exact (ih.cons a).trans List.perm_middle.symm

theorem Forall_filter (xs : List A) (P P' : A → Prop) [∀ x, Decidable (P' x)] :
    (∀ x, P' x → P x) → Forall P (xs.filter (fun x => decide (P' x))) := by
  intro hPP' x hx
  rw [List.mem_filter] at hx
  exact hPP' x (of_decide_eq_true hx.2)

end filter_proof

section permutation_transport
variable {A : Type}

/-- Transport a consequence of the filter predicate through a permutation. -/
theorem Forall_perm_filter_mono (xs ys : List A) (P Q : A → Prop) [∀ x, Decidable (P x)]
    (h : List.Perm (xs.filter (fun x => decide (P x))) ys)
    (hPQ : ∀ x, P x → Q x) : Forall Q ys := by
  intro x hx
  exact Forall_filter xs Q P hPQ x (h.mem_iff.mpr hx)

/-- A filter's predicate remains true of every element after permutation. -/
theorem Forall_perm_filter (xs ys : List A) (P : A → Prop) [∀ x, Decidable (P x)]
    (h : List.Perm (xs.filter (fun x => decide (P x))) ys) : Forall P ys :=
  Forall_perm_filter_mono xs ys P P h (fun _ hx => hx)

end permutation_transport

section sorted_list_proof
variable {A : Type} (R : A → A → Prop)

theorem sorted_append_middle_el (xs ys : List A) (m : A) :
    Transitive R → Sorted R xs → Sorted R ys → Forall (fun e => R e m) xs → Forall (fun e => R m e) ys →
    Sorted R (xs ++ ys) := by
  intro hT hxs hys hfx hfy
  induction xs with
  | nil => simpa using hys
  | cons a xs ih =>
    cases xs with
    | nil =>
      cases ys with
      | nil => exact List.IsChain.singleton a
      | cons b ys =>
        exact List.IsChain.cons_cons (hT _ _ _ (hfx a (by simp)) (hfy b (by simp))) (by simpa using hys)
    | cons b xs =>
      cases hxs with
      | cons_cons hab hrest =>
        exact List.IsChain.cons_cons hab (ih hrest (fun e he => hfx e (List.mem_cons_of_mem a he)))

end sorted_list_proof

end RefinedCExamples.tutorial.quicksort_solution.list_proofs
