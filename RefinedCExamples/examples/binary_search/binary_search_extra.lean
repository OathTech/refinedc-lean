import RefinedC.Caesium.base
/-!
The side file the Lean-annotated copy `RefinedCExamples/examples/binary_search.c` imports (`//@rc::import
binary_search_extra from RefinedCExamples.examples.binary_search`): upstream's
`examples/proofs/binary_search/binary_search_extra.v` (RefinedC 2e89846b, BSD: docs/licenses/RefinedC-BSD.txt) transcribed
into Lean by hand — the two lemmas the source's `rc::tactics` apply, over
the dictionary's counterparts: Coq's `StronglySorted R l.*2` is `List.Pairwise R (l.map Prod.snd)`, stdpp's `l !! i = Some (xa, x)`
is `l[i]? = some (xa, x)`, and upstream's instance binder `` `{!Transitive R} `` is an explicit premise `(hT : Transitive R)`
— the dictionary's `Transitive R` is the proposition Coq's definitional class unfolds to, not a Lean class, so it cannot be
an instance-implicit binder (Lean-forced; the generated proof's `liApply` leaves it as a goal, which `solve_goal` closes
from the context's `Transitive R` hypothesis, as Coq's `apply:` resolves the instance from the context); the proofs Lean's
(a proof of the identical statement is not mirrored). Upstream's `From caesium Require Import base.` is `import RefinedC.Caesium.base`.
-/

-- L-namespace: a side file declares in the namespace of its module path, as the printed modules do
namespace RefinedCExamples.examples.binary_search.binary_search_extra
open RefinedC.Caesium

theorem binary_search_cond_1 {A B : Type} (ya : A) (y : B) (R : B → B → Prop) (l : List (A × B)) (i j : Nat) (xa : A) (x z : B)
    (hT : Transitive R) :
    R y z → List.Pairwise R (l.map Prod.snd) → l[i]? = some (xa, x) → l[j]? = some (ya, y) → i ≤ j → R x z := by
  intro hyz hs hi hj hij
  rcases Nat.lt_or_eq_of_le hij with hlt | heq
  · obtain ⟨hi', hil⟩ := List.getElem?_eq_some_iff.mp hi
    obtain ⟨hj', hjl⟩ := List.getElem?_eq_some_iff.mp hj
    have h := List.pairwise_iff_getElem.mp hs i j (by simpa using hi') (by simpa using hj') hlt
    simp only [List.getElem_map, hil, hjl] at h
    exact hT _ _ _ h hyz
  · subst heq
    rw [hi] at hj
    cases hj
    exact hyz

theorem binary_search_cond_2 {A B : Type} (ya : A) (y : B) (R : B → B → Prop) (l : List (A × B)) (i j : Nat) (xa : A) (x z : B)
    (hT : Transitive R) :
    ¬ R y z → List.Pairwise R (l.map Prod.snd) → l[i]? = some (xa, x) → l[j]? = some (ya, y) → j ≤ i → ¬ R x z := by
  intro hneg hs hi hj hji hxz
  rcases Nat.lt_or_eq_of_le hji with hlt | heq
  · obtain ⟨hi', hil⟩ := List.getElem?_eq_some_iff.mp hi
    obtain ⟨hj', hjl⟩ := List.getElem?_eq_some_iff.mp hj
    have h := List.pairwise_iff_getElem.mp hs j i (by simpa using hj') (by simpa using hi') hlt
    simp only [List.getElem_map, hil, hjl] at h
    exact hneg (hT _ _ _ h hxz)
  · subst heq
    rw [hi] at hj
    cases hj
    exact hneg hxz

end RefinedCExamples.examples.binary_search.binary_search_extra
