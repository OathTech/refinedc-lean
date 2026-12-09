import RefinedC.Lithium
/-!
The side file the Lean-annotated copy `RefinedCExamples/tutorial/t07_arrays.c` imports (`//@rc::import
t07_arrays_extra from RefinedCExamples.tutorial.t07_arrays`): upstream's `tutorial/proofs/t07_arrays/t07_arrays_extra.v`
(RefinedC 2e89846b, BSD: docs/licenses/RefinedC-BSD.txt) transcribed into Lean by hand — `index_of_min_list_Z`
over `List Int` with Lean's `l[i]?` for stdpp's `l !! i`, and the three lemmas the source's `rc::lemmas` name, their
proofs Lean's (a proof of the identical statement is not mirrored); `sum_list_Z`, which no annotation of the source
uses, is not carried. Upstream's `Opaque index_of_min_list_Z` seals nothing (`Opaque` is a strategy hint), so the
definition is a plain `def` here; its `Global Typeclasses Opaque index_of_min_list_Z` is the port's `hint_opaque`
registration at the end (the command is the Lithium port's, hence the import).
-/

-- L-namespace: a side file declares in the namespace of its module path, as the printed modules do
namespace RefinedCExamples.tutorial.t07_arrays.t07_arrays_extra

/-- `index_of_min_list_Z l i`: the `i`-th element of `l` exists and is a minimum of `l`. -/
def index_of_min_list_Z (l : List Int) (i : Nat) : Prop :=
  ∃ x : Int, l[i]? = some x ∧ ∀ (j : Nat) (y : Int), l[j]? = some y → x ≤ y

theorem index_of_min_list_Z_take_1 (l : List Int) (h : 1 ≤ l.length) : index_of_min_list_Z (l.take 1) 0 := by
  match l with
  | [] => simp at h
  | x :: l =>
    refine ⟨x, by simp, fun j y hj => ?_⟩
    have ht : (x :: l).take 1 = [x] := by simp
    rw [ht, List.getElem?_singleton] at hj
    split at hj
    · exact (Option.some.inj hj) ▸ Int.le_refl x
    · exact absurd hj (by simp)

theorem index_of_min_list_Z_take_last (m i : Nat) (xm xi : Int) (l : List Int)
    (hlen : i < l.length) (hmi : m < i) (hm : l[m]? = some xm) (hi : l[i]? = some xi) (hlt : xi < xm)
    (hmin : index_of_min_list_Z (l.take i) m) : index_of_min_list_Z (l.take (i + 1)) i := by
  obtain ⟨xm', h1, h2⟩ := hmin
  rw [List.getElem?_take_of_lt hmi, hm] at h1
  have hx := Option.some.inj h1; subst hx
  refine ⟨xi, by rw [List.getElem?_take_of_succ, hi], fun j y hj => ?_⟩
  by_cases hji : j < i
  · have hle := h2 j y (by rw [List.getElem?_take_of_lt hji]; rw [List.getElem?_take_of_lt (by omega)] at hj; exact hj)
    omega
  · obtain ⟨hjl, _⟩ := List.getElem?_eq_some_iff.mp hj
    rw [List.length_take] at hjl
    have hji' : j = i := by omega
    subst hji'
    rw [List.getElem?_take_of_succ, hi] at hj
    have hy := Option.some.inj hj; subst hy
    exact Int.le_refl _

theorem index_of_min_list_Z_take_not_last (m i : Nat) (xm xi : Int) (l : List Int)
    (hlen : i < l.length) (hmi : m < i) (hm : l[m]? = some xm) (hi : l[i]? = some xi) (hle : xm ≤ xi)
    (hmin : index_of_min_list_Z (l.take i) m) : index_of_min_list_Z (l.take (i + 1)) m := by
  obtain ⟨xm', h1, h2⟩ := hmin
  rw [List.getElem?_take_of_lt hmi, hm] at h1
  have hx := Option.some.inj h1; subst hx
  refine ⟨xm, by rw [List.getElem?_take_of_lt (by omega), hm], fun j y hj => ?_⟩
  by_cases hji : j < i
  · exact h2 j y (by rw [List.getElem?_take_of_lt hji]; rw [List.getElem?_take_of_lt (by omega)] at hj; exact hj)
  · obtain ⟨hjl, _⟩ := List.getElem?_eq_some_iff.mp hj
    rw [List.length_take] at hjl
    have hji' : j = i := by omega
    subst hji'
    rw [List.getElem?_take_of_succ, hi] at hj
    have hy := Option.some.inj hj; subst hy
    exact hle

/-! `t07_arrays_extra.v:93`: `Global Typeclasses Opaque index_of_min_list_Z` (line 94's `Opaque` seals nothing, above). -/
hint_opaque index_of_min_list_Z : typeclass_instances
end RefinedCExamples.tutorial.t07_arrays.t07_arrays_extra
