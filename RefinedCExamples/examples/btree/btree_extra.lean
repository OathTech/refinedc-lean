import RefinedC.Typing
/-!
The side file the Lean-annotated `examples/btree.h` imports (`//@rc::import btree_extra from RefinedCExamples.examples.btree`):
upstream's `examples/proofs/btree/btree_extra.v` (RefinedC 2e89846b, BSD: docs/licenses/RefinedC-BSD.txt) in Lean.
The definitions are upstream's over the port's counterparts; two of upstream's dependencies have no dictionary row and
are defined here as what upstream's are — `StronglySorted R l` (Coq's `Sorted.StronglySorted`) as `List.Pairwise R l`,
and the big union `⋃` of a list of maps as the fold of the port's `∪`. The instances are upstream's at upstream's cost
(`Global Existing Instance simpl_eq_cons_app_sym | 5` as `attribute [instance 1001 - 5]`). NOT PORTED:
the list and `StronglySorted` lemmas (`:4`–`:175`) and the
`btree_invariant` lemmas (`:263`–`:453`), whose upstream proofs rest on stdpp's set-solver and `naive_solver`; the proofs'
`rc::tactics` items that name them stop at them. `Global Typeclasses Opaque btree_invariant` is `hint_opaque`.
-/
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing Iris
-- L-namespace: a side file declares in the namespace of its module path, as the printed modules do
namespace RefinedCExamples.examples.btree.btree_extra

/-- Coq's `StronglySorted R l` (upstream's requirement on the keys), as Lean's `List.Pairwise`. -/
def StronglySorted {A : Type} (R : A → A → Prop) (l : List A) : Prop := List.Pairwise R l

/-- stdpp's `⋃ l` on a list of maps: the fold of the port's `∪` (left-biased) from the empty map. -/
def union_list {V : Type} (l : List (gmap Int V)) : gmap Int V := l.foldr (fun m acc => m ∪ acc) ∅

-- `btree_extra.v:176`: `Notation array_p ly elts n := (array ly (elts ++ replicate n (uninit ly))) (only parsing)`.
notation:max "array_p " ly:max elts:max n:max => array ly (elts ++ List.replicate n (uninit ly))

section defs
variable {GF : BundledGFunctors} [TypeG GF]

/-- `:183`: the refinement of a B-tree. -/
structure btree_rfmt (GF : BundledGFunctors) [TypeG GF] where BR ::
  br_root : Bool
  br_height : Nat
  br_min : Int
  br_max : Int
  br_map : gmap Int (RefinedType GF)

export btree_rfmt (BR br_root br_height br_min br_max br_map)

/-- `:195` (cost 0). -/
@[li_instance] instance (priority := 1001 - 0) simpl_and_btree_rfmt (r : btree_rfmt GF) (b : Bool) (h : Nat) (min_k max_k : Int)
    (m : gmap Int (RefinedType GF)) :
    SimplAnd (r = BR b h min_k max_k m) (b = r.br_root ∧ h = r.br_height ∧ min_k = r.br_min ∧ max_k = r.br_max ∧ m = r.br_map) :=
  ⟨by cases r; constructor
      · intro h; cases h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩; rfl⟩

/-- `:201` (cost 1: the `IsEx` premise is non-dependent and counts, as the port's own `simpl_ex_neq_nil … [IsEx l]` is
priced; upstream's hint database gives the same cost). -/
@[li_instance] instance (priority := 1001 - 1) simple_ex_br_map_eq_empty (r : btree_rfmt GF) [IsEx r] :
    SimplAnd (br_map r = ∅) (∃ b h min max, r = BR b h min max ∅) :=
  ⟨by cases r; constructor
      · intro h; simp only at h; subst h; exact ⟨_, _, _, _, rfl⟩
      · rintro ⟨b, h, mn, mx, he⟩; cases he; rfl⟩

/-- `:205` (cost 0). -/
@[li_instance] instance (priority := 1001 - 0) simpl_eq_cons_app {A : Type} (x : A) (l1 l2 : List A) :
    SimplAnd (x :: l1 = l2 ++ l1) ([x] = l2) :=
  ⟨⟨fun h => (List.append_cancel_right (h.symm.trans rfl : l2 ++ l1 = [x] ++ l1)).symm,
    fun h => by subst h; rfl⟩⟩

/-- `:215`–`:217`: `simpl_and_impl_sym (=) (simpl_eq_cons_app x l1 l2)`, `Global Existing Instance … | 5` (the port's
form for its own `_sym` instances: `AutomationSimplification.lean`). -/
@[li_instance] instance (priority := 1001 - 5) simpl_eq_cons_app_sym {A : Type} (x : A) (l1 l2 : List A) :
    SimplAnd (l2 ++ l1 = x :: l1) ([x] = l2) := simpl_and_impl_sym Eq (simpl_eq_cons_app x l1 l2)

/-- stdpp's `list_insert_id` (`l !! i = Some x → <[i:=x]> l = l`), which the source's `rc::tactics` items rewrite with; a
lemma the dictionary lacks, proved here over the port's list insert (`List.set`). -/
theorem list_insert_id {A : Type} (l : List A) (i : Nat) (x : A) (h : l[i]? = some x) : (<[i := x]> l) = l := by
  show l.set i x = l
  apply List.ext_getElem?; intro j
  rw [List.getElem?_set]
  split
  · rename_i hij; subst hij; rw [ite_eq_left (List.getElem?_eq_some_iff.mp h).1]; exact h.symm
  · rfl

/-- stdpp's `map_eq_dec_empty` (`Decision (m = ∅)`, decided without value equality), which upstream's `bool_decide (br_map r
≠ ∅)` resolves to: over the port's `gmap` by `Std.ExtTreeMap.isEmpty`; a counterpart the dictionary lacks, defined here. -/
instance gmap_eq_empty_dec {V : Type} (m : gmap Int V) : Decidable (m = ∅) :=
  decidable_of_iff (m.isEmpty = true) Std.ExtTreeMap.isEmpty_iff

/-- `:230`: the B-tree invariant. -/
def btree_invariant (o : Nat) (r : btree_rfmt GF) (n : Nat) (ks : List Int) (vs : List (RefinedType GF))
    (cs : List (btree_rfmt GF)) : Prop :=
  if decide (br_map r ≠ ∅) then
    n = ks.length ∧ n = vs.length ∧ n < o ∧ cs.length = n + 1 ∧
    (if br_root r then True else (o + o - 1) / 2 ≤ n + 1) ∧
    br_height r > 0 ∧
    (∀ (i : Nat) (d : btree_rfmt GF), cs[i]? = some d → br_height d = br_height r - 1) ∧
    StronglySorted (· < ·) ks ∧
    (∀ k : Int, is_Some ((br_map r)[k]?) → br_min r ≤ k ∧ k ≤ br_max r) ∧
    (∀ d : btree_rfmt GF, cs[0]? = some d → br_min d = br_min r) ∧
    (∀ (i : Nat) (d : btree_rfmt GF), i ≠ 0 → cs[i]? = some d → ks[i - 1]? = some (br_min d - 1)) ∧
    (∀ d : btree_rfmt GF, cs[n]? = some d → br_max d = br_max r) ∧
    (∀ (i : Nat) (d : btree_rfmt GF), i ≠ n → cs[i]? = some d → ks[i]? = some (br_max d + 1)) ∧
    (∀ (i : Nat) (d : btree_rfmt GF), cs[i]? = some d → ∀ k : Int, is_Some ((br_map d)[k]?) → br_min d ≤ k ∧ k ≤ br_max d) ∧
    br_map r = list_to_map (ks.zip vs) ∪ union_list (br_map <$> cs)
  else
    n = 0 ∧ ks = [] ∧ vs = [] ∧ cs = [] ∧ br_height r = 0

-- `r`'s emptiness is determined by the `TCFastDone` premise (upstream's `fast_done` instantiates it from the context).
/-- `:257` (cost 1: one non-dependent premise). -/
@[li_instance] instance (priority := 1001 - 1) simpl_and_btree_invariant_empty (o : Nat) (r : btree_rfmt GF) (n : Nat) (ks : List Int)
    (vs : List (RefinedType GF)) (cs : List (btree_rfmt GF)) [h : TCFastDone (br_map r = ∅)] :
    SimplAnd (btree_invariant o r n ks vs cs) (n = 0 ∧ ks = [] ∧ vs = [] ∧ cs = [] ∧ br_height r = 0) :=
  ⟨by unfold btree_invariant; rw [ite_eq_right (by simp [h.tc_fast_done])]; exact Iff.rfl⟩

/-- `:455`. -/
def BRroot (h : Nat) (m : gmap Int (RefinedType GF)) : btree_rfmt GF :=
  { br_root := true, br_height := h, br_min := min_int i32, br_max := max_int i32, br_map := m }

/-- `:463`. -/
def non_root (r : btree_rfmt GF) : btree_rfmt GF :=
  { br_root := false, br_height := r.br_height, br_min := r.br_min, br_max := r.br_max, br_map := r.br_map }

/-- `:471`: stdpp's `alter (λ _, place p) k m` as the port's `partial_alter` of the mapped function. -/
def make_sp (p : loc) (k : Int) (m : gmap Int (RefinedType GF)) : gmap Int (RefinedType GF) :=
  partial_alter (Option.map fun _ => (place p : RefinedType GF)) k m

end defs

-- `:475`: `Global Typeclasses Opaque btree_invariant`.
hint_opaque btree_invariant : typeclass_instances
end RefinedCExamples.examples.btree.btree_extra
