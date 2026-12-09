import RefinedC.Typing
open scoped RefinedC.Lithium
/-!
The side file the Lean-annotated copy `RefinedCExamples/examples/quick_sort.c` imports (`//@rc::import quick_sort_lemmas
from RefinedCExamples.examples.quick_sort`): upstream's `examples/proofs/quick_sort/quick_sort_lemmas.v` (RefinedC
2e89846b, BSD: docs/licenses/RefinedC-BSD.txt) transcribed into Lean by hand — the
interval equality `xs =[I]= ys` with its lemmas, `unchanged` with its `SimplBoth` instance, the `range` inductive with its
`ElemOf` (the dictionary's `Membership`), `Decision` (`Decidable`) and `SimplBoth` instances, `range_forall`, `range_empty`,
`extends` (the reserved word escaped, `«extends»`) with `range_forall_extend` and `range_forall_insert`, `partitioned` with its
`SimplBoth` instance, `perm_insert_swap`, `sorted` with `sorted_nil`, `sorted_combine` and `sorted_qsort`, over the dictionary's
counterparts (`<[i:=x]> l` the insert notation over `List.set`, `l !! i = Some x` as `l[i]? = some x`, `Permutation` as `List.Perm`,
`Z.to_nat` as `Int.toNat`); upstream's `Notation "I ⊆ J" := (∀ i, I i → J i)` is written out in `interval_eq_weaken`'s
statement (Lean's `⊆` is the class `HasSubset`'s notation; Lean-forced, unobservable); `Global Typeclasses Opaque` is the port's `hint_opaque`; every instance at upstream's cost
(`priority := 1001 - c`, the priority-less `Global Instance` cost 0). Upstream's `Ltac`s the annotations call — `simpl_insert`,
`solve_unchanged`, `solve_length_by_perm`, `solve_perm_by_trans` — are Lean tactics of the same control flow over the port's
fronts (a `match goal` arm is a search over the local context; a failing arm is the port's level-0 failure, as Ltac's
`match goal` fails; `eauto` the port's front); `split_eq` (a proof-internal `destruct (decide …)`) is not needed by any Lean
proof. The lemmas' statements are upstream's, their proofs Lean's (a proof of the identical statement is not mirrored):
stdpp's `list_insert_id` the `simpl_insert` rewrite uses is proved here under the dictionary. NOT PORTED (proof tooling of
`sorted_qsort`, whose Lean proof takes another route): the natmap section — `natmap_to_list_disjoint_maps`, `indexed`,
`indexed_lookup`, `unindexed`, `unindexed_elem_of`, `strip_Nones_Forall_Some`, `indexed_unindexed`, `filter_index`,
`filter_index_eq`, `filter_in_range`, `filter_out_range`, `filter_in_out_range_perm`, `filter_in_range_perm`,
`range_forall_iff_Forall` (`quick_sort_lemmas.v:156–268`; the dictionary has no `natmap`): a `range_forall` over a range of
indices transports along a permutation that fixes the indices outside the range through the segment of the list
(`(xs.drop a).take (b - a)`, a permutation by cancelling the equal prefix and suffix), the private lemmas `perm_segment` and
`range_forall_ie_perm` below — nothing admitted.
-/

-- L-namespace: a side file declares in the namespace of its module path, as the printed modules do
namespace RefinedCExamples.examples.quick_sort.quick_sort_lemmas
open RefinedC.Caesium RefinedC.Lithium

/-- stdpp's `list_insert_id : l !! i = Some x → <[i:=x]> l = l` (`list_basics.v`) under the dictionary; the proof Lean's. -/
theorem list_insert_id {A : Type} (l : List A) (i : Nat) (x : A) : l[i]? = some x → <[i:=x]> l = l := by
  intro h
  show l.set i x = l
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact List.set_getElem_self hi

/-- `quick_sort_lemmas.v:9`: `Definition interval : Type := nat → Prop`. -/
def interval : Type := Nat → Prop

/-- `:11`. -/
def interval_eq (I : interval) {A : Type} (xs ys : List A) : Prop := ∀ i, I i → xs[i]? = ys[i]?

/-- `:14`: `Notation "xs =[ I ]= ys"`. -/
notation:50 xs:51 " =[" I:0 "]= " ys:51 => interval_eq I xs ys

/-- `:16`. -/
theorem interval_eq_refl (I : interval) {A : Type} (xs : List A) : xs =[I]= xs := fun _ _ => rfl

/-- `:20`. -/
theorem interval_eq_trans (I : interval) {A : Type} (xs ys zs : List A) : xs =[I]= zs → zs =[I]= ys → xs =[I]= ys :=
  fun hxz hzy i hi => (hxz i hi).trans (hzy i hi)

/-- `:27`. -/
theorem interval_eq_insert (I : interval) {A : Type} (xs ys : List A) (i : Nat) (x : A) :
    ¬ I i → xs =[I]= ys → (<[i:=x]> xs) =[I]= ys := by
  intro hi he j hj
  have hne : i ≠ j := fun h => hi (h ▸ hj)
  show (xs.set i x)[j]? = ys[j]?
  rw [List.getElem?_set_ne hne]
  exact he j hj

/-- `:37` — upstream's `Notation "I ⊆ J" := (∀ i, I i → J i)` (`:35`) written out: Lean's `⊆` is the class `HasSubset`'s
notation, and an instance on `interval` would hide the quantifier from the solver `solve_unchanged` runs on the goal
`apply interval_eq_weaken` leaves (upstream's `solve_goal` sees the `∀`), so the statement carries the proposition the
notation abbreviates. -/
theorem interval_eq_weaken (I J : interval) {A : Type} (xs ys : List A) : (∀ i, I i → J i) → xs =[J]= ys → xs =[I]= ys :=
  fun hs he i hi => he i (hs i hi)

/-- `:44`: the lists agree outside `[l, r]`. -/
def unchanged (l r : Int) {A : Type} (xs ys : List A) : Prop :=
  xs =[fun i => (i : Int) < l]= ys ∧ xs =[fun i => (i : Int) > r]= ys
/-! `:46`: `Global Typeclasses Opaque unchanged`. -/
hint_opaque unchanged : typeclass_instances

/-- `:61`: `Global Instance simpl_unchanged … SimplBoth (unchanged l r xs ys) (…)` (cost 0). -/
@[li_instance] instance (priority := 1001 - 0) simpl_unchanged {A : Type} (l r : Int) (xs ys : List A) :
    SimplBoth (unchanged l r xs ys) (xs =[fun i => (i : Int) < l]= ys ∧ xs =[fun i => (i : Int) > r]= ys) :=
  fun _ => ⟨⟨id, id⟩⟩

/-- `:66`: `Inductive range := ie | ei` (`[l, r)`, `(l, r]`). -/
inductive range : Type
  | ie : Nat → Nat → range
  | ei : Nat → Nat → range
export range (ie ei)

/-- `:71`: `Global Instance range_elem_of : ElemOf nat range` (the dictionary's `Membership`). -/
instance range_elem_of : Membership Nat range :=
  ⟨fun I i => match I with
    | ie l r => l ≤ i ∧ i < r
    | ei l r => l < i ∧ i ≤ r⟩
/-! `:76`: `Global Typeclasses Opaque range_elem_of`. -/
hint_opaque range_elem_of : typeclass_instances

/-- `:78`: `Decision (i ∈ I)`. -/
instance range_elem_of_decision (i : Nat) (I : range) : Decidable (i ∈ I) :=
  match I with
  | ie l r => inferInstanceAs (Decidable (l ≤ i ∧ i < r))
  | ei l r => inferInstanceAs (Decidable (l < i ∧ i ≤ r))

/-- `:85`: `SimplBoth (i ∈ ie l r) (l ≤ i ∧ i < r)` (cost 0). -/
@[li_instance] instance (priority := 1001 - 0) simpl_range_elem_of_ie (l r i : Nat) : SimplBoth (i ∈ ie l r) (l ≤ i ∧ i < r) :=
  fun _ => ⟨⟨id, id⟩⟩

/-- `:89`: `SimplBoth (i ∈ ei l r) (l < i ∧ i ≤ r)` (cost 0). -/
@[li_instance] instance (priority := 1001 - 0) simpl_range_elem_of_ei (l r i : Nat) : SimplBoth (i ∈ ei l r) (l < i ∧ i ≤ r) :=
  fun _ => ⟨⟨id, id⟩⟩

/-- `:93`. -/
def range_forall (I : range) {A : Type} (φ : A → Prop) (xs : List A) : Prop :=
  ∀ i x, i ∈ I → (xs[i]? = some x → φ x)

/-- `:96`. -/
def range_empty (I : range) : Prop :=
  match I with
  | ie l r | ei l r => r ≤ l

/-- `:101`. -/
theorem range_forall_empty {A : Type} (xs : List A) (I : range) (φ : A → Prop) :
    range_empty I → range_forall I φ xs := by
  intro he i x hi _
  cases I with
  | ie l r => obtain ⟨h1, h2⟩ := hi; simp only [range_empty] at he; omega
  | ei l r => obtain ⟨h1, h2⟩ := hi; simp only [range_empty] at he; omega

/-- `:107`: `Inductive extends` (the reserved word escaped). -/
inductive «extends» {A : Type} (φ : A → Prop) (xs : List A) : range → range → Prop
  | extends_left (l r : Nat) (x : A) : xs[r]? = some x → φ x → «extends» φ xs (ie l (r + 1)) (ie l r)
  | extends_right (l r : Nat) (x : A) : xs[l]? = some x → φ x → «extends» φ xs (ei (l - 1) r) (ei l r)
export «extends» (extends_left extends_right)

/-- `:120`. -/
theorem range_forall_extend {A : Type} (φ : A → Prop) (I J : range) (xs : List A) :
    «extends» φ xs J I → range_forall I φ xs → range_forall J φ xs := by
  intro h he i x hi hx
  cases h with
  | extends_left l r y hr hy =>
    obtain ⟨hli, hir⟩ := hi
    by_cases hri : r = i
    · subst hri; rw [hr] at hx; cases hx; exact hy
    · exact he i x ⟨hli, by omega⟩ hx
  | extends_right l r y hl hy =>
    obtain ⟨hli, hir⟩ := hi
    by_cases hli' : l = i
    · subst hli'; rw [hl] at hx; cases hx; exact hy
    · exact he i x ⟨by omega, hir⟩ hx

/-- `:129`. -/
theorem range_forall_insert {A : Type} (xs : List A) (I : range) (φ : A → Prop) (i : Nat) (x : A) :
    i ∉ I → range_forall I φ xs → range_forall I φ (<[i:=x]> xs) := by
  intro hi he j y hj hy
  have hne : i ≠ j := fun h => hi (h ▸ hj)
  change (xs.set i x)[j]? = some y at hy
  rw [List.getElem?_set_ne hne] at hy
  exact he j y hj hy

/-- `:137`: `partitioned l s t r key xs`. -/
def partitioned (l s t r : Nat) (key : Int) (xs : List Int) : Prop :=
  range_forall (ie l s) (fun x => x ≤ key) xs ∧ range_forall (ei t r) (fun x => key ≤ x) xs
/-! `:139`: `Global Typeclasses Opaque partitioned`. -/
hint_opaque partitioned : typeclass_instances

/-- `:141`: `SimplBoth (partitioned l s t r key xs) (…)` (cost 0). -/
@[li_instance] instance (priority := 1001 - 0) simpl_partitioned (l s t r : Nat) (key : Int) (xs : List Int) :
    SimplBoth (partitioned l s t r key xs)
      (range_forall (ie l s) (fun x => x ≤ key) xs ∧ range_forall (ei t r) (fun x => key ≤ x) xs) :=
  fun _ => ⟨⟨id, id⟩⟩

/-- the swap of the values written at two distinct positions is a permutation (the induction of `perm_insert_swap`). -/
private theorem perm_set_swap_head {A : Type} (x y : A) : ∀ (l : List A) (j : Nat), j < l.length →
    List.Perm (y :: l.set j x) (x :: l.set j y)
  | [], _, h => absurd h (by simp)
  | d :: l, 0, _ => by simp only [List.set_cons_zero]; exact List.Perm.swap x y l
  | d :: l, j + 1, h => by
    simp only [List.set_cons_succ]
    have ih := perm_set_swap_head x y l j (by simpa using h)
    exact (List.Perm.swap d y _).trans ((ih.cons d).trans (List.Perm.swap x d _))

private theorem perm_set_swap {A : Type} (x y : A) : ∀ (l : List A) (i j : Nat), i ≠ j → i < l.length → j < l.length →
    List.Perm ((l.set i y).set j x) ((l.set i x).set j y)
  | [], _, _, _, hi, _ => absurd hi (by simp)
  | c :: l, 0, 0, hne, _, _ => absurd rfl hne
  | c :: l, 0, j + 1, _, _, hj => by
    simp only [List.set_cons_zero, List.set_cons_succ]
    exact perm_set_swap_head x y l j (by simpa using hj)
  | c :: l, i + 1, 0, _, hi, _ => by
    simp only [List.set_cons_zero, List.set_cons_succ]
    exact perm_set_swap_head y x l i (by simpa using hi)
  | c :: l, i + 1, j + 1, hne, hi, hj => by
    simp only [List.set_cons_succ]
    exact (perm_set_swap x y l i j (fun h => hne (by omega)) (by simpa using hi) (by simpa using hj)).cons c

/-- `:256`. -/
theorem perm_insert_swap {A : Type} (l1 l2 : List A) (i j : Nat) (x y : A) :
    i < l1.length → l1[j]? = some y → List.Perm (<[i:=x]> l1) l2 → List.Perm (<[j:=x]> (<[i:=y]> l1)) l2 := by
  intro hlt hj hp
  change List.Perm ((l1.set i y).set j x) l2
  change List.Perm (l1.set i x) l2 at hp
  by_cases hij : i = j
  · subst hij; rw [List.set_set]; exact hp
  · obtain ⟨hjl, rfl⟩ := List.getElem?_eq_some_iff.mp hj
    have h := @List.set_getElem_self _ (l1.set i x) j (by simpa using hjl)
    rw [List.getElem_set_ne hij] at h
    rw [← h] at hp
    exact (perm_set_swap x l1[j] l1 i j hij hlt hjl).trans hp

/-- `:291`. -/
def sorted (l r : Int) (xs : List Int) : Prop :=
  ∀ (i j : Nat) (x y : Int), l ≤ i ∧ i < j ∧ j ≤ r → xs[i]? = some x → xs[j]? = some y → x ≤ y

/-- `:295`. -/
theorem sorted_nil (xs : List Int) (l r : Int) : r ≤ l → sorted l r xs := by
  intro h i j x y hij _ _; omega

/-- `:300`. -/
theorem sorted_combine (xs : List Int) (k : Nat) (key lo hi : Int) :
    xs[k]? = some key → partitioned lo.toNat k k hi.toNat key xs → sorted lo (k - 1) xs → sorted (k + 1) hi xs →
    sorted lo hi xs := by
  intro hk ⟨hle, hge⟩ hsl hsr i j x y hij hx hy
  by_cases hjk : j < k
  · exact hsl i j x y (by omega) hx hy
  by_cases hki : k < i
  · exact hsr i j x y (by omega) hx hy
  have hxkey : x ≤ key := by
    by_cases hki' : k = i
    · subst hki'; rw [hk] at hx; cases hx; exact Int.le_refl _
    · exact hle i x ⟨by omega, by omega⟩ hx
  have hkeyy : key ≤ y := by
    by_cases hkj : k = j
    · subst hkj; rw [hk] at hy; cases hy; exact Int.le_refl _
    · exact hge j y ⟨by omega, by omega⟩ hy
  omega

/-- the segment `[a, b)` of a list is permuted by a permutation that fixes the indices outside it. -/
private theorem perm_segment {A : Type} (a b : Nat) (xs ys : List A) (hab : a ≤ b) (hp : List.Perm ys xs)
    (heq : ∀ i, (i < a ∨ b ≤ i) → ys[i]? = xs[i]?) :
    List.Perm ((ys.drop a).take (b - a)) ((xs.drop a).take (b - a)) := by
  have h1 : ys.take a = xs.take a := List.ext_getElem? fun i => by
    by_cases hi : i < a
    · rw [List.getElem?_take_of_lt hi, List.getElem?_take_of_lt hi]; exact heq i (Or.inl hi)
    · rw [List.getElem?_take_eq_none (by omega), List.getElem?_take_eq_none (by omega)]
  have h2 : ys.drop b = xs.drop b := List.ext_getElem? fun i => by
    rw [List.getElem?_drop, List.getElem?_drop]; exact heq (b + i) (Or.inr (by omega))
  have hy : ys = ys.take a ++ ((ys.drop a).take (b - a) ++ ys.drop b) := by
    have hb : ys.drop b = (ys.drop a).drop (b - a) := by rw [List.drop_drop, show a + (b - a) = b from by omega]
    rw [hb, List.take_append_drop, List.take_append_drop]
  have hx : xs = xs.take a ++ ((xs.drop a).take (b - a) ++ xs.drop b) := by
    have hb : xs.drop b = (xs.drop a).drop (b - a) := by rw [List.drop_drop, show a + (b - a) = b from by omega]
    rw [hb, List.take_append_drop, List.take_append_drop]
  rw [hy, hx, h1, h2] at hp
  exact (List.perm_append_right_iff _).mp ((List.perm_append_left_iff _).mp hp)

/-- `range_forall` over `[a, b)` transports along a permutation that fixes the indices outside `[a, b)`. -/
private theorem range_forall_ie_perm {A : Type} (φ : A → Prop) (a b : Nat) (xs ys : List A) (hp : List.Perm ys xs)
    (heq : ∀ i, (i < a ∨ b ≤ i) → ys[i]? = xs[i]?) :
    range_forall (ie a b) φ xs → range_forall (ie a b) φ ys := by
  intro hxs i x hi hx
  obtain ⟨hai, hib⟩ := hi
  have hseg := perm_segment a b xs ys (by omega) hp heq
  have hmem : x ∈ (ys.drop a).take (b - a) := by
    rw [List.mem_iff_getElem?]
    exact ⟨i - a, by rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, show a + (i - a) = i from by omega]; exact hx⟩
  rw [hseg.mem_iff, List.mem_iff_getElem?] at hmem
  obtain ⟨j, hj⟩ := hmem
  have hjlt : j < b - a := by
    have := (List.getElem?_eq_some_iff.mp hj).1
    simp only [List.length_take, List.length_drop] at this; omega
  rw [List.getElem?_take_of_lt hjlt, List.getElem?_drop] at hj
  exact hxs (a + j) x ⟨by omega, by omega⟩ hj

/-- `:325`. -/
theorem sorted_qsort (xs1 xs2 xs3 : List Int) (k : Nat) (key lo hi : Int) :
    xs1[k]? = some key → partitioned lo.toNat k k hi.toNat key xs1 → List.Perm xs2 xs1 → unchanged lo (k - 1) xs2 xs1 →
    sorted lo (k - 1) xs2 → List.Perm xs3 xs2 → unchanged (k + 1) hi xs3 xs2 → sorted (k + 1) hi xs3 → sorted lo hi xs3 := by
  intro hk ⟨hle, hge⟩ hp21 ⟨heq21, heq21'⟩ hsl hp32 ⟨heq32, heq32'⟩ hsr
  -- `xs3` agrees with `xs2` below `k + 1` and with `xs1` at `k`
  have h32 : ∀ i, i ≤ k → xs3[i]? = xs2[i]? := fun i h => heq32 i (show (i : Int) < (k : Int) + 1 by omega)
  have h21 : ∀ i, k ≤ i → xs2[i]? = xs1[i]? := fun i h => heq21' i (show (i : Int) > (k : Int) - 1 by omega)
  apply sorted_combine xs3 k key lo hi
  · rw [h32 k (Nat.le_refl k), h21 k (Nat.le_refl k)]; exact hk
  · constructor
    · -- `[lo, k)`: `xs1` to `xs2` by the permutation fixing the outside, `xs2` to `xs3` pointwise
      have h2 : range_forall (ie lo.toNat k) (fun x => x ≤ key) xs2 :=
        range_forall_ie_perm _ _ _ xs1 xs2 hp21 (fun i hi => by
          rcases hi with h | h
          · exact heq21 i (show (i : Int) < lo by omega)
          · exact h21 i h) hle
      intro i x hi hx
      exact h2 i x hi (by rw [← h32 i (by obtain ⟨_, h⟩ := hi; omega)]; exact hx)
    · -- `(k, hi]`: `xs1` to `xs2` pointwise, `xs2` to `xs3` by the permutation fixing the outside
      have h2 : range_forall (ei k hi.toNat) (fun x => key ≤ x) xs2 := fun i x hi hx =>
        hge i x hi (by rw [← h21 i (by obtain ⟨h, _⟩ := hi; omega)]; exact hx)
      have h3 : range_forall (ie (k + 1) (hi.toNat + 1)) (fun x => key ≤ x) xs3 :=
        range_forall_ie_perm _ _ _ xs2 xs3 hp32 (fun i hi => by
          rcases hi with h | h
          · exact heq32 i (show (i : Int) < (k : Int) + 1 by omega)
          · exact heq32' i (show (i : Int) > hi by omega))
          (fun i x hm hx => by obtain ⟨h1, h2'⟩ := hm; exact h2 i x ⟨by omega, by omega⟩ hx)
      intro i x hm hx
      obtain ⟨h1, h2'⟩ := hm
      exact h3 i x ⟨by omega, by omega⟩ hx
  · intro i j x y hij hx hy
    exact hsl i j x y hij (by rw [← h32 i (by omega)]; exact hx) (by rw [← h32 j (by omega)]; exact hy)
  · exact hsr

end RefinedCExamples.examples.quick_sort.quick_sort_lemmas

/-! Upstream's `Ltac`s the annotations call (`quick_sort_lemmas.v:3`, `:48`, `:275`, `:284`), as Lean tactics of the same
control flow: a `match goal` arm is a search over the goal and the local context, an arm's tactic on the first match, the
port's level-0 failure (`liNoMatch`) when no arm matches — what Ltac's `match goal` raises, which `liTry` absorbs. Declared
outside the namespace (a tactic's name is global, as an `Ltac`'s is). -/
open Lean Elab Tactic Meta in
/-- `:3`: `Ltac simpl_insert := match goal with | [ H : ?xs !! ?i = Some ?x |- context [ (<[?i:=?x]> ?xs) ] ] =>
rewrite (list_insert_id _ _ _ H) end`. -/
elab "simpl_insert" : tactic => withMainContext do
  let goal ← instantiateMVars (← getMainTarget)
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let some (_, lhs, rhs) := ty.eq? | continue
    let some (_, x) := rhs.app2? ``Option.some | continue
    let .app (.app getE xs) i := lhs | continue
    unless getE.isAppOfArity ``GetElem?.getElem? 5 do continue
    let pat ← try mkAppM ``RefinedC.Caesium.MapInsert.insert #[i, x, xs] catch _ => continue
    unless (goal.find? (· == pat)).isSome do continue
    let pf ← mkAppM ``RefinedCExamples.examples.quick_sort.quick_sort_lemmas.list_insert_id #[xs, i, x, d.toExpr]
    let g ← getMainGoal
    let r ← g.rewrite goal pf
    let g' ← g.replaceTargetEq r.eNew r.eqProof
    replaceMainGoal (g' :: r.mvarIds)
    return
  RefinedC.Lithium.liNoMatch m!"simpl_insert: no hypothesis `xs[i]? = some x` with `<[i:=x]> xs` in the goal"

open Lean Elab Tactic Meta in
/-- `:48`: `Ltac solve_unchanged := try done; match goal with | [ |- ?X =[_]= ?X ] => by apply interval_eq_refl | [ |- <[_:=_]> _
=[_]= _ ] => apply interval_eq_insert; [ solve_goal | solve_unchanged ] | [ _ : ?X =[?a]= ?Y |- ?X =[_]= ?Y ] => apply
interval_eq_weaken with (J := a); [ solve_goal | solve_unchanged ] | [ _ : ?X =[_]= ?Z |- ?X =[_]= _ ] => apply
interval_eq_trans with (zs := Z); solve_unchanged end` — the four arms in upstream's order on the first hypothesis that
matches, the next hypothesis on an arm's failure (Ltac's `match goal` backtracks). -/
partial def solveUnchanged : TacticM Unit := do
  try evalTactic (← `(tactic| done)) catch _ => pure ()
  if (← getUnsolvedGoals).isEmpty then return
  withMainContext do
  let goal ← instantiateMVars (← getMainTarget)
  let some (_, _, lhs, rhs) := goal.app4? ``RefinedCExamples.examples.quick_sort.quick_sort_lemmas.interval_eq
    | RefinedC.Lithium.liNoMatch m!"solve_unchanged: the goal is not `_ =[_]= _`"
  -- arm 1
  if ← isDefEq lhs rhs then
    evalTactic (← `(tactic| apply RefinedCExamples.examples.quick_sort.quick_sort_lemmas.interval_eq_refl))
    if (← getUnsolvedGoals).isEmpty then return
    RefinedC.Lithium.liNoMatch m!"solve_unchanged: `interval_eq_refl` left a goal"
  -- arm 2
  if lhs.isAppOfArity ``RefinedC.Caesium.MapInsert.insert 7 then
    evalTactic (← `(tactic| apply RefinedCExamples.examples.quick_sort.quick_sort_lemmas.interval_eq_insert))
    let gs ← getUnsolvedGoals
    match gs with
    | [g1, g2] =>
      setGoals [g1]; evalTactic (← `(tactic| solve_goal))
      setGoals [g2]; solveUnchanged
      return
    | _ => RefinedC.Lithium.liNoMatch m!"solve_unchanged: `interval_eq_insert` did not leave two goals"
  -- arm 3 and arm 4 over the context, the first hypothesis `X =[a]= Y` (resp. `X =[_]= Z`) whose tactic succeeds
  let s ← saveState
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let some (a, _, x, y) := ty.app4? ``RefinedCExamples.examples.quick_sort.quick_sort_lemmas.interval_eq | continue
    if (← isDefEq x lhs) && (← isDefEq y rhs) then
      try
        evalTactic (← `(tactic| apply RefinedCExamples.examples.quick_sort.quick_sort_lemmas.interval_eq_weaken (J := $(← Term.exprToSyntax a))))
        let gs ← getUnsolvedGoals
        match gs with
        | [g1, g2] =>
          setGoals [g1]; evalTactic (← `(tactic| solve_goal))
          setGoals [g2]; solveUnchanged
          return
        | _ => throwError "solve_unchanged: `interval_eq_weaken` did not leave two goals"
      catch _ => s.restore
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let some (_, _, x, z) := ty.app4? ``RefinedCExamples.examples.quick_sort.quick_sort_lemmas.interval_eq | continue
    if ← isDefEq x lhs then
      try
        evalTactic (← `(tactic| apply RefinedCExamples.examples.quick_sort.quick_sort_lemmas.interval_eq_trans (zs := $(← Term.exprToSyntax z))))
        let gs ← getUnsolvedGoals
        for g in gs do
          setGoals [g]; solveUnchanged
        return
      catch _ => s.restore
  RefinedC.Lithium.liNoMatch m!"solve_unchanged: no arm matches"

elab "solve_unchanged" : tactic => solveUnchanged

open Lean Elab Tactic Meta in
/-- `:275`: `Ltac solve_length_by_perm := repeat match goal with | [ H : ?xs ≡ₚ ?ys |- context [ (length ?xs) ] ] => rewrite
(Permutation_length H) end; solve_goal`. -/
partial def solveLengthByPerm : TacticM Unit := withMainContext do
  let goal ← instantiateMVars (← getMainTarget)
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let some (_, xs, _) := ty.app3? ``List.Perm | continue
    let pat ← mkAppM ``List.length #[xs]
    unless (goal.find? (· == pat)).isSome do continue
    let pf ← mkAppM ``List.Perm.length_eq #[d.toExpr]
    let g ← getMainGoal
    let r ← g.rewrite goal pf
    let g' ← g.replaceTargetEq r.eNew r.eqProof
    replaceMainGoal (g' :: r.mvarIds)
    solveLengthByPerm
    return
  evalTactic (← `(tactic| solve_goal))

elab "solve_length_by_perm" : tactic => solveLengthByPerm

/-- `:284`: `Ltac solve_perm_by_trans := repeat (eapply Permutation_trans; eauto)` — `eapply Permutation_trans` is the
port's `liApply List.Perm.trans` (the middle list a metavariable; the front translates the host's `apply` failure to
Ltac's level 0, where the host's `apply` would raise an implementation error through `liRepeat`), Coq's `;` over its goals
`<;>`, `eauto` the port's front, Coq's `repeat` the port's `liRepeat` (the host's `repeat` would swallow a counterpart's
refusal). -/
macro "solve_perm_by_trans" : tactic => `(tactic| liRepeat (liApply List.Perm.trans <;> eauto))
