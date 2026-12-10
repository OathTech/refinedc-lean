import RefinedC.Typing
/-!
The side file the Lean-annotated copy `RefinedCExamples/examples/VerifyThis2021/challenge1.c` imports
(`//@rc::import challenge1_lemmas from RefinedCExamples.examples.VerifyThis2021.challenge1`): upstream's
`examples/VerifyThis2021/proofs/challenge1/challenge1_lemmas.v` (RefinedC 2e89846b, BSD: docs/licenses/RefinedC-BSD.txt)
transcribed into Lean by hand, IN PART: the definitions the specifications name — `lexico_lt` (`bool_decide` as the
dictionary's `bif decide …`) with its infix `<ₗ`, `swap` (stdpp's `default 0 (A !! i)` as `A[i]?.getD 0`, `<[i:=x]> A` the
dictionary's list insert), `next_start`, `next_end`, the inductives `next_partial_swap` and `next_perm` (`≡ₚ` the dictionary's
`List.Perm`, `Sorted Z.ge` the dictionary's `Sorted (· ≥ ·)`), the instances `ge_trans` (`Transitive Z.ge`, the dictionary's
`Transitive`) and `lexico_trans`, and the lemmas with a short Lean proof — `take_cons'`, `take_0'`, `drop_cons'`, `drop_0'`,
`lookup_cons_eq_0`, `insert_cons_ne_0`, `tail_drop`, `Sorted_small`, `swap_intro`, `next_start_Sorted`, `next_start_lt`,
`next_end_gt`, `next_end_upper`, `next_partial_swap_mono`, `next_perm_implies_perm`, `next_perm_implies_lexico`,
`lexico_irrefl` — and the instances `simpl_and_fmap_snoc` (stdpp's `TCEq` premise, which has no counterpart, as the direct pattern
`[f y]`: the same unification) and `simpl_next_start_Unsafe` (its `TCFastDone` premise determining `i2`, as the
mutable-map side file's) — their statements upstream's, their proofs Lean's (a proof of the identical statement is not mirrored).
NOT PORTED (the statements are stated nowhere here, so nothing
is admitted): the `simplify_list` hint database and tactic (`challenge1_lemmas.v:32–82`: `Hint Rewrite … using list_lia` into
a named database and an `Ltac` over `simplify_length`/`autorewrite`/`list_lia`, stdpp tooling with no front in the port), `insert_eq_0`, `StronglySorted_NoDup`, `Sorted_lookup_next`,
`Sorted_insert`, `delete_drop`, `insert_Permutation`, `exists_snoc`, the `lexico` section's `lexico_top`, `lexico_bot`,
`lexico_bot'`, `lexico_eq`, `swap_app_l`, `swap_app_r`, `swap_start_end`, `next_start_bound`, `next_end_exists`, `next_partial_finish_step` (`:452–531`, upstream's longest proof),
`next_partial_finish`, `next_perm_end`, `next_perm_cons`, `next_perm_app`, `next_perm_next`, `all_perms` and `perms_no_dup`
— the lemmas `next`'s and `permut`'s `rc::tactics` holes name (`next_perm_end`, `next_perm_next`, `next_end_exists`,
`all_perms`, `perms_no_dup`); their Lean proofs are list-combinatorial arguments of several hundred lines in the upstream
(`Sorted_StronglySorted`, `delete_Permutation`, `Permutation_inj`-style reasoning over stdpp's list library),
so the holes naming them stop at the unknown name where the script reaches them.
-/

-- L-namespace: a side file declares in the namespace of its module path, as the printed modules do
namespace RefinedCExamples.examples.VerifyThis2021.challenge1.challenge1_lemmas
open RefinedC.Caesium RefinedC.Lithium

/-! `challenge1_lemmas.v:7–30`: the list facts with a side condition (stdpp's `pred n` is `n - 1`). -/
theorem take_cons' {A : Type} (n : Nat) (a : A) (l : List A) : n ≠ 0 → take n (a :: l) = a :: take (n - 1) l := by
  cases n with
  | zero => intro h; exact absurd rfl h
  | succ n => intro _; rfl
theorem take_0' {A : Type} (n : Nat) (l : List A) : n = 0 → take n l = [] := by
  intro h; subst h; rfl
theorem drop_cons' {A : Type} (n : Nat) (a : A) (l : List A) : n ≠ 0 → drop n (a :: l) = drop (n - 1) l := by
  cases n with
  | zero => intro h; exact absurd rfl h
  | succ n => intro _; rfl
theorem drop_0' {A : Type} (n : Nat) (l : List A) : n = 0 → drop n l = l := by
  intro h; subst h; rfl
theorem lookup_cons_eq_0 {A : Type} (l : List A) (x : A) (i : Nat) : i = 0 → (x :: l)[i]? = some x := by
  intro h; subst h; rfl
theorem insert_cons_ne_0 {A : Type} (l : List A) (x y : A) (i : Nat) : i ≠ 0 → (<[i := y]> (x :: l)) = x :: (<[i - 1 := y]> l) := by
  cases i with
  | zero => intro h; exact absurd rfl h
  | succ i => intro _; rfl
theorem tail_drop {A : Type} (l : List A) : l.tail = drop 1 l := by
  cases l <;> rfl

/-- `challenge1_lemmas.v:84`: `SimplBoth ((f <$> l) ++ [x] = k) (f <$> l ++ [y] = k) | 1` under `TCEq x (f y)`. stdpp's `TCEq`
has no counterpart in the port (`RefinedC/Caesium/COUNTERPART-DICTIONARY.md` names none); its one role here is to unify `x` with `f y` for an
output `y`, which the pattern `[f y]` asks of the instance's own unification directly — the same instantiation, no observable
difference. -/
@[li_instance] instance (priority := 1001 - 1) simpl_and_fmap_snoc {A B : Type} (f : A → B) (l : List A) (y : A) (k : List B) :
    SimplBoth (List.map f l ++ [f y] = k) (List.map f (l ++ [y]) = k) := by
  intro _; constructor; rw [List.map_append, List.map_cons, List.map_nil]; exact Iff.rfl

/-- `challenge1_lemmas.v:87`: `Transitive Z.ge`. -/
theorem ge_trans : Transitive (fun a b : Int => a ≥ b) := fun _ _ _ h1 h2 => Int.le_trans h2 h1

/-- `challenge1_lemmas.v:90`. -/
theorem Sorted_small {A : Type} (R : A → A → Prop) (l : List A) : l.length ≤ 1 → Sorted R l := by
  intro h
  match l, h with
  | [], _ => exact List.IsChain.nil
  | [_], _ => exact List.IsChain.singleton _
  | _ :: _ :: _, h => simp at h

/-- `challenge1_lemmas.v:160`: the lexicographic order on `list Z`, a `Fixpoint` over both lists. -/
def lexico_lt : List Int → List Int → Bool
  | [], [] => false
  | x1 :: l1', x2 :: l2' => bif decide (x1 = x2) then lexico_lt l1' l2' else decide (x1 < x2)
  | _, _ => false

/-- `challenge1_lemmas.v:167`: `Infix "<ₗ" := lexico_lt (at level 80)`. -/
infix:80 " <ₗ " => lexico_lt

/-- `challenge1_lemmas.v:231`: `Transitive (λ l1 l2 : list Z, l1 <ₗ l2)`. -/
theorem lexico_trans : Transitive (fun l1 l2 : List Int => (l1 <ₗ l2) = true) := by
  intro l1
  induction l1 with
  | nil => intro l2 l3 h1; cases l2 <;> simp [lexico_lt] at h1
  | cons x1 l1 ih =>
    intro l2 l3 h1 h2
    cases l2 with
    | nil => simp [lexico_lt] at h1
    | cons x2 l2 =>
      cases l3 with
      | nil => simp [lexico_lt] at h2
      | cons x3 l3 =>
        simp only [lexico_lt] at h1 h2 ⊢
        by_cases e12 : x1 = x2
        · subst e12
          simp only [decide_true, Bool.cond_true] at h1
          by_cases e23 : x1 = x3
          · subst e23; simp only [decide_true, Bool.cond_true] at h2 ⊢; exact ih l2 l3 h1 h2
          · simp only [e23, decide_false, Bool.cond_false] at h2 ⊢; exact h2
        · simp only [e12, decide_false, Bool.cond_false, decide_eq_true_eq] at h1
          by_cases e23 : x2 = x3
          · subst e23; simp only [e12, decide_false, Bool.cond_false, decide_eq_true_eq]; exact h1
          · simp only [e23, decide_false, Bool.cond_false, decide_eq_true_eq] at h2
            have e13 : x1 ≠ x3 := by omega
            simp only [e13, decide_false, Bool.cond_false, decide_eq_true_eq]; omega

/-- `challenge1_lemmas.v:238`. -/
theorem lexico_irrefl (A : List Int) : ¬ ((A <ₗ A) = true) := by
  induction A with
  | nil => simp [lexico_lt]
  | cons x l ih => simp only [lexico_lt, decide_true, Bool.cond_true]; exact ih

/-- `challenge1_lemmas.v:243`: the swap of two positions (`default 0 (A !! i)` the dictionary's `getD`). -/
def swap (i j : Nat) (A : List Int) : List Int :=
  <[j := A[i]?.getD 0]> (<[i := A[j]?.getD 0]> A)
hint_opaque swap : typeclass_instances

/-- `challenge1_lemmas.v:247`. -/
theorem swap_intro (i : Nat) (ni : Int) (j : Nat) (nj : Int) (A : List Int) :
    A[i]? = some ni → A[j]? = some nj → (<[j := ni]> (<[i := nj]> A)) = swap i j A := by
  intro hi hj; unfold swap; rw [hi, hj]; rfl

/-- `challenge1_lemmas.v:284`: the position `i` starts the next permutation's change. -/
def next_start (i : Nat) (A : List Int) : Prop :=
  ∃ ni niprev, A[i]? = some ni ∧ A[i - 1]? = some niprev ∧ niprev < ni ∧ Sorted (fun a b : Int => a ≥ b) (drop i A)
hint_opaque next_start : typeclass_instances

/-- `challenge1_lemmas.v:290`: the position `j` ends it. -/
def next_end (i j : Nat) (A : List Int) : Prop :=
  ∃ nj ni, A[j]? = some nj ∧ A[i - 1]? = some ni ∧ ni < nj ∧ i ≤ j ∧
    (∀ (u : Nat) nu, A[u]? = some nu → j < u → nu ≤ ni)
hint_opaque next_end : typeclass_instances

/-- `challenge1_lemmas.v:297`: the partial reversal of the tail, swap by swap. -/
inductive next_partial_swap : Nat → Nat → Nat → List Int → List Int → Prop
  | NPSBase (s i j : Nat) (A Acur : List Int) (e : Nat) :
      next_end i e A →
      s = i →
      j = A.length - 1 →
      Acur = swap (s - 1) e A →
      next_partial_swap s i j Acur A
  | NPSStep (s i j : Nat) (A A' Acur : List Int) :
      s < i →
      j < A.length - 1 →
      i ≤ j + 1 →
      next_partial_swap s (i - 1) (j + 1) A' A →
      Acur = swap (i - 1) (j + 1) A' →
      next_partial_swap s i j Acur A
export next_partial_swap (NPSBase NPSStep)

/-- `challenge1_lemmas.v:312`: the next permutation in the lexicographic order, or none. -/
inductive next_perm : List Int → Option (List Int) → Prop
  | NPNext (l1 l2 : List Int) :
      List.Perm l1 l2 →
      (l1 <ₗ l2) = true →
      (∀ l3, List.Perm l3 l1 → (l1 <ₗ l3) = true → (l3 <ₗ l2) = true → False) →
      next_perm l1 (some l2)
  | NPEnd (l1 : List Int) :
      ¬ (∃ l2, List.Perm l1 l2 ∧ (l1 <ₗ l2) = true) →
      next_perm l1 none
export next_perm (NPNext NPEnd)

/-- `challenge1_lemmas.v:332`. -/
theorem next_start_Sorted (i : Nat) (A : List Int) : next_start i A → Sorted (fun a b : Int => a ≥ b) (drop i A) := by
  rintro ⟨_, _, _, _, _, h⟩; exact h

-- `simpl_next_start_Unsafe`'s `TCFastDone` premise determines the `i2` of the conclusion from the context (Coq's `fast_done`
-- instantiates it).
/-- `challenge1_lemmas.v:337`: `SimplAndUnsafe (next_start i1 A) (i1 = i2)` under `TCFastDone (next_start i2 A)` — no cost
stated: one premise, cost 1 by the engine's reading. -/
@[li_instance] instance (priority := 1001 - 1) simpl_next_start_Unsafe (i1 i2 : Nat) (A : List Int) [h : TCFastDone (next_start i2 A)] :
    SimplAndUnsafe (next_start i1 A) (i1 = i2) :=
  ⟨fun he => he ▸ h.tc_fast_done⟩

/-- `challenge1_lemmas.v:341`. -/
theorem next_start_lt (i : Nat) (A : List Int) (ni niprev : Int) :
    next_start i A → A[i]? = some ni → A[i - 1]? = some niprev → niprev < ni := by
  rintro ⟨ni', niprev', h1, h2, h3, _⟩ h1' h2'
  rw [h1] at h1'; rw [h2] at h2'
  cases h1'; cases h2'; exact h3

/-- `challenge1_lemmas.v:347`. -/
theorem next_end_gt (j i e : Nat) (A : List Int) (niprev nj : Int) :
    next_end i e A → A[i - 1]? = some niprev → A[j]? = some nj → ¬ nj ≤ niprev → ¬ e < j := by
  rintro ⟨_, ni, _, h2, _, _, hall⟩ h2' hj hnle hlt
  rw [h2] at h2'; cases h2'
  exact hnle (hall j nj hj hlt)

/-- `challenge1_lemmas.v:385`. -/
theorem next_end_upper (i e : Nat) (A : List Int) : next_end i e A → e ≤ A.length - 1 := by
  rintro ⟨nj, _, hj, _⟩
  obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hj
  omega

/-- `challenge1_lemmas.v:391`. -/
theorem next_partial_swap_mono (s1 s2 i1 i2 j1 j2 : Nat) (Acur1 Acur2 A1 A2 : List Int) :
    next_partial_swap s1 i1 j1 Acur1 A1 → s1 = s2 → i1 = i2 → j1 = j2 → Acur1 = Acur2 → A1 = A2 →
    next_partial_swap s2 i2 j2 Acur2 A2 := by
  intro h e1 e2 e3 e4 e5; subst e1 e2 e3 e4 e5; exact h

/-- `challenge1_lemmas.v:525`. -/
theorem next_perm_implies_perm (A B : List Int) : next_perm A (some B) → List.Perm A B := by
  intro h; cases h with | NPNext _ hp _ _ => exact hp
/-- `challenge1_lemmas.v:528`. -/
theorem next_perm_implies_lexico (A B : List Int) : next_perm A (some B) → (A <ₗ B) = true := by
  intro h; cases h with | NPNext _ _ hl _ => exact hl

end RefinedCExamples.examples.VerifyThis2021.challenge1.challenge1_lemmas
