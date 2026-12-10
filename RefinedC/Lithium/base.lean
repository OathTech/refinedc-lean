import Iris.ProofMode
import RefinedC.Caesium.base
import RefinedC.Caesium.LeanSupport.LithiumInstances

/-!
FOLLOWED: RefinedC 2e89846b, lithium/base.v (BSD, docs/licenses/RefinedC-BSD.txt): ported on demand,
the items a later statement needs, in the file's order. Today: the `TCOneIsSome` classes (base.v:228–242) and
`TCDone` (base.v:244–245), the premises of `typing/programs.v`'s simplification and write rules; `AssumeInj` with
`assume_inj_inj` (base.v:249–250), `list_Forall` (base.v:306) and `list_subequiv` (base.v:532), the heads of
`lithium/simpl_instances.v`'s instances; the nine lemmas of `normalize.v`'s rewrite set (base.v:266–280, 379, 807–836), `tac_and_assoc`, `tac_exist_assoc`,
`list_fmap_Forall2_proper` (base.v:221–224, 482), the lemmas the typing automation applies (base.v:274's `Is_true_eq` not mirrored: `Is_true b` ↦ `b = true` makes it the identity).
The file re-exports stdpp (`From stdpp Require Export …`), so the
stdpp and Coq-stdlib counterparts the port needs sit here too: `TCExists`, `TCFastDone`, `eq_Symmetric`, `neq_Symmetric`, `Inj`,
`TCForall2`, `maybe2_cons`, `rotate_nat_add`, `locked`.
-/

universe u v

namespace RefinedC.Lithium
open scoped RefinedC.Caesium

/-- base.v:228: `Inductive TCOneIsSome`, an `Existing Class`, its two constructors `Existing Instance`s. -/
class inductive TCOneIsSome {A : Type} : Option A → Option A → Prop
  | tc_one_is_some_left (n1 : A) (o2 : Option A) : TCOneIsSome (some n1) o2
  | tc_one_is_some_right (o1 : Option A) (n2 : A) : TCOneIsSome o1 (some n2)

attribute [instance 1001 - 0, li_instance] TCOneIsSome.tc_one_is_some_left TCOneIsSome.tc_one_is_some_right

/-- base.v:235: `Inductive TCOneIsSome3`, likewise. -/
class inductive TCOneIsSome3 {A : Type} : Option A → Option A → Option A → Prop
  | tc_one_is_some3_left (n1 : A) (o2 o3 : Option A) : TCOneIsSome3 (some n1) o2 o3
  | tc_one_is_some3_middle (o1 : Option A) (n2 : A) (o3 : Option A) : TCOneIsSome3 o1 (some n2) o3
  | tc_one_is_some3_right (o1 o2 : Option A) (n3 : A) : TCOneIsSome3 o1 o2 (some n3)

attribute [instance 1001 - 0, li_instance] TCOneIsSome3.tc_one_is_some3_left TCOneIsSome3.tc_one_is_some3_middle
  TCOneIsSome3.tc_one_is_some3_right

/-- stdpp `base.v:416`: `Class Inj {A B} (R : relation A) (S : relation B) (f : A → B) : Prop := inj x y : S (f x) (f y) →
R x y`, a counterpart for an upstream dependency as `TCExists` is: the premise of `assume_inj_inj` below, relational
where Lean core's `Function.Injective` is `(=)`/`(=)` only. -/
class Inj {A : Type u} {B : Type v} (R : A → A → Prop) (S : B → B → Prop) (f : A → B) : Prop where
  inj (x y : A) : S (f x) (f y) → R x y

/-- base.v:249: `AssumeInj` is a hint that automation should treat `f` as if it were injective, even though the
injectivity might not be provable. -/
class AssumeInj {A : Type u} {B : Type v} (R : A → A → Prop) (S : B → B → Prop) (f : A → B) : Prop where
  assume_inj : True

/-- base.v:250; cost 1 (the `Inj` premise). -/
@[li_instance] instance (priority := 1001 - 1) assume_inj_inj {A : Type u} {B : Type v} (R : A → A → Prop) (S : B → B → Prop) (f : A → B)
    [Inj R S f] : AssumeInj R S f := ⟨trivial⟩

/-- base.v:306: `Definition list_Forall {A} (P : nat → A → Prop) (xs : list A) : Prop := ∀ i x, xs !! i = Some x → P i x`;
`Typeclasses Opaque` (line 308): a `def`. -/
def list_Forall {A : Type u} (P : Nat → A → Prop) (xs : List A) : Prop := ∀ i x, xs[i]? = some x → P i x

/-- base.v:532: `Definition list_subequiv {A} (ignored : list nat) (l1 l2 : list A) : Prop := ∀ i, length l1 = length l2 ∧
(i ∉ ignored → l1 !! i = l2 !! i)`. -/
def list_subequiv {A : Type u} (ignored : List Nat) (l1 l2 : List A) : Prop :=
  ∀ i, l1.length = l2.length ∧ (i ∉ ignored → l1[i]? = l2[i]?)

/-- base.v:538: `Instance list_subequiv_equiv ig : Equivalence (list_subequiv ig)`; Coq's `Equivalence` ↦ the three Lean
core classes its proofs feed — `Std.Symm` under upstream's name (the one `simpl_both_sym (list_subequiv ig) …` consults),
`Std.Refl` and `Trans` beside it (the typing ledger's `PreOrder` rule); cost 0. -/
@[li_instance] instance (priority := 1001 - 0) list_subequiv_equiv {A : Type u} (ig : List Nat) :
    Std.Symm (list_subequiv (A := A) ig) :=
  ⟨fun _ _ h i => ⟨(h i).1.symm, fun hi => ((h i).2 hi).symm⟩⟩
@[li_instance] instance (priority := 1001 - 0) list_subequiv_equiv_refl {A : Type u} (ig : List Nat) :
    Std.Refl (list_subequiv (A := A) ig) :=
  ⟨fun _ _ => ⟨rfl, fun _ => rfl⟩⟩
@[li_instance] instance (priority := 1001 - 0) list_subequiv_equiv_trans {A : Type u} (ig : List Nat) :
    Trans (list_subequiv (A := A) ig) (list_subequiv ig) (list_subequiv ig) :=
  ⟨fun h1 h2 i => ⟨(h1 i).1.trans (h2 i).1, fun hi => ((h1 i).2 hi).trans ((h2 i).2 hi)⟩⟩

/-- stdpp `list_basics.v:40`: `maybe2 cons`, the `Maybe2 (@cons A)` instance (`λ l, match l with x :: l => Some (x, l) | _ =>
None end`); Lean core and Batteries have no `uncons`: a counterpart for an upstream dependency, the head of
`lithium/simpl_instances.v`'s `simpl_to_cons_*` and the refinement in `typing/tyfold.v:31`. -/
def maybe2_cons {A : Type u} : List A → Option (A × List A)
  | [] => none
  | x :: l => some (x, l)

/-- stdpp `numbers.v:1611`: `rotate_nat_add base offset len := Z.to_nat ((Z.of_nat base + Z.of_nat offset) `mod` Z.of_nat
len)` (the `mod` Coq's `Z.modulo`, the port's counterpart); no existing Lean counterpart: a local definition for an upstream dependency
(`rotate n l` itself is Lean core's `List.rotateLeft l n`, the same list). -/
def rotate_nat_add (base offset len : Nat) : Nat :=
  (RefinedC.Caesium.Z.modulo ((base : Int) + (offset : Int)) (len : Int)).toNat

/-- base.v:266: `bool_decide (bool_to_Z b ≠ 0) = b` (an entry of `normalize.v`'s rewrite set; `bool_decide` ↦ `decide`,
`bool_to_Z` the port's). -/
theorem bool_to_Z_neq_0_bool_decide (b : Bool) : decide (RefinedC.Caesium.bool_to_Z b ≠ 0) = b := by
  cases b <;> simp [RefinedC.Caesium.bool_to_Z]
/-- base.v:270: `bool_decide (bool_to_Z b = 0) = negb b`. -/
theorem bool_to_Z_eq_0_bool_decide (b : Bool) : decide (RefinedC.Caesium.bool_to_Z b = 0) = !b := by
  cases b <;> simp [RefinedC.Caesium.bool_to_Z]
/-- base.v:277: `bool_decide (x = x) = true`. -/
theorem bool_decide_eq_x_x_true {A : Sort u} (x : A) [Decidable (x = x)] : decide (x = x) = true :=
  decide_eq_true rfl
/-- base.v:280: `(if bool_decide P then x else x) = x` (Coq's `if` on `bool` ↦ `bif`). -/
theorem if_bool_decide_eq_branches {A : Sort u} (P : Prop) [Decidable P] (x : A) :
    (bif decide P then x else x) = x := by
  cases decide P <;> rfl
/-- base.v:379: `list_insert i x l = <[i := x]> l` (stdpp's raw `list_insert` ↦ `List.set`, the port's insert instance
folding it). -/
theorem list_insert_fold {A : Type} (l : List A) (i : Nat) (x : A) : List.set l i x = <[i:=x]> l := rfl

/-- Proof tooling (not an item): every positive natural is a power of two times an odd number. -/
private theorem exists_pow_two_mul_odd : ∀ m : Nat, 0 < m → ∃ k a, m = 2 ^ k * (2 * a + 1)
  | m, hm => by
    rcases Nat.mod_two_eq_zero_or_one m with h | h
    · obtain ⟨m', hm'⟩ : ∃ m', m = 2 * m' := ⟨m / 2, by omega⟩
      have hm'pos : 0 < m' := by omega
      obtain ⟨k, a, hka⟩ := exists_pow_two_mul_odd m' hm'pos
      exact ⟨k + 1, a, by rw [hm', hka, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ k)]⟩
    · exact ⟨0, m / 2, by rw [Nat.pow_zero, Nat.one_mul]; omega⟩
  termination_by m => m
  decreasing_by omega

/-- Proof tooling (not an item): the exponent of two in `2 ^ k * odd` bounds every power of two dividing it. -/
private theorem le_of_pow_two_dvd_mul_odd (k k' a : Nat) (h : 2 ^ k ∣ 2 ^ k' * (2 * a + 1)) : k ≤ k' := by
  refine Nat.le_of_not_lt fun hlt => ?_
  have hk : k = k' + (k - k') := by omega
  rw [hk, Nat.pow_add] at h
  have h2 : 2 ^ (k - k') ∣ 2 * a + 1 :=
    Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos k') h
  have h3 : 2 ∣ 2 * a + 1 :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : 1 ≤ k - k')) h2
  omega

/-- Proof tooling (not an item): `factor2'` of a positive natural is the exponent of two in its odd decomposition. -/
private theorem factor2'_eq (m k a : Nat) (h : m = 2 ^ k * (2 * a + 1)) : RefinedC.Caesium.factor2' m = some k := by
  have hm : 0 < m := by rw [h]; exact Nat.mul_pos (Nat.two_pow_pos k) (by omega)
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  show some (RefinedC.Caesium.Pos_factor2 (Pos.ofNat m')) = some k
  rw [RefinedC.Caesium.Pos_factor2_of_toNat (Pos.ofNat m') k a (by rw [Pos.toNat_ofNat]; exact h)]

/-- base.v:807: `is_power_of_two n → keep_factor2 n x = n` (an entry of `normalize.v`'s rewrite set, over the port's
`keep_factor2` and `is_power_of_two`). -/
theorem keep_factor2_is_power_of_two (n x : Nat) : RefinedC.Caesium.is_power_of_two n → RefinedC.Caesium.keep_factor2 n x = n := by
  rintro ⟨m, rfl⟩
  unfold RefinedC.Caesium.keep_factor2
  rw [factor2'_eq (2 ^ m) m 0 (by simp)]
  rfl
/-- base.v:823: `is_power_of_two n → (n | m) → (n `min` keep_factor2 m n) = n`. -/
theorem keep_factor2_min_eq (n m : Nat) : RefinedC.Caesium.is_power_of_two n → n ∣ m → min n (RefinedC.Caesium.keep_factor2 m n) = n := by
  rintro ⟨k, rfl⟩ hdvd
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · show min (2 ^ k) (RefinedC.Caesium.keep_factor2 0 (2 ^ k)) = 2 ^ k
    unfold RefinedC.Caesium.keep_factor2
    show min (2 ^ k) (2 ^ k) = 2 ^ k
    exact Nat.min_self _
  · obtain ⟨k', a, hka⟩ := exists_pow_two_mul_odd m hm
    unfold RefinedC.Caesium.keep_factor2
    rw [factor2'_eq m k' a hka]
    show min (2 ^ k) (2 ^ k') = 2 ^ k
    rw [hka] at hdvd
    exact Nat.min_eq_left (Nat.pow_le_pow_right (by decide) (le_of_pow_two_dvd_mul_odd k k' a hdvd))
/-- base.v:828: `1 `min` keep_factor2 n 1 = 1`. -/
theorem keep_factor2_min_1 (n : Nat) : min 1 (RefinedC.Caesium.keep_factor2 n 1) = 1 := by
  unfold RefinedC.Caesium.keep_factor2
  cases RefinedC.Caesium.factor2' n with
  | none => rfl
  | some k => exact Nat.min_eq_left (Nat.one_le_two_pow)
/-- base.v:836: `keep_factor2 n (keep_factor2 n m) = keep_factor2 n m`. -/
theorem keep_factor2_twice (n m : Nat) :
    RefinedC.Caesium.keep_factor2 n (RefinedC.Caesium.keep_factor2 n m) = RefinedC.Caesium.keep_factor2 n m := by
  unfold RefinedC.Caesium.keep_factor2
  cases RefinedC.Caesium.factor2' n <;> rfl

/-! The four `base.v` lemmas upstream's examples use through `rc::lemmas`/`rc::tactics` (`mutable_map.c:84, 85, 152,
177, 195, 228`, `tutorial/t04_alloc.c:20`), which no theory file uses: ported with upstream's statements at the dictionary's spellings — `filter P l` ↦
`l.filter (fun y => decide (P y))`, `<[i:=x]> l` ↦ `<[i:=x]> l` (the insert spelling the normalisation set's
`list_insert_fold` folds `List.set` to, the form a goal carries: `length_filter_insert` stated over `List.set` met no
goal, the `rc::tactics` holes' `liRw` matching at reducible transparency through no instance — `mutable_map.c`'s
`fsm_insert`/`fsm_remove`, as `normalize.lean`'s `length_insert`), `l !! i` ↦ `l[i]?`,
`bool_decide` ↦ `decide`, upstream's `if b then … else …` on a `bool` ↦ `bif` — the proofs Lean's. -/

/-- base.v:403: `length_filter_insert`: `l !! i = Some x' → length (filter P (<[i:=x]>l)) = (length (filter P l) + (if
bool_decide (P x) then 1 else 0) - (if bool_decide (P x') then 1 else 0))%nat`. -/
theorem length_filter_insert {A : Type} (P : A → Prop) [DecidablePred P] (l : List A) (i : Nat) (x x' : A)
    (h : l[i]? = some x') :
    (List.filter (fun y => decide (P y)) (<[i:=x]> l)).length =
      (l.filter (fun y => decide (P y))).length + (bif decide (P x) then 1 else 0) - (bif decide (P x') then 1 else 0) := by
  show ((l.set i x).filter (fun y => decide (P y))).length = _
  induction l generalizing i with
  | nil => simp at h
  | cons a l ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [List.set_cons_zero, List.filter_cons]
      by_cases hx : P x <;> by_cases ha : P a <;> simp [hx, ha]
    | succ i =>
      simp only [List.getElem?_cons_succ] at h
      have ih' := ih i h
      -- the subtraction is exact: a kept `x'` sits in `l`'s filter, so its length is positive
      have hpos : P x' → 0 < (l.filter (fun y => decide (P y))).length := fun hx' =>
        List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_of_getElem? h, decide_eq_true hx'⟩)
      simp only [List.set_cons_succ, List.filter_cons]
      by_cases hx' : P x'
      · have hpos := hpos hx'
        by_cases ha : P a <;> simp [ha, hx', ih']
        omega
      · by_cases ha : P a <;> simp [ha, hx', ih']
        omega

/-- base.v:415: `length_filter_replicate_True`: `P x → length (filter P (replicate len x)) = len`. -/
theorem length_filter_replicate_True {A : Type u} (P : A → Prop) [DecidablePred P] (x : A) (len : Nat) (hx : P x) :
    ((List.replicate len x).filter (fun y => decide (P y))).length = len := by
  simp [hx]

/-- base.v:618: `list_subequiv_split`: `length l1 = length l2 → list_subequiv [i] l1 l2 ↔ take i l1 = take i l2 ∧ drop
(S i) l1 = drop (S i) l2`. -/
theorem list_subequiv_split {A : Type u} (l1 l2 : List A) (i : Nat) (hlen : l1.length = l2.length) :
    list_subequiv [i] l1 l2 ↔ l1.take i = l2.take i ∧ l1.drop (i + 1) = l2.drop (i + 1) := by
  constructor
  · intro hsub
    refine ⟨List.ext_getElem? fun n => ?_, List.ext_getElem? fun n => ?_⟩
    · simp only [List.getElem?_take]
      split
      · exact (hsub n).2 (by simp; omega)
      · rfl
    · simp only [List.getElem?_drop]
      exact (hsub (i + 1 + n)).2 (by simp; omega)
  · rintro ⟨htake, hdrop⟩ n
    refine ⟨hlen, fun hn => ?_⟩
    have hn' : n ≠ i := by simpa using hn
    rcases Nat.lt_or_gt_of_ne hn' with h | h
    · have := congrArg (·[n]?) htake
      simpa [List.getElem?_take, h] using this
    · have := congrArg (·[n - (i + 1)]?) hdrop
      simpa [List.getElem?_drop, Nat.add_sub_cancel' h] using this

/-- base.v:812: `keep_factor2_leq`: `is_power_of_two n → (n | m) → n ≤ keep_factor2 m n` — upstream's proof through
`keep_factor2_0`, `keep_factor2_mult` and `keep_factor2_is_power_of_two`, here through `keep_factor2_min_eq`
(base.v:823, above). -/
theorem keep_factor2_leq (n m : Nat) (hpow : RefinedC.Caesium.is_power_of_two n) (hdvd : n ∣ m) :
    n ≤ RefinedC.Caesium.keep_factor2 m n := by
  have h := Nat.min_le_right n (RefinedC.Caesium.keep_factor2 m n)
  rwa [keep_factor2_min_eq n m hpow hdvd] at h

/-- base.v:221: `P ∧ Q ∧ R → (P ∧ Q) ∧ R` (the typing automation's `naive_simpl.v` refines with it: the solver's). -/
theorem tac_and_assoc (P Q R : Prop) : P ∧ Q ∧ R → (P ∧ Q) ∧ R := fun ⟨hp, hq, hr⟩ => ⟨⟨hp, hq⟩, hr⟩
/-- base.v:224: `(∃ x, P x ∧ R) → (∃ x, P x) ∧ R` (likewise). -/
theorem tac_exist_assoc {A : Sort u} (P : A → Prop) (R : Prop) : (∃ x, P x ∧ R) → (∃ x, P x) ∧ R :=
  fun ⟨x, hp, hr⟩ => ⟨⟨x, hp⟩, hr⟩
/-- base.v:482: `Proper (pointwise_relation A R ==> (=) ==> Forall2 R) fmap` as the pointwise law (the dictionary;
the typing automation's `unfold_type_equiv` applies it); `Forall2` the port's counterpart. -/
theorem list_fmap_Forall2_proper {A B : Type} (R : B → B → Prop) (f g : A → B) (hfg : ∀ x, R (f x) (g x))
    (l : List A) : RefinedC.Caesium.Forall2 R (l.map f) (l.map g) := by
  induction l with
  | nil => exact List.Forall₂.nil
  | cons x l ih => exact List.Forall₂.cons (hfg x) ih

/-- base.v:244: `Class TCDone (P : Prop) : Prop := done_proof : P`. Its `Hint Extern 1 (TCDone ?P) => (change P; done)`
(line 245) is a tactic-backed instance, the solver's (`tc_done_hint`, `solvers.lean`). -/
class TCDone (P : Prop) : Prop where
  done_proof : P

set_option checkBinderAnnotations false in
/-- stdpp `base.v:186`: `Inductive TCExists`, an `Existing Class`, its two constructors `Existing Instance`s at `| 10`
and `| 20`. A counterpart for an upstream dependency (the dictionary in `CORRESPONDENCE.md`): stdpp is not ported
and Lean core and iris-lean have no counterpart; its `Hint Mode ! ! !` has none either (ordinary inputs). The
constructors' premises are instance-implicit, as `Existing Instance` makes every premise a class subgoal; Lean's binder
check wants a class at the premise's head, which the variable predicate `P` is not, so the check is off for this one
declaration (listed in `AGENTS.md`). -/
class inductive TCExists {A : Type} (P : A → Prop) : List A → Prop
  | TCExists_cons_hd (x : A) (l : List A) [P x] : TCExists P (x :: l)
  | TCExists_cons_tl (x : A) (l : List A) [TCExists P l] : TCExists P (x :: l)

attribute [instance 1001 - 10, li_instance] TCExists.TCExists_cons_hd
attribute [instance 1001 - 20, li_instance] TCExists.TCExists_cons_tl

/-- stdpp `tactics.v:77`: `Class TCFastDone (P : Prop) : Prop := tc_fast_done : P`, a counterpart for an upstream dependency as
`TCExists` is (the class premise of `typing/padded.v`'s `simpl_padded_hyp_eq_layout`). Its `Hint Extern 1
(TCFastDone ?P) => (change P; fast_done)` (cost 1) is a tactic-backed instance, the solver's
(`tc_fast_done_hint`, `solvers.lean`). `P` is a `semiOutParam`: stdpp states no `Hint Mode` for the class, and
`fast_done` instantiates the evars of `P` from the context (`simpl_Some`'s `x`, the globals' `l`), so a premise
`TCFastDone (o = some ?x)` is attempted with its hole and the hint assigns it — what Lean's synthesis-order check needs
to be told to accept the instances that have such a premise. -/
class TCFastDone (P : semiOutParam Prop) : Prop where
  tc_fast_done : P


set_option checkBinderAnnotations false in
/-- stdpp `base.v:176`: `Inductive TCForall2 {A B} (P : A → B → Prop) : list A → list B → Prop`, an `Existing Class` whose
constructors are `Existing Instance`s (costs 0 and 2), hint modes `! ! ! ! -` and `! ! ! - !` (either list may be the
unknown; the `!` mode — a known head, `LiHintMode.allows` — the engine checks, and the lists are ordinary inputs). A counterpart for an upstream dependency as `TCExists` is
(iris-lean's `Iris.Std` has `TCForall` only): the type argument of `lithium/simpl_instances.v`'s
`simpl_exist_TCForall2`. The constructor's premise `P x y` is instance-implicit as `TCExists`'s, the binder check off
on this one declaration (listed in `AGENTS.md`). -/
class inductive TCForall2 {A : Type u} {B : Type v} (P : A → B → Prop) : List A → List B → Prop
  | TCForall2_nil : TCForall2 P [] []
  | TCForall2_cons (x : A) (y : B) (xs : List A) (ys : List B) [P x y] [TCForall2 P xs ys] :
      TCForall2 P (x :: xs) (y :: ys)

/-- stdpp `option.v`'s `is_Some_None : ¬is_Some None`, the lemma its `Hint Resolve is_Some_None : core` resolves (Coq's
`trivial`; `solvers.lean`'s `core` table): a counterpart for an upstream dependency as `TCForall2` is, Caesium's
`is_Some` (the dictionary's) having no such lemma. -/
theorem is_Some_None {A : Type} : ¬ RefinedC.Caesium.is_Some (none : Option A) := fun ⟨_, h⟩ => nomatch h

/-- stdpp `option.v`'s `mk_is_Some : x = Some y → is_Some x`, the lemma its `Hint Resolve mk_is_Some : core` resolves (Coq's
`eauto`, cost 2, beside the extern `eexists; fast_done`: the generated
`ti_tags_valid` obligations' `case; eauto`): a counterpart for an upstream dependency as `is_Some_None` is. -/
theorem mk_is_Some {A : Type} (x : Option A) (y : A) (h : x = some y) : RefinedC.Caesium.is_Some x := ⟨y, h⟩

attribute [instance 1001 - 0, li_instance] TCForall2.TCForall2_nil
attribute [instance 1001 - 2, li_instance] TCForall2.TCForall2_cons

/-- stdpp `base.v:148`: `Inductive TCTrue : Prop := TCTrue_intro`, an `Existing Class`, its constructor an `Existing
Instance` (cost 0). A counterpart for an upstream dependency as `TCExists` is (the
libxml2 side files of this repository guard rules with stdpp's `TCUnless`; upstream's own use,
`typing/array.v:536`, sits in a commented-out rule). -/
class inductive TCTrue : Prop
  | TCTrue_intro : TCTrue

attribute [instance 1001 - 0, li_instance] TCTrue.TCTrue_intro

/-- stdpp `base.v:156`: `Inductive TCFalse : Prop := .`, an `Existing Class` with no constructor and no instance — the
class no search solves. -/
class inductive TCFalse : Prop

/-- stdpp `base.v:103`: `Inductive TCIf (P Q R : Prop) : Prop := TCIf_true : P → Q → TCIf P Q R | TCIf_false : R → TCIf
P Q R`, an `Existing Class` with no `Existing Instance`: its resolution is the `Hint Extern 0 (TCIf _ _ _) => first
[notypeclasses refine (TCIf_true _ _ _ _ _); [tc_solve|] | notypeclasses refine (TCIf_false _ _ _ _)]` of lines
108–110 — `P` searched and committed, `Q` left as the goal, else `R` — registered as `tc_if_hint` in `solvers.lean`,
where `tc_solve` is at hand. No hint mode (upstream declares none). The constructors' premises are ordinary
arguments, the extern's goals, not class subgoals. -/
class inductive TCIf (P Q R : Prop) : Prop
  | TCIf_true (h : P) (hq : Q) : TCIf P Q R
  | TCIf_false (hr : R) : TCIf P Q R

/-- stdpp `base.v:163`: `Notation TCUnless P := (TCIf P TCFalse TCTrue)` — a notation, as upstream's: the class goal is
`TCIf P TCFalse TCTrue` itself, which `tc_if_hint` resolves (`TCUnless P` holds when the search for `P` fails: `P`
found leaves `TCFalse`, which nothing solves and `first` does not revisit). -/
scoped notation:max "TCUnless " P:max => TCIf P TCFalse TCTrue

/-- Coq's `Classes.RelationClasses`: `Instance eq_Symmetric : Symmetric (@eq A)`, the instance behind every
`simpl_both_sym (=) …` of `lithium/simpl_instances.v` and `caesium/bitfield.v`'s split; stdpp's `Symmetric R` is Lean
core's `Std.Symm R`, which core instantiates for no relation: a counterpart for an upstream dependency as `TCExists` is;
cost 0 (`Symmetric` instances of the stdlib carry no premise). -/
@[li_instance] instance (priority := 1001 - 0) eq_Symmetric {A : Sort u} : Std.Symm (@Eq A) := ⟨fun _ _ => Eq.symm⟩

/-- Coq's `Classes.RelationClasses:188`: `Instance neq_Symmetric : Symmetric (fun x y : A => x <> y)`, behind
`simpl_both_sym (≠) …` (`lithium/simpl_instances.v`'s `simpl_bool_to_Z_nonzero_sym`); a counterpart as `eq_Symmetric`;
cost 0. -/
@[li_instance] instance (priority := 1001 - 0) neq_Symmetric {A : Sort u} : Std.Symm (@Ne A) := ⟨fun _ _ => Ne.symm⟩

/-- lithium/normalize.v:28: `Create HintDb lithium_rewrite discriminated`, the rewrite set of the normalization
(`normalize_autorewrite`, the typing automation's `normalize_hook`), a simp set here. Lean-forced placement: a simp
attribute is usable only from the module after its registration, so the set is registered in this module and populated
in `normalize.lean`, the file's module (the typing automation adds its own entries later, as `typing/automation/normalize.v`
does with `Hint Rewrite … : lithium_rewrite`). -/
register_simp_attr lithium_rewrite

/-- caesium/bitfield.v:260: `Create HintDb bitfield_rewrite discriminated`, the rewrite set of the bitfield
normalisation (`normalize_bitfield`, the Lithium split `bitfield.lean`, which populates it with the file's eighteen
`Hint Rewrite … [using can_solve | lia]` entries); a simp set here, placed as `lithium_rewrite` is (Lean-forced: the
attribute is usable only from the module after its registration). -/
register_simp_attr bitfield_rewrite

section LiRewriteTable
open Lean Meta Elab Command

/-- An entry of a `Hint Rewrite c₁ … cₙ [using tac] : db` command (lithium/normalize.v:33–58,
typing/automation/normalize.v:4–5; `loc_eq.v:14–20`): the set, the lemma, the `using` tactic's name (`can_solve`, `fast_done`, `lia`, none) — a
upstream fact kept with the entry, read by the `autorewrite` counterpart for the rules' order and each rule's discharger. -/
structure LiRewriteEntry where
  db : Name
  lemma : Name
  usingTac : Option Name
  deriving Inhabited

initialize liRewriteEntriesExt : SimplePersistentEnvExtension LiRewriteEntry (Array LiRewriteEntry) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun s e => s.push e
    addImportedFn := fun ess => ess.foldl (fun s es => s ++ es) #[] }

/-- The `Hint Rewrite` entries of the set `db`, in registration order (upstream's: each `Hint Rewrite` line of the file,
the typing's lines after lithium's). -/
def liRewriteEntries (env : Environment) (db : Name) : Array LiRewriteEntry :=
  (liRewriteEntriesExt.getState env).filter (·.db == db)

/-- The `using` tactic of an entry (`liRewriteUsing`): `can_solve`, `fast_done`, `lia`, or none. -/
def liRewriteUsing (env : Environment) (db lemma : Name) : Option Name :=
  ((liRewriteEntriesExt.getState env).find? fun e => e.db == db && e.lemma == lemma).bind (·.usingTac)

/-- Coq's `Hint Rewrite c₁ … cₙ [using tac] : db` (`autorewrite.ml`): each lemma added to the simp set `db` (the set's
attribute, as `attribute [db] c` does) and recorded as an entry with its `using` tactic, in order; the tactic must be one
of upstream's three (`can_solve`, `fast_done`; `lia` for `typing/automation/loc_eq.v:16–20`'s entries).
A `<-` entry is written with the lemma's symmetric counterpart. -/
syntax (name := hintRewriteCmd) "hint_rewrite " (" using " ident)? ident+ " : " ident : command

elab_rules : command
  | `(hint_rewrite $[using $tac?]? $cs* : $db) => do
    let dbName := db.getId
    let some ext ← liftCoreM (Meta.getSimpExtension? dbName)
      | throwErrorAt db "hint_rewrite: `{dbName}` is not a registered rewrite set"
    let usingTac ← tac?.mapM fun t => do
      let n := t.getId
      unless n == `can_solve || n == `fast_done || n == `lia do
        throwErrorAt t "hint_rewrite: the `using` tactic is one of upstream's three, `can_solve`, `fast_done` or `lia`, got `{n}`"
      pure n
    for c in cs do
      let n ← liftCoreM (realizeGlobalConstNoOverloadWithInfo c)
      liftTermElabM <| Meta.addSimpTheorem ext n (post := true) (inv := false) .global (eval_prio default)
      modifyEnv (liRewriteEntriesExt.addEntry · { db := dbName, lemma := n, usingTac })

end LiRewriteTable

/-- ssreflect's `locked` (`Coq/ssr/ssreflect.v:383`: `Definition locked A := let: tt := master_key in fun x : A => x`,
sealed behind an opaque key, with `lock : x = locked x` and the `unlock` tactic) ↦ an `@[irreducible]` identity with its
unlocking equation; a counterpart for an upstream dependency as `TCExists` is: the field of `lithium/lvar.v`'s
`LVAR_HINT`. -/
@[irreducible] def locked {A : Sort u} (x : A) : A := x

/-- ssreflect's `lock`/`unlock`: `locked x = x`. -/
theorem unlock {A : Sort u} {x : A} : locked x = x := by unfold locked; rfl

/-! ## The Ltac items of the file -/

/-- base.v:111: `get_head e`: the head of an application (`?h _ => get_head h`, to a fixpoint). -/
def get_head (e : Lean.Expr) : Lean.Expr := e.getAppFn

/-! ## The hint registration points: the counterparts of Coq's hint commands

Coq's `Create HintDb db [discriminated]`, `Hint Constants/Variables/Projections Opaque : db`, `Hint Transparent c :
db`, `Hint Opaque c : db` (`Typeclasses Opaque c` is the same on `typeclass_instances`), `Hint Mode C (+|!|-)*` and
`Hint Extern cost (pattern) => tac : db` are the registration commands the search consults. The port keeps their
tables as upstream has them — a database with its transparency state, the modes per class, an extern with its cost,
database, pattern and tactic; the instances with their costs are Lean's instance table (`instance (priority := 1001 −
cost)`) — and the search engine reads them (`RefinedC.Search`, registered through
`hooks.lean`'s extension points). Each table is a persistent environment extension; the commands and attributes below
are its registration points, each failing closed (an unknown database, a class with the wrong number of modes, an
extern that is not a `TacticM Unit`). `unify … with db` runs at the database's opacity (`liWithHintDb`, under Lean's `@[irreducible]` seals). The
extensions are inert in this module (an `initialize`), so the first registrations are `definitions.lean`'s. -/

section HintRegistration
open Lean Meta Elab Command

/-- A hint database with its transparency state: every constant transparent unless `Hint Constants Opaque`, with the
`Hint Transparent`/`Hint Opaque` exceptions; `Hint Variables Opaque` (let-bound variables not unfolded); `Hint
Projections Opaque`. -/
structure LiHintDb where
  name : Name
  discriminated : Bool := false
  constantsOpaque : Bool := false
  variablesOpaque : Bool := false
  projectionsOpaque : Bool := false
  transparentConsts : Array Name := #[]
  opaqueConsts : Array Name := #[]
  deriving Inhabited

/-- The database commands as table entries. -/
inductive LiHintDbEntry where
  | create (db : LiHintDb)
  | constantsOpaque (db : Name)
  | variablesOpaque (db : Name)
  | projectionsOpaque (db : Name)
  | transparentConst (db c : Name)
  | opaqueConst (db c : Name)
  deriving Inhabited

private def updateLiHintDb (m : NameMap LiHintDb) (n : Name) (f : LiHintDb → LiHintDb) : NameMap LiHintDb :=
  match m.find? n with
  | some db => m.insert n (f db)
  | none => m

def LiHintDbEntry.apply (m : NameMap LiHintDb) : LiHintDbEntry → NameMap LiHintDb
  | .create db => m.insert db.name db
  | .constantsOpaque n => updateLiHintDb m n fun db => { db with constantsOpaque := true }
  | .variablesOpaque n => updateLiHintDb m n fun db => { db with variablesOpaque := true }
  | .projectionsOpaque n => updateLiHintDb m n fun db => { db with projectionsOpaque := true }
  | .transparentConst n c => updateLiHintDb m n fun db =>
      { db with transparentConsts := db.transparentConsts.push c, opaqueConsts := db.opaqueConsts.erase c }
  | .opaqueConst n c => updateLiHintDb m n fun db =>
      { db with opaqueConsts := db.opaqueConsts.push c, transparentConsts := db.transparentConsts.erase c }

initialize liHintDbExt : SimplePersistentEnvExtension LiHintDbEntry (NameMap LiHintDb) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := LiHintDbEntry.apply
    addImportedFn := fun ess => ess.foldl (fun m es => es.foldl LiHintDbEntry.apply m) {} }

/-- The database named `db`; an unknown database fails closed. -/
def getLiHintDb {m : Type → Type} [Monad m] [MonadEnv m] [MonadError m] (db : Name) : m LiHintDb := do
  let some d := (liHintDbExt.getState (← getEnv)).find? db | throwError "no hint database `{db}`"
  return d

private def addLiHintDbEntry (db : Name) (e : LiHintDbEntry) : CommandElabM Unit := do
  discard <| getLiHintDb (m := CommandElabM) db
  modifyEnv (liHintDbExt.addEntry · e)

/-- `Create HintDb db [discriminated]`. -/
elab "create_hint_db " db:ident disc:(&"discriminated")? : command => do
  if (liHintDbExt.getState (← getEnv)).contains db.getId then
    throwError "create_hint_db: the database `{db.getId}` exists"
  modifyEnv (liHintDbExt.addEntry · (.create { name := db.getId, discriminated := disc.isSome }))

/-- `Hint Constants Opaque : db`. -/
elab "hint_constants_opaque " db:ident : command => addLiHintDbEntry db.getId (.constantsOpaque db.getId)
/-- `Hint Variables Opaque : db`. -/
elab "hint_variables_opaque " db:ident : command => addLiHintDbEntry db.getId (.variablesOpaque db.getId)
/-- `Hint Projections Opaque : db`. -/
elab "hint_projections_opaque " db:ident : command => addLiHintDbEntry db.getId (.projectionsOpaque db.getId)
/-- `Hint Transparent c : db`. -/
elab "hint_transparent " c:ident " : " db:ident : command => do
  addLiHintDbEntry db.getId (.transparentConst db.getId (← resolveGlobalConstNoOverload c))
/-- `Hint Opaque c : db`; `Typeclasses Opaque c` is `hint_opaque c : typeclass_instances`. -/
elab "hint_opaque " c:ident " : " db:ident : command => do
  addLiHintDbEntry db.getId (.opaqueConst db.getId (← resolveGlobalConstNoOverload c))

/-- The database's unfoldability (Coq's transparency state): `Hint Transparent` first, then `Hint Opaque`, then every
class in `typeclass_instances` (Coq's `Class` command registers each class opaque there, `classes.ml`: the rule here,
no per-class line), then `Hint Projections Opaque`, else the constants' default. -/
def LiHintDb.canUnfold (db : LiHintDb) (ci : ConstantInfo) : CoreM Bool := do
  if db.transparentConsts.contains ci.name then return true
  if db.opaqueConsts.contains ci.name then return false
  if db.name == `typeclass_instances && isClass (← getEnv) ci.name then return false
  if db.projectionsOpaque && (← isProjectionFn ci.name) then return false
  return !db.constantsOpaque

/-- `k` at the database's opacity: `Meta.withCanUnfoldPred` composed with Lean's reducibility — an `@[irreducible]`
constant never unfolds (Lean's seal, Coq's `Opaque` and `Qed`: `locked`, `ty_exists_rty`, `type_fixpoint`; the predicate
alone would replace `canUnfoldDefault` wholesale, so the seals would unfold under
`typeclass_instances` and `Op (locked 1)` be solved by `Op 1` where Coq has no match), then `LiHintDb.canUnfold`
(every other unfolding decision the database's; a theorem or an `opaque` constant is never a candidate below `.all`
transparency, which no counterpart sets); `Hint Variables Opaque` as `zetaDelta := false`; an unknown database fails
closed. -/
def liWithHintDb {α : Type} (db : Name) (k : MetaM α) : MetaM α := do
  let d ← getLiHintDb (m := MetaM) db
  let k' := withCanUnfoldPred (fun _ ci => do
    if ← isIrreducible ci.name then return false
    d.canUnfold ci) k
  if d.variablesOpaque then withConfig (fun c => { c with zetaDelta := false }) k' else k'

/-- Coq's hint modes: `+` an input (not an evar), `!` an input not headed by an evar, `-` an output. -/
inductive LiHintMode where
  | plus | bang | minus
  deriving Inhabited, BEq, Repr

/-- Coq's meaning of a hint mode on an argument of a class goal (`Hints.ml`: `ModeInput`, `ModeNoHeadEvar`,
`ModeOutput`): `+` — the argument must be ground, no unresolved metavariable anywhere in it; `!` — the argument's head
must not be a metavariable (it may contain some); `-` — an output, anything. A class goal is tried under a mode vector
only when every argument is allowed (the engine's check; `!` is a known head, not a ground term). -/
def LiHintMode.allows (m : LiHintMode) (e : Lean.Expr) : Lean.MetaM Bool := do
  let e ← Lean.instantiateMVars e
  match m with
  | .plus => return !e.hasExprMVar
  | .bang => return !e.getAppFn.isMVar
  | .minus => return true

/-- The mode table: per class, its mode vectors in registration order — Coq's `Hint Mode` is cumulative (a second
command adds a vector; `TCForall2`, `TCDiag` carry two) and a class goal passes when some vector allows it. -/
initialize liHintModeExt : SimplePersistentEnvExtension (Name × Array LiHintMode) (NameMap (Array (Array LiHintMode))) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m e => m.insert e.1 ((m.getD e.1 #[]).push e.2)
    addImportedFn := fun ess => ess.foldl (fun m es => es.foldl (fun m e => m.insert e.1 ((m.getD e.1 #[]).push e.2)) m) {} }

/-- Coq's mode check on a class goal's arguments (`Hints.ml`'s `check_mode` over the class's modes): the goal passes
when some registered vector allows every argument; a class with no vector is unconstrained. -/
def liHintModesAllow (modes : Array (Array LiHintMode)) (args : Array Expr) : Lean.MetaM Bool := do
  if modes.isEmpty then return true
  modes.anyM fun v => do
    if v.size != args.size then return false
    (v.zip args).allM fun (m, a) => m.allows a

/-- `Hint Mode C (+|!|-)*`, one mode per argument of the class (the implicit ones included, as Coq counts them), cumulative:
`attribute [li_hint_mode + ! -] C`. -/
syntax (name := liHintModeAttr) "li_hint_mode" (("+" <|> "!" <|> "-"))+ : attr

private def forallArity : Expr → Nat
  | .forallE _ _ b _ => forallArity b + 1
  | _ => 0

private partial def firstAtom? : Syntax → Option String
  | .atom _ v => some v
  | .node _ _ args => args.findSome? firstAtom?
  | _ => none

initialize registerBuiltinAttribute {
  name := `liHintModeAttr
  descr := "Coq's `Hint Mode`: the argument modes of a class, read by the search engine"
  add := fun decl stx _ => do
    unless stx.getKind == ``liHintModeAttr do throwError "li_hint_mode: unexpected syntax"
    let modes ← stx[1].getArgs.mapM fun s => do
      match firstAtom? s with
      | some "+" => pure LiHintMode.plus
      | some "!" => pure LiHintMode.bang
      | some "-" => pure LiHintMode.minus
      | _ => throwError "li_hint_mode: unexpected mode {s}"
    unless isClass (← getEnv) decl do throwError "li_hint_mode: `{decl}` is not a class"
    let arity := forallArity (← getConstInfo decl).type
    unless modes.size == arity do
      throwError "li_hint_mode: `{decl}` has {arity} arguments, {modes.size} modes given"
    modifyEnv (liHintModeExt.addEntry · (decl, modes))
}

/-- A hint extern whose upstream tactic has at most one success — a `notypeclasses refine`, a `class_apply`
(`autoapply`, one unifier result), a `solve`, an `exact` — declared on its registration: `@[li_hint_extern … ,
li_extern_single_success]`. The search engine reads the tag: after such an extern's success it never asks for a further one, where an untagged extern's failing
continuation refuses noisily (an `eassumption`, several hypotheses possible, is not tagged). -/
initialize liExternSingleSuccessAttr : TagAttribute ←
  registerTagAttribute `li_extern_single_success
    "the hint extern's tactic has at most one success (Coq's `solve`, `exact`, `notypeclasses refine`, `class_apply`)"

/-- Coq's `#[projections(primitive)]` on a record (`li_prod`, pure_definitions.v:10; `iProp_to_Prop`, definitions.v:145;
`li_done_evar_type`, interpreter.v:603), declared on the port's structure: `@[li_primitive_projections]`. Observable
through `cbv`/`unfold`: the δ of a primitive projection's
compatibility constant leaves a projection of a variable as the projection — `li_fst y`, matched by every `li_fst _`
pattern and printed `y.1ₗ` — where a non-primitive record's unfolds to its `match`. The host's structure projections are all primitive (`S.f` the compatibility constant over the `.proj` node), but
its `.proj` node is no application of `S.f`, which the port's patterns are; the `cbv`/`unfold` counterparts read the tag
and keep a tagged projection applied where its argument is no constructor (`RefinedC/Tactics/Reduction.lean`,
`liUnfoldPrimitiveProjection`); an untagged structure's projection unfolds as the host unfolds it. -/
initialize liPrimitiveProjectionsAttr : TagAttribute ←
  registerTagAttribute `li_primitive_projections
    "upstream's record is `#[projections(primitive)]`: `cbv`/`unfold` keep its projection of a non-constructor applied"

/-- The kind of a hint entry (`hints.ml`'s `hint`): Coq's `Hint Extern` — a tactic — or `Hint Resolve` — a term,
`Res_pf {rhint_term = c; …}` (`hints.ml:921–952`), applied through its conclusion's unification with the goal
(`unify_resolve_nodelta`, `auto.ml:66, 307`). A `Hint Resolve` registration carries its term, so that `trivial`'s counterpart checks the conclusion before applying
it, as upstream does. -/
inductive LiHintKind where
  | extern
  | resolve
  deriving Inhabited, BEq, Repr

/-! The failure classes' tags (the doc block `FailureClasses` below): declared here, before the hint registrations,
because a registration can raise class 2. -/
def liNoMatchTag : Name := `RefinedC.Lithium.liNoMatch
def liUnsupportedTag : Name := `RefinedC.Lithium.liUnsupported
def liImplErrorTag : Name := `RefinedC.Lithium.liImplError
/-- The tag of the no-engine failure (`hooks.lean`'s `liNoEngine`; class 2). -/
def liNoEngineTag : Name := `RefinedC.Lithium.liNoEngine

/-- A hint entry: `Hint Extern cost (pattern) => tac : db` — `decl` the tactic (a `TacticM Unit` the engine runs on the
class goal, the goals it leaves resolved by the search) — or `Hint Resolve c : db` — `decl` the term, a constant whose
type's conclusion the pattern spells (Coq computes the pattern from the hnf'd type; here it is stated and checked at
registration); its cost, its database and its pattern (the holes abstracted, `openAbstractMVarsResult` reopens them). -/
structure LiHintExtern where
  decl : Name
  cost : Nat
  db : Name
  pattern : AbstractMVarsResult
  kind : LiHintKind := .extern
  deriving Inhabited

initialize liHintExternExt : SimplePersistentEnvExtension LiHintExtern (Array LiHintExtern) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun ess => ess.flatten }

/-! ## `Proper` registrations: the typing's monotonicity theorems as the instances upstream registers
(the `f_equiv'` row of the typing ledger)

Upstream registers each type constructor's monotonicity as a setoid instance (`Global Instance struct_le : Proper
(Forall2 (⊑) ==> (⊑)) (struct sl)`, `optionalO_type_le : Proper (pointwise_relation A (⊑) ==> (⊑) ==> eq ==> (⊑))
optionalO_type`, …), and `f_equiv'` (`typing/type.v:676–683`) applies them by `simple apply (_ : Proper (R ==> … ==> R)
f)`, the instance found by `typeclasses eauto`. The port carries each such instance as a theorem of the same name
(the counterpart dictionary's reading of `Proper`: the premises in the relation's order, the conclusion `R (f …) (f …)`),
so the registration is this table — `@[li_proper f]` on the theorem names the function upstream's instance is on —
and `f_equiv'`'s arm applies the theorems registered for the head in registration order, most recent first (Coq's
resolution of one function's instances), an absence being upstream's ordinary failure (no instance found; the
`match goal` moves on). Lean-forced: the host has no `Proper` class the typing's relations instantiate. -/

/-- A `Proper` registration: the function upstream's instance is on, the theorem that carries it. -/
structure LiProperEntry where
  head : Name
  decl : Name
  deriving Inhabited

initialize liProperExt : SimplePersistentEnvExtension LiProperEntry (Array LiProperEntry) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun ess => ess.flatten }

/-- The theorems registered for the head `f`, in registration order. -/
def liProperTheorems (env : Environment) (f : Name) : Array Name :=
  ((liProperExt.getState env).filter (·.head == f)).map (·.decl)

/-- `Global Instance thm : Proper (…) f` as `@[li_proper f] theorem thm : … → R (f …) (f …)`. -/
syntax (name := liProperAttr) "li_proper " ident : attr

initialize registerBuiltinAttribute {
  name := `liProperAttr
  descr := "Coq's `Proper` registration: the monotonicity theorem of the named function, read by `f_equiv'`"
  add := fun decl stx _ => do
    let `(attr| li_proper $f:ident) := stx | throwError "li_proper: unexpected syntax"
    let head ← realizeGlobalConstNoOverloadWithInfo f
    modifyEnv (liProperExt.addEntry · { head, decl })
}

/-! ## Upstream's registration counter: a registration's upstream position

Coq's hint databases order equal-cost candidates by recency — a counter assigned at each registration event as the
files load, `Require` by `Require`, line by line (`hints.ml`). The port's modules do not lay the
registrations out as upstream's files do: a split upstream file's instances and externs sit in several topic modules
in an order the import linearisation decides, which places some consecutive upstream pairs the other way round.
So every registration of an upstream file — Lithium's, Caesium's and the typing's, 70 files in the load order of the
hint-db print's consumer (Lithium's `simpl_instances … all` load after
`typing/fixpoint.v`, Caesium's `builtins_specs`/`bitfield` after `tagged_ptr.v`, so a module key per package would be a
third order) — carries its upstream position explicitly: the index of the upstream file in Coq's load order and the upstream
line of its `Instance`/`Hint Extern`, with the module that stands for the file (the file's forwarder
`RefinedC.Typing.typing.<file>` for a split typing file, the registration's own module otherwise; the table's
documentation, read by nothing) — in the table below, written by the generated module `RefinedC/Typing/UpstreamOrder.lean`
(the audit script's `--write-upstream-order`, from upstream's sources: the instances matched by name — `Program
Instance`s included — the externs by the upstream line their docstring cites;
drift-checked by `--upstream-order-drift`), and the engine keys a positioned hint by `(the file's load index, the upstream line)`: the order is upstream's by
construction within a file and across files whatever the port's linearisation, instances and externs in the one
sequence. A registration without a position is a dependency's counterpart (iris-lean's, Lean core's: before every
upstream file, as Iris and stdpp load before `lithium/base.v`), a consumer's (after every upstream file, as a consumer's
registrations load after upstream's) or one of the port's own (a counterpart upstream registers elsewhere or
not at all — `TCExists`'s, the `GFunctors` preconditions, the `Trans`/`Symmetric` counterparts), whose equal-cost tie with a positioned hint the engine refuses as unsupported
(upstream has no event to decide it by). Lean-forced: the host's registration order is its instance extension's
entry order per module, not a counter across files. -/

/-- A registration's upstream position: the index of its upstream file in Coq's load order (the DFS post-order of the
`Require`s of `typing adequacy malloc annotations` over `lithium`, `caesium` and `typing`; the generator's
`upstream_load_order`), the upstream line, and the port module standing for the file (the table's documentation; the
engine keys by the file and the line alone: a key through the environment's import
index of the standing module would be a third order, neither upstream's flat list nor its load order). -/
structure LiUpstreamPos where
  decl : Name
  file : Nat
  line : Nat
  standing : Name
  deriving Inhabited

/-- The table: each positioned registration's `(file, line)`. -/
structure LiUpstreamTable where
  byDecl : Std.HashMap Name (Nat × Nat) := {}
  deriving Inhabited

def LiUpstreamTable.add (t : LiUpstreamTable) (e : LiUpstreamPos) : LiUpstreamTable :=
  { byDecl := t.byDecl.insert e.decl (e.file, e.line) }

initialize liUpstreamPosExt : SimplePersistentEnvExtension LiUpstreamPos LiUpstreamTable ←
  registerSimplePersistentEnvExtension {
    addEntryFn := LiUpstreamTable.add
    addImportedFn := fun ess => ess.foldl (fun s es => es.foldl LiUpstreamTable.add s) {} }

/-- The upstream position of the registered hint `n`, when it carries one: its file's load index and the upstream line. -/
def liUpstreamPos? (env : Environment) (n : Name) : Option (Nat × Nat) := (liUpstreamPosExt.getState env).byDecl[n]?

/-- The positioned registrations: every name of the table (the engine's reading of which modules hold one). -/
def liUpstreamPositioned (env : Environment) : Array Name :=
  (liUpstreamPosExt.getState env).byDecl.fold (init := #[]) fun acc n _ => acc.push n

/-- `upstream_registration file line standing decl`: the registered hint `decl` (an instance of the host's table or an
extern of the port's) at the upstream line `line` of the file with load index `file`, which the module `standing`
stands for (documentation); a name that is neither is refused. -/
syntax (name := upstreamRegistrationCmd) "upstream_registration " num num ident ident : command

elab_rules : command
  | `(upstream_registration $file:num $line:num $standing:ident $decl:ident) => do
    let n ← liftCoreM (realizeGlobalConstNoOverloadWithInfo decl)
    let env ← getEnv
    let isInst ← liftTermElabM (Meta.isInstance n)
    let isExtern := (liHintExternExt.getState env).any (·.decl == n)
    unless isInst || isExtern do
      throwErrorAt decl "upstream_registration: `{n}` is neither a registered instance nor a hint extern"
    modifyEnv (liUpstreamPosExt.addEntry · { decl := n, file := file.getNat, line := line.getNat, standing := standing.getId })

/-- A pattern's named hole carries its type: an untyped
`?f` applied in a pattern — `(?f _ ∧ ?f _)` — is a postponed application the elaborator replaces by a fresh hole each
time, so the registered pattern reads `(?m ∧ ?n)`, two bare holes, and matches `wrap 1 ∧ wrap2 1 2`, which Coq's
pattern (`?f := wrap` on both sides) refuses; the typed `((?g : Nat → Prop) _ ∧ ?g _)` keeps the sharing. A pattern
whose elaboration leaves a postponed problem is refused at registration, the hole named. -/
def liRefusePostponedHoles (decl : Name) : TermElabM Unit := do
  let pending := (← get).syntheticMVars.toList.filter fun (_, d) => match d.kind with | .postponed .. => true | _ => false
  unless pending.isEmpty do
    let holes := pending.map fun (_, d) => m!"`{(d.stx.reprint.getD (toString d.stx)).trimAscii}`"
    throwError "li_hint_extern: the pattern of `{decl}` leaves {pending.length} postponed hole(s) ({MessageData.joinSep holes ", "}): a named hole in a pattern must carry its type (`(?f : A → Prop) _`), or its applications lose their sharing"

/-- `Hint Extern cost (pattern) => tac : db` as `@[li_hint_extern cost (pattern) : db] def tac : TacticM Unit`; the
database `typeclass_instances` when none is named; a pattern whose elaboration leaves a postponed hole is refused
(`liRefusePostponedHoles`). -/
syntax (name := liHintExternAttr) "li_hint_extern " num " (" term ")" (" : " ident)? : attr

initialize registerBuiltinAttribute {
  name := `liHintExternAttr
  descr := "Coq's `Hint Extern`: a tactic hint with its cost, database and pattern, read by the search engine"
  add := fun decl stx _ => do
    let `(attr| li_hint_extern $cost ($pat) $[: $db?]?) := stx | throwError "li_hint_extern: unexpected syntax"
    let db := match db? with | some d => d.getId | none => `typeclass_instances
    discard <| getLiHintDb (m := CoreM) db
    let ci ← getConstInfo decl
    let tacTy := mkApp (mkConst ``Lean.Elab.Tactic.TacticM) (mkConst ``Unit)
    unless ← MetaM.run' (isDefEq ci.type tacTy) do
      throwError "li_hint_extern: `{decl}` must be a `TacticM Unit`, has type{indentExpr ci.type}"
    -- the pattern's holes stay holes, an instance argument the elaborator cannot resolve included (Coq's pattern has
    -- no instance arguments to resolve); what it can resolve it does
    let pattern ← MetaM.run' <| Term.TermElabM.run' <| withReader (fun ctx => { ctx with ignoreTCFailures := true }) do
      let e ← Term.elabTerm pat none
      Term.synthesizeSyntheticMVars (postpone := .yes)
      liRefusePostponedHoles decl
      abstractMVars (← instantiateMVars e)
    modifyEnv (liHintExternExt.addEntry · { decl, cost := cost.getNat, db, pattern })
}

/-- A hint term's conclusion as Coq's clenv takes it (`clenv_environments`, `clenv.ml`: after `hnf` at the top, the
syntactic products stripped to metavariables, no reduction between them — `Hint Resolve`'s `make_apply_entry` and a
local hint's `make_resolve_hyp`, `hints.ml:921–998`): `whnf` once, then `forallMetaTelescope`. A reducing telescope
would read `¬ P ?x` as `False` under a premise `P ?x`. -/
def liHintConclusion (ty : Expr) : MetaM Expr := do
  let (_, _, concl) ← forallMetaTelescope (← whnf ty)
  return concl

/-- `Hint Resolve c : db` as `@[li_hint_resolve cost (pattern) : db] theorem c' : … := …`: the registration carries the
term `c'` (the counterpart of `c`; Coq's `Res_pf`), which `trivial`'s counterpart applies through its conclusion's unification
with the goal; the cost and the pattern as upstream's `Print HintDb` line states them (Coq derives both from the
hnf'd type: the premises' count, the conclusion), the pattern checked against the term's conclusion here: the
conclusion must match the pattern with only the pattern's holes assignable (a narrower pattern — one that would skip
a hint Coq consults, the `core` database selecting by head and `Res_pf` unifying — fails to build; a wider one is
accepted, as Coq's own pattern is at least as wide as the conclusion).
The database `typeclass_instances` when none is named. -/
syntax (name := liHintResolveAttr) "li_hint_resolve " num " (" term ")" (" : " ident)? : attr

initialize registerBuiltinAttribute {
  name := `liHintResolveAttr
  descr := "Coq's `Hint Resolve`: a term hint with its cost, database and pattern, applied through its conclusion"
  add := fun decl stx _ => do
    let `(attr| li_hint_resolve $cost ($pat) $[: $db?]?) := stx | throwError "li_hint_resolve: unexpected syntax"
    let db := match db? with | some d => d.getId | none => `typeclass_instances
    discard <| getLiHintDb (m := CoreM) db
    -- A term hint is applied by its kind only where its consumer dispatches by kind: the `core` database
    -- (`solvers.lean`'s `trivial` counterpart). Every other database is searched through the hook (`hooks.lean`), whose
    -- registered realisation applies tactic hints (`li_hint_extern`) and would run a term as a tactic:
    -- until the term-hint application path exists, a `.resolve`
    -- registration there is unsupported capability — refused here, at registration (class 2, fail closed), never
    -- accepted and then dispatched.
    unless db == `core do
      throw (Exception.error stx (.tagged liUnsupportedTag m!"unsupported capability: `li_hint_resolve` to the database `{db}` — a term hint is applied by kind only in `core` (the `trivial` counterpart); a database the search hook serves takes tactic hints (`li_hint_extern`) until the term-hint application path exists"))
    let ci ← getConstInfo decl
    let pattern ← MetaM.run' <| Term.TermElabM.run' <| withReader (fun ctx => { ctx with ignoreTCFailures := true }) do
      let e ← Term.elabTerm pat none
      Term.synthesizeSyntheticMVars (postpone := .yes)
      liRefusePostponedHoles decl
      abstractMVars (← instantiateMVars e)
    -- the pattern covers the term's conclusion (Coq's `make_apply_entry`: the hnf'd type's conclusion): the
    -- conclusion's metavariables opened first, rigid at the deeper depth where the pattern's holes are opened
    let fits ← MetaM.run' do
      let concl ← liHintConclusion ci.type
      withNewMCtxDepth do
        let (_, _, p) ← openAbstractMVarsResult pattern
        isDefEq p concl
    unless fits do
      throwError "li_hint_resolve: the pattern `{pat}` is not the conclusion of `{decl}`'s type{indentExpr ci.type}"
    modifyEnv (liHintExternExt.addEntry · { decl, cost := cost.getNat, db, pattern, kind := .resolve })
}

/-! ## `Arguments c : simpl never` -/

initialize liSimplNeverExt : SimplePersistentEnvExtension Name NameSet ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun s n => s.insert n
    addImportedFn := fun ess => ess.foldl (fun s es => es.foldl (fun s n => s.insert n) s) {} }

/-- Coq's `Arguments c : simpl never` as a registration, read by the `simpl` counterpart (`liSimplTac`,
`proof_state.lean`): its projection rule leaves an application of `c` as it is. -/
def liSimplNever (env : Environment) (c : Name) : Bool := (liSimplNeverExt.getState env).contains c

/-- `Arguments c : simpl never`. -/
elab "simpl_never " c:ident : command => do
  modifyEnv (liSimplNeverExt.addEntry · (← resolveGlobalConstNoOverload c))

/-! The Lean-side silencing table `simpl_never_simproc` (an environment extension, its accessor and command) is
with the `simpl` counterpart in `RefinedC/Tactics/Reduction.lean`: it names Lean simprocs, not upstream facts. -/

/-! ## `Arguments c x₁ … xₙ /` (and `!x`): the simpl-unfolding directive -/

/-- Coq's `Arguments c a₁ … aₙ /` (with `!aᵢ` for an argument that must evaluate to a constructor): "the reduction
tactics unfold `c` when applied to n arguments", whatever its body; per
constant, the count of arguments before the `/` (the port's own positions, the implicit ones included as Coq's `About`
counts them) and the positions marked `!`. -/
initialize liSimplArgumentsExt : SimplePersistentEnvExtension (Name × Nat × List Nat) (NameMap (Nat × List Nat)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m e => m.insert e.1 e.2
    addImportedFn := fun ess => ess.foldl (fun m es => es.foldl (fun m e => m.insert e.1 e.2) m) {} }

/-- The directive registered for `c`, if any: the arity before the `/` and the `!` positions. -/
def liSimplArguments (env : Environment) (c : Name) : Option (Nat × List Nat) := (liSimplArgumentsExt.getState env).find? c

/-- `Arguments c _ … !_ … /` as `simpl_arguments c _ … !_ … /`: one `_` or `!_` per argument before the slash. -/
syntax (name := liSimplArgumentsCmd) "simpl_arguments " ident (("_" <|> "!_"))+ " /" : command

open Lean Elab Command in
@[command_elab liSimplArgumentsCmd] def elabLiSimplArguments : CommandElab := fun stx => do
  let c ← liftCoreM <| resolveGlobalConstNoOverload stx[1]
  let args := stx[2].getArgs
  let bangs := (args.toList.zipIdx.filter fun (a, _) => firstAtom? a == some "!_").map (·.2)
  modifyEnv (liSimplArgumentsExt.addEntry · (c, args.size, bangs))

end HintRegistration

/-! ## Coq's `cbv [c₁ … cₙ]` on a term (the Ltac dictionary, `proof_state.lean`) -/

open Lean Meta in
/-! The realisation of Coq's `cbv [c₁ … cₙ]` on a term, `liCbvConsts`, is `RefinedC/Tactics/Reduction.lean`'s
`cbvTactic` (one device with `unfoldTactic`), registered into
`li_cbv_ref`; the front `liCbv` (`tactics.lean`) reads it; upstream's definition-time evaluation (`[type_from_syntax]`,
syntax.v:227) and the port's lemma proofs (`liFromSyntaxProof`) use the port's evaluator `liFromSyntaxEval`
(`syntax.lean`, this body), definition and proof tooling. -/

/-! ## The three failure classes (the Ltac dictionary's failure rule, `proof_state.lean`) -/

section FailureClasses
open Lean Elab Tactic

/-! ### The three failure classes at the counterpart boundary

1. Ordinary no-match or exhaustion: Ltac's level-0 failure and the levels above it, which `first`, `match`, `solve`,
   `repeat`, `try`, `||` and `tryif` treat as upstream's combinators do — an alternative may be chosen from it. It has
   two sources and no other: the port's own raise — `liNoMatch` (Ltac's `fail`, a pattern that matches nothing, a
   `lazymatch` without an arm, an exhausted `first`) and `liFail n` (the levels) — and a host primitive's ordinary
   failure, translated at the call site through `liHost` by the table `LiHostPrim.heads` (the `apply`/`exact`/`rfl`/
   `assumption`/`rewrite`/`omega`/… family: each primitive with the heads of the host's message for its ordinary
   failure, probed on the toolchain), the site naming the primitive it calls for upstream's tactic of that role.
2. Unsupported capability: a stub, an unported arm, a parked counterpart, a refused shape, the missing engine — tagged
   `liUnsupportedTag` (the engine's `liNoEngineTag` counts with it): uncatchable by every exported combinator, so no
   alternative is ever chosen from it. A pattern may reject an inapplicable arm before a missing body is invoked; once
   the body is required, its absence never means "try the next arm".
3. Implementation error: a cycle bound met, the kernel's check throwing (`liImplError`, tagged `liImplErrorTag`), the
   host's runtime errors (heartbeats, recursion depth) — and, by default, every host exception the port has not
   translated: an unknown identifier in a quotation, an application type mismatch, a stale free variable, a kernel
   exception, a primitive failing outside its ordinary failure (`liHost` tags these). A `throwError` left untranslated
   in the port is an implementation error by construction.

The classification is `liUncatchable` (`proof_state.lean`), read by every catching combinator: class 1 is what
carries `liNoMatchTag` or `liFail`'s level; everything else is uncatchable. -/

/-! The three classes' tags (`liNoMatchTag`, `liUnsupportedTag`, `liImplErrorTag`) and the no-engine tag are declared
above the hint registrations, which raise class 2 at registration (the `li_hint_resolve` attribute). -/

/-- The internal exception of `liFail n` for `n ≥ 1` (`proof_state.lean`): class 1 at its level. -/
initialize liFailExceptionId : InternalExceptionId ← registerInternalExceptionId `RefinedC.Lithium.liFail

/-- Ordinary no-match or exhaustion (class 1) at level 0, the port's own: Ltac's `fail`, a pattern that matches
nothing, a `lazymatch` without an arm, an exhausted `first`. -/
def liNoMatch {m : Type → Type} [Monad m] [MonadExcept Exception m] [AddMessageContext m] {α : Type}
    (msg : MessageData) : m α := do
  throw (Exception.error .missing (.tagged liNoMatchTag (← addMessageContext msg)))

/-- Class 1: the port's `liNoMatch`, or a level of `liFail`. -/
def liIsNoMatch : Exception → Bool
  | .error _ msg => msg.hasTag (· == liNoMatchTag)
  | .internal id _ => id == liFailExceptionId

/-- Unsupported capability (class 2): `what` is not ported — a stub, an unported arm. -/
def liNotPorted {α : Type} (what : String) : TacticM α := do
  throw (Exception.error .missing (.tagged liUnsupportedTag (← addMessageContext m!"unsupported capability: {what} is not ported")))

/-- Unsupported capability (class 2): a parked counterpart or a refused shape, `what` naming it. -/
def liUnsupported {α : Type} (what : MessageData) : TacticM α := do
  throw (Exception.error .missing (.tagged liUnsupportedTag (← addMessageContext m!"unsupported capability: {what}")))

def liIsUnsupported : Exception → Bool
  | .error _ msg => msg.hasTag (· == liUnsupportedTag)
  | _ => false

/-- Implementation error (class 3), raised where the port detects one: a cycle bound, the kernel's check throwing, a
host primitive failing outside its ordinary failure. -/
def liImplError {m : Type → Type} [Monad m] [MonadExcept Exception m] [AddMessageContext m] {α : Type}
    (what : MessageData) : m α := do
  throw (Exception.error .missing (.tagged liImplErrorTag (← addMessageContext m!"implementation error: {what}")))

/-- Class 3 by the port's own tag (an untagged host exception is class 3 as well: `liUncatchable`). -/
def liIsImplError : Exception → Bool
  | .error _ msg => msg.hasTag (· == liImplErrorTag)
  | _ => false

/-- Whether an exception's class is already decided — one of the port's tags, or a level of `liFail`. -/
def liIsClassified : Exception → Bool
  | .error _ msg => msg.hasTag fun n => n == liNoMatchTag || n == liUnsupportedTag || n == liImplErrorTag || n == liNoEngineTag
  | .internal id _ => id == liFailExceptionId

/-- The leading text of a message — its text pieces through contexts, tags, nesting and composition, the lazy parts
(a goal, an expression) skipped, so that nothing is rendered: the host's messages are recognised by it. (`m!"Tactic
`{n}` failed: …"` is a composition whose first piece is "Tactic `" and whose second is the name: the
first piece alone does not show which tactic failed.) -/
partial def liMessageText : MessageData → String
  | .ofFormatWithInfos f => f.fmt.pretty
  | .withContext _ m => liMessageText m
  | .withNamingContext _ m => liMessageText m
  | .nest _ m => liMessageText m
  | .group m => liMessageText m
  | .tagged _ m => liMessageText m
  | .compose a b => liMessageText a ++ liMessageText b
  | .trace _ m _ => liMessageText m
  | _ => ""

/-- The host primitives whose ordinary failure a call site translates to class 1 (`liHost`), each where the port
calls it for upstream's tactic of the same role: Coq's `apply`/`eapply`/`simple apply`, `constructor`, `exact`,
`reflexivity`, `eassumption`/`assumption`, `contradiction`, `symmetry`, `lia` (the counterpart's two procedures),
`intro`, `case`/`destruct`/`discriminate`'s descent, `injection`, `rewrite`, `clear`, a class-typed hole of `change`;
`simp`, `refine`, `unfold`, `congr` the host's primitives the printed scripts' hand-written holes call through the fronts `liSimp`, `liRefine`, `liUnfold`, `liCongr` (`simp` with no progress, a mismatching `refine`, an `unfold` with nothing to unfold their ordinary failures; the host's `congr` has no ordinary failure in 4.32.2 — it leaves a goal it cannot split as it is, as Coq's `f_equal` never fails — so its list is empty and any failure is class 3); `elab` the elaboration of a printed script's term by the `apply` front
(its ordinary failure a compound term's instance problem the elaborator does not
postpone, any other elaboration failure — an unknown identifier among them — class 3 with the message naming the
elaboration); `iris tac` is one of iris-lean's proof-mode tactics (`istart`, `iintro`, `isplit`, `ipureintro`,
`iempintro`, `iassumption`), whose failures are prefixed by the tactic's name. -/
inductive LiHostPrim where
  | apply | constructor | exact | rfl | assumption | contradiction | symm | omega | lia | intro | cases | injection
  | rewrite | clear | synth | elab
  | simp | refine | unfold | congr
  | witness | generalize
  | iris (tac : String)

def LiHostPrim.name : LiHostPrim → String
  | .apply => "apply" | .constructor => "constructor" | .exact => "exact" | .rfl => "rfl"
  | .assumption => "assumption" | .contradiction => "contradiction" | .symm => "symm" | .omega => "omega"
  | .lia => "lia" | .intro => "intro" | .cases => "cases" | .injection => "injection" | .rewrite => "rewrite"
  | .clear => "clear" | .synth => "synthInstance" | .elab => "elaboration" | .witness => "exists" | .generalize => "generalize"
  | .simp => "simp" | .refine => "refine" | .unfold => "unfold" | .congr => "congr" | .iris tac => tac

/-- The table: the heads of the host's message for each primitive's ordinary failure (toolchain 4.32.2
— `Tactic `apply` failed: could not unify …`, `Tactic `constructor` failed: no applicable constructor`,
`Type mismatch`, `Tactic `rfl` failed: …` and `Tactic `apply` failed: …` (the host's `rfl` reports the one
matching `@[refl]` lemma's `apply` failure, iris-lean's `SIdx.le_refl` on `b ≤ b` over `Int`), `Tactic `assumption` failed`, `Tactic `contradiction` failed`, `No
applicable symmetry lemma found for …` and `Symmetry lemmas only apply to binary relations, not …` (a `∀` goal), `omega could not prove the goal`, `` `grind` failed `` (the `lia` counterpart's
first procedure), `Tactic `introN` failed: …`, `Tactic `cases` failed …` (a non-inductive major premise, a dependent
elimination that does not solve), `Tactic `injection` failed: …`, `Tactic `rewrite` failed: …` (no occurrence, the
motive), `Tactic `clear` failed: …`, `failed to synthesize` (`.synth`, and `.elab` for the `apply` front's elaboration of its term: the compound term's instance problem the elaborator decides at once), `istart: …`/`iintro: …`/…); anything else the primitive
throws — a term that does not elaborate, an ill-built application, a stale variable — is class 3. The host's
anonymous-constructor refusal `Invalid `⟨...⟩` notation` (the expected type with several constructors, or none) is the
ordinary failure of `exact` and `refine` (the holes' `liRefine
⟨_, ?_⟩`/`liExact ⟨5, …⟩` on a side condition that is no existential — Coq's `refine (ex_intro _ _ _)` and `exact
(ex_intro _ 5 _)` fail at level 0 there); its third form, an expected type
not yet known (a goal that is a metavariable), is read the same, where Coq's `refine` would unify the goal — a
departure no printed hole reaches, recorded on the fronts' row. `witness` is `liExists t`'s elaboration of the
witness against the evar's type (a type mismatch Coq's `exists t`'s level-0 failure); `generalize` is
`destruct t`'s abstraction of a term in the goal and in every hypothesis mentioning it (the counterpart behind
`liDestructTerm`, `MVarId.generalizeHyp`: `result is not type correct` the ordinary failure, Coq's `destruct t` failing
to abstract at level 0). -/
def LiHostPrim.heads : LiHostPrim → List String
  | .apply => ["Tactic `apply` failed"]
  | .constructor => ["Tactic `constructor` failed"]
  | .exact => ["Type mismatch", "type mismatch", "Invalid `⟨...⟩` notation"]
  | .rfl => ["Tactic `rfl` failed", "The rfl tactic failed", "Tactic `apply` failed"]
  | .assumption => ["Tactic `assumption` failed"]
  | .contradiction => ["Tactic `contradiction` failed"]
  | .symm => ["No applicable symmetry lemma found", "Symmetry lemmas only apply to binary relations", "Tactic `symm` failed"]
  | .omega => ["omega could not prove the goal"]
  | .lia => ["`grind` failed"]
  | .intro => ["Tactic `introN` failed", "Tactic `intro` failed"]
  | .cases => ["Tactic `cases` failed"]
  | .injection => ["Tactic `injection` failed"]
  | .rewrite => ["Tactic `rewrite` failed"]
  | .clear => ["Tactic `clear` failed"]
  | .synth => ["failed to synthesize"]
  | .elab => ["failed to synthesize"]
  | .simp => ["`simp` made no progress", "simp made no progress"]
  | .refine => ["Type mismatch", "type mismatch", "Invalid `⟨...⟩` notation"]
  | .witness => ["Type mismatch", "type mismatch"]
  | .generalize => ["Tactic `generalize` failed"]
  | .unfold => ["Tactic `unfold` failed"]
  | .congr => []
  | .iris tac => [tac ++ ":"]

/-- A host primitive called for upstream's tactic of the same role: its ordinary failure (the table) becomes class 1,
re-thrown with the primitive named and the host's message inside; an exception already classified (one of the port's
tags, a level — the port's own raise inside the call, a nested combinator's) passes through; any other exception of
the call is class 3, tagged with the primitive and the host's message. The host's tactic abort (`abortTactic`, after
`logUnassignedAndAbort`: a term with holes the elaborator cannot synthesize — Coq's `exact (c _)`/`apply (c _)` fail
ordinarily there, `Cannot infer this placeholder`) is the ordinary failure of the two term-taking primitives, `exact`
and `apply`, and of `refine` (a placeholder it cannot synthesize — recorded, the fronts' row: Coq's `refine (c _)` goes on with the hole as a goal, probed under the switch, where the host's aborts; the hole author's `?_` is the Lean spelling), with the logged error carried in the message; for any other primitive it stays uncatchable. The catch is
the raw one (`tryCatchThe`, no state restore), so the host's log can be read; the enclosing combinator restores. -/
def liHost {m : Type → Type} [Monad m] [MonadExceptOf Exception m] [MonadLiftT CoreM m] {α : Type}
    (p : LiHostPrim) (t : m α) : m α :=
  tryCatchThe Exception t fun e => do
    if e.isInterrupt || e.isRuntime || liIsClassified e then throwThe Exception e
    match e with
    | .error ref msg =>
      let text := liMessageText msg
      if p.heads.any (fun h => text.startsWith h) then
        throwThe Exception (Exception.error ref (.tagged liNoMatchTag m!"{p.name}: {msg}"))
      else
        throwThe Exception (Exception.error ref (.tagged liImplErrorTag
          m!"implementation error: the host's `{p.name}` failed outside its ordinary failure ({p.heads}): {msg}"))
    | .internal id _ =>
      let logged ← (Core.getMessageLog : CoreM MessageLog)
      let last := (logged.toList.filter (·.severity == .error)).getLast?.map (·.data)
      let lastMsg : MessageData := last.getD m!"(nothing logged)"
      if id == Elab.abortTacticExceptionId && (match p with | .exact | .apply | .refine => true | _ => false) then
        throwThe Exception (Exception.error .missing (.tagged liNoMatchTag
          m!"{p.name}: the host aborted the tactic after logging an elaboration error of its term: {lastMsg}"))
      else
        throwThe Exception (Exception.error .missing (.tagged liImplErrorTag
          m!"implementation error: the host's `{p.name}` threw the internal exception `{id.toString}` (the last logged error: {lastMsg})"))

end FailureClasses


/-! ## The conversion check of the port's goal and hypothesis changes -/

open Lean Meta in
/-- The conversion check of every change of a goal or a hypothesis in the port:
`isDefEq` at the default transparency, its assignments discarded (`withoutModifyingState`) — upstream's
`change_no_check` instantiates nothing (it checks nothing; Coq's kernel checks the conversion at `Qed`), and the
host's `MVarId.change`, which keeps the unifier's assignments, fixed a universe of `liExInst`'s `tac_li_ex_inst` to
`Prop` on the way to a conversion (found on the way); the metavariables cannot simply be read-only either, a
delayed-assigned one (`?f EX` behind a `λ EX, …` the port builds) comparing equal to itself only when the unifier may
look at its assignment. -/
def liIsConvertible (a b : Expr) : MetaM Bool := do
  if ← withoutModifyingState (isDefEq a b) then return true
  -- the elaborator's unifier is weaker than the kernel on computations over string literals (a decision of `"out" =
  -- "out"` reached through a pair's projection, as `subst_l`'s lookup reaches it, is stuck for `Meta.whnf` and
  -- computed by the kernel): the kernel's own judgement on closed terms, the check the rule names
  let a ← instantiateMVars a
  let b ← instantiateMVars b
  if a.hasMVar || b.hasMVar then return false
  match Kernel.isDefEq (← getEnv) (← getLCtx) a b with
  | .ok r => return r
  | .error ex => liImplError m!"the kernel's conversion check threw: {ex.toMessageData {}}"

open Lean Meta in
/-- The goal replaced by a convertible statement, the conversion checked (`liIsConvertible`); the host's
`replaceTargetDefEq` behind it, and the kernel's check at the end as Coq's at `Qed`. -/
def liChangeTarget (g : MVarId) (e : Expr) : MetaM MVarId := g.withContext do
  let t ← instantiateMVars (← g.getType)
  unless ← liIsConvertible t e do
    liNoMatch m!"change: the goal{indentExpr t}\nis not definitionally equal to{indentExpr e}"
  g.replaceTargetDefEq e

open Lean Meta in
/-- A hypothesis changed to a convertible type (Coq's `change … in H`, `unfold … in H`), the conversion checked as the
goal's; in place (`replaceLocalDeclDefEq`: the same free variable, the same position, nothing re-created), as Coq's
change of a hypothesis leaves the context's order — the host's
`changeLocalDecl` reverts and reintroduces the hypothesis and its dependents, moving the changed one to the end
(observable under `refined_solver`'s `unfold iff, not in *`: `H_4 : a < b → False` would move
behind the side condition's hypotheses on `min` where upstream keeps it in place). -/
def liChangeLocalDecl (g : MVarId) (h : FVarId) (ty : Expr) : MetaM MVarId := g.withContext do
  let t ← instantiateMVars (← h.getType)
  unless ← liIsConvertible t ty do
    liNoMatch m!"change in a hypothesis: its type{indentExpr t}\nis not definitionally equal to{indentExpr ty}"
  g.replaceLocalDeclDefEq h ty

open Lean Meta in
/-- Coq's `… in *` over the hypotheses, one hypothesis at a time with the goal's context re-read after each change: a
change of a hypothesis by its proof re-creates it and the hypotheses depending on it (`replaceLocalDecl` reverts and
reintroduces them, under new free variables; the definitional change `liChangeLocalDecl` is in place), so a fold over the context
captured beforehand hands a later step a stale variable (on `looping_add`: `unfold
CODE_MARKER in *` fails with `unknown free variable` after a first change re-creates `H_7 : acc > 0` with `acc`).
Each pass scans the current context in order, implementation details skipped, each hypothesis with its
instantiated type, and applies the first change `step` makes (`some` the new goal); the passes end when none changes,
so `step` must settle (a normal form: a hypothesis it changed it leaves alone afterwards); a bound fails noisily. -/
def liEachHyp (g : MVarId) (step : MVarId → LocalDecl → Expr → MetaM (Option MVarId)) : MetaM MVarId := do
  let mut g := g
  for _ in [0:10000] do
    let changed? ← g.withContext do
      let ds := (← getLCtx).foldl (fun acc d => if d.isImplementationDetail then acc else acc.push d) #[]
      let mut res : Option MVarId := none
      for d in ds do
        let ty ← instantiateMVars d.type
        if let some g' ← step g d ty then
          res := some g'
          break
      pure res
    match changed? with
    | some g' => g := g'
    | none => return g
  liImplError m!"the change of the hypotheses does not settle after 10000 steps"

open Lean Meta in
/-- The hypotheses whose instantiated type `f` maps to a different type, each changed by the checked conversion
(`liChangeLocalDecl`) through `liEachHyp` — the comparison on the instantiated type, so a type carrying an assigned
metavariable is not a change (`changing acc : Int`, a hypothesis without the constant). -/
def liChangeHypsWhere (g : MVarId) (f : LocalDecl → Expr → MetaM (Option Expr)) : MetaM MVarId :=
  liEachHyp g fun g d ty => do
    match ← f d ty with
    | some ty' => if ty' != ty then some <$> liChangeLocalDecl g d.fvarId ty' else pure none
    | none => pure none

end RefinedC.Lithium
