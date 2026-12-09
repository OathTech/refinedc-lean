import RefinedC.Lithium.simpl_classes
import RefinedC.Lithium.pure_definitions
import RefinedC.Lithium.proof_state -- the refine counterpart of the hint externs' tactics
import RefinedC.Caesium.base

/-!
FOLLOWED: RefinedC 2e89846b, lithium/simpl_instances.v (BSD, docs/licenses/RefinedC-BSD.txt): the one Lean module for the one
Coq file, item by item in the file's order. The dictionary (`RefinedC/Caesium/base.lean`'s and this package's):
`bool_decide P` ↦ `decide P`, `Decision P` ↦ `Decidable P`, `Is_true b` ↦ `b = true`, `negb` ↦ `!`, `eqb` ↦ `==`,
`S n` ↦ `n + 1`, `pred n` ↦ `n - 1`, `Z.of_nat n` ↦ `(n : Int)`, `Z.to_nat` ↦ `Int.toNat`, Coq's `if b then … else …`
on a `bool` ↦ `bif … then … else …`, `(a | b)` ↦ `a ∣ b`, `a `mod` b` ↦ `Z.modulo a b`, `a `rem` b` ↦ `Z.rem a b`,
`z ≪ n` ↦ `z ≪ n` (the port's `Z.shiftl`), `l !! i` ↦ `l[i]?`, `l !!! i` ↦ `l[i]!`, `<[i:=x]> l` ↦ `<[i:=x]> l` (the
port's `List.set` instance), `f <$> l` ↦ `l.map f` on lists and `f <$> o` on options, `x ∈ l` ↦ `x ∈ l`, `Forall`/
`Forall2`/`replicate`/`is_Some`/`bool_to_Z`/`is_power_of_two` ↦ the port's, `filter P l` ↦ `l.filter (fun x => decide
(P x))`, `rev` ↦ `reverse`, `drop` ↦ `drop`, `rotate n l` ↦ Lean core's `List.rotateLeft l n`, stdpp's `maybe2 cons`,
`rotate_nat_add` and `TCForall2` and the file's own `list_subequiv`, `list_Forall`, `AssumeInj` ↦ `base.lean`'s;
`Symmetric (=)`/`(≠)` ↦ the counterparts `eq_Symmetric`/`neq_Symmetric` there. Every instance's priority is upstream's own
hint cost as `(priority := 1001 - cost)`; a `_sym` definition registered by `Global Existing Instance … | 5` is an
instance at `1001 - 5`. The three `Hint Extern`s (`SimplExist` on a syntactic product, equality and `Type`) are
tactic-backed instances: their lemmas are theorems here and their registrations close the file. Private
declarations are proof tooling, not items.
-/

universe u v

namespace RefinedC.Lithium
open _root_.Iris Iris.BI RefinedC.Caesium

variable {GF : BundledGFunctors}

/-! Proof tooling (not items): the constructors of the classes' notations. -/
private theorem simpl_both_intro {P Ps : Prop} (h : P ↔ Ps) : SimplBoth P Ps := fun _ => ⟨h⟩
private theorem simpl_and_intro {P Ps : Prop} (h : P ↔ Ps) : SimplAnd P Ps := ⟨h⟩
private theorem simpl_impl_intro {P Ps : Prop} (h : P ↔ Ps) : SimplImpl P Ps := ⟨h⟩
private theorem simpl_and_unsafe_intro {P Ps : Prop} (h : Ps → P) : SimplAndUnsafe P Ps := ⟨h⟩
private theorem simpl_impl_unsafe_intro {changed : Bool} {P Ps : Prop} (h : P → Ps) :
    SimplImplUnsafe changed P Ps := ⟨h⟩

/-! ## SimplExist (simpl_instances.v:9–31) -/

/-- simpl_instances.v:10; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_exist_unit : SimplExist (GF := GF) Unit (fun P => P ()) where
  simpl_exist _ := exists_intro ()

/-- simpl_instances.v:12: `SimplExist (A * B) (λ P, ∃ x y, P (x, y))`, registered by the `Hint Extern 2 (SimplExist (_ * _)
_)` of line 15 ("we only want syntactic products"), a tactic-backed instance (`simpl_exist_prod_hint` below). -/
theorem simpl_exist_prod (A : Type u) (B : Type v) :
    SimplExist (GF := GF) (A × B) (fun P => iprop(∃ x y, P (x, y))) where
  simpl_exist _ := by
    iintro ⟨%x, %y, H⟩
    iexists (x, y)
    iexact H

/-- simpl_instances.v:17; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_exist_sigT (A : Type u) (f : A → Type v) :
    SimplExist (GF := GF) ((x : A) × f x) (fun P => iprop(∃ x y, P ⟨x, y⟩)) where
  simpl_exist _ := by
    iintro ⟨%x, %y, H⟩
    iexists ⟨x, y⟩
    iexact H

/-- simpl_instances.v:19; cost 0 (upstream's explicit proof argument `x` is instance-implicit: the counterpart's
constructors are its instances, and binder kinds are not mirrored). -/
@[li_instance] instance (priority := 1001 - 0) simpl_exist_TCForall2 (A B : Type) (l1 : List A) (l2 : List B) (P : A → B → Prop)
    [x : TCForall2 P l1 l2] : SimplExist (GF := GF) (TCForall2 P l1 l2) (fun P => P x) where
  simpl_exist _ := exists_intro x

/-- simpl_instances.v:21: `SimplExist (x = x) (λ P, P eq_refl)`, registered by the `Hint Extern 2 (SimplExist (_ = _) _)` of
line 24 ("we only want syntactic equalities"). -/
theorem simpl_exist_eq {A : Sort u} (x : A) : SimplExist (GF := GF) (x = x) (fun P => P rfl) where
  simpl_exist _ := exists_intro rfl

/-- simpl_instances.v:26: `SimplExist Type (λ P, P A)`, registered by the `Hint Extern 2 (SimplExist Type _)` of line 30
(with its `shelve` of the evar for the type). -/
theorem simpl_exist_type (A : Type u) : SimplExist (GF := GF) (Type u) (fun P => P A) where
  simpl_exist _ := exists_intro A

/-! ## SimplImpl and SimplAnd (simpl_instances.v:34–394; `Local Open Scope Z_scope`: the unannotated numbers are
integers) -/

/-- simpl_instances.v:37; cost 1. -/
@[li_instance] instance (priority := 1001 - 1) simpl_or_false1 (P1 P2 : Prop) [h : CanSolve (¬ P2)] : SimplBoth (P1 ∨ P2) P1 :=
  simpl_both_intro ⟨fun hor => hor.resolve_right h.can_solve_proof, Or.inl⟩
/-- simpl_instances.v:40; cost 1. -/
@[li_instance] instance (priority := 1001 - 1) simpl_or_false2 (P1 P2 : Prop) [h : CanSolve (¬ P1)] : SimplBoth (P1 ∨ P2) P2 :=
  simpl_both_intro ⟨fun hor => hor.resolve_left h.can_solve_proof, Or.inr⟩

/-- simpl_instances.v:44; cost 1. -/
@[li_instance] instance (priority := 1001 - 1) simpl_double_neg_elim_dec (P : Prop) [Decidable P] : SimplBoth (¬ ¬ P) P :=
  simpl_both_intro ⟨Decidable.of_not_not, fun hp hn => hn hp⟩

/-- simpl_instances.v:48; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_eq_pair_l (A : Type u) (B : Type v) (x : A) (y : B) (xy : A × B) :
    SimplAnd ((x, y) = xy) (x = xy.1 ∧ y = xy.2) :=
  simpl_and_intro ⟨fun h => by subst h; exact ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ => by cases xy; subst h1; subst h2; rfl⟩

/-- simpl_instances.v:52; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_eq_pair_r (A : Type u) (B : Type v) (xy : A × B) (x : A) (y : B) :
    SimplAnd (xy = (x, y)) (xy.1 = x ∧ xy.2 = y) :=
  simpl_and_intro ⟨fun h => by subst h; exact ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ => by cases xy; subst h1; subst h2; rfl⟩

/-- simpl_instances.v:56; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_to_cons_None (A : Type u) (l : List A) :
    SimplBoth (maybe2_cons l = none) (l = []) :=
  simpl_both_intro (by cases l <;> simp [maybe2_cons])
/-- simpl_instances.v:59: `simpl_both_sym (=) (simpl_to_cons_None A l)`, `Existing Instance` at `| 5`. -/
@[li_instance] instance (priority := 1001 - 5) simpl_to_cons_None_sym (A : Type u) (l : List A) :
    SimplBoth (none = maybe2_cons l) (l = []) := simpl_both_sym Eq (simpl_to_cons_None A l)

/-- simpl_instances.v:63; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_to_cons_Some (A : Type u) (l : List A) (x : A × List A) :
    SimplBoth (maybe2_cons l = some x) (l = x.1 :: x.2) :=
  simpl_both_intro (by cases l <;> cases x <;> simp [maybe2_cons])
/-- simpl_instances.v:66; `| 5`. -/
@[li_instance] instance (priority := 1001 - 5) simpl_to_cons_Some_sym (A : Type u) (l : List A) (x : A × List A) :
    SimplBoth (some x = maybe2_cons l) (l = x.1 :: x.2) := simpl_both_sym Eq (simpl_to_cons_Some A l x)

/-- simpl_instances.v:70; cost 1. -/
@[li_instance] instance (priority := 1001 - 1) simpl_ex_neq_nil (A : Type u) (l : List A) [IsEx l] :
    SimplBoth (l ≠ []) (∃ x l', l = x :: l') :=
  simpl_both_intro (by cases l <;> simp)

/-- simpl_instances.v:74; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_gt_0_neg (n : Nat) : SimplBoth (¬ (0 < n)) (n = 0) :=
  simpl_both_intro (by omega)

/-- simpl_instances.v:80 ("for hyps, but not in the goal"); cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_gt_0_impl (n : Nat) : SimplImpl (0 < n) (∃ n', n = n' + 1) :=
  simpl_impl_intro ⟨fun _ => ⟨n - 1, by omega⟩, fun ⟨_, h⟩ => by omega⟩
/-- simpl_instances.v:82; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_gt_0_and (n : Nat) : SimplBoth (0 < n + 1) True :=
  simpl_both_intro ⟨fun _ => trivial, fun _ => Nat.succ_pos n⟩

/-- simpl_instances.v:85; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_bool_decide_true (P : Prop) [Decidable P] :
    SimplBoth (decide P = true) P := simpl_both_intro decide_eq_true_iff
/-- simpl_instances.v:88; `| 5`. -/
@[li_instance] instance (priority := 1001 - 5) simpl_bool_decide_true_sym (P : Prop) [Decidable P] :
    SimplBoth (true = decide P) P := simpl_both_sym Eq (simpl_bool_decide_true P)
/-- simpl_instances.v:92; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_bool_decide_false (P : Prop) [Decidable P] :
    SimplBoth (decide P = false) (¬ P) := simpl_both_intro decide_eq_false_iff_not
/-- simpl_instances.v:95; `| 5`. -/
@[li_instance] instance (priority := 1001 - 5) simpl_bool_decide_false_sym (P : Prop) [Decidable P] :
    SimplBoth (false = decide P) (¬ P) := simpl_both_sym Eq (simpl_bool_decide_false P)

/-- simpl_instances.v:99; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_bool_decide_eq (P1 P2 : Prop) [Decidable P1] [Decidable P2] :
    SimplBoth (decide P1 = decide P2) (P1 ↔ P2) :=
  simpl_both_intro (by by_cases h1 : P1 <;> by_cases h2 : P2 <;> simp [h1, h2])

/-- simpl_instances.v:103; cost 1 (its `CanSolve` premise). -/
@[li_instance] instance (priority := 1001 - 1) simpl_if_bool_decide_true (P : Prop) (x y : Prop) [Decidable P] [h : CanSolve P] :
    SimplBoth (bif decide P then x else y) x :=
  simpl_both_intro (by rw [decide_eq_true h.can_solve_proof]; exact Iff.rfl)
/-- simpl_instances.v:106; cost 1. -/
@[li_instance] instance (priority := 1001 - 1) simpl_if_bool_decide_false (P : Prop) (x y : Prop) [Decidable P]
    [h : CanSolve (¬ P)] : SimplBoth (bif decide P then x else y) y :=
  simpl_both_intro (by rw [decide_eq_false h.can_solve_proof]; exact Iff.rfl)

/-- simpl_instances.v:110 (`Is_true b` ↦ `b = true`, the dictionary: the statement degenerates to `SimplBoth (b = true)
(b = true)`); cost 0 in upstream. Parked as Lean-forced, not registered: its input form is the counterpart's output — upstream's instance rewrites the coercion's
spelling into the equality, which in Lean already is the equality — and registered it reports `changed := true` on every
`b = true` premise, so `liImpl` loops. A `theorem` (a proposition), never an instance. -/
theorem simpl_Is_true_true (b : Bool) : SimplBoth (b = true) (b = true) :=
  simpl_both_intro Iff.rfl
/-- simpl_instances.v:112; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_Is_true_false (b : Bool) : SimplBoth (¬ (b = true)) (b = false) :=
  simpl_both_intro (by cases b <;> simp)

/-- simpl_instances.v:115; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_negb_true (b : Bool) : SimplBoth ((!b) = true) (b = false) :=
  simpl_both_intro (by cases b <;> simp)
/-- simpl_instances.v:118; `| 5`. -/
@[li_instance] instance (priority := 1001 - 5) simpl_negb_true_sym (b : Bool) : SimplBoth (true = (!b)) (b = false) :=
  simpl_both_sym Eq (simpl_negb_true b)
/-- simpl_instances.v:121; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_negb_false (b : Bool) : SimplBoth ((!b) = false) (b = true) :=
  simpl_both_intro (by cases b <;> simp)
/-- simpl_instances.v:124; `| 5`. -/
@[li_instance] instance (priority := 1001 - 5) simpl_negb_false_sym (b : Bool) : SimplBoth (false = (!b)) (b = true) :=
  simpl_both_sym Eq (simpl_negb_false b)

/-- simpl_instances.v:128; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_eqb_true (b1 b2 : Bool) : SimplBoth ((b1 == b2) = true) (b1 = b2) :=
  simpl_both_intro (by cases b1 <;> cases b2 <;> decide)
/-- simpl_instances.v:131; `| 5`. -/
@[li_instance] instance (priority := 1001 - 5) simpl_eqb_true_sym (b1 b2 : Bool) : SimplBoth (true = (b1 == b2)) (b1 = b2) :=
  simpl_both_sym Eq (simpl_eqb_true b1 b2)
/-- simpl_instances.v:134; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_eqb_false (b1 b2 : Bool) : SimplBoth ((b1 == b2) = false) (b1 = !b2) :=
  simpl_both_intro (by cases b1 <;> cases b2 <;> decide)
/-- simpl_instances.v:137; `| 5`. -/
@[li_instance] instance (priority := 1001 - 5) simpl_eqb_false_sym (b1 b2 : Bool) : SimplBoth (false = (b1 == b2)) (b1 = !b2) :=
  simpl_both_sym Eq (simpl_eqb_false b1 b2)

/-- simpl_instances.v:141; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_min_glb_nat (n1 n2 m : Nat) :
    SimplBoth (m ≤ min n1 n2) (m ≤ n1 ∧ m ≤ n2) := simpl_both_intro (by omega)
/-- simpl_instances.v:144; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_min_glb (n1 n2 m : Int) :
    SimplBoth (m ≤ min n1 n2) (m ≤ n1 ∧ m ≤ n2) := simpl_both_intro (by omega)
/-- simpl_instances.v:147; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_max_glb_nat (n1 n2 m : Nat) :
    SimplBoth (max n1 n2 ≤ m) (n1 ≤ m ∧ n2 ≤ m) := simpl_both_intro (by omega)
/-- simpl_instances.v:150; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_max_glb (n1 n2 m : Int) :
    SimplBoth (max n1 n2 ≤ m) (n1 ≤ m ∧ n2 ≤ m) := simpl_both_intro (by omega)

/-- simpl_instances.v:154; cost 1. -/
@[li_instance] instance (priority := 1001 - 1) simpl_gt_both (n1 n2 : Nat) [h : CanSolve (n1 ≠ 0)] :
    SimplBoth (n1 > n2 * n1) (n2 = 0) :=
  simpl_both_intro ⟨fun hgt => by
      rcases Nat.eq_zero_or_pos n2 with h0 | hpos
      · exact h0
      · exact absurd hgt (Nat.not_lt.mpr (Nat.le_mul_of_pos_left n1 hpos)),
    fun h0 => by subst h0; rw [Nat.zero_mul]; exact Nat.pos_of_ne_zero h.can_solve_proof⟩
/-- simpl_instances.v:157; cost 1. -/
@[li_instance] instance (priority := 1001 - 1) simpl_ge_both (n1 n2 : Nat) [h : CanSolve (n1 ≠ 0)] :
    SimplBoth (n1 ≥ n2 * n1) (n2 = 0 ∨ n2 = 1) :=
  simpl_both_intro ⟨fun hge => by
      rcases Nat.lt_or_ge n2 2 with hlt | hge2
      · omega
      · have := Nat.mul_le_mul_right n1 hge2
        have := Nat.pos_of_ne_zero h.can_solve_proof
        omega,
    fun h01 => by rcases h01 with h0 | h1 <;> subst_vars <;> simp⟩
/-- simpl_instances.v:160; cost 1. -/
@[li_instance] instance (priority := 1001 - 1) simpl_ge_both_Z (n1 n2 : Int) [h : CanSolve (0 < n1)] :
    SimplBoth (n1 ≥ n2 * n1) (1 ≥ n2) :=
  simpl_both_intro (by
    have key : n2 * n1 ≤ 1 * n1 ↔ n2 ≤ 1 := Int.mul_le_mul_iff_of_pos_right h.can_solve_proof
    rw [Int.one_mul] at key
    exact key)
/-- simpl_instances.v:163; cost 1. -/
@[li_instance] instance (priority := 1001 - 1) simpl_neq_ge_both_Z (n1 n2 : Int) [h : CanSolve (0 < n1)] :
    SimplBoth (¬ (n1 ≥ n2 * n1)) (n2 > 1) :=
  simpl_both_intro (by
    have key : n2 * n1 ≤ 1 * n1 ↔ n2 ≤ 1 := Int.mul_le_mul_iff_of_pos_right h.can_solve_proof
    rw [Int.one_mul] at key
    exact (not_congr key).trans Int.not_le)
/-- simpl_instances.v:166; cost 1. -/
@[li_instance] instance (priority := 1001 - 1) simpl_gt_neq_0_both (n1 n2 : Nat) [h : CanSolve (n1 ≠ 0)] :
    SimplBoth (¬ n1 > n2 * n1) (n2 > 0) :=
  simpl_both_intro ⟨fun hn => by
      rcases Nat.eq_zero_or_pos n2 with h0 | hpos
      · subst h0; rw [Nat.zero_mul] at hn; exact absurd (Nat.pos_of_ne_zero h.can_solve_proof) hn
      · exact hpos,
    fun hpos hgt => absurd hgt (Nat.not_lt.mpr (Nat.le_mul_of_pos_left n1 hpos))⟩
/-- simpl_instances.v:169; cost 1. -/
@[li_instance] instance (priority := 1001 - 1) simpl_ge_neq_0_both (n1 n2 : Nat) [h : CanSolve (n1 ≠ 0)] :
    SimplBoth (¬ n1 ≥ n2 * n1) (n2 > 1) :=
  simpl_both_intro ⟨fun hn => by
      rcases Nat.lt_or_ge n2 2 with hlt | hge2
      · exfalso; apply hn
        rcases Nat.lt_or_ge n2 1 with h0 | h1
        · have : n2 = 0 := by omega
          subst this; simp
        · have : n2 = 1 := by omega
          subst this; simp
      · exact hge2,
    fun hgt hge => by
      have := Nat.mul_le_mul_right n1 hgt
      have := Nat.pos_of_ne_zero h.can_solve_proof
      omega⟩

/-- simpl_instances.v:172; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_mult_0 (n m : Int) : SimplBoth (n * m = 0) (n = 0 ∨ m = 0) :=
  simpl_both_intro Int.mul_eq_zero
/-- simpl_instances.v:175; `| 5`. -/
@[li_instance] instance (priority := 1001 - 5) simpl_mult_0_sym (n m : Int) : SimplBoth (0 = n * m) (n = 0 ∨ m = 0) :=
  simpl_both_sym Eq (simpl_mult_0 n m)

/-- simpl_instances.v:179; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_nat_le_0 (n : Nat) : SimplBoth (n ≤ 0) (n = 0) := simpl_both_intro (by omega)

/-- simpl_instances.v:183; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_mult_neq_0 (n m : Int) : SimplBoth (n * m ≠ 0) (n ≠ 0 ∧ m ≠ 0) :=
  simpl_both_intro Int.mul_ne_zero_iff
/-- simpl_instances.v:186; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_mult_le (z1 z2 : Int) :
    SimplBoth (0 ≤ z1 * z2) ((0 ≤ z1 ∧ 0 ≤ z2) ∨ (z1 ≤ 0 ∧ z2 ≤ 0)) :=
  simpl_both_intro ⟨fun h => by
      rcases Int.lt_or_le z1 0 with h1 | h1 <;> rcases Int.lt_or_le z2 0 with h2 | h2
      · exact Or.inr ⟨Int.le_of_lt h1, Int.le_of_lt h2⟩
      · have hle : z1 * z2 ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (Int.le_of_lt h1) h2
        rcases Int.mul_eq_zero.mp (Int.le_antisymm hle h) with h0 | h0
        · omega
        · exact Or.inr ⟨Int.le_of_lt h1, Int.le_of_eq h0⟩
      · have hle : z1 * z2 ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos h1 (Int.le_of_lt h2)
        rcases Int.mul_eq_zero.mp (Int.le_antisymm hle h) with h0 | h0
        · exact Or.inr ⟨Int.le_of_eq h0, Int.le_of_lt h2⟩
        · omega
      · exact Or.inl ⟨h1, h2⟩,
    fun h => by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Int.mul_nonneg h1 h2
      · exact Int.mul_nonneg_of_nonpos_of_nonpos h1 h2⟩

/-- simpl_instances.v:190 (Coq's `Z.divide` is `∃ z, b = z * a`, Lean's `Dvd` `∃ c, b = a * c`: the statement keeps the
upstream's `∃ n, b = n * a`); cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_divides_impl (a b : Int) : SimplImpl (a ∣ b) (∃ n, b = n * a) :=
  simpl_impl_intro ⟨fun ⟨c, hc⟩ => ⟨c, by rw [hc, Int.mul_comm]⟩, fun ⟨n, hn⟩ => ⟨n, by rw [hn, Int.mul_comm]⟩⟩

/-- simpl_instances.v:194; cost 1. -/
@[li_instance] instance (priority := 1001 - 1) simpl_divides_and (a b : Int) [h : CanSolve (a ≠ 0 ∧ Z.modulo b a = 0)] :
    SimplAnd (a ∣ b) True :=
  simpl_and_intro ⟨fun _ => trivial, fun _ => Int.dvd_of_fmod_eq_zero h.can_solve_proof.2⟩
/-- simpl_instances.v:197; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_divides_and_mul_r (a b : Int) : SimplAnd (a ∣ b * a) True :=
  simpl_and_intro ⟨fun _ => trivial, fun _ => Int.dvd_mul_left b a⟩
/-- simpl_instances.v:201; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_nat_divides_and_mul_r (a b : Nat) : SimplAnd (a ∣ b * a) True :=
  simpl_and_intro ⟨fun _ => trivial, fun _ => Nat.dvd_mul_left a b⟩

/-- Proof tooling (not an item): a product that is a power of two has both factors powers of two (upstream's
`is_power_of_two_mult`, base.v:875, a lemma only this proof uses). -/
private theorem pow_two_mul_inv (m : Nat) : ∀ n1 n2 : Nat, n1 * n2 = 2 ^ m →
    (∃ k, n1 = 2 ^ k) ∧ (∃ k, n2 = 2 ^ k) := by
  induction m with
  | zero =>
    intro n1 n2 h
    rw [Nat.pow_zero] at h
    exact ⟨⟨0, by rw [Nat.eq_one_of_mul_eq_one_right h, Nat.pow_zero]⟩,
      ⟨0, by rw [Nat.eq_one_of_mul_eq_one_left h, Nat.pow_zero]⟩⟩
  | succ m ih =>
    intro n1 n2 h
    rw [Nat.pow_succ] at h
    rcases Nat.mod_two_eq_zero_or_one n1 with h1 | h1
    · obtain ⟨k, hk⟩ : ∃ k, n1 = k * 2 := ⟨n1 / 2, by omega⟩
      subst hk
      have h' : k * n2 = 2 ^ m := by
        apply Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_two)
        rw [← h, Nat.mul_right_comm]
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := ih k n2 h'
      exact ⟨⟨a + 1, by rw [ha, Nat.pow_succ]⟩, ⟨b, hb⟩⟩
    · rcases Nat.mod_two_eq_zero_or_one n2 with h2 | h2
      · obtain ⟨k, hk⟩ : ∃ k, n2 = k * 2 := ⟨n2 / 2, by omega⟩
        subst hk
        have h' : n1 * k = 2 ^ m := by
          apply Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_two)
          rw [← h, Nat.mul_assoc]
        obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := ih n1 k h'
        exact ⟨⟨a, ha⟩, ⟨b + 1, by rw [hb, Nat.pow_succ]⟩⟩
      · exfalso
        have hodd : (n1 * n2) % 2 = 1 := by rw [Nat.mul_mod, h1, h2]
        rw [h, Nat.mul_mod_left] at hodd
        exact absurd hodd (by decide)

/-- simpl_instances.v:205; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_is_power_of_two_mult (n1 n2 : Nat) :
    SimplBoth (is_power_of_two (n1 * n2)) (is_power_of_two n1 ∧ is_power_of_two n2) :=
  simpl_both_intro ⟨fun ⟨m, hm⟩ => pow_two_mul_inv m n1 n2 hm,
    fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ => ⟨a + b, by rw [ha, hb, Nat.pow_add]⟩⟩

/-- simpl_instances.v:210 ("quite specific and for mpool"); cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_forall_eq_plus (n x : Nat) : SimplBoth (x = n + x) (n = 0) :=
  simpl_both_intro (by omega)

/-- simpl_instances.v:214; cost 1. -/
@[li_instance] instance (priority := 1001 - 1) simpl_n_mul_m_minus (n m k : Int) [h : CanSolve (m ≠ 0)] :
    SimplBoth (n * m - m = k * m) (n - 1 = k) :=
  simpl_both_intro ⟨fun hk => Int.eq_of_mul_eq_mul_right h.can_solve_proof (by rw [Int.sub_mul, Int.one_mul]; exact hk),
    fun hk => by rw [← hk, Int.sub_mul, Int.one_mul]⟩
/-- simpl_instances.v:220; `| 5`. -/
@[li_instance] instance (priority := 1001 - 5) simpl_n_mul_m_minus_sym (n m k : Int) [CanSolve (m ≠ 0)] :
    SimplBoth (k * m = n * m - m) (n - 1 = k) := simpl_both_sym Eq (simpl_n_mul_m_minus n m k)
/-- simpl_instances.v:224; cost 1. -/
@[li_instance] instance (priority := 1001 - 1) simpl_n_mul_m_minus_nat (n m k : Nat) [h : CanSolve (m ≠ 0)] :
    SimplBoth (n * m - m = k * m) (n - 1 = k) :=
  simpl_both_intro ⟨fun hk => Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero h.can_solve_proof)
      (by rw [Nat.sub_mul, Nat.one_mul]; exact hk),
    fun hk => by rw [← hk, Nat.sub_mul, Nat.one_mul]⟩
/-- simpl_instances.v:231; `| 5`. -/
@[li_instance] instance (priority := 1001 - 5) simpl_n_mul_m_minus_nat_sym (n m k : Nat) [CanSolve (m ≠ 0)] :
    SimplBoth (k * m = n * m - m) (n - 1 = k) := simpl_both_sym Eq (simpl_n_mul_m_minus_nat n m k)
/-- simpl_instances.v:234; cost 1. -/
@[li_instance] instance (priority := 1001 - 1) simpl_cancel_mult_nat (n1 n2 m : Nat) [h : CanSolve (m ≠ 0)] :
    SimplBoth (n1 * m = n2 * m) (n1 = n2) :=
  simpl_both_intro ⟨Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero h.can_solve_proof), fun hk => by rw [hk]⟩
/-- simpl_instances.v:237; cost 1. -/
@[li_instance] instance (priority := 1001 - 1) simpl_cancel_mult_nat_1 (n m : Nat) [h : CanSolve (m ≠ 0)] :
    SimplBoth (n * m = m) (n = 1) :=
  simpl_both_intro ⟨fun hk => Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero h.can_solve_proof)
      (by rw [Nat.one_mul]; exact hk), fun hk => by rw [hk, Nat.one_mul]⟩
/-- simpl_instances.v:240; `| 5`. -/
@[li_instance] instance (priority := 1001 - 5) simpl_cancel_mult_nat_1_sym (n m : Nat) [CanSolve (m ≠ 0)] :
    SimplBoth (m = n * m) (n = 1) := simpl_both_sym Eq (simpl_cancel_mult_nat_1 n m)
/-- simpl_instances.v:243; cost 1. -/
@[li_instance] instance (priority := 1001 - 1) simpl_cancel_mult_le_nat (n1 n2 m : Nat) [h : CanSolve (0 < m)] :
    SimplBoth (n1 * m ≤ n2 * m) (n1 ≤ n2) := simpl_both_intro (Nat.mul_le_mul_right_iff h.can_solve_proof)
/-- simpl_instances.v:246; cost 1. -/
@[li_instance] instance (priority := 1001 - 1) simpl_cancel_mult_le (n1 n2 m : Int) [h : CanSolve (0 < m)] :
    SimplBoth (n1 * m ≤ n2 * m) (n1 ≤ n2) := simpl_both_intro (Int.mul_le_mul_iff_of_pos_right h.can_solve_proof)
/-- simpl_instances.v:249; cost 1. -/
@[li_instance] instance (priority := 1001 - 1) simpl_cancel_mult_eq (n1 n2 m : Int) [h : CanSolve (0 ≠ m)] :
    SimplBoth (n1 * m = n2 * m) (n1 = n2) :=
  simpl_both_intro ⟨Int.eq_of_mul_eq_mul_right (Ne.symm h.can_solve_proof), fun hk => by rw [hk]⟩
/-- simpl_instances.v:252; cost 1. -/
@[li_instance] instance (priority := 1001 - 1) simpl_cancel_mult_neq (n1 n2 m : Int) [h : CanSolve (0 ≠ m)] :
    SimplBoth (n1 * m ≠ n2 * m) (n1 ≠ n2) :=
  simpl_both_intro (not_congr ⟨Int.eq_of_mul_eq_mul_right (Ne.symm h.can_solve_proof), fun hk => by rw [hk]⟩)
/-- simpl_instances.v:255 (the left side in `Z`, the right side the integer of a natural product); cost 1. -/
@[li_instance] instance (priority := 1001 - 1) simpl_cancel_mult_nat_Z (n1 n2 m : Nat) [h : CanSolve (m ≠ 0)] :
    SimplBoth ((n1 : Int) * (m : Int) = ((n2 * m : Nat) : Int)) (n1 = n2) :=
  simpl_both_intro ⟨fun hk => by
      rw [Int.natCast_mul] at hk
      exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero h.can_solve_proof) (Int.ofNat_inj.mp hk),
    fun hk => by rw [hk, Int.natCast_mul]⟩
/-- simpl_instances.v:258; `| 5`. -/
@[li_instance] instance (priority := 1001 - 5) simpl_cancel_mult_nat_Z_sym (n1 n2 m : Nat) [CanSolve (m ≠ 0)] :
    SimplBoth (((n2 * m : Nat) : Int) = (n1 : Int) * (m : Int)) (n1 = n2) :=
  simpl_both_sym Eq (simpl_cancel_mult_nat_Z n1 n2 m)
/-- simpl_instances.v:261 (the premise `n > 0` in `Z`, as the scope reads it); cost 1. -/
@[li_instance] instance (priority := 1001 - 1) simpl_Zsub_to_nat (n m : Nat) [h : CanSolve ((n : Int) > 0)] :
    SimplBoth ((n : Int) - 1 = (m : Int)) (n - 1 = m) :=
  simpl_both_intro (by have := h.can_solve_proof; omega)
/-- simpl_instances.v:264; `| 5`. -/
@[li_instance] instance (priority := 1001 - 5) simpl_Zsub_to_nat_sym (n m : Nat) [CanSolve ((n : Int) > 0)] :
    SimplBoth ((m : Int) = (n : Int) - 1) (n - 1 = m) := simpl_both_sym Eq (simpl_Zsub_to_nat n m)
/-- simpl_instances.v:267; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_Zadd_to_nat (n m : Nat) :
    SimplBoth ((n : Int) + 1 = (m : Int)) (n + 1 = m) := simpl_both_intro (by omega)
/-- simpl_instances.v:270; `| 5`. -/
@[li_instance] instance (priority := 1001 - 5) simpl_Zadd_to_nat_sym (n m : Nat) :
    SimplBoth ((m : Int) = (n : Int) + 1) (n + 1 = m) := simpl_both_sym Eq (simpl_Zadd_to_nat n m)
/-- simpl_instances.v:273; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_n_add_sub_n_nat (n m k : Nat) : SimplBoth (n + m - n = k) (m = k) :=
  simpl_both_intro (by omega)
/-- simpl_instances.v:276; `| 5`. -/
@[li_instance] instance (priority := 1001 - 5) simpl_n_add_sub_n_nat_sym (n m k : Nat) : SimplBoth (k = n + m - n) (m = k) :=
  simpl_both_sym Eq (simpl_n_add_sub_n_nat n m k)
/-- simpl_instances.v:279; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_nat_sub_0 (n m : Nat) : SimplBoth (m - 0 = n) (n = m) :=
  simpl_both_intro (by omega)
/-- simpl_instances.v:282; `| 5`. -/
@[li_instance] instance (priority := 1001 - 5) simpl_nat_sub_0_sym (n m : Nat) : SimplBoth (n = m - 0) (n = m) :=
  simpl_both_sym Eq (simpl_nat_sub_0 n m)

/-! The counterpart dictionary's shim for Coq's `nat` subtraction: Coq's `Nat.sub` recurses on its first argument, so `?m - 0` is stuck for the
hint database's unifier and `simpl_nat_sub_0` above applies to a literal `_ - 0` alone; the host's `Nat.sub` recurses
on its second, `Nat.sub ?m 0` reduces to `?m`, and the instance would apply to every `Nat` equation (`lid = y.1` over
`lock_id`, iris-lean's `GName`, an `abbrev` for `Nat`: the search loops between this
instance and its `_sym`). `Nat.sub` opaque for `typeclass_instances` alone makes the port's unifier stuck as Coq's
is; upstream declares no such directive (its `sub` is transparent and stuck by its recursion), so this row is the
dictionary's and not `opacity.lean`'s generated upstream set. Its cost: a hint-database unification of a
concrete `S k - 0` or `S k - S l` against its reduct, which Coq's `fix` on the constructor converts and the opaque
`Nat.sub` would not. -/
hint_opaque Nat.sub : typeclass_instances

/-- simpl_instances.v:286 (`n =@{Z} 0`: the natural as an integer); cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_eq_0 (n : Nat) : SimplBoth ((n : Int) = 0) (n = 0) := simpl_both_intro (by omega)
/-- simpl_instances.v:289; `| 5`. -/
@[li_instance] instance (priority := 1001 - 5) simpl_eq_0_sym (n : Nat) : SimplBoth ((0 : Int) = n) (n = 0) :=
  simpl_both_sym Eq (simpl_eq_0 n)
/-- simpl_instances.v:292; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_eq_1 (n : Nat) : SimplBoth ((n : Int) = 1) (n = 1) := simpl_both_intro (by omega)
/-- simpl_instances.v:295: `simpl_both_sym (=) (simpl_eq_0 n)` — upstream's definition takes `simpl_eq_0`, not
`simpl_eq_1`, so its statement is `SimplBoth (0 = n) (n = 0)` again, a second registration of `simpl_eq_0_sym` at `| 5`
and no symmetric instance for `1 = n`; apparently a copy-paste slip upstream (`simpl_eq_0` for `simpl_eq_1`),
mirrored unchanged, to be reported. -/
@[li_instance] instance (priority := 1001 - 5) simpl_eq_1_sym (n : Nat) : SimplBoth ((0 : Int) = n) (n = 0) :=
  simpl_both_sym Eq (simpl_eq_0 n)
/-- simpl_instances.v:298; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_eq_2 (n : Nat) : SimplBoth ((n : Int) = 2) (n = 2) := simpl_both_intro (by omega)
/-- simpl_instances.v:301; `| 5`. -/
@[li_instance] instance (priority := 1001 - 5) simpl_eq_2_sym (n : Nat) : SimplBoth ((2 : Int) = n) (n = 2) :=
  simpl_both_sym Eq (simpl_eq_2 n)
/-- simpl_instances.v:304; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_eq_3 (n : Nat) : SimplBoth ((n : Int) = 3) (n = 3) := simpl_both_intro (by omega)
/-- simpl_instances.v:307; `| 5`. -/
@[li_instance] instance (priority := 1001 - 5) simpl_eq_3_sym (n : Nat) : SimplBoth ((3 : Int) = n) (n = 3) :=
  simpl_both_sym Eq (simpl_eq_3 n)
/-- simpl_instances.v:310; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_eq_4 (n : Nat) : SimplBoth ((n : Int) = 4) (n = 4) := simpl_both_intro (by omega)
/-- simpl_instances.v:313; `| 5`. -/
@[li_instance] instance (priority := 1001 - 5) simpl_eq_4_sym (n : Nat) : SimplBoth ((4 : Int) = n) (n = 4) :=
  simpl_both_sym Eq (simpl_eq_4 n)
/-- simpl_instances.v:316; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_eq_5 (n : Nat) : SimplBoth ((n : Int) = 5) (n = 5) := simpl_both_intro (by omega)
/-- simpl_instances.v:319; `| 5`. -/
@[li_instance] instance (priority := 1001 - 5) simpl_eq_5_sym (n : Nat) : SimplBoth ((5 : Int) = n) (n = 5) :=
  simpl_both_sym Eq (simpl_eq_5 n)
/-- simpl_instances.v:322; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_eq_6 (n : Nat) : SimplBoth ((n : Int) = 6) (n = 6) := simpl_both_intro (by omega)
/-- simpl_instances.v:325; `| 5`. -/
@[li_instance] instance (priority := 1001 - 5) simpl_eq_6_sym (n : Nat) : SimplBoth ((6 : Int) = n) (n = 6) :=
  simpl_both_sym Eq (simpl_eq_6 n)
/-- simpl_instances.v:328; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_eq_7 (n : Nat) : SimplBoth ((n : Int) = 7) (n = 7) := simpl_both_intro (by omega)
/-- simpl_instances.v:331; `| 5`. -/
@[li_instance] instance (priority := 1001 - 5) simpl_eq_7_sym (n : Nat) : SimplBoth ((7 : Int) = n) (n = 7) :=
  simpl_both_sym Eq (simpl_eq_7 n)
/-- simpl_instances.v:334; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_eq_8 (n : Nat) : SimplBoth ((n : Int) = 8) (n = 8) := simpl_both_intro (by omega)
/-- simpl_instances.v:337; `| 5`. -/
@[li_instance] instance (priority := 1001 - 5) simpl_eq_8_sym (n : Nat) : SimplBoth ((8 : Int) = n) (n = 8) :=
  simpl_both_sym Eq (simpl_eq_8 n)
/-- simpl_instances.v:340; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_eq_9 (n : Nat) : SimplBoth ((n : Int) = 9) (n = 9) := simpl_both_intro (by omega)
/-- simpl_instances.v:343; `| 5`. -/
@[li_instance] instance (priority := 1001 - 5) simpl_eq_9_sym (n : Nat) : SimplBoth ((9 : Int) = n) (n = 9) :=
  simpl_both_sym Eq (simpl_eq_9 n)

/-- simpl_instances.v:347; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_eq_Ztonat (n m : Nat) : SimplBoth ((n : Int) = (m : Int)) (n = m) :=
  simpl_both_intro (by omega)

/-- simpl_instances.v:351; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_bool_to_Z_0 (b : Bool) : SimplBoth (0 = bool_to_Z b) (b = false) :=
  simpl_both_intro (by cases b <;> simp [bool_to_Z])
/-- simpl_instances.v:354; `| 5`. -/
@[li_instance] instance (priority := 1001 - 5) simpl_bool_to_Z_0_sym (b : Bool) : SimplBoth (bool_to_Z b = 0) (b = false) :=
  simpl_both_sym Eq (simpl_bool_to_Z_0 b)
/-- simpl_instances.v:357; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_bool_to_Z_1 (b : Bool) : SimplBoth (1 = bool_to_Z b) (b = true) :=
  simpl_both_intro (by cases b <;> simp [bool_to_Z])
/-- simpl_instances.v:360; `| 5`. -/
@[li_instance] instance (priority := 1001 - 5) simpl_bool_to_Z_1_sym (b : Bool) : SimplBoth (bool_to_Z b = 1) (b = true) :=
  simpl_both_sym Eq (simpl_bool_to_Z_1 b)
/-- simpl_instances.v:364; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_bool_to_Z_nonzero (b : Bool) : SimplBoth (bool_to_Z b ≠ 0) (b = true) :=
  simpl_both_intro (by cases b <;> simp [bool_to_Z])
/-- simpl_instances.v:367: `simpl_both_sym (≠) …`; `| 5`. -/
@[li_instance] instance (priority := 1001 - 5) simpl_bool_to_Z_nonzero_sym (b : Bool) : SimplBoth (0 ≠ bool_to_Z b) (b = true) :=
  simpl_both_sym Ne (simpl_bool_to_Z_nonzero b)

/-- simpl_instances.v:371; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_add_eq_0 (n m : Nat) : SimplBoth (n + m = 0) (n = 0 ∧ m = 0) :=
  simpl_both_intro (by omega)
/-- simpl_instances.v:374; `| 5`. -/
@[li_instance] instance (priority := 1001 - 5) simpl_add_eq_0_sym (n m : Nat) : SimplBoth (0 = n + m) (n = 0 ∧ m = 0) :=
  simpl_both_sym Eq (simpl_add_eq_0 n m)

/-- simpl_instances.v:378; cost 1. -/
@[li_instance] instance (priority := 1001 - 1) simpl_and_S (n m : Nat) [ContainsEx n] : SimplAnd (n + 1 = m) (m > 0 ∧ n = m - 1) :=
  simpl_and_intro (by omega)
/-- simpl_instances.v:381: `simpl_and_impl_sym (=) …`; `| 5`. -/
@[li_instance] instance (priority := 1001 - 5) simpl_and_S_sym (n m : Nat) [ContainsEx n] : SimplAnd (m = n + 1) (m > 0 ∧ n = m - 1) :=
  simpl_and_impl_sym Eq (simpl_and_S n m)

/-- simpl_instances.v:385; cost 1. -/
@[li_instance] instance (priority := 1001 - 1) simpl_and_Z_of_nat (n : Nat) (m : Int) [ContainsEx n] :
    SimplAnd ((n : Int) = m) (0 ≤ m ∧ n = m.toNat) := simpl_and_intro (by omega)
/-- simpl_instances.v:388; `| 5`. -/
@[li_instance] instance (priority := 1001 - 5) simpl_and_Z_of_nat_sym (n : Nat) (m : Int) [ContainsEx n] :
    SimplAnd (m = (n : Int)) (0 ≤ m ∧ n = m.toNat) := simpl_and_impl_sym Eq (simpl_and_Z_of_nat n m)

/-- simpl_instances.v:392; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_both_shiftl_nonneg (z n : Int) : SimplBoth (0 ≤ z ≪ n) (0 ≤ z) :=
  simpl_both_intro (by
    show 0 ≤ z <<< n ↔ 0 ≤ z
    cases z <;> cases n <;>
      first
      | exact ⟨fun _ => Int.natCast_nonneg _, fun _ => Int.natCast_nonneg _⟩
      | exact ⟨fun h => absurd h (Int.not_le.mpr (Int.negSucc_lt_zero _)),
          fun h => absurd h (Int.not_le.mpr (Int.negSucc_lt_zero _))⟩)

/-! ## Lists and options (simpl_instances.v:397–777; at `Type`, where the port's counterparts `Forall`, `Forall2`,
`replicate`, `is_Some` and `<[i:=x]>` sit and `Option`'s functor keeps one level: a universe annotation, not mirrored) -/

/-- simpl_instances.v:397; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_in_nil {A : Type} (x : A) : SimplBoth (x ∈ ([] : List A)) False :=
  simpl_both_intro (by simp)
/-- simpl_instances.v:400; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_not_in_nil {A : Type} (x : A) : SimplBoth (x ∉ ([] : List A)) True :=
  simpl_both_intro (by simp)
/-- simpl_instances.v:403; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_in_cons {A : Type} (x : A) (y : A) (ys : List A) :
    SimplBoth (x ∈ y :: ys) (x = y ∨ x ∈ ys) := simpl_both_intro List.mem_cons
/-- simpl_instances.v:406; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_not_in_cons {A : Type} (x : A) (y : A) (ys : List A) :
    SimplBoth (x ∉ y :: ys) (x ≠ y ∧ x ∉ ys) := simpl_both_intro (by simp [not_or])

/-- simpl_instances.v:410; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_both_forall_nil {A : Type} (f : A → Prop) : SimplBoth (Forall f []) True :=
  simpl_both_intro (by simp [Forall])
/-- simpl_instances.v:413; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_both_forall_cons {A : Type} (f : A → Prop) (x : A) (xs : List A) :
    SimplBoth (Forall f (x :: xs)) (f x ∧ Forall f xs) := simpl_both_intro List.forall_mem_cons

/-- simpl_instances.v:417; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) list_Forall_simpl_and {A : Type} (P : Nat → A → Prop) (xs : List A) :
    SimplAnd (list_Forall P xs) (∀ i x, xs[i]? = some x → P i x) := simpl_and_intro Iff.rfl

/-- simpl_instances.v:421; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_both_forall2_nil {A : Type} {B : Type} (f : A → B → Prop) :
    SimplBoth (Forall2 f [] []) True := simpl_both_intro ⟨fun _ => trivial, fun _ => List.Forall₂.nil⟩
/-- simpl_instances.v:424; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_both_forall2_cons {A : Type} {B : Type} (f : A → B → Prop) (x : A) (y : B)
    (xs : List A) (ys : List B) : SimplBoth (Forall2 f (x :: xs) (y :: ys)) (f x y ∧ Forall2 f xs ys) :=
  simpl_both_intro List.forall₂_cons

/-- simpl_instances.v:428; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_length_0 {A : Type} (l : List A) : SimplBoth (l.length = 0) (l = []) :=
  simpl_both_intro List.length_eq_zero_iff
/-- simpl_instances.v:431; `| 5`. -/
@[li_instance] instance (priority := 1001 - 5) simpl_length_0_sym (A : Type) (l : List A) : SimplBoth (0 = l.length) (l = []) :=
  simpl_both_sym Eq (simpl_length_0 l)

/-- simpl_instances.v:435; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_length_S {A : Type} (l : List A) (n : Nat) :
    SimplAnd (l.length = n + 1) (∃ hd tl, l = hd :: tl ∧ tl.length = n) :=
  simpl_and_intro (by
    cases l with
    | nil => simp
    | cons a l =>
      simp only [List.length_cons, Nat.add_right_cancel_iff, List.cons.injEq]
      exact ⟨fun h => ⟨a, l, ⟨rfl, rfl⟩, h⟩, fun ⟨_, _, ⟨_, h2⟩, h⟩ => h2 ▸ h⟩)
/-- simpl_instances.v:443; `| 5`. -/
@[li_instance] instance (priority := 1001 - 5) simpl_length_S_sym (A : Type) (l : List A) (n : Nat) :
    SimplAnd (n + 1 = l.length) (∃ hd tl, l = hd :: tl ∧ tl.length = n) := simpl_and_impl_sym Eq (simpl_length_S l n)

/-- simpl_instances.v:447; cost 2. -/
@[li_instance] instance (priority := 1001 - 2) simpl_length_ex_add {A : Type} (n m : Nat) (p : List A) [ContainsEx p]
    [h : CanSolve (m ≤ n)] : SimplAnd (n = p.length + m) (n - m = p.length) :=
  simpl_and_intro (by have := h.can_solve_proof; omega)
/-- simpl_instances.v:455; `| 5`. -/
@[li_instance] instance (priority := 1001 - 5) simpl_length_ex_add_sym (A : Type) (n m : Nat) (p : List A) [ContainsEx p]
    [CanSolve (m ≤ n)] : SimplAnd (p.length + m = n) (n - m = p.length) :=
  simpl_and_impl_sym Eq (simpl_length_ex_add n m p)

/-- Proof tooling (not an item): upstream's `list_insert_subequiv` (base.v:607), a lemma only this proof uses. -/
private theorem list_insert_subequiv_aux {A : Type} (l1 l2 : List A) (j : Nat) (x1 : A) (hj : j < l1.length) :
    <[j:=x1]> l1 = l2 ↔ list_subequiv [j] l1 l2 ∧ l2[j]? = some x1 := by
  show l1.set j x1 = l2 ↔ _
  constructor
  · rintro rfl
    refine ⟨fun i => ⟨(List.length_set ..).symm, fun hi => ?_⟩, List.getElem?_set_self hj⟩
    rw [List.getElem?_set_ne (Ne.symm (by simpa using hi))]
  · rintro ⟨hs, hl⟩
    apply List.ext_getElem?
    intro i
    by_cases hij : i = j
    · subst hij; rw [List.getElem?_set_self hj, hl]
    · rw [List.getElem?_set_ne (Ne.symm hij)]
      exact (hs i).2 (by simpa using hij)

/-- simpl_instances.v:459; cost 1. -/
@[li_instance] instance (priority := 1001 - 1) simpl_insert_list_subequiv {A : Type} (l1 l2 : List A) (j : Nat) (x1 : A)
    [h : CanSolve (j < l1.length)] :
    SimplBoth (<[j:=x1]> l1 = l2) (list_subequiv [j] l1 l2 ∧ l2[j]? = some x1) :=
  simpl_both_intro (list_insert_subequiv_aux l1 l2 j x1 h.can_solve_proof)
/-- simpl_instances.v:462; `| 5`. -/
@[li_instance] instance (priority := 1001 - 5) simpl_insert_list_subequiv_sym (A : Type) (l1 l2 : List A) (j : Nat) (x1 : A)
    [CanSolve (j < l1.length)] : SimplBoth (l2 = <[j:=x1]> l1) (list_subequiv [j] l1 l2 ∧ l2[j]? = some x1) :=
  simpl_both_sym Eq (simpl_insert_list_subequiv l1 l2 j x1)

/-- Proof tooling (not an item): upstream's `list_subequiv_insert_in_l` and `list_subequiv_insert_ne_l` (base.v:554,
574), lemmas only this proof uses. -/
private theorem list_subequiv_insert_aux {A : Type} (l1 l2 : List A) (j : Nat) (x1 : A) (ig : List Nat)
    (hj : j < l1.length) :
    list_subequiv ig (<[j:=x1]> l1) l2 ↔
      bif decide (j ∈ ig) then list_subequiv ig l1 l2 else list_subequiv (j :: ig) l1 l2 ∧ l2[j]? = some x1 := by
  show list_subequiv ig (l1.set j x1) l2 ↔ _
  by_cases hin : j ∈ ig
  · rw [decide_eq_true hin]
    show list_subequiv ig (l1.set j x1) l2 ↔ list_subequiv ig l1 l2
    constructor <;> intro hs i <;> obtain ⟨hlen, hlk⟩ := hs i <;> rw [List.length_set] at * <;>
      refine ⟨hlen, fun hi => ?_⟩
    · rw [← hlk hi, List.getElem?_set_ne (fun h => by subst h; exact hi hin)]
    · rw [List.getElem?_set_ne (fun h => by subst h; exact hi hin)]; exact hlk hi
  · rw [decide_eq_false hin]
    show list_subequiv ig (l1.set j x1) l2 ↔ list_subequiv (j :: ig) l1 l2 ∧ l2[j]? = some x1
    constructor
    · intro hs
      refine ⟨fun i => ?_, ?_⟩
      · obtain ⟨hlen, hlk⟩ := hs i
        rw [List.length_set] at hlen
        refine ⟨hlen, fun hi => ?_⟩
        have hij : i ≠ j := fun h => hi (h ▸ List.mem_cons_self)
        rw [← hlk (fun h => hi (List.mem_cons_of_mem _ h)), List.getElem?_set_ne (Ne.symm hij)]
      · obtain ⟨_, hlk⟩ := hs j
        rw [← hlk hin, List.getElem?_set_self hj]
    · rintro ⟨hs, hl⟩ i
      obtain ⟨hlen, hlk⟩ := hs i
      rw [List.length_set]
      refine ⟨hlen, fun hi => ?_⟩
      by_cases hij : i = j
      · subst hij; rw [List.getElem?_set_self hj, hl]
      · rw [List.getElem?_set_ne (Ne.symm hij)]
        exact hlk (by simp [hij, hi])

/-- simpl_instances.v:466; cost 1. -/
@[li_instance] instance (priority := 1001 - 1) simpl_insert_subequiv {A : Type} (l1 l2 : List A) (j : Nat) (x1 : A) (ig : List Nat)
    [h : CanSolve (j < l1.length)] :
    SimplBoth (list_subequiv ig (<[j:=x1]> l1) l2)
      (bif decide (j ∈ ig) then list_subequiv ig l1 l2 else list_subequiv (j :: ig) l1 l2 ∧ l2[j]? = some x1) :=
  simpl_both_intro (list_subequiv_insert_aux l1 l2 j x1 ig h.can_solve_proof)
/-- simpl_instances.v:474: `simpl_both_sym (list_subequiv ig) …`; `| 5`. -/
@[li_instance] instance (priority := 1001 - 5) simpl_insert_subequiv_sym {A : Type} (l1 l2 : List A) (j : Nat) (x1 : A)
    (ig : List Nat) [CanSolve (j < l1.length)] :
    SimplBoth (list_subequiv ig l2 (<[j:=x1]> l1))
      (bif decide (j ∈ ig) then list_subequiv ig l1 l2 else list_subequiv (j :: ig) l1 l2 ∧ l2[j]? = some x1) :=
  simpl_both_sym (list_subequiv ig) (simpl_insert_subequiv l1 l2 j x1 ig)

/-- simpl_instances.v:478; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_ig_nil_subequiv {A : Type} (l1 l2 : List A) :
    SimplBoth (list_subequiv [] l1 l2) (l1 = l2) :=
  simpl_both_intro ⟨fun hs => List.ext_getElem? fun i => (hs i).2 (List.not_mem_nil),
    fun h => h ▸ fun _ => ⟨rfl, fun _ => rfl⟩⟩

/-- simpl_instances.v:485; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_nil_subequiv {A : Type} (l : List A) (ig : List Nat) :
    SimplBoth (list_subequiv ig [] l) (l = []) :=
  simpl_both_intro ⟨fun hs => List.length_eq_zero_iff.mp (hs 0).1.symm,
    fun h => h ▸ fun _ => ⟨rfl, fun _ => rfl⟩⟩
/-- simpl_instances.v:488; `| 5`. -/
@[li_instance] instance (priority := 1001 - 5) simpl_nil_subequiv_sym {A : Type} (l : List A) (ig : List Nat) :
    SimplBoth (list_subequiv ig l []) (l = []) := simpl_both_sym (list_subequiv ig) (simpl_nil_subequiv l ig)

/-- Proof tooling (not an item): upstream's `list_subequiv_app_r` (base.v:588), a lemma only this proof uses. -/
private theorem list_subequiv_app_r_aux {A : Type} (l1 l2 l3 : List A) (ig : List Nat) :
    list_subequiv ig (l1 ++ l3) (l2 ++ l3) ↔ list_subequiv ig l1 l2 := by
  constructor <;> intro hs i <;> obtain ⟨hlen, hlk⟩ := hs i <;> simp only [List.length_append] at hlen ⊢
  · refine ⟨by omega, fun hi => ?_⟩
    have := hlk hi
    rw [List.getElem?_append, List.getElem?_append] at this
    by_cases h1 : i < l1.length
    · rw [ite_eq_left h1, ite_eq_left (by omega)] at this; exact this
    · rw [List.getElem?_eq_none_iff.mpr (by omega), List.getElem?_eq_none_iff.mpr (by omega)]
  · refine ⟨by omega, fun hi => ?_⟩
    have := hlk hi
    rw [List.getElem?_append, List.getElem?_append]
    by_cases h1 : i < l1.length
    · rw [ite_eq_left h1, ite_eq_left (by omega)]; exact this
    · rw [ite_eq_right h1, ite_eq_right (by omega), hlen]

/-- simpl_instances.v:492; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_app_r_subequiv {A : Type} (l1 l2 suffix : List A) (ig : List Nat) :
    SimplBoth (list_subequiv ig (l1 ++ suffix) (l2 ++ suffix)) (list_subequiv ig l1 l2) :=
  simpl_both_intro (list_subequiv_app_r_aux l1 l2 suffix ig)
/-- simpl_instances.v:496; `| 5`. -/
@[li_instance] instance (priority := 1001 - 5) simpl_app_r_subequiv_sym {A : Type} (l1 l2 suffix : List A) (ig : List Nat) :
    SimplBoth (list_subequiv ig (l2 ++ suffix) (l1 ++ suffix)) (list_subequiv ig l1 l2) :=
  simpl_both_sym (list_subequiv ig) (simpl_app_r_subequiv l1 l2 suffix ig)

/-- simpl_instances.v:504 ("the other direction requires `Inj`, which we cannot prove if `f` goes into a type");
cost 1. -/
@[li_instance] instance (priority := 1001 - 1) simpl_fmap_fmap_subequiv_Unsafe {A : Type} {B : Type} (l1 l2 : List A)
    (ig : List Nat) (f : A → B) [AssumeInj Eq Eq f] :
    SimplAndUnsafe (list_subequiv ig (l1.map f) (l2.map f)) (list_subequiv ig l1 l2) :=
  simpl_and_unsafe_intro fun hs i => by
    obtain ⟨hlen, hlk⟩ := hs i
    refine ⟨by simp [hlen], fun hi => ?_⟩
    rw [List.getElem?_map, List.getElem?_map, hlk hi]

/-- simpl_instances.v:510 ("the other direction might not hold if `ig` contains indices out of bounds"); cost 1. -/
@[li_instance] instance (priority := 1001 - 1) simpl_subequiv_ex {A : Type} (l1 l2 : List A) (ig : List Nat) [IsEx l2] :
    SimplAndUnsafe (list_subequiv ig l1 l2)
      (List.foldr (fun (i : Nat) (f : List A → Prop) => fun l' => (∃ x, f (<[i:=x]> l') : Prop)) (fun l' => l2 = l') ig l1) :=
  simpl_and_unsafe_intro (by
    induction ig generalizing l1 with
    | nil => rintro rfl _; exact ⟨rfl, fun _ => rfl⟩
    | cons j ig ih =>
      rintro ⟨x, hx⟩ i
      obtain ⟨hlen, hlk⟩ := ih (l1.set j x) hx i
      rw [List.length_set] at hlen
      refine ⟨hlen, fun hi => ?_⟩
      have hij : i ≠ j := fun h => hi (h ▸ List.mem_cons_self)
      rw [← hlk (fun h => hi (List.mem_cons_of_mem _ h)), List.getElem?_set_ne (Ne.symm hij)])

/-- simpl_instances.v:523; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_fmap_nil {A : Type} {B : Type} (l : List A) (f : A → B) :
    SimplBoth (l.map f = []) (l = []) := simpl_both_intro List.map_eq_nil_iff
/-- simpl_instances.v:526; `| 5`. -/
@[li_instance] instance (priority := 1001 - 5) simpl_fmap_nil_sym {A : Type} {B : Type} (l : List A) (f : A → B) :
    SimplBoth ([] = l.map f) (l = []) := simpl_both_sym Eq (simpl_fmap_nil l f)
/-- simpl_instances.v:529; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_fmap_cons_and {A : Type} {B : Type} (x : B) (l : List A) (l2 : List B)
    (f : A → B) : SimplAnd (l.map f = x :: l2) (∃ x' l2', l = x' :: l2' ∧ f x' = x ∧ l2'.map f = l2) :=
  simpl_and_intro List.map_eq_cons_iff
/-- simpl_instances.v:532; `| 5`. -/
@[li_instance] instance (priority := 1001 - 5) simpl_fmap_cons_and_sym {A : Type} {B : Type} (x : B) (l : List A) (l2 : List B)
    (f : A → B) : SimplAnd (x :: l2 = l.map f) (∃ x' l2', l = x' :: l2' ∧ f x' = x ∧ l2'.map f = l2) :=
  simpl_and_impl_sym Eq (simpl_fmap_cons_and x l l2 f)
/-- simpl_instances.v:535; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_fmap_cons_impl {A : Type} {B : Type} (x : B) (l : List A) (l2 : List B)
    (f : A → B) : SimplImpl (l.map f = x :: l2) (∃ x' l2', l = x' :: l2' ∧ f x' = x ∧ l2'.map f = l2) :=
  simpl_impl_intro List.map_eq_cons_iff
/-- simpl_instances.v:538; `| 5`. -/
@[li_instance] instance (priority := 1001 - 5) simpl_fmap_cons_impl_sym {A : Type} {B : Type} (x : B) (l : List A) (l2 : List B)
    (f : A → B) : SimplImpl (x :: l2 = l.map f) (∃ x' l2', l = x' :: l2' ∧ f x' = x ∧ l2'.map f = l2) :=
  simpl_and_impl_sym Eq (simpl_fmap_cons_impl x l l2 f)

/-- simpl_instances.v:542; cost 1. -/
@[li_instance] instance (priority := 1001 - 1) simpl_fmap_app_and {A : Type} {B : Type} (l l1 l2 : List A) (f : A → B)
    [AssumeInj Eq Eq f] : SimplAndUnsafe (l.map f = l1.map f ++ l2.map f) (l = l1 ++ l2) :=
  simpl_and_unsafe_intro fun h => by rw [h, List.map_append]
/-- simpl_instances.v:547; `| 5`. -/
@[li_instance] instance (priority := 1001 - 5) simpl_fmap_app_and_sym {A : Type} {B : Type} (l l1 l2 : List A) (f : A → B)
    [AssumeInj Eq Eq f] : SimplAndUnsafe (l1.map f ++ l2.map f = l.map f) (l = l1 ++ l2) :=
  simpl_and_impl_sym Eq (simpl_fmap_app_and l l1 l2 f)

/-- simpl_instances.v:551; cost 1. -/
@[li_instance] instance (priority := 1001 - 1) simpl_fmap_assume_inj_Unsafe {A : Type} {B : Type} (l1 l2 : List A) (f : A → B)
    [AssumeInj Eq Eq f] : SimplAndUnsafe (l1.map f = l2.map f) (l1 = l2) :=
  simpl_and_unsafe_intro fun h => by rw [h]

/-- simpl_instances.v:555; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_replicate_app_and {A : Type} (l1 l2 : List A) (x : A) (n : Nat) :
    SimplAnd (replicate n x = l1 ++ l2)
      (∃ n', l1 = replicate n' x ∧ l2 = replicate (n - n') x ∧ n' ≤ n) :=
  simpl_and_intro ⟨fun hr => by
      have hn : n = l1.length + l2.length := by
        have := congrArg List.length hr
        simpa using this
      have h1 : l1 = replicate l1.length x := List.eq_replicate_iff.mpr ⟨rfl, fun y hy =>
        (List.eq_replicate_iff.mp hr.symm).2 y (List.mem_append_left _ hy)⟩
      have h2 : l2 = replicate l2.length x := List.eq_replicate_iff.mpr ⟨rfl, fun y hy =>
        (List.eq_replicate_iff.mp hr.symm).2 y (List.mem_append_right _ hy)⟩
      exact ⟨l1.length, h1, by rw [hn, Nat.add_sub_cancel_left]; exact h2, by omega⟩,
    fun ⟨n', h1, h2, hle⟩ => by
      subst h1; subst h2
      show List.replicate n x = List.replicate n' x ++ List.replicate (n - n') x
      rw [List.replicate_append_replicate, Nat.add_sub_cancel' hle]⟩
/-- simpl_instances.v:568; `| 5`. -/
@[li_instance] instance (priority := 1001 - 5) simpl_replicate_app_and_sym {A : Type} (l1 l2 : List A) (x : A) (n : Nat) :
    SimplAnd (l1 ++ l2 = replicate n x)
      (∃ n', l1 = replicate n' x ∧ l2 = replicate (n - n') x ∧ n' ≤ n) :=
  simpl_and_impl_sym Eq (simpl_replicate_app_and l1 l2 x n)

/-- simpl_instances.v:572; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_replicate_eq_nil {A : Type} (x : A) (n : Nat) :
    SimplBoth (replicate n x = []) (n = 0) := simpl_both_intro (List.replicate_eq_nil_iff x)
/-- simpl_instances.v:575; `| 5`. -/
@[li_instance] instance (priority := 1001 - 5) simpl_replicate_eq_nil_sym {A : Type} (x : A) (n : Nat) :
    SimplBoth ([] = replicate n x) (n = 0) := simpl_both_sym Eq (simpl_replicate_eq_nil x n)

/-- simpl_instances.v:579; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_replicate_cons {A : Type} (l : List A) (x x' : A) (n : Nat) :
    SimplBoth (replicate n x = x' :: l) (n > 0 ∧ x' = x ∧ l = replicate (n - 1) x) :=
  simpl_both_intro (by cases n <;> simp [List.replicate_succ, eq_comm])
/-- simpl_instances.v:582; `| 5`. -/
@[li_instance] instance (priority := 1001 - 5) simpl_replicate_cons_sym {A : Type} (l : List A) (x x' : A) (n : Nat) :
    SimplBoth (x' :: l = replicate n x) (n > 0 ∧ x' = x ∧ l = replicate (n - 1) x) :=
  simpl_both_sym Eq (simpl_replicate_cons l x x' n)

/-- simpl_instances.v:586; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_replicate_lookup {A : Type} (x x' : A) (n m : Nat) :
    SimplBoth ((replicate n x)[m]? = some x') (x' = x ∧ m < n) :=
  simpl_both_intro (by
    show (List.replicate n x)[m]? = some x' ↔ _
    rw [List.getElem?_replicate]
    by_cases h : m < n <;> simp [h, eq_comm])
/-- simpl_instances.v:589; `| 5`. -/
@[li_instance] instance (priority := 1001 - 5) simpl_replicate_lookup_sym {A : Type} (x x' : A) (n m : Nat) :
    SimplBoth (some x' = (replicate n x)[m]?) (x' = x ∧ m < n) := simpl_both_sym Eq (simpl_replicate_lookup x x' n m)

/-- simpl_instances.v:593; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_replicate_eq {A : Type} (x : A) (n n' : Nat) :
    SimplBoth (replicate n x = replicate n' x) (n = n') :=
  simpl_both_intro (by show List.replicate n x = List.replicate n' x ↔ _; simp [List.replicate_inj])

/-- simpl_instances.v:601; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_replicate_elem_of {A : Type} (x x' : A) (n : Nat) :
    SimplBoth (x' ∈ replicate n x) (x' = x ∧ n ≠ 0) :=
  simpl_both_intro (by show x' ∈ List.replicate n x ↔ _; rw [List.mem_replicate, and_comm])

/-- simpl_instances.v:605 (`filter P l` ↦ `l.filter (fun x => decide (P x))`); cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_filter_nil {A : Type} (P : A → Prop) [∀ x, Decidable (P x)] (l : List A) :
    SimplBoth (l.filter (fun x => decide (P x)) = []) (∀ x, x ∈ l → ¬ P x) :=
  simpl_both_intro (by simp [List.filter_eq_nil_iff])
/-- simpl_instances.v:608; `| 5`. -/
@[li_instance] instance (priority := 1001 - 5) simpl_filter_nil_sym {A : Type} (P : A → Prop) [∀ x, Decidable (P x)] (l : List A) :
    SimplBoth ([] = l.filter (fun x => decide (P x))) (∀ x, x ∈ l → ¬ P x) :=
  simpl_both_sym Eq (simpl_filter_nil P l)

/-- simpl_instances.v:612; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_app_r_id {A : Type} (l1 l2 : List A) : SimplBoth (l2 = l1 ++ l2) (l1 = []) :=
  simpl_both_intro (by simp)
/-- simpl_instances.v:620; `| 5`. -/
@[li_instance] instance (priority := 1001 - 5) simpl_app_r_id_sym {A : Type} (l1 l2 : List A) : SimplBoth (l1 ++ l2 = l2) (l1 = []) :=
  simpl_both_sym Eq (simpl_app_r_id l1 l2)
/-- simpl_instances.v:624; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_app_l_id {A : Type} (l1 l2 : List A) : SimplBoth (l1 = l1 ++ l2) (l2 = []) :=
  simpl_both_intro (by simp)
/-- simpl_instances.v:632; `| 5`. -/
@[li_instance] instance (priority := 1001 - 5) simpl_app_l_id_sym {A : Type} (l1 l2 : List A) : SimplBoth (l1 ++ l2 = l1) (l2 = []) :=
  simpl_both_sym Eq (simpl_app_l_id l1 l2)

/-- simpl_instances.v:637 ("make something more general"); upstream's `x :: l1 ++ l2` is `x :: (l1 ++ l2)` — Coq's `::`
and `++` share level 60 and associate to the right, where Lean's `::` binds tighter than `++` (the dictionary's
precedence hazards); cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_cons_app_eq {A : Type} (l1 l2 l3 : List A) (x : A) :
    SimplBoth (x :: (l1 ++ l2) = l3 ++ l2) (x :: l1 = l3) :=
  simpl_both_intro ⟨fun h => @List.append_cancel_right A (x :: l1) l2 l3 h, fun h => by subst h; rfl⟩
/-- simpl_instances.v:640; `| 5` (parenthesised as upstream parses, as above). -/
@[li_instance] instance (priority := 1001 - 5) simpl_cons_app_eq_sym {A : Type} (l1 l2 l3 : List A) (x : A) :
    SimplBoth (l3 ++ l2 = x :: (l1 ++ l2)) (x :: l1 = l3) := simpl_both_sym Eq (simpl_cons_app_eq l1 l2 l3 x)

/-- simpl_instances.v:644; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_lookup_app {A : Type} (l1 l2 : List A) (i : Nat) (x : A) :
    SimplBoth ((l1 ++ l2)[i]? = some x)
      (bif decide (i < l1.length) then l1[i]? = some x else l2[i - l1.length]? = some x) :=
  simpl_both_intro (by by_cases h : i < l1.length <;> simp [List.getElem?_append, h])
/-- simpl_instances.v:652; `| 5`. -/
@[li_instance] instance (priority := 1001 - 5) simpl_lookup_app_sym {A : Type} (l1 l2 : List A) (i : Nat) (x : A) :
    SimplBoth (some x = (l1 ++ l2)[i]?)
      (bif decide (i < l1.length) then l1[i]? = some x else l2[i - l1.length]? = some x) :=
  simpl_both_sym Eq (simpl_lookup_app l1 l2 i x)

/-- simpl_instances.v:656; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_rev_nil {A : Type} (l : List A) : SimplBoth (l.reverse = []) (l = []) :=
  simpl_both_intro List.reverse_eq_nil_iff
/-- simpl_instances.v:663; `| 5`. -/
@[li_instance] instance (priority := 1001 - 5) simpl_rev_nil_sym {A : Type} (l : List A) : SimplBoth ([] = l.reverse) (l = []) :=
  simpl_both_sym Eq (simpl_rev_nil l)

/-- simpl_instances.v:667; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_lookup_drop {A : Type} (l : List A) (n i : Nat) (x : A) :
    SimplBoth ((l.drop n)[i]? = some x) (l[n + i]? = some x) := simpl_both_intro (by rw [List.getElem?_drop])
/-- simpl_instances.v:670; `| 5`. -/
@[li_instance] instance (priority := 1001 - 5) simpl_lookup_drop_sym {A : Type} (l : List A) (n i : Nat) (x : A) :
    SimplBoth (some x = (l.drop n)[i]?) (l[n + i]? = some x) := simpl_both_sym Eq (simpl_lookup_drop l n i x)

/-- simpl_instances.v:674; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_fmap_lookup {A : Type} {B : Type} (l : List A) (i : Nat) (f : A → B) (x : B) :
    SimplBoth ((l.map f)[i]? = some x) (∃ y : A, x = f y ∧ l[i]? = some y) :=
  simpl_both_intro (by
    rw [List.getElem?_map, Option.map_eq_some_iff]
    constructor
    · rintro ⟨y, h1, h2⟩; exact ⟨y, h2.symm, h1⟩
    · rintro ⟨y, h1, h2⟩; exact ⟨y, h2, h1.symm⟩)
/-- simpl_instances.v:681; `| 5`. -/
@[li_instance] instance (priority := 1001 - 5) simpl_fmap_lookup_sym {A : Type} {B : Type} (l : List A) (i : Nat) (f : A → B)
    (x : B) : SimplBoth (some x = (l.map f)[i]?) (∃ y : A, x = f y ∧ l[i]? = some y) :=
  simpl_both_sym Eq (simpl_fmap_lookup l i f x)

/-- simpl_instances.v:684; cost 1. -/
@[li_instance] instance (priority := 1001 - 1) simpl_lookup_insert_eq {A : Type} (l : List A) (i j : Nat) (x x' : A)
    [h : CanSolve (i = j)] : SimplBoth ((<[i:=x']> l)[j]? = some x) (x = x' ∧ j < l.length) :=
  simpl_both_intro (by
    have hij := h.can_solve_proof; subst hij
    show (l.set i x')[i]? = some x ↔ _
    by_cases hi : i < l.length
    · rw [List.getElem?_set_self hi]; simp [hi, eq_comm]
    · rw [List.getElem?_eq_none_iff.mpr (by simpa using hi)]; simp [hi])
/-- simpl_instances.v:690; `| 5`. -/
@[li_instance] instance (priority := 1001 - 5) simpl_lookup_insert_eq_sym {A : Type} (l : List A) (i j : Nat) (x x' : A)
    [CanSolve (i = j)] : SimplBoth (some x = (<[i:=x']> l)[j]?) (x = x' ∧ j < l.length) :=
  simpl_both_sym Eq (simpl_lookup_insert_eq l i j x x')
/-- simpl_instances.v:693; cost 1. -/
@[li_instance] instance (priority := 1001 - 1) simpl_lookup_insert_neq {A : Type} (l : List A) (i j : Nat) (x x' : A)
    [h : CanSolve (i ≠ j)] : SimplBoth ((<[i:=x']> l)[j]? = some x) (l[j]? = some x) :=
  simpl_both_intro (by show (l.set i x')[j]? = some x ↔ _; rw [List.getElem?_set_ne h.can_solve_proof])
/-- simpl_instances.v:699; `| 5`. -/
@[li_instance] instance (priority := 1001 - 5) simpl_lookup_insert_neq_sym {A : Type} (l : List A) (i j : Nat) (x x' : A)
    [CanSolve (i ≠ j)] : SimplBoth (some x = (<[i:=x']> l)[j]?) (l[j]? = some x) :=
  simpl_both_sym Eq (simpl_lookup_insert_neq l i j x x')

/-- simpl_instances.v:703 (`l !!! i` ↦ `l[i]!`); `| 30`. -/
@[li_instance] instance (priority := 1001 - 30) simpl_and_lookup_ex {A : Type} (l : List A) (i : Nat) (v : A) [IsEx v]
    [Inhabited A] : SimplAnd (l[i]? = some v) (i < l.length ∧ v = l[i]!) :=
  simpl_and_intro ⟨fun h => by
      obtain ⟨hi, hv⟩ := List.getElem?_eq_some_iff.mp h
      exact ⟨hi, by rw [getElem!_pos l i hi, hv]⟩,
    fun ⟨hi, hv⟩ => by rw [hv, getElem!_pos l i hi]; exact List.getElem?_eq_getElem hi⟩
/-- simpl_instances.v:710; `| 30`. -/
@[li_instance] instance (priority := 1001 - 30) simpl_and_lookup_ex_sym {A : Type} (l : List A) (i : Nat) (v : A) [IsEx v]
    [Inhabited A] : SimplAnd (some v = l[i]?) (i < l.length ∧ v = l[i]!) :=
  simpl_and_impl_sym Eq (simpl_and_lookup_ex l i v)

/-- simpl_instances.v:714; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_and_lookup_lookup_total {A : Type} (l : List A) (i : Nat) [Inhabited A] :
    SimplBoth (l[i]? = some l[i]!) (i < l.length) :=
  simpl_both_intro ⟨fun h => (List.getElem?_eq_some_iff.mp h).1,
    fun hi => by rw [getElem!_pos l i hi]; exact List.getElem?_eq_getElem hi⟩
/-- simpl_instances.v:717; `| 5`. -/
@[li_instance] instance (priority := 1001 - 5) simpl_and_lookup_lookup_total_sym {A : Type} (l : List A) (i : Nat) [Inhabited A] :
    SimplBoth (some l[i]! = l[i]?) (i < l.length) := simpl_both_sym Eq (simpl_and_lookup_lookup_total l i)

/-- simpl_instances.v:721 ("the `false` is important here: we learn, but do not remove the lookup"); `| 100`. -/
@[li_instance] instance (priority := 1001 - 100) simpl_learn_insert_some_len_impl {A : Type} (l : List A) (i : Nat) (x : A) :
    SimplImplUnsafe false (l[i]? = some x) (i < l.length) :=
  simpl_impl_unsafe_intro fun h => (List.getElem?_eq_some_iff.mp h).1

/-- simpl_instances.v:727; `| 100`. -/
@[li_instance] instance (priority := 1001 - 100) simpl_is_Some_unfold {A : Type} (o : Option A) :
    SimplBoth (is_Some o) (∃ x, o = some x) := simpl_both_intro Iff.rfl

/-- simpl_instances.v:731; `| 1`. The `x` its `TCFastDone` premise determines is not fixed by the head (Coq's `fast_done`
instantiates it from the context): `TCFastDone`'s argument is a `semiOutParam`. -/
@[li_instance] instance (priority := 1001 - 1) simpl_Some {A : Type} (o : Option A) (x x' : A) [h : TCFastDone (o = some x)] :
    SimplBoth (o = some x') (x = x') :=
  simpl_both_intro (by have ho := h.tc_fast_done; subst ho; simp)
/-- simpl_instances.v:734; `| 5` (the premise as `simpl_Some`'s). -/
@[li_instance] instance (priority := 1001 - 5) simpl_Some_sym {A : Type} (o : Option A) (x x' : A) [TCFastDone (o = some x)] :
    SimplBoth (some x' = o) (x = x') := simpl_both_sym Eq (simpl_Some o x x')

/-- simpl_instances.v:738; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_both_fmap_Some (A : Type) (B : Type) (f : A → B) (o : Option A) (x : B) :
    SimplBoth (f <$> o = some x) (∃ x', o = some x' ∧ x = f x') :=
  simpl_both_intro (by
    show Option.map f o = some x ↔ _
    rw [Option.map_eq_some_iff]
    constructor
    · rintro ⟨y, h1, h2⟩; exact ⟨y, h1, h2.symm⟩
    · rintro ⟨y, h1, h2⟩; exact ⟨y, h1, h2.symm⟩)
/-- simpl_instances.v:741; `| 5`. -/
@[li_instance] instance (priority := 1001 - 5) simpl_both_fmap_Some_sym (A : Type) (B : Type) (f : A → B) (o : Option A) (x : B) :
    SimplBoth (some x = f <$> o) (∃ x', o = some x' ∧ x = f x') := simpl_both_sym Eq (simpl_both_fmap_Some A B f o x)

/-- simpl_instances.v:745; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_both_option_fmap_None {A : Type} {B : Type} (f : A → B) (x : Option A) :
    SimplBoth (f <$> x = none) (x = none) :=
  simpl_both_intro (by show Option.map f x = none ↔ _; exact Option.map_eq_none_iff)
/-- simpl_instances.v:748; `| 5`. -/
@[li_instance] instance (priority := 1001 - 5) simpl_both_option_fmap_None_sym {A : Type} {B : Type} (f : A → B) (x : Option A) :
    SimplBoth (none = f <$> x) (x = none) := simpl_both_sym Eq (simpl_both_option_fmap_None f x)
/-- simpl_instances.v:751; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_both_option_fmap_neq_None {A : Type} {B : Type} (f : A → B) (x : Option A) :
    SimplBoth (f <$> x ≠ none) (x ≠ none) :=
  simpl_both_intro (by show Option.map f x ≠ none ↔ _; exact not_congr Option.map_eq_none_iff)
/-- simpl_instances.v:755 ("should this be SimplBoth?"); cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_impl_option_neq_None {A : Type} (x : Option A) :
    SimplImpl (x ≠ none) (∃ y, x = some y) := simpl_impl_intro (by cases x <;> simp)

/-- Proof tooling (not an item): stdpp's `rotate_nat_add` in natural arithmetic. -/
private theorem rotate_nat_add_eq (b o len : Nat) : rotate_nat_add b o len = (b + o) % len := by
  unfold rotate_nat_add RefinedC.Caesium.Z.modulo
  rw [Int.fmod_eq_emod, ite_eq_left (Or.inl (Int.natCast_nonneg len)), Int.add_zero, ← Int.natCast_add,
    ← Int.natCast_emod, Int.toNat_natCast]

/-- Proof tooling (not an item): stdpp's `lookup_rotate_r_Some` over Lean core's `rotateLeft`, a lemma only this proof
uses. -/
private theorem lookup_rotateLeft_Some {A : Type} (b : Nat) (l : List A) (i : Nat) (x : A) :
    (l.rotateLeft b)[i]? = some x ↔ l[(b + i) % l.length]? = some x ∧ i < l.length := by
  unfold List.rotateLeft
  simp only []
  split
  · rename_i hle
    rcases l with _ | ⟨a, _ | ⟨c, l⟩⟩
    · simp
    · show ([a])[i]? = some x ↔ ([a])[(b + i) % [a].length]? = some x ∧ i < [a].length
      simp only [List.length_singleton, Nat.mod_one]
      cases i <;> simp
    · simp at hle
  · rename_i hgt
    have hpos : 0 < l.length := by omega
    have hk : b % l.length < l.length := Nat.mod_lt _ hpos
    rw [List.getElem?_append]
    simp only [List.length_drop, List.getElem?_drop, List.getElem?_take]
    by_cases h1 : i < l.length - b % l.length
    · rw [ite_eq_left h1]
      have : (b + i) % l.length = b % l.length + i := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (a := i) (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [this]
      exact ⟨fun h => ⟨h, by omega⟩, fun h => h.1⟩
    · rw [ite_eq_right h1]
      by_cases h2 : i < l.length
      · rw [ite_eq_left (by omega)]
        have : (b + i) % l.length = i - (l.length - b % l.length) := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (a := i) h2, Nat.mod_eq_sub_mod (by omega),
            Nat.mod_eq_of_lt (by omega)]
          omega
        rw [this]
        exact ⟨fun h => ⟨h, h2⟩, fun h => h.1⟩
      · rw [ite_eq_right (by omega)]
        exact ⟨fun h => by simp at h, fun h => absurd h.2 h2⟩

/-- simpl_instances.v:759 (`rotate b l` ↦ `List.rotateLeft l b`); cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_both_rotate_lookup_Some (A : Type) (b : Nat) (l : List A) (i : Nat) (x : A) :
    SimplBoth ((l.rotateLeft b)[i]? = some x) (l[rotate_nat_add b i l.length]? = some x ∧ i < l.length) :=
  simpl_both_intro (by rw [rotate_nat_add_eq]; exact lookup_rotateLeft_Some b l i x)
/-- simpl_instances.v:763; `| 5`. -/
@[li_instance] instance (priority := 1001 - 5) simpl_both_rotate_lookup_Some_sym (A : Type) (b : Nat) (l : List A) (i : Nat)
    (x : A) : SimplBoth (some x = (l.rotateLeft b)[i]?) (l[rotate_nat_add b i l.length]? = some x ∧ i < l.length) :=
  simpl_both_sym Eq (simpl_both_rotate_lookup_Some A b l i x)

/-- simpl_instances.v:770 ("unsafe because the other direction does not hold if base ≥ len"); cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_rotate_nat_add_0_Unsafe (base offset len : Nat) :
    SimplAndUnsafe (base = rotate_nat_add base offset len) (base < len ∧ offset = 0) :=
  simpl_and_unsafe_intro fun ⟨hlt, ho⟩ => by
    subst ho; rw [rotate_nat_add_eq, Nat.add_zero, Nat.mod_eq_of_lt hlt]

/-- simpl_instances.v:774 (`(… + 1) `rem` len` in `Z` over the naturals' integers); cost 1. -/
@[li_instance] instance (priority := 1001 - 1) simpl_rotate_nat_add_next_Unsafe (base offset1 offset2 len : Nat)
    [CanSolve (0 < len)] :
    SimplAndUnsafe (Z.rem ((rotate_nat_add base offset1 len : Int) + 1) (len : Int) =
      (rotate_nat_add base offset2 len : Int)) (offset2 = offset1 + 1) :=
  simpl_and_unsafe_intro fun ho => by
    subst ho
    rw [rotate_nat_add_eq, rotate_nat_add_eq]
    unfold RefinedC.Caesium.Z.rem
    have h1 : ((base + offset1) % len : Nat) + (1 : Int) = (((base + offset1) % len + 1 : Nat) : Int) := by
      rw [Int.natCast_add]; rfl
    rw [h1, Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _), ← Int.natCast_emod, Int.ofNat_inj]
    rw [← Nat.add_assoc, Nat.add_mod (base + offset1) 1 len, Nat.add_mod ((base + offset1) % len) 1 len, Nat.mod_mod]

/-! ## The hint externs as tactic instances -/

open Lean Meta Elab Tactic in
/-- simpl_instances.v:15: `Hint Extern 2 (SimplExist (_ * _) _) => (notypeclasses refine (simpl_exist_prod _ _ _)) :
typeclass_instances` ("we only want syntactic products"): the registration (`li_hint_extern`, `base.lean`) and the
tactic, `notypeclasses refine` of the lemma. -/
@[li_hint_extern 2 (SimplExist (_ × _) _) : typeclass_instances, li_extern_single_success]
def simpl_exist_prod_hint : TacticM Unit := do
  discard <| liNotypeclassesRefine (← mkConstWithFreshMVarLevels ``simpl_exist_prod)

open Lean Meta Elab Tactic in
/-- simpl_instances.v:24: `Hint Extern 2 (SimplExist (_ = _) _) => (notypeclasses refine (simpl_exist_eq _ _ _))` ("we
only want syntactic equalities"). -/
@[li_hint_extern 2 (SimplExist (_ = _) _) : typeclass_instances, li_extern_single_success]
def simpl_exist_eq_hint : TacticM Unit := do
  discard <| liNotypeclassesRefine (← mkConstWithFreshMVarLevels ``simpl_exist_eq)

open Lean Meta Elab Tactic in
/-- simpl_instances.v:30: `Hint Extern 2 (SimplExist Type _) => (notypeclasses refine (simpl_exist_type _ _); shelve)`:
the pattern's `Type` at any universe (Coq's `Type` is a universe hole), the lemma's type argument the goal the refine
leaves, shelved ("necessary to make TC search succeed"). -/
@[li_hint_extern 2 (SimplExist (Type _) _) : typeclass_instances, li_extern_single_success]
def simpl_exist_type_hint : TacticM Unit := do
  discard <| liNotypeclassesRefine (← mkConstWithFreshMVarLevels ``simpl_exist_type)
  liShelve

end RefinedC.Lithium
