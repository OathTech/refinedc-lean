import RefinedC.Lithium.base
import RefinedC.Lithium.pure_definitions
import RefinedC.Lithium.proof_state -- the `class_apply` counterpart of the hint externs' tactics

/-!
FOLLOWED: RefinedC 2e89846b, lithium/normalize.v (BSD, docs/licenses/RefinedC-BSD.txt): the Gallina of the one Coq file in the
file's order: the three `tac_normalize_goal*` lemmas the normalization tactics refine
with, the rewrite set `lithium_rewrite` (registered in `base.lean`, populated here by `hint_rewrite … [using tac] : lithium_rewrite`, one
command per `Hint Rewrite` line with its `using` tactic — the entries' order and dischargers a table the `autorewrite`
counterpart reads —, each entry the Lean counterpart of its lemma by the dictionary, a `<-` entry the counterpart's
symmetric form), the typeclass
normalization (`NormalizeWalk`, `Normalize` with their hint modes as `outParam`s, the three instances at upstream's
priorities, the eleven lemmas of the file's `Hint Extern n … => class_apply …` registrations as `li_hint_extern` registrations
whose tactic is `liClassApply`), and
the Ltac (`normalize_goal`, `normalize_goal_and`, `normalize_goal_impl`, `normalize_autorewrite`).
The dictionary: `length` ↦ `List.length`, `take`/`drop`/`rotate`/`replicate`/`rev`/`<[i:=x]>`/
`!!` as `simpl_instances.lean`'s, `f <$> l` ↦ `l.map f`, `S i` ↦ `i + 1`, `(n - 0)%nat` ↦ `n - 0`, `[x] ++ l` as written.
-/

universe u v

namespace RefinedC.Lithium
open RefinedC.Caesium

/-! ## General normalization infrastructure (normalize.v:7–23) -/

/-- normalize.v:8. -/
theorem tac_normalize_goal (P1 P2 : Prop) : P2 = P1 → P1 → P2 := fun h => h ▸ id
/-- normalize.v:11. -/
theorem tac_normalize_goal_and (P1 P2 T : Prop) : P2 = P1 → P1 ∧ T → P2 ∧ T := fun h => h ▸ id
/-- normalize.v:14. -/
theorem tac_normalize_goal_impl (P1 P2 T : Prop) : P2 = P1 → (P1 → T) → (P2 → T) := fun h => h ▸ id

open Lean Elab Meta Tactic in
/-- normalize.v:30: `normalize_autorewrite := autorewrite with lithium_rewrite; exact: eq_refl` — the typing automation's
`normalize_hook` (automation.v:18). The `autorewrite`: the set's entries as rewrite rules
left to right to a fixpoint — the host's `Meta.simp` over the `lithium_rewrite` simp set (`base.lean`; the entries in
this module and the typing's `automation/normalize.v`), with no simproc and no lemma of the host's own —, an entry's
side conditions by its own `using` tactic from the `hint_rewrite` table: `can_solve` (the solver hook) for the
conditional entries, `fast_done` (the port's, `solvers.lean`) for `bool_decide_eq_true_2`/`false_2` (`can_solve` for these two
would be a stronger discharger than upstream's) —, each attempt on a saved state restored
when it fails; then `exact: eq_refl` (`liExactEqRefl`: the goal `P = ?P'` of `normalize_goal`, its right side assigned
the rewritten left). -/
def normalize_autorewrite : TacticM Unit := focus <| withMainContext do
  -- `autorewrite with lithium_rewrite`: the `autorewrite` counterpart (`liAutorewrite`, `autorewriteTactic` of
  -- `RefinedC/Tactics/Rewriting.lean`), then the port's `exact: eq_refl`
  liAutorewrite `lithium_rewrite
  liExactEqRefl

open Lean Elab Meta Tactic in
scoped elab (name := normalize_autorewrite_tactic) "normalize_autorewrite" : tactic => withoutRecover normalize_autorewrite

open Lean Elab Meta Tactic in
/-- normalize.v:19: `normalize_goal := notypeclasses refine (tac_normalize_goal _ _ _ _); [normalize_hook|]`. -/
def normalize_goal : TacticM Unit := focus <| withMainContext do
  let [gh, grest] ← liNotypeclassesRefine (← mkConstWithFreshMVarLevels ``tac_normalize_goal) (holes := some 4) | throwError "normalize_goal: two goals expected"
  setGoals [gh]; normalize_hook
  setGoals ((← getUnsolvedGoals) ++ [grest])

open Lean Elab Meta Tactic in
/-- normalize.v:21: `normalize_goal_and := notypeclasses refine (tac_normalize_goal_and _ _ _ _ _); [normalize_hook|]`. -/
def normalize_goal_and : TacticM Unit := focus <| withMainContext do
  let [gh, grest] ← liNotypeclassesRefine (← mkConstWithFreshMVarLevels ``tac_normalize_goal_and) (holes := some 5) | throwError "normalize_goal_and: two goals expected"
  setGoals [gh]; normalize_hook
  setGoals ((← getUnsolvedGoals) ++ [grest])

open Lean Elab Meta Tactic in
/-- normalize.v:23: `normalize_goal_impl := notypeclasses refine (tac_normalize_goal_impl _ _ _ _ _); [normalize_hook|]`. -/
def normalize_goal_impl : TacticM Unit := focus <| withMainContext do
  let [gh, grest] ← liNotypeclassesRefine (← mkConstWithFreshMVarLevels ``tac_normalize_goal_impl) (holes := some 5) | throwError "normalize_goal_impl: two goals expected"
  setGoals [gh]; normalize_hook
  setGoals ((← getUnsolvedGoals) ++ [grest])

open Lean Elab Tactic in
scoped elab (name := normalize_goal_tactic) "normalize_goal" : tactic => withoutRecover normalize_goal
open Lean Elab Tactic in
scoped elab (name := normalize_goal_and_tactic) "normalize_goal_and" : tactic => withoutRecover normalize_goal_and
open Lean Elab Tactic in
scoped elab (name := normalize_goal_impl_tactic) "normalize_goal_impl" : tactic => withoutRecover normalize_goal_impl

/-! ## First version of normalization based on `autorewrite` (normalize.v:26–58): the rewrite set `lithium_rewrite`,
registered in `base.lean`. The `using can_solve`/`using fast_done` side-condition tactics of the conditional entries are
the solver's. -/

/-- Proof tooling (not items): the symmetric forms of the core lemmas whose `Hint Rewrite <-` entries rewrite right to
left, and the two counterparts core states differently. -/
theorem fmap_take_sym {A : Type u} {B : Type v} (f : A → B) (n : Nat) (l : List A) :
    (l.map f).take n = (l.take n).map f := (List.map_take ..).symm
theorem fmap_drop_sym {A : Type u} {B : Type v} (f : A → B) (n : Nat) (l : List A) :
    (l.map f).drop n = (l.drop n).map f := (List.map_drop ..).symm
theorem list_fmap_insert_sym {A : Type u} {B : Type v} (f : A → B) (l : List A) (i : Nat) (x : A) :
    (l.map f).set i (f x) = (l.set i x).map f := (List.map_set ..).symm
theorem Nat_add_assoc_sym (n m p : Nat) : n + (m + p) = n + m + p := (Nat.add_assoc ..).symm
theorem Nat_mul_sub_distr_r_sym (n m p : Nat) : n * p - m * p = (n - m) * p := (Nat.sub_mul ..).symm
theorem length_rotate {A : Type u} (n : Nat) (l : List A) : (l.rotateLeft n).length = l.length := by
  unfold List.rotateLeft
  simp only []
  split
  · rfl
  · simp only [List.length_append, List.length_drop, List.length_take]
    have := Nat.mod_lt n (by omega : 0 < l.length)
    omega
theorem Z2Nat_inj_sub (n m : Int) (h : 0 ≤ m) : (n - m).toNat = n.toNat - m.toNat := by omega
/-- stdpp's `drop_app_ge : length l ≤ n → drop n (l ++ k) = drop (n - length l) k`, which core states only in its
`drop_append` form (core's `drop_append_of_le_length` is stdpp's `drop_app_le`, the other side condition). -/
theorem drop_app_ge {A : Type u} (l k : List A) (n : Nat) (h : l.length ≤ n) :
    (l ++ k).drop n = k.drop (n - l.length) := by
  rw [List.drop_append, List.drop_eq_nil_of_le h, List.nil_append]
/-- stdpp's `length_insert : length (<[i:=x]> l) = length l` over the port's insert spelling — `<[i:=x]> l` is
`MapInsert.insert i x l` (`RefinedC/Caesium/base.lean:129`), the normal form `list_insert_fold` (normalize.v:37) folds `List.set`
to. Core's `List.length_set` states it over `List.set`, which the `autorewrite` counterpart's `rewrite` (`kabstract` at
reducible transparency) does not see through the instance, so the entry never met a goal in the set's own normal form
(`permute`'s bounds side conditions under `<[i := _]>`, `tutorial/t07_arrays.c:15–16`). -/
theorem length_insert {A : Type} (l : List A) (i : Nat) (x : A) : (<[i:=x]> l).length = l.length :=
  List.length_set ..

-- normalize.v:33: `Hint Rewrite @drop_0 @take_ge using can_solve`.
hint_rewrite using can_solve List.drop_zero List.take_of_length_le : lithium_rewrite
-- normalize.v:34: `Hint Rewrite @take_app_le @drop_app_ge using can_solve`.
hint_rewrite using can_solve List.take_append_of_le_length drop_app_ge : lithium_rewrite
-- normalize.v:35: the length lemmas (`length_insert` over the insert spelling, above).
hint_rewrite length_insert List.length_append List.length_map length_rotate List.length_replicate List.length_drop List.length_take : lithium_rewrite
-- normalize.v:36: `Hint Rewrite <- @fmap_take @fmap_drop`.
hint_rewrite fmap_take_sym fmap_drop_sym : lithium_rewrite
-- normalize.v:37: `Hint Rewrite @list_insert_fold`.
hint_rewrite list_insert_fold : lithium_rewrite
/-- stdpp's `list_insert_insert_eq : <[i:=x]> (<[i:=y]> l) = <[i:=x]> l` over the port's insert spelling, as `length_insert`
above: core's `List.set_set` states it over `List.set`, which the `autorewrite` counterpart's `rewrite` does not see through the
instance, so the entry never met a goal in the set's normal form
(`examples/quick_sort.c`'s `partition` leaves `(<[lo := y]><[lo := y]>es).Perm es` at its tail, where upstream's
`normalize_and_simpl_goal` collapses the doubled insert). -/
theorem list_insert_insert_eq {A : Type} (l : List A) (i : Nat) (x y : A) : <[i:=x]> (<[i:=y]> l) = <[i:=x]> l :=
  List.set_set y
-- normalize.v:38: `Hint Rewrite @list_insert_insert_eq` (at the insert spelling, above).
hint_rewrite list_insert_insert_eq : lithium_rewrite
-- normalize.v:39: `Hint Rewrite @drop_drop`.
hint_rewrite List.drop_drop : lithium_rewrite
-- normalize.v:40: the replicate lemmas.
hint_rewrite List.tail_replicate List.take_replicate List.drop_replicate : lithium_rewrite
-- normalize.v:41: `Hint Rewrite <- @app_assoc @cons_middle`.
hint_rewrite List.append_assoc List.singleton_append : lithium_rewrite
-- normalize.v:42: `Hint Rewrite @app_nil_r @rev_involutive`.
hint_rewrite List.append_nil List.reverse_reverse : lithium_rewrite
-- normalize.v:43: `Hint Rewrite <- @list_fmap_insert`.
hint_rewrite list_fmap_insert_sym : lithium_rewrite
-- normalize.v:44: `Hint Rewrite Nat.sub_0_r Nat.add_0_r Nat.sub_diag`.
hint_rewrite Nat.sub_zero Nat.add_zero Nat.sub_self : lithium_rewrite
-- normalize.v:45: `Hint Rewrite Nat2Z.id`.
hint_rewrite Int.toNat_natCast : lithium_rewrite
-- normalize.v:46: `Hint Rewrite Z2Nat.inj_mul Z2Nat.inj_sub Z2Nat.id using can_solve`.
hint_rewrite using can_solve Int.toNat_mul Z2Nat_inj_sub Int.toNat_of_nonneg : lithium_rewrite
-- normalize.v:47: `Hint Rewrite Nat.succ_pred_pos using can_solve`.
hint_rewrite using can_solve Nat.succ_pred_eq_of_pos : lithium_rewrite
-- normalize.v:48: `Hint Rewrite Nat.add_assoc Nat.min_id`.
hint_rewrite Nat_add_assoc_sym Nat.min_self : lithium_rewrite
-- normalize.v:49: `Hint Rewrite Z.quot_mul using can_solve`.
hint_rewrite using can_solve Int.mul_tdiv_cancel : lithium_rewrite
-- normalize.v:50: `Hint Rewrite <-Nat.mul_sub_distr_r Z.mul_add_distr_r Z.mul_sub_distr_r`.
hint_rewrite Nat_mul_sub_distr_r_sym Int.add_mul Int.sub_mul : lithium_rewrite
-- normalize.v:51: `Hint Rewrite @bool_decide_eq_x_x_true @if_bool_decide_eq_branches`.
hint_rewrite bool_decide_eq_x_x_true if_bool_decide_eq_branches : lithium_rewrite
-- normalize.v:52: `Hint Rewrite @bool_decide_eq_true_2 @bool_decide_eq_false_2 using fast_done`.
hint_rewrite using fast_done decide_eq_true decide_eq_false : lithium_rewrite
-- normalize.v:53: `Hint Rewrite bool_to_Z_neq_0_bool_decide bool_to_Z_eq_0_bool_decide`.
hint_rewrite bool_to_Z_neq_0_bool_decide bool_to_Z_eq_0_bool_decide : lithium_rewrite
-- normalize.v:54: `Hint Rewrite keep_factor2_is_power_of_two keep_factor2_min_eq using can_solve`.
hint_rewrite using can_solve keep_factor2_is_power_of_two keep_factor2_min_eq : lithium_rewrite
-- normalize.v:55: `Hint Rewrite keep_factor2_min_1 keep_factor2_twice`.
hint_rewrite keep_factor2_min_1 keep_factor2_twice : lithium_rewrite

/-- normalize.v:56: `Local Definition lookup_insert_gmap A K … := lookup_insert_eq (M := gmap K) (A := A)`, the
`gmap` lookup of an insert over the port's counterpart (`Std.ExtTreeMap K A compare`, whose lawful finite-map instance asks
`Ord`, `TransOrd` and `LawfulEqOrd` of the key). -/
theorem lookup_insert_gmap (A K : Type) [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    (m : Std.ExtTreeMap K A compare) (k : K) (v : A) : (<[k:=v]> m) !! k = some v :=
  Std.ExtTreeMap.getElem?_insert_self
-- normalize.v:58: `Hint Rewrite lookup_insert_gmap`.
hint_rewrite lookup_insert_gmap : lithium_rewrite

/-! ## Second version of normalization based on typeclasses (normalize.v:60–133) -/

/-- normalize.v:61; hint mode `+ - + -` (line 63): `progress` and `b` outputs. -/
class NormalizeWalk {A : Sort u} (progress : outParam Bool) (a : A) (b : outParam A) : Prop where
  normalize_walk : a = b
/-- normalize.v:62; hint mode `+ - + -` (line 64). -/
class Normalize {A : Sort u} (progress : outParam Bool) (a : A) (b : outParam A) : Prop where
  normalize : a = b

/-- normalize.v:66 ("this does not go under binders"); the `Hint Extern 50 (NormalizeWalk _ (?f ?x) _) => class_apply
normalize_walk_app` of line 72 as a registration below: its `(?f ?x)` pattern is a star key here (an application of
two unknowns, matched by higher-order unification as Coq's `class_apply` does). The `TCEq` premise is iris-lean's
`Iris.Std.TCEq` (stdpp's class, `Iris/Std/TC.lean:38`). -/
theorem normalize_walk_app {A : Sort u} {B : Sort v} (f f' : A → B) (x x' : A) (r : B)
    (p1 p2 p3 : Bool) [h1 : NormalizeWalk p1 f f'] [h2 : NormalizeWalk p2 x x'] [Iris.Std.TCEq (p1 || p2) true]
    [h3 : Normalize p3 (f' x') r] :
    NormalizeWalk true (f x) r :=
  ⟨by rw [h1.normalize_walk, h2.normalize_walk, h3.normalize]⟩

/-- normalize.v:73; `| 100`. -/
@[li_instance] instance (priority := 1001 - 100) normalize_walk_end_progress {A : Sort u} (x x' : A) [h : Normalize true x x'] :
    NormalizeWalk true x x' := ⟨h.normalize⟩
/-- normalize.v:76; `| 101`. -/
@[li_instance] instance (priority := 1001 - 101) normalize_walk_end {A : Sort u} (x : A) : NormalizeWalk false x x := ⟨rfl⟩
/-- normalize.v:79; `| 100`. -/
@[li_instance] instance (priority := 1001 - 100) normalize_end {A : Sort u} (x : A) : Normalize false x x := ⟨rfl⟩

/-- normalize.v:82; the `Hint Extern 5 (Normalize _ (length (_ <$> _)) _) => class_apply …` of line 85 as a registration below. -/
theorem normalize_fmap_length {A : Type u} {B : Type v} (f : A → B) (l : List A) (r : Nat) (p : Bool)
    [h : Normalize p l.length r] : Normalize true (l.map f).length r :=
  ⟨by rw [List.length_map, h.normalize]⟩
/-- normalize.v:86; the `Hint Extern 5 (Normalize _ (length (<[_:=_]> _)) _) => class_apply …` of line 89 as a registration below. -/
theorem normalize_insert_length {A : Type} (i : Nat) (x : A) (l : List A) (r : Nat) (p : Bool)
    [h : Normalize p l.length r] : Normalize true (<[i:=x]> l).length r :=
  ⟨by show (l.set i x).length = r; rw [List.length_set, h.normalize]⟩
/-- normalize.v:90; the `Hint Extern 5 (Normalize _ (length (_ ++ _)) _) => class_apply …` of line 94 as a registration below. -/
theorem normalize_app_length {A : Type u} (l1 l2 : List A) (r1 r2 r3 : Nat) (p1 p2 p3 : Bool)
    [h1 : Normalize p1 l1.length r1] [h2 : Normalize p2 l2.length r2] [h3 : Normalize p3 (r1 + r2) r3] :
    Normalize true (l1 ++ l2).length r3 :=
  ⟨by rw [List.length_append, h1.normalize, h2.normalize, h3.normalize]⟩
/-- normalize.v:95; the `Hint Extern 5 (Normalize _ (((_ ++ _) ++ _)) _) => class_apply …` of line 99 as a registration below. -/
theorem normalize_app_assoc {A : Type u} (l1 l2 l3 : List A) (r1 r2 : List A) (p1 p2 : Bool)
    [h1 : Normalize p1 (l2 ++ l3) r1] [h2 : Normalize p2 (l1 ++ r1) r2] : Normalize true ((l1 ++ l2) ++ l3) r2 :=
  ⟨by rw [List.append_assoc, h1.normalize, h2.normalize]⟩
/-- normalize.v:100 ("the hint extern is especially important for this lemma as otherwise tc search loops on goals
of the form `l ++ [_]`"); the `Hint Extern 5 (Normalize _ (_ ++ [_] ++ _) _) => class_apply …` of line 106 as a registration below. Coq's `++` is
right-associative and Lean's left-associative, so upstream's `l1 ++ [x] ++ l2` is `l1 ++ ([x] ++ l2)` here (the
dictionary's precedence hazards). -/
theorem normalize_cons_middle {A : Type u} (x : A) (l1 l2 : List A) (r1 r2 : List A) (p1 p2 : Bool)
    [h1 : Normalize p1 (x :: l2) r1] [h2 : Normalize p2 (l1 ++ r1) r2] : Normalize true (l1 ++ ([x] ++ l2)) r2 :=
  ⟨by rw [List.singleton_append, h1.normalize, h2.normalize]⟩
/-- normalize.v:106; the `Hint Extern 5 (Normalize _ (_ ++ []) _) => class_apply …` of line 110 as a registration below. -/
theorem normalize_app_nil_r {A : Type u} (l : List A) : Normalize true (l ++ []) l := ⟨List.append_nil l⟩
/-- normalize.v:110; the `Hint Extern 5 (Normalize _ (rev (rev _)) _) => class_apply …` of line 114 as a registration below. -/
theorem normalize_rev_involutive {A : Type u} (l : List A) : Normalize true l.reverse.reverse l :=
  ⟨List.reverse_reverse l⟩
/-- normalize.v:114; the `Hint Extern 5 (Normalize _ (_ - 0)%nat _) => class_apply …` of line 118 as a registration below. -/
theorem normalize_minus_n_O (n : Nat) : Normalize true (n - 0) n := ⟨Nat.sub_zero n⟩
/-- normalize.v:118 (`rotate n l` ↦ `List.rotateLeft l n`); the `Hint Extern 5 (Normalize _ (length (rotate _ _)) _)` of
line 122 as a registration below (the `Hint Extern 5 (Normalize _ (length (rotate _ _)) _) => class_apply …`). -/
theorem normalize_rotate_length {A : Type u} (n : Nat) (l : List A) (r : Nat) (p : Bool)
    [h : Normalize p l.length r] : Normalize true (l.rotateLeft n).length r :=
  ⟨by rw [length_rotate, h.normalize]⟩
/-- normalize.v:122; the `Hint Extern 5 (Normalize _ (length (replicate _ _)) _) => class_apply …` of line 126 as a registration below. -/
theorem normalize_replicate_length {A : Type} (n : Nat) (l : A) : Normalize true (replicate n l).length n :=
  ⟨List.length_replicate⟩

/-! ## The hint registrations of the file: the `Hint Mode`s of lines 63 and 64, and the
eleven `Hint Extern n (pattern) => class_apply c : typeclass_instances` (lines 72–126) as `li_hint_extern` registrations
whose tactic is `liClassApply c` — the engine's apply of the lemma, not instances at cost
(an instance unifies where upstream's pattern matches syntactically). -/

open Lean Elab Tactic in
/-- normalize.v:72: `Hint Extern 50 (NormalizeWalk _ (?f ?x) _) => class_apply normalize_walk_app`. -/
@[li_hint_extern 50 (NormalizeWalk _ ((_ : _ → _) _) _) : typeclass_instances, li_extern_single_success]
def normalize_walk_app_hint : TacticM Unit := liClassApply ``normalize_walk_app
open Lean Elab Tactic in
/-- normalize.v:85: `Hint Extern 5 (Normalize _ (length (_ <$> _)) _) => class_apply normalize_fmap_length`. -/
@[li_hint_extern 5 (Normalize _ (List.length (List.map _ _)) _) : typeclass_instances, li_extern_single_success]
def normalize_fmap_length_hint : TacticM Unit := liClassApply ``normalize_fmap_length
open Lean Elab Tactic in
/-- normalize.v:89: `Hint Extern 5 (Normalize _ (length (<[_:=_]> _)) _) => class_apply normalize_insert_length`. -/
@[li_hint_extern 5 (Normalize _ (List.length (<[_:=_]> _)) _) : typeclass_instances, li_extern_single_success]
def normalize_insert_length_hint : TacticM Unit := liClassApply ``normalize_insert_length
open Lean Elab Tactic in
/-- normalize.v:94: `Hint Extern 5 (Normalize _ (length (_ ++ _)) _) => class_apply normalize_app_length`. -/
@[li_hint_extern 5 (Normalize _ (List.length ((_ : List _) ++ _)) _) : typeclass_instances, li_extern_single_success]
def normalize_app_length_hint : TacticM Unit := liClassApply ``normalize_app_length
open Lean Elab Tactic in
/-- normalize.v:99: `Hint Extern 5 (Normalize _ (((_ ++ _) ++ _)) _) => class_apply normalize_app_assoc`. -/
@[li_hint_extern 5 (Normalize _ (((_ : List _) ++ _) ++ _) _) : typeclass_instances, li_extern_single_success]
def normalize_app_assoc_hint : TacticM Unit := liClassApply ``normalize_app_assoc
open Lean Elab Tactic in
/-- normalize.v:106: `Hint Extern 5 (Normalize _ (_ ++ [_] ++ _) _) => class_apply normalize_cons_middle` (Coq's `++`
right-associative: `_ ++ ([_] ++ _)`). -/
@[li_hint_extern 5 (Normalize _ ((_ : List _) ++ ([_] ++ _)) _) : typeclass_instances, li_extern_single_success]
def normalize_cons_middle_hint : TacticM Unit := liClassApply ``normalize_cons_middle
open Lean Elab Tactic in
/-- normalize.v:110: `Hint Extern 5 (Normalize _ (_ ++ []) _) => class_apply normalize_app_nil_r`. -/
@[li_hint_extern 5 (Normalize _ ((_ : List _) ++ []) _) : typeclass_instances, li_extern_single_success]
def normalize_app_nil_r_hint : TacticM Unit := liClassApply ``normalize_app_nil_r
open Lean Elab Tactic in
/-- normalize.v:114: `Hint Extern 5 (Normalize _ (rev (rev _)) _) => class_apply normalize_rev_involutive`. -/
@[li_hint_extern 5 (Normalize _ (List.reverse (List.reverse _)) _) : typeclass_instances, li_extern_single_success]
def normalize_rev_involutive_hint : TacticM Unit := liClassApply ``normalize_rev_involutive
open Lean Elab Tactic in
/-- normalize.v:118: `Hint Extern 5 (Normalize _ (_ - 0)%nat _) => class_apply normalize_minus_n_O`. -/
@[li_hint_extern 5 (Normalize _ ((_ : Nat) - 0) _) : typeclass_instances, li_extern_single_success]
def normalize_minus_n_O_hint : TacticM Unit := liClassApply ``normalize_minus_n_O
open Lean Elab Tactic in
/-- normalize.v:122: `Hint Extern 5 (Normalize _ (length (rotate _ _)) _) => class_apply normalize_rotate_length`
(`rotate n l` ↦ `List.rotateLeft l n`). -/
@[li_hint_extern 5 (Normalize _ (List.length (List.rotateLeft _ _)) _) : typeclass_instances, li_extern_single_success]
def normalize_rotate_length_hint : TacticM Unit := liClassApply ``normalize_rotate_length
open Lean Elab Tactic in
/-- normalize.v:126: `Hint Extern 5 (Normalize _ (length (replicate _ _)) _) => class_apply normalize_replicate_length`. -/
@[li_hint_extern 5 (Normalize _ (List.length (replicate _ _)) _) : typeclass_instances, li_extern_single_success]
def normalize_replicate_length_hint : TacticM Unit := liClassApply ``normalize_replicate_length

/-! ## The hint registrations of the file: the `Hint Mode`s of lines 63 and 64 -/

attribute [li_hint_mode + - + -] NormalizeWalk
attribute [li_hint_mode + - + -] Normalize

end RefinedC.Lithium
