import RefinedC.Iris.ControlLifting
import RefinedC.Iris.StmtRules

/-!
FOLLOWED: RefinedC 2e89846b, caesium/lifting.v:817–882,1164–1169,1261–1304 (BSD).
Conditional and assertion rules retain source bounds and update premises;
statement names use the repository statement-prefix policy.
-/

namespace RefinedC.Iris
open RefinedC.Caesium _root_.Iris Iris.BI Iris.ProofMode Iris.ProgramLogic
variable {GF : BundledGFunctors} [RefinedCG GF]

def wp_if_precond (l : loc) : IProp GF :=
  match l.1 with
  | ProvNull => iprop(⌜l = NULL_loc⌝)
  | ProvAlloc _ => loc_in_bounds l 0
  | ProvFnPtr => iprop(True)

theorem wp_if_precond_null : ⊢ wp_if_precond (GF := GF) NULL_loc := pure_intro rfl

theorem wp_if_precond_alloc (l : loc) :
    loc_in_bounds l 0 ⊢ wp_if_precond (GF := GF) l := by
  iintro H
  ihave %⟨id, hp⟩ := loc_in_bounds_has_alloc_id $$ H
  simp only [wp_if_precond, hp]
  iexact H

theorem wp_if_precond_heap_loc_eq (l : loc) (σ : state) :
    ⊢@{IProp GF} wp_if_precond l -∗ state_ctx σ -∗
      ⌜heap_loc_eq l NULL_loc σ.st_heap = some (decide (l = NULL_loc))⌝ := by
  unfold wp_if_precond
  cases hp : l.1 with
  | ProvNull =>
    iintro %he _
    subst l
    ipureintro
    simpa using heap_loc_eq_NULL_NULL σ.st_heap
  | ProvAlloc id =>
    iintro H Hσ
    ihave %hb := loc_in_bounds_to_heap_loc_in_bounds $$ H Hσ
    ipureintro
    have hn : l ≠ NULL_loc := fun h => by rw [h] at hp; cases hp
    simpa only [hn, decide_false] using heap_loc_eq_alloc_NULL l σ.st_heap hb
  | ProvFnPtr =>
    iintro _ _
    ipureintro
    have hn : l ≠ NULL_loc := fun h => by rw [h] at hp; cases hp
    simpa only [hn, decide_false] using heap_loc_eq_fnptr_NULL l σ.st_heap hp

private theorem cast_ptr_bool (l : loc) (v : val) (σ : state)
    (hv : val_to_loc v = some l)
    (he : heap_loc_eq l NULL_loc σ.st_heap = some (decide (l = NULL_loc))) :
    cast_to_bool PtrOp v σ.st_heap = some (decide (l ≠ NULL_loc)) := by
  simp only [cast_to_bool, hv]
  change (heap_loc_eq l NULL_loc σ.st_heap >>= fun b => some (!b)) = _
  rw [he]
  simp

theorem wp_if_int (Φ : val → IProp GF) (it : int_type) (v : val) (e1 e2 : expr) (n : Int) (hv : val_to_Z v it = some n) :
    (if n ≠ 0 then WP (to_rtexpr e1) {{ Φ }} else WP (to_rtexpr e2) {{ Φ }}) ⊢
      WP (to_rtexpr (IfE (IntOp it) (Val v) e1 e2)) {{ Φ }} := by
  iintro H
  iapply wp_lift_expr_step ⊤ _ Φ (by simp only [to_rtexpr, to_val])
  iintro %σ Hσ
  have hc : cast_to_bool (IntOp it) v σ.st_heap = some (decide (n ≠ 0)) := by
    simp only [cast_to_bool, hv]
    rfl
  imodintro
  isplit
  · ipureintro; exact ⟨[], _, σ, [], IfES v (IntOp it) e1 e2 (decide (n ≠ 0)) σ hc⟩
  iintro !> %obs %e' %σ' %forks %hs _
  cases hs with
  | IfES _ _ _ _ b' _ hb =>
    have heq : b' = decide (n ≠ 0) := Option.some.inj (hb.symm.trans hc)
    subst b'
    imodintro
    isplit; exact pure_intro rfl
    iframe Hσ
    by_cases hn : n = 0
    · simp [hn, coerce_rtexpr]
      iexact H
    · simp [hn, coerce_rtexpr]
      iexact H

theorem wp_if_bool (Φ : val → IProp GF) (v : val) (e1 e2 : expr) (b : Bool) (hv : val_to_bool v = some b) :
    (if b then WP (to_rtexpr e1) {{ Φ }} else WP (to_rtexpr e2) {{ Φ }}) ⊢
      WP (to_rtexpr (IfE BoolOp (Val v) e1 e2)) {{ Φ }} := by
  iintro H
  iapply wp_lift_expr_step ⊤ _ Φ (by simp only [to_rtexpr, to_val])
  iintro %σ Hσ
  have hc : cast_to_bool BoolOp v σ.st_heap = some b := hv
  imodintro
  isplit
  · ipureintro; exact ⟨[], _, σ, [], IfES v BoolOp e1 e2 (b) σ hc⟩
  iintro !> %obs %e' %σ' %forks %hs _
  cases hs with
  | IfES _ _ _ _ b' _ hb =>
    have heq : b' = b := Option.some.inj (hb.symm.trans hc)
    subst b'
    imodintro
    isplit; exact pure_intro rfl
    iframe Hσ
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true, coerce_rtexpr]
    all_goals iexact H

theorem wp_if_ptr (Φ : val → IProp GF) (v : val) (e1 e2 : expr) (l : loc) (hv : val_to_loc v = some l) :
    wp_if_precond l ⊢ (if l ≠ NULL_loc then WP (to_rtexpr e1) {{ Φ }} else WP (to_rtexpr e2) {{ Φ }}) -∗
      WP (to_rtexpr (IfE PtrOp (Val v) e1 e2)) {{ Φ }} := by
  iintro Hp H
  iapply wp_lift_expr_step ⊤ _ Φ (by simp only [to_rtexpr, to_val])
  iintro %σ Hσ
  ihave %he := wp_if_precond_heap_loc_eq $$ Hp Hσ
  have hc := cast_ptr_bool l v σ hv he
  imodintro
  isplit
  · ipureintro; exact ⟨[], _, σ, [], IfES v PtrOp e1 e2 (decide (l ≠ NULL_loc)) σ hc⟩
  iintro !> %obs %e' %σ' %forks %hs _
  cases hs with
  | IfES _ _ _ _ b' _ hb =>
    have heq : b' = decide (l ≠ NULL_loc) := Option.some.inj (hb.symm.trans hc)
    subst b'
    imodintro
    isplit; exact pure_intro rfl
    iframe Hσ
    by_cases hn : l = NULL_loc
    · simp [hn, coerce_rtexpr]
      iexact H
    · simp [hn, coerce_rtexpr]
      iexact H

theorem stmt_if_ptr (Q : gmap label stmt) (Ψ : val → IProp GF) (v : val)
    (s1 s2 : stmt) (l : loc) (join : Option label) (hv : val_to_loc v = some l) :
    wp_if_precond l ⊢
      (if l ≠ NULL_loc then stmt_wp ⊤ Q Ψ s1 else stmt_wp ⊤ Q Ψ s2) -∗
      stmt_wp ⊤ Q Ψ (IfS PtrOp join (Val v) s1 s2) := by
  unfold stmt_wp
  iintro Hp H %Φ %rf %hQ Hret
  iapply wp_lift_stmt_step
  iintro %σ Hσ
  ihave %he := wp_if_precond_heap_loc_eq $$ Hp Hσ
  have hc := cast_ptr_bool l v σ hv he
  imodintro
  isplit
  · ipureintro; exact ⟨[], _, σ, [], IfSS PtrOp join v s1 s2 rf σ _ hc⟩
  iintro !> %obs %e' %σ' %forks %hs _
  cases hs with
  | IfSS _ _ _ _ _ _ _ b hb =>
    have heq : b = decide (l ≠ NULL_loc) := Option.some.inj (hb.symm.trans hc)
    subst b
    imodintro
    isplit; exact pure_intro rfl
    iframe Hσ
    by_cases hn : l = NULL_loc
    · simp [hn]
      iapply H $$ %Φ %rf %hQ Hret
    · simp [hn]
      iapply H $$ %Φ %rf %hQ Hret

theorem stmt_assert_bool (Q : gmap label stmt) (Ψ : val → IProp GF) (v : val)
    (s : stmt) (b : Bool) (hv : val_to_bool v = some b) (hb : b = true) :
    stmt_wp ⊤ Q Ψ s ⊢ stmt_wp ⊤ Q Ψ (Assert BoolOp (Val v) s) := by
  subst b
  simpa only [Assert, Bool.true_eq, ite_true] using stmt_if_bool Q Ψ v s StuckS true none hv

theorem stmt_assert_int (Q : gmap label stmt) (Ψ : val → IProp GF) (it : int_type)
    (v : val) (s : stmt) (n : Int) (hv : val_to_Z v it = some n) (hn : n ≠ 0) :
    stmt_wp ⊤ Q Ψ s ⊢ stmt_wp ⊤ Q Ψ (Assert (IntOp it) (Val v) s) := by
  simpa only [Assert, ite_eq_left hn] using stmt_if_int Q Ψ it none v s StuckS n hv

theorem stmt_assert_ptr (Q : gmap label stmt) (Ψ : val → IProp GF) (v : val)
    (s : stmt) (l : loc) (hv : val_to_loc v = some l) (hl : l ≠ NULL_loc) :
    wp_if_precond l ⊢ stmt_wp ⊤ Q Ψ s -∗ stmt_wp ⊤ Q Ψ (Assert PtrOp (Val v) s) := by
  simpa only [Assert, ite_eq_left hl] using stmt_if_ptr Q Ψ v s StuckS l none hv

theorem stmt_annot (n : Nat) {A : Type} (a : A) (Q : gmap label stmt)
    (Ψ : val → IProp GF) (s : stmt) :
    (|={⊤}[∅]▷=>^[n] stmt_wp ⊤ Q Ψ s) ⊢ stmt_wp ⊤ Q Ψ (AnnotStmt n a s) := by
  induction n with
  | zero => exact .rfl
  | succ n ih =>
    rw [annot_stmt_S]
    exact (step_fupd_mono ih).trans (stmt_skip Q Ψ (AnnotStmt n a s))

end RefinedC.Iris
