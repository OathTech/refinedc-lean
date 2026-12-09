import RefinedC.Iris.Lifting
import RefinedC.Caesium.LeanSupport.LithiumInstances

/-!
FOLLOWED: RefinedC 2e89846b, caesium/lifting.v:23–24,52–143 (BSD).
The general runtime-step factor uses the exact port relation. The source
expression/statement disjunction is retained by the two public wrappers.
-/

namespace RefinedC.Iris
open RefinedC.Caesium _root_.Iris Iris.BI Iris.ProofMode Iris.ProgramLogic
variable {GF : BundledGFunctors} [RefinedCG GF]

@[li_instance] instance (priority := 1001 - 0) into_val_val (v : val) : Language.IntoVal (to_rtexpr (Val v)) v :=
  ⟨by change of_val v = _; simp only [to_rtexpr, of_val]⟩

theorem wp_alloc_failed (E : CoPset) (Φ : val → IProp GF) :
    ⊢ WP runtime_expr.AllocFailed @ E {{ Φ }} := by
  iloeb as IH
  iapply wp_runtime_step_fupd E _ Φ rfl
  iintro %σ Hσ
  iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
  iintro HE
  isplit
  · ipureintro
    exact ⟨[], _, σ, [], AllocFailedStep σ⟩
  iintro %obs %e' %σ' %forks %hs _
  generalize he : runtime_expr.AllocFailed = e at hs
  cases hs with
  | ExprStep e _ _ _ _ _ => cases e <;> simp [to_rtexpr] at he
  | StmtStep s _ _ _ _ _ _ => cases s <;> simp [to_rtstmt] at he
  | AllocFailedStep =>
    iintro !> !>
    imod HE
    imodintro
    iframe Hσ IH
    exact pure_intro rfl

theorem wp_runtime_step (E : CoPset) (e : runtime_expr) (Φ : val → IProp GF)
    (hnv : to_val e = none) :
    (∀ σ, state_ctx σ ={E}=∗
      ⌜∃ obs e' σ' forks, runtime_step e σ obs e' σ' forks⌝ ∗
      ▷ ∀ obs e' σ' forks, ⌜runtime_step e σ obs e' σ' forks⌝ -∗
        ⌜heap_state_invariant σ'.st_heap⌝ ={E}=∗
          ⌜forks = []⌝ ∗ state_ctx σ' ∗ WP e' @ E {{ Φ }})
    ⊢ WP e @ E {{ Φ }} := by
  iintro H
  iapply wp_runtime_step_fupd E e Φ hnv
  iintro %σ Hσ
  imod H $$ %σ Hσ with ⟨Hred, H⟩
  iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
  iintro HE
  iframe Hred
  iintro %obs %e' %σ' %forks %hs %hi !> !>
  imod HE
  iapply H $$ %obs %e' %σ' %forks %hs %hi

theorem wp_lift_expr_step (E : CoPset) (e : expr) (Φ : val → IProp GF)
    (hnv : to_val (to_rtexpr e) = none) :
    (∀ σ, state_ctx σ ={E}=∗
      ⌜∃ obs e' σ' forks, expr_step e σ obs e' σ' forks⌝ ∗
      ▷ ∀ obs e' σ' forks, ⌜expr_step e σ obs e' σ' forks⌝ -∗
        ⌜heap_state_invariant σ'.st_heap⌝ ={E}=∗
          ⌜forks = []⌝ ∗ state_ctx σ' ∗ WP e' @ E {{ Φ }})
    ⊢ WP (to_rtexpr e) @ E {{ Φ }} := by
  simpa only [runtime_expr_step_iff] using wp_runtime_step E (to_rtexpr e) Φ hnv

theorem wp_lift_stmt_step (E : CoPset) (s : stmt) (rf : runtime_function) (Φ : val → IProp GF) :
    (∀ σ, state_ctx σ ={E}=∗
      ⌜∃ obs e' σ' forks, stmt_step s rf σ obs e' σ' forks⌝ ∗
      ▷ ∀ obs e' σ' forks, ⌜stmt_step s rf σ obs e' σ' forks⌝ -∗
        ⌜heap_state_invariant σ'.st_heap⌝ ={E}=∗
          ⌜forks = []⌝ ∗ state_ctx σ' ∗ WP e' @ E {{ Φ }})
    ⊢ WP (to_rtstmt rf s) @ E {{ Φ }} := by
  simpa only [runtime_stmt_step_iff] using wp_runtime_step E (to_rtstmt rf s) Φ rfl

theorem wp_c_lift_step_fupd (E : CoPset) (e : runtime_expr)
    (step_rel : state → List Empty → runtime_expr → state → List runtime_expr → Prop)
    (Φ : val → IProp GF)
    (he : (∃ e', e = to_rtexpr e' ∧ step_rel = expr_step e') ∨
      (∃ rf s, e = to_rtstmt rf s ∧ step_rel = stmt_step s rf)) (hnv : to_val e = none) :
    (∀ σ, state_ctx σ ={E,∅}=∗
      ⌜∃ obs e' σ' forks, step_rel σ obs e' σ' forks⌝ ∗
      ∀ obs e' σ' forks, ⌜step_rel σ obs e' σ' forks⌝ -∗
        ⌜heap_state_invariant σ'.st_heap⌝ ={∅}=∗ ▷ |={∅,E}=>
          ⌜forks = []⌝ ∗ state_ctx σ' ∗ WP e' @ E {{ Φ }})
    ⊢ WP e @ E {{ Φ }} := by
  rcases he with ⟨e', rfl, rfl⟩ | ⟨rf, s, rfl, rfl⟩
  · exact wp_lift_expr_step_fupd E e' Φ hnv
  · exact wp_lift_stmt_step_fupd E s rf Φ

theorem wp_c_lift_step (E : CoPset) (e : runtime_expr)
    (step_rel : state → List Empty → runtime_expr → state → List runtime_expr → Prop)
    (Φ : val → IProp GF)
    (he : (∃ e', e = to_rtexpr e' ∧ step_rel = expr_step e') ∨
      (∃ rf s, e = to_rtstmt rf s ∧ step_rel = stmt_step s rf)) (hnv : to_val e = none) :
    (∀ σ, state_ctx σ ={E}=∗
      ⌜∃ obs e' σ' forks, step_rel σ obs e' σ' forks⌝ ∗
      ▷ ∀ obs e' σ' forks, ⌜step_rel σ obs e' σ' forks⌝ -∗
        ⌜heap_state_invariant σ'.st_heap⌝ ={E}=∗
          ⌜forks = []⌝ ∗ state_ctx σ' ∗ WP e' @ E {{ Φ }})
    ⊢ WP e @ E {{ Φ }} := by
  rcases he with ⟨e', rfl, rfl⟩ | ⟨rf, s, rfl, rfl⟩
  · exact wp_lift_expr_step E e' Φ hnv
  · exact wp_lift_stmt_step E s rf Φ

end RefinedC.Iris
