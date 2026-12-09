import RefinedC.Iris.LiftingCore
import RefinedC.Caesium.notation
import RefinedC.Caesium.LeanSupport.LithiumInstances

/-!
FOLLOWED: RefinedC 2e89846b, caesium/lifting.v:39–46 (BSD).
Atomicity is derived from the exact Caesium head steps and value subredexes,
using the candidate evaluation-context language interface.
-/

namespace RefinedC.Iris
open RefinedC.Caesium _root_.Iris Iris.ProgramLogic

private theorem cas_subredexes (ot : op_type) (v1 v2 v3 : val) :
    EctxLanguage.SubredexesAreValues (to_rtexpr (CAS ot (Val v1) (Val v2) (Val v3))) := by
  apply EctxItemLanguage.subredexes_are_values
  intro Ki e he
  cases Ki with
  | StmtCtx E rf => simp only [to_rtexpr, EctxItemLanguage.fillItem, lang_fill_item, reduceCtorEq] at he
  | ExprCtx E =>
    cases E <;> simp_all [EctxItemLanguage.fillItem, lang_fill_item, expr_fill_item, to_rtexpr,
      runtime_expr.Expr.injEq, rtexpr.RTCAS.injEq]
    all_goals
      rcases he with ⟨_, h1, h2, h3⟩
      first | (rw [← h1]; rfl) | (rw [← h2]; rfl) | (rw [← h3]; rfl)

@[li_instance] instance (priority := 1001 - 0) cas_atomic (a : Language.Atomicity) (ot : op_type) (v1 v2 v3 : val) :
    Language.Atomic a (to_rtexpr (CAS ot (Val v1) (Val v2) (Val v3))) := by
  apply Language.stronglyAtomic_atomic
  apply EctxLanguage.Atomic.ofBaseAtomic
  · intro σ obs e' σ' forks hs
    have h := (runtime_expr_step_iff _ _ _ _ _ _).mp hs
    cases h <;> simp [toVal, to_rtexpr, to_val]
  · exact cas_subredexes ot v1 v2 v3

@[li_instance] instance (priority := 1001 - 0) skipe_atomic (a : Language.Atomicity) (v : val) :
    Language.Atomic a (to_rtexpr (SkipE (Val v))) := by
  apply Language.stronglyAtomic_atomic
  apply EctxLanguage.Atomic.ofBaseAtomic
  · intro σ obs e' σ' forks hs
    have h := (runtime_expr_step_iff _ _ _ _ _ _).mp hs
    cases h
    simp [toVal, to_rtexpr, to_val]
  · apply EctxItemLanguage.subredexes_are_values
    intro Ki e he
    cases Ki with
    | StmtCtx E rf => simp only [to_rtexpr, EctxItemLanguage.fillItem, lang_fill_item, reduceCtorEq] at he
    | ExprCtx E =>
      cases E <;> simp_all [EctxItemLanguage.fillItem, lang_fill_item, expr_fill_item, to_rtexpr,
        runtime_expr.Expr.injEq, rtexpr.RTSkipE.injEq]
      cases he
      rfl

@[li_instance] instance (priority := 1001 - 0) deref_atomic (a : Language.Atomicity) (l : loc) (ot : op_type) (mc : Bool) :
    Language.Atomic a (to_rtexpr (Deref ScOrd ot mc (Val (val_of_loc l)))) := by
  apply Language.stronglyAtomic_atomic
  apply EctxLanguage.Atomic.ofBaseAtomic
  · intro σ obs e' σ' forks hs
    have h := (runtime_expr_step_iff _ _ _ _ _ _).mp hs
    cases h
    simp [toVal, to_rtexpr, to_val]
  · apply EctxItemLanguage.subredexes_are_values
    intro Ki e he
    cases Ki with
    | StmtCtx E rf => simp only [to_rtexpr, EctxItemLanguage.fillItem, lang_fill_item, reduceCtorEq] at he
    | ExprCtx E =>
      cases E <;> simp_all [EctxItemLanguage.fillItem, lang_fill_item, expr_fill_item, to_rtexpr,
        runtime_expr.Expr.injEq, rtexpr.RTDeref.injEq]
      cases he.2.2.2
      rfl

@[li_instance] instance (priority := 1001 - 0) use_atomic (a : Language.Atomicity) (l : loc) (ot : op_type) (mc : Bool) :
    Language.Atomic a (to_rtexpr (Use ScOrd ot mc (Val (val_of_loc l)))) :=
  deref_atomic a l ot mc

end RefinedC.Iris
