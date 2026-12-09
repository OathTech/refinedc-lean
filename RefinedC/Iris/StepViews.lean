import RefinedC.Caesium.lang

/-!
FOLLOWED: RefinedC 2e89846b, caesium/lifting.v:82–86, inversion of
runtime_step in wp_c_lift_step_fupd (BSD). These are inversion lemmas for
the existing clone constructors, not an alternative operational relation.
-/

namespace RefinedC.Iris
open RefinedC.Caesium

theorem runtime_expr_step_iff (e : expr) (σ : state) (obs : List Empty)
    (e' : runtime_expr) (σ' : state) (forks : List runtime_expr) :
    runtime_step (to_rtexpr e) σ obs e' σ' forks ↔ expr_step e σ obs e' σ' forks := by
  constructor
  · intro h
    generalize he : to_rtexpr e = re at h
    cases h with
    | ExprStep e0 _ _ _ _ _ hs =>
      have h := to_rtexpr_inj he
      subst e0
      exact hs
    | StmtStep => cases e <;> simp [to_rtexpr, to_rtstmt] at he
    | AllocFailedStep => cases e <;> simp [to_rtexpr] at he
  · exact ExprStep _ _ _ _ _ _

theorem runtime_stmt_step_iff (s : stmt) (rf : runtime_function) (σ : state) (obs : List Empty)
    (e' : runtime_expr) (σ' : state) (forks : List runtime_expr) :
    runtime_step (to_rtstmt rf s) σ obs e' σ' forks ↔ stmt_step s rf σ obs e' σ' forks := by
  constructor
  · intro h
    generalize he : to_rtstmt rf s = re at h
    cases h with
    | ExprStep e _ _ _ _ _ => cases e <;> simp [to_rtexpr, to_rtstmt] at he
    | StmtStep s0 rf0 _ _ _ _ _ hs =>
      obtain ⟨h1, h2⟩ := to_rtstmt_inj.inj2 _ _ _ _ he
      subst rf0; subst s0
      exact hs
    | AllocFailedStep => simp [to_rtstmt] at he
  · exact StmtStep _ _ _ _ _ _ _

end RefinedC.Iris
