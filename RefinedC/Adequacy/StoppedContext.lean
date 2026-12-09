import RefinedC.Adequacy.Boundary

/-! Projection between isolated port executions and their caller contexts.

COPY: cerberus-caesium@b7c5a1fe3ae148e4f90c036a72b6045a85fde4bf,
CoreCaesium/CoreCaesium/StoppedContext.lean. Only the import, this provenance
comment and the names `Boundary.lean` declares changed; every proof is retained.
Copyright 2026 Oath Technologies. SPDX-License-Identifier: BSD-3-Clause
-/

namespace RefinedC.Iris
open RefinedC.Caesium RefinedC.Adequacy

def noExit : Exit := fun _ _ _ => False

/-- Finite executions of precisely the port's contextual step relation. -/
inductive Steps (c0 : Cfg) : Cfg → Prop
  | refl : Steps c0 c0
  | step {c c' : Cfg} : Steps c0 c →
      CStep c.expr c.store c'.expr c'.store → Steps c0 c'

theorem step_in_context (K : List lang_ectx) {e e' : runtime_expr} {σ σ' : state}
    (hnv : to_val e = none) (h : CStep (fill K e) σ e' σ') :
    ∃ e1, e' = fill K e1 ∧ CStep e σ e1 σ' := by
  induction K generalizing e with
  | nil => exact ⟨e', rfl, h⟩
  | cons Ki K ih =>
    obtain ⟨e1, he1, hs⟩ := ih (fill_item_nonvalue Ki e) h
    obtain ⟨e2, he2, hinner⟩ := hs.in_context Ki hnv
    exact ⟨e2, he1.trans (congrArg (fill K) he2), hinner⟩

/-- A step from an installed statement either retains its outer frame or
performs that frame's actual ReturnS cleanup. Inner returns retain the frame. -/
theorem stmt_step_or_return (rf : runtime_function) (s : rtstmt)
    {σ σ' : state} {e' : runtime_expr} (h : CStep (Stmt rf s) σ e' σ') :
    (∃ s', e' = Stmt rf s') ∨
    ∃ v, Stmt rf s = to_rtstmt rf (stmt.Return (Val v)) ∧ e' = of_val v ∧
      free_blocks σ.st_heap StackAlloc rf.rf_locs σ'.st_heap ∧ σ'.st_fntbl = σ.st_fntbl := by
  obtain ⟨K, e0, e1, he, he', hs⟩ := h
  rcases List.eq_nil_or_concat K with hk | ⟨L, Ki, rfl⟩
  · subst K
    simp only [fill_nil] at he he'
    subst e'
    cases hs with
    | ExprStep e _ _ _ _ _ hs => cases e <;> simp [to_rtexpr] at he
    | StmtStep s0 rf0 _ _ _ _ _ hs =>
      change Stmt rf s = Stmt rf0 _ at he
      have heq := (runtime_expr.Stmt.inj he).1
      subst rf0
      cases hs with
      | ReturnS _ _ _ v hf =>
        exact Or.inr ⟨v, he, by simp only [coerce_rtexpr, to_rtexpr, of_val], hf, rfl⟩
      | AssignS o rf σ s0 v1 v2 l v' ot hv hv2 hat =>
        left; cases o <;> exact ⟨_, rfl⟩
      | IfSS => exact Or.inl ⟨_, rfl⟩
      | SwitchS => exact Or.inl ⟨_, rfl⟩
      | GotoS => exact Or.inl ⟨_, rfl⟩
      | FreeS => exact Or.inl ⟨_, rfl⟩
      | SkipSS => exact Or.inl ⟨_, rfl⟩
      | ExprSS => exact Or.inl ⟨_, rfl⟩
    | AllocFailedStep => contradiction
  · rw [List.concat_eq_append, fill_append] at he he'
    change Stmt rf s = lang_fill_item Ki (fill L e0) at he
    change e' = lang_fill_item Ki (fill L e1) at he'
    cases Ki with
    | ExprCtx E => cases he
    | StmtCtx E rf' =>
      have heq := (runtime_expr.Stmt.inj he).1
      subst rf'
      exact Or.inl ⟨stmt_fill_item E (fill L e1), he'⟩

theorem fill_injective (K : List lang_ectx) : Function.Injective (fill K) := by
  induction K with
  | nil => exact fun _ _ h => h
  | cons Ki K ih =>
    intro e e' h
    exact fill_item_inj Ki (ih h)

/-- Every prefix before the selected return still contains its installed frame.
The projected path starts at this entry, so a subsequent reuse of the frame is
not admitted across the first return. -/
theorem prefix_project (μ : Activation) (s0 : rtstmt) (σ0 : state)
    {c : Cfg}
    (h : Prefix noExit μ ⟨fill μ.caller (Stmt μ.frame s0), σ0⟩ c) :
    ∃ s, c.expr = fill μ.caller (Stmt μ.frame s) ∧
      Steps ⟨Stmt μ.frame s0, σ0⟩ ⟨Stmt μ.frame s, c.store⟩ := by
  induction h with
  | refl => exact ⟨s0, rfl, .refl⟩
  | @step c c' _ hs hboundary ih =>
    obtain ⟨s, he, hpath⟩ := ih
    rw [he] at hs
    obtain ⟨e', he', hinner⟩ := step_in_context μ.caller rfl hs
    rcases stmt_step_or_return μ.frame s hinner with ⟨s', rfl⟩ | ⟨v, hv, hv', hf, ht⟩
    · exact ⟨s', he', hpath.step hinner⟩
    · exact False.elim (hboundary (Or.inl ⟨v, he.trans (congrArg (fill μ.caller) hv),
        he'.trans (congrArg (fill μ.caller) hv'), hf, ht⟩))

/-- Isolated adequacy suffices for any caller, even one that gets stuck after
return. This theorem makes no claim about the continuation after the boundary. -/
theorem safe_until_boundary_of_isolated (μ : Activation) (s0 : rtstmt) (σ0 : state)
    (safe : ∀ c, Steps ⟨Stmt μ.frame s0, σ0⟩ c → ¬ Stuck c.expr c.store) :
    SafeUntilBoundary noExit μ ⟨fill μ.caller (Stmt μ.frame s0), σ0⟩ := by
  intro c hp
  obtain ⟨s, he, hs⟩ := prefix_project μ s0 σ0 hp
  have hns := (notStuck_iff_not_bad _ _).mpr (safe _ hs)
  rcases hns with ⟨v, hv⟩ | ⟨e', σ', hstep⟩
  · cases hv
  · rw [he]
    exact step_not_bad (hstep.context μ.caller)

/-- A boundary reached from this entry is the return of the projected outer
frame, not an inner call's return. The result is a step on the same isolated path. -/
theorem return_project (μ : Activation) (s0 : rtstmt) (σ0 : state)
    {c c' : Cfg} {v : val}
    (hp : Prefix noExit μ ⟨fill μ.caller (Stmt μ.frame s0), σ0⟩ c)
    (hr : Return μ c c' v) :
    Steps ⟨Stmt μ.frame s0, σ0⟩ ⟨of_val v, c'.store⟩ := by
  obtain ⟨s, he, hs⟩ := prefix_project μ s0 σ0 hp
  have hstep := return_is_step μ c c' v hr
  rw [he] at hstep
  obtain ⟨e', he', hi⟩ := step_in_context μ.caller rfl hstep
  have hv : e' = of_val v := fill_injective μ.caller (he'.symm.trans hr.2.1)
  subst e'
  exact hs.step hi

/-- Lifting an isolated path either leaves the selected outer frame installed,
or witnesses precisely its first matching return. A value cannot step further
on the isolated path, so no caller step enters the returned case. -/
theorem stopped_path_lift (μ : Activation) (s0 : rtstmt) (σ0 : state)
    {c : Cfg} (hpath : Steps ⟨Stmt μ.frame s0, σ0⟩ c) :
    (∃ s, c.expr = Stmt μ.frame s ∧
      Prefix noExit μ ⟨fill μ.caller (Stmt μ.frame s0), σ0⟩
        ⟨fill μ.caller c.expr, c.store⟩) ∨
    ∃ cr v, c.expr = of_val v ∧
      Prefix noExit μ ⟨fill μ.caller (Stmt μ.frame s0), σ0⟩ cr ∧
      Return μ cr ⟨fill μ.caller c.expr, c.store⟩ v := by
  induction hpath with
  | refl => exact .inl ⟨s0, rfl, .refl⟩
  | @step c c' _ hs ih =>
    rcases ih with ⟨s, he, hp⟩ | ⟨cr, v, he, _, _⟩
    · have hi : CStep (Stmt μ.frame s) c.store c'.expr c'.store := he ▸ hs
      rcases stmt_step_or_return μ.frame s hi with ⟨s', he'⟩ | ⟨v, hv, hv', hf, ht⟩
      · left
        refine ⟨s', he', hp.step (hs.context μ.caller) ?_⟩
        rintro (⟨v, hr⟩ | hx)
        · have hval := fill_injective μ.caller hr.2.1
          rw [he'] at hval
          cases hval
        · exact hx
      · right
        refine ⟨⟨fill μ.caller c.expr, c.store⟩, v, hv', hp, ?_⟩
        exact ⟨congrArg (fill μ.caller) (he.trans hv), congrArg (fill μ.caller) hv', hf, ht⟩
    · have hnv := hs.nonvalue
      rw [he] at hnv
      cases hnv

theorem return_exists_of_isolated (μ : Activation) (s0 : rtstmt) (σ0 σ' : state) (v : val)
    (hpath : Steps ⟨Stmt μ.frame s0, σ0⟩ ⟨of_val v, σ'⟩) :
    ∃ cr, Prefix noExit μ ⟨fill μ.caller (Stmt μ.frame s0), σ0⟩ cr ∧
      Return μ cr ⟨fill μ.caller (of_val v), σ'⟩ v := by
  rcases stopped_path_lift μ s0 σ0 hpath with ⟨s, he, _⟩ | ⟨cr, v', he, hp, hr⟩
  · cases he
  · have hv : v = v' := by cases he; rfl
    subst v'
    exact ⟨cr, hp, hr⟩

end RefinedC.Iris
