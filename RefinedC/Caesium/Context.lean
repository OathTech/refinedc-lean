import RefinedC.Caesium.lang

/-! OURS, not a transcription: the project's own
context-closure notions over upstream's relations of `lang.v` — `fill` (Iris's `ectxi_language.fill` over `lang_ectx`),
`CStep` (Iris's `prim_step` at the port's language, no observations or forks), `Stuck` and `NotStuck` (Iris's `stuck` and
`not_stuck`) — restated Iris-free over `RefinedC.Caesium.lang`, with their lemmas. A dependency definition: the activation boundary (`RefinedC.Adequacy.Boundary`,
Iris-free by design) and the Iris language instance (`RefinedC.Iris.Language`'s agreement lemmas, `Lifting`'s proof, the
adequacy conclusion `¬ Stuck`) both use them, so they sit in the package below both. Moving the file here makes none of
its declarations an upstream transcription; the record is `RefinedC/Caesium/CORRESPONDENCE.md`'s entry for this module.

The operational interface of the Iris language instance. These are steps of the unchanged
relational port; executable hooks do not occur in this interface. -/

namespace RefinedC.Caesium

def fill (K : List lang_ectx) (e : runtime_expr) : runtime_expr :=
  K.foldl (fun e Ki => lang_fill_item Ki e) e

def CStep (e : runtime_expr) (σ : state) (e' : runtime_expr) (σ' : state) : Prop :=
  ∃ (K : List lang_ectx) (e0 e1 : runtime_expr),
    e = fill K e0 ∧ e' = fill K e1 ∧ runtime_step e0 σ [] e1 σ' []

def Stuck (e : runtime_expr) (σ : state) : Prop :=
  to_val e = none ∧ ¬ ∃ e' σ', CStep e σ e' σ'

theorem fill_nil (e : runtime_expr) : fill [] e = e := rfl

theorem fill_append (K L : List lang_ectx) (e : runtime_expr) :
    fill (K ++ L) e = fill L (fill K e) := by
  exact List.foldl_append

theorem fill_item_nonvalue (Ki : lang_ectx) (e : runtime_expr) :
    to_val (lang_fill_item Ki e) = none := by
  cases Ki with
  | ExprCtx E => cases E <;> rfl
  | StmtCtx E rf => rfl

theorem fill_nonvalue (K : List lang_ectx) (e : runtime_expr)
    (h : to_val e = none) : to_val (fill K e) = none := by
  induction K generalizing e with
  | nil => exact h
  | cons Ki K ih => exact ih _ (fill_item_nonvalue Ki e)

theorem runtime_step_empty {e e' : runtime_expr} {σ σ' : state}
    {obs : List Empty} {forks : List runtime_expr}
    (h : runtime_step e σ obs e' σ' forks) : obs = [] ∧ forks = [] := by
  cases h with
  | ExprStep _ _ _ _ _ _ h => cases h <;> exact ⟨rfl, rfl⟩
  | StmtStep _ _ _ _ _ _ _ h => cases h <;> exact ⟨rfl, rfl⟩
  | AllocFailedStep => exact ⟨rfl, rfl⟩

theorem CStep.head {e e' : runtime_expr} {σ σ' : state}
    (h : runtime_step e σ [] e' σ' []) : CStep e σ e' σ' :=
  ⟨[], e, e', rfl, rfl, h⟩

theorem CStep.context {e e' : runtime_expr} {σ σ' : state}
    (h : CStep e σ e' σ') (L : List lang_ectx) :
    CStep (fill L e) σ (fill L e') σ' := by
  obtain ⟨K, e0, e1, rfl, rfl, h⟩ := h
  exact ⟨K ++ L, e0, e1, (fill_append K L e0).symm,
    (fill_append K L e1).symm, h⟩

theorem CStep.nonvalue {e e' : runtime_expr} {σ σ' : state}
    (h : CStep e σ e' σ') : to_val e = none := by
  obtain ⟨K, e0, e1, rfl, _, h⟩ := h
  exact fill_nonvalue K e0 (val_stuck _ _ _ _ _ _ h)

/-- A head redex cannot simultaneously contain a reducible proper subexpression. -/
theorem head_fill_nil {e e' e0 : runtime_expr} {σ σ' : state} (K : List lang_ectx)
    (head : runtime_step e σ [] e' σ' []) (eq : e = fill K e0)
    (nv : to_val e0 = none) : K = [] := by
  rcases List.eq_nil_or_concat K with h | ⟨L, Ki, rfl⟩
  · exact h
  · have hs : runtime_step (lang_fill_item Ki (fill L e0)) σ [] e' σ' [] := by
      have hs' : runtime_step (fill (L.concat Ki) e0) σ [] e' σ' [] := eq ▸ head
      simpa [List.concat_eq_append, fill_append, fill] using hs'
    obtain ⟨v, hv⟩ := expr_ctx_step_val Ki (fill L e0) σ [] e' σ' [] hs
    rw [fill_nonvalue L e0 nv] at hv
    cases hv

theorem CStep.of_head {e e' e1 : runtime_expr} {σ σ' σ1 : state}
    (head : runtime_step e σ [] e1 σ1 []) (step : CStep e σ e' σ') :
    runtime_step e σ [] e' σ' [] := by
  obtain ⟨K, e0, e2, he, he', hs⟩ := step
  have hk := head_fill_nil K head he (val_stuck _ _ _ _ _ _ hs)
  subst K
  simpa [fill] using he ▸ he' ▸ hs

theorem CStep.in_context {e e' : runtime_expr} {σ σ' : state} (Ki : lang_ectx)
    (nv : to_val e = none) (step : CStep (lang_fill_item Ki e) σ e' σ') :
    ∃ e1, e' = lang_fill_item Ki e1 ∧ CStep e σ e1 σ' := by
  obtain ⟨K, e0, e2, he, he', hs⟩ := step
  rcases List.eq_nil_or_concat K with hk | ⟨L, Kj, hk⟩
  · subst K
    have hroot : runtime_step (lang_fill_item Ki e) σ [] e' σ' [] := by
      simpa [fill] using he ▸ he' ▸ hs
    obtain ⟨v, hv⟩ := expr_ctx_step_val Ki e σ [] e' σ' [] hroot
    rw [nv] at hv
    cases hv
  · subst K
    have heq : lang_fill_item Ki e = lang_fill_item Kj (fill L e0) := by
      simpa [List.concat_eq_append, fill_append, fill] using he
    have hij := fill_item_no_val_inj Ki Kj e (fill L e0) nv
      (fill_nonvalue L e0 (val_stuck _ _ _ _ _ _ hs)) heq
    subst Kj
    have hi := fill_item_inj Ki heq
    refine ⟨fill L e2, ?_, L, e0, e2, hi, rfl, hs⟩
    simpa [List.concat_eq_append, fill_append, fill] using he'

theorem step_not_bad {e e' : runtime_expr} {σ σ' : state}
    (h : CStep e σ e' σ') : ¬ Stuck e σ :=
  fun bad => bad.2 ⟨e', σ', h⟩

theorem value_not_bad (v : val) (σ : state) : ¬ Stuck (of_val v) σ := by
  intro h
  cases h.1

theorem allocFailed_context_step (K : List lang_ectx) (σ : state) :
    CStep (fill K AllocFailed) σ (fill K AllocFailed) σ :=
  ⟨K, AllocFailed, AllocFailed, rfl, rfl, AllocFailedStep σ⟩

theorem allocFailed_not_bad (K : List lang_ectx) (σ : state) :
    ¬ Stuck (fill K AllocFailed) σ :=
  step_not_bad (allocFailed_context_step K σ)

theorem goto_not_bad (rf : runtime_function) (σ : state) (b : label) (s : stmt)
    (h : rf.rf_fn.f_code !! b = some s) :
    ¬ Stuck (to_rtstmt rf (Goto b)) σ :=
  step_not_bad (CStep.head (StmtStep _ _ _ _ _ _ _ (GotoS rf σ b s h)))

theorem nested_skip_not_bad (v : val) (σ : state) :
    ¬ Stuck (fill [ExprCtx SkipECtx, ExprCtx SkipECtx]
      (to_rtexpr (SkipE (Val v)))) σ :=
  step_not_bad ((CStep.head (ExprStep _ _ _ _ _ _ (SkipES v σ))).context _)

private theorem item_ne_stuck (Ki : lang_ectx) (e : runtime_expr) :
    lang_fill_item Ki e ≠ Expr RTStuckE := by
  cases Ki with
  | ExprCtx E => cases E <;> simp [lang_fill_item, expr_fill_item]
  | StmtCtx E rf => simp [lang_fill_item]

private theorem fill_eq_stuck (K : List lang_ectx) (e : runtime_expr)
    (h : fill K e = Expr RTStuckE) : K = [] ∧ e = Expr RTStuckE := by
  induction K generalizing e with
  | nil => exact ⟨rfl, h⟩
  | cons Ki K ih =>
    have hi := ih (lang_fill_item Ki e) h
    exact False.elim (item_ne_stuck Ki e hi.2)

private theorem runtime_source_ne_stuck {e e' : runtime_expr} {σ σ' : state}
    (h : runtime_step e σ [] e' σ' []) : e ≠ Expr RTStuckE := by
  cases h with
  | ExprStep _ _ _ _ _ _ h => cases h <;> simp [to_rtexpr]
  | StmtStep => simp [to_rtstmt]
  | AllocFailedStep => simp

theorem stuck_bad (σ : state) : Stuck (Expr RTStuckE) σ := by
  refine ⟨rfl, ?_⟩
  rintro ⟨e', σ', K, e0, e1, h, _, hs⟩
  exact runtime_source_ne_stuck hs (fill_eq_stuck K e0 h.symm).2

theorem Stuck.item {e : runtime_expr} {σ : state} (bad : Stuck e σ) (Ki : lang_ectx) :
    Stuck (lang_fill_item Ki e) σ := by
  refine ⟨fill_item_nonvalue Ki e, ?_⟩
  rintro ⟨e', σ', hs⟩
  obtain ⟨e1, _, h⟩ := hs.in_context Ki bad.1
  exact bad.2 ⟨e1, σ', h⟩

theorem Stuck.context {e : runtime_expr} {σ : state} (bad : Stuck e σ)
    (K : List lang_ectx) : Stuck (fill K e) σ := by
  induction K generalizing e with
  | nil => exact bad
  | cons Ki K ih => exact ih (bad.item Ki)

/-- The standard not-stuck shape; agreement with the Iris language instance is
`RefinedC.Iris.notStuck_iff`. -/
def NotStuck (e : runtime_expr) (σ : state) : Prop :=
  (∃ v, to_val e = some v) ∨ ∃ e' σ', CStep e σ e' σ'

theorem notStuck_iff_not_bad (e : runtime_expr) (σ : state) :
    NotStuck e σ ↔ ¬ Stuck e σ := by
  classical
  unfold NotStuck Stuck
  cases h : to_val e <;> simp

end RefinedC.Caesium
