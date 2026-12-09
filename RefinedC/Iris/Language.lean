import RefinedC.Caesium.Context
import Iris.ProgramLogic.EctxiLanguage

/-!
FOLLOWED: RefinedC 2e89846b, theories/caesium/lang.v:714–720.
The mixin's relational laws are the port's existing transcription in
RefinedC.Caesium.lang; this module supplies the split Iris instance and proves agreement
with RefinedC.Caesium.Context. No driver/evaluator operation defines the relation.

DESIGN SOURCE CONSULTED: cerberus-sl spike/T5-rebuild@af06f0c2,
CerberusIris/CerberusIris/Lang.lean. Its driver mirror is not this language;
no definition or proof is copied from that module.
-/

namespace RefinedC.Iris
open RefinedC.Caesium Iris.ProgramLogic

instance instLanguage : EctxItemLanguage runtime_expr lang_ectx state Empty val where
  ofVal := of_val
  toVal := to_val
  toVal_coe := to_of_val
  coe_of_toVal_eq_some := of_to_val _ _
  baseStep c obs c' := runtime_step c.1 c.2 obs c'.1 c'.2.1 c'.2.2
  fillItem := lang_fill_item
  fillItem_inj h := fill_item_inj _ h
  fillItem_val e Ki h := by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨w, hw⟩ := fill_item_val Ki e ⟨v, hv⟩
    exact Option.isSome_iff_exists.mpr ⟨w, hw⟩
  fillItem_no_val_inj Ki Kj h1 h2 h := fill_item_no_val_inj Ki Kj _ _ h1 h2 h
  val_stuck h := RefinedC.Caesium.val_stuck _ _ _ _ _ _ h
  base_ctx_step_val h := by
    obtain ⟨v, hv⟩ := expr_ctx_step_val _ _ _ _ _ _ _ h
    exact Option.isSome_iff_exists.mpr ⟨v, hv⟩

theorem fill_agrees (K : List lang_ectx) (e : runtime_expr) :
    EvContext.fill K e = RefinedC.Caesium.fill K e := rfl

/-- Agreement includes the observations and fork list, not just the expression. -/
theorem primStep_iff (e e' : runtime_expr) (σ σ' : state)
    (obs : List Empty) (forks : List runtime_expr) :
    PrimStep.primStep (e, σ) obs (e', σ', forks) ↔
      obs = [] ∧ forks = [] ∧ CStep e σ e' σ' := by
  constructor
  · intro h
    cases h with
    | @intro e0 e1 K h =>
      have hs : runtime_step e0 σ obs e1 σ' forks := h
      obtain ⟨rfl, rfl⟩ := runtime_step_empty hs
      exact ⟨rfl, rfl, K, e0, e1, rfl, rfl, hs⟩
  · rintro ⟨rfl, rfl, K, e0, e1, rfl, rfl, h⟩
    exact BaseStep.ContextStep.intro h

theorem notStuck_iff (e : runtime_expr) (σ : state) :
    PrimStep.NotStuck (e, σ) ↔ ¬ Stuck e σ := by
  rw [← notStuck_iff_not_bad]
  change ((to_val e).isSome ∨ ∃ obs e' σ' forks,
    PrimStep.primStep (e, σ) obs (e', σ', forks)) ↔ RefinedC.Caesium.NotStuck e σ
  simp only [primStep_iff, RefinedC.Caesium.NotStuck, Option.isSome_iff_exists]
  constructor
  · rintro (h | ⟨_, e', σ', _, _, _, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨e', σ', h⟩
  · rintro (h | ⟨e', σ', h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨[], e', σ', [], rfl, rfl, h⟩

end RefinedC.Iris
