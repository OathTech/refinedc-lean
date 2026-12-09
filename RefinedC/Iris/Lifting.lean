import RefinedC.Iris.Language
import RefinedC.Iris.GhostFacts
import RefinedC.Iris.StepViews
import Iris.ProgramLogic.Lifting

/-!
FOLLOWED: RefinedC 2e89846b, caesium/lifting.v:9–20, 64–103,
1002–1004 (BSD, docs/licenses/RefinedC-BSD.txt).
The language instance is the exact port instance. The state interpretation
forgets step counts and observations, as in Coq; it does not forget physical state.
-/

namespace RefinedC.Iris
open RefinedC.Caesium _root_.Iris Iris.BI Iris.ProofMode Iris.ProgramLogic

class RefinedCG (GF : BundledGFunctors) where
  invG : InvGS GF
  heapG : HeapG GF

attribute [reducible, instance] RefinedCG.heapG

instance caesiumStateInterp {GF : BundledGFunctors} [RefinedCG GF] :
    StateInterp state Empty GF where
  stateInterp σ _ _ _ := state_ctx σ

instance caesiumIrisG {GF : BundledGFunctors} [RefinedCG GF] :
    IrisGS_gen .hasLC runtime_expr GF where
  invGS := RefinedCG.invG
  numLatersPerStep _ := 0
  forkPost _ := iprop(True)
  stateInterp_mono _ _ _ _ := by
    letI := RefinedCG.invG (GF := GF)
    exact fupd_intro

section
variable {GF : BundledGFunctors} [RefinedCG GF]

/-- The common runtime-step core of wp_c_lift_step_fupd. -/
theorem wp_runtime_step_fupd (E : CoPset) (e : runtime_expr) (Φ : val → IProp GF)
    (hnv : to_val e = none) :
    (∀ σ, state_ctx σ ={E,∅}=∗
      ⌜∃ obs e' σ' forks, runtime_step e σ obs e' σ' forks⌝ ∗
      ∀ obs e' σ' forks, ⌜runtime_step e σ obs e' σ' forks⌝ -∗
        ⌜heap_state_invariant σ'.st_heap⌝ ={∅}=∗ ▷ |={∅,E}=>
          ⌜forks = []⌝ ∗ state_ctx σ' ∗ WP e' @ E {{ Φ }})
    ⊢ WP e @ E {{ Φ }} := by
  iintro H
  iapply wp_lift_step_fupd hnv
  iintro %σ %ns %obs %obs' %nt Hσ
  dsimp only [StateInterp.stateInterp, caesiumIrisG, caesiumStateInterp]
  ihave %hinv : ⌜heap_state_invariant σ.st_heap⌝ $$ [Hσ]
  · unfold state_ctx heap_state_ctx
    icases Hσ with ⟨⟨%hinv, _⟩, _⟩
    exact pure_intro hinv
  imod H $$ Hσ with ⟨%hred, H⟩
  obtain ⟨os, e0, σ0, fs, hhead⟩ := hred
  obtain ⟨rfl, rfl⟩ := runtime_step_empty hhead
  imodintro
  isplit
  · ipureintro
    exact ⟨[], e0, σ0, [], (primStep_iff _ _ _ _ _ _).mpr ⟨rfl, rfl, CStep.head hhead⟩⟩
  iintro %e' %σ' %forks %hstep _
  obtain ⟨rfl, rfl, hcstep⟩ := (primStep_iff _ _ _ _ _ _).mp hstep
  have hrstep := CStep.of_head hhead hcstep
  have hinv' := runtime_step_preserves_invariant _ _ _ _ _ _ hrstep hinv
  imod H $$ %([] : List Empty) %e' %σ' %([] : List runtime_expr) %hrstep %hinv' with H
  iintro !> !>
  imod H with ⟨%hforks, Hσ, Hwp⟩
  clear hforks
  imodintro
  iframe
  iapply BigSepL.bigSepL_nil.mpr
  itrivial

theorem wp_lift_expr_step_fupd (E : CoPset) (e : expr) (Φ : val → IProp GF)
    (hnv : to_val (to_rtexpr e) = none) :
    (∀ σ, state_ctx σ ={E,∅}=∗
      ⌜∃ obs e' σ' forks, expr_step e σ obs e' σ' forks⌝ ∗
      ∀ obs e' σ' forks, ⌜expr_step e σ obs e' σ' forks⌝ -∗
        ⌜heap_state_invariant σ'.st_heap⌝ ={∅}=∗ ▷ |={∅,E}=>
          ⌜forks = []⌝ ∗ state_ctx σ' ∗ WP e' @ E {{ Φ }})
    ⊢ WP (to_rtexpr e) @ E {{ Φ }} := by
  simpa only [runtime_expr_step_iff] using wp_runtime_step_fupd E (to_rtexpr e) Φ hnv

theorem wp_lift_stmt_step_fupd (E : CoPset) (s : stmt) (rf : runtime_function) (Φ : val → IProp GF) :
    (∀ σ, state_ctx σ ={E,∅}=∗
      ⌜∃ obs e' σ' forks, stmt_step s rf σ obs e' σ' forks⌝ ∗
      ∀ obs e' σ' forks, ⌜stmt_step s rf σ obs e' σ' forks⌝ -∗
        ⌜heap_state_invariant σ'.st_heap⌝ ={∅}=∗ ▷ |={∅,E}=>
          ⌜forks = []⌝ ∗ state_ctx σ' ∗ WP e' @ E {{ Φ }})
    ⊢ WP (to_rtstmt rf s) @ E {{ Φ }} := by
  simpa only [runtime_stmt_step_iff] using wp_runtime_step_fupd E (to_rtstmt rf s) Φ rfl

/-- RefinedC's installed-statement WP. Its return continuation uses the top
mask, exactly as lifting.v:1003; only the body's WP uses E. -/
def stmt_wp (E : CoPset) (Q : gmap label stmt) (Ψ : val → IProp GF) (s : stmt) : IProp GF := iprop%
  ∀ (Φ : val → IProp GF) (rf : runtime_function), ⌜Q = rf.rf_fn.f_code⌝ -∗
    (∀ v, Ψ v -∗ WP (to_rtstmt rf (Return (Val v))) {{ Φ }}) -∗
    WP (to_rtstmt rf s) @ E {{ Φ }}

end
end RefinedC.Iris
