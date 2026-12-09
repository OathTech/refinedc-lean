import RefinedC.Iris.Lifting

/-!
FOLLOWED: RefinedC 2e89846b, caesium/lifting.v:1046–1119 (BSD).
The installed-return rule is the no-slot specialization of wp_call's final
ReturnS argument. It performs the port's actual cleanup relation.
-/

namespace RefinedC.Iris
open RefinedC.Caesium _root_.Iris Iris.BI Iris.ProofMode Iris.ProgramLogic

variable {GF : BundledGFunctors} [RefinedCG GF]

theorem wp_return_nil (E : CoPset) (rf : runtime_function) (v : val) (Φ : val → IProp GF)
    (hslots : rf.rf_locs = []) :
    ▷ Φ v ⊢ WP (to_rtstmt rf (Return (Val v))) @ E {{ Φ }} := by
  iintro HΦ
  iapply wp_lift_stmt_step_fupd
  iintro %σ Hσ
  iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
  iintro HE
  isplit
  · ipureintro
    have hf : free_blocks σ.st_heap StackAlloc rf.rf_locs σ.st_heap := by
      rw [hslots]; exact FreeBlocks_nil _ _
    exact ⟨[], to_rtexpr (Val v), _, [], ReturnS rf σ σ.st_heap v hf⟩
  iintro %obs %e' %σ' %forks %hs _
  cases hs with
  | ReturnS _ _ _ _ hf =>
    rw [hslots] at hf
    cases hf
    iintro !> !>
    imod HE
    imodintro
    isplit; exact pure_intro rfl
    isplitl [Hσ]
    · cases σ; iexact Hσ
    · iapply wp_value (Expr := runtime_expr) (e := coerce_rtexpr (Val v)) (v := v)
        ⟨by change of_val v = _; simp only [coerce_rtexpr, to_rtexpr, of_val]⟩
      iexact HΦ

theorem wp_goto (E : CoPset) (rf : runtime_function) (b : label) (s : stmt) (Φ : val → IProp GF)
    (hcode : rf.rf_fn.f_code !! b = some s) :
    ▷ WP (to_rtstmt rf s) @ E {{ Φ }} ⊢ WP (to_rtstmt rf (Goto b)) @ E {{ Φ }} := by
  iintro Hwp
  iapply wp_lift_stmt_step_fupd
  iintro %σ Hσ
  iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
  iintro HE
  isplit
  · ipureintro
    exact ⟨[], to_rtstmt rf s, σ, [], GotoS rf σ b s hcode⟩
  iintro %obs %e' %σ' %forks %hs _
  cases hs with
  | GotoS _ _ _ s' hs =>
    have heq : s' = s := Option.some.inj (hs.symm.trans hcode)
    subst s'
    iintro !> !>
    imod HE
    imodintro
    iframe
    exact pure_intro rfl

theorem stmt_return (Q : gmap label stmt) (Ψ : val → IProp GF) (v : val) :
    Ψ v -∗ stmt_wp ⊤ Q Ψ (Return (Val v)) := by
  unfold stmt_wp
  iintro Hv %Φ %rf _ HΨ
  iapply HΨ $$ Hv

theorem stmt_goto (Q : gmap label stmt) (Ψ : val → IProp GF) (b : label) (s : stmt)
    (hcode : Q !! b = some s) :
    ▷ stmt_wp ⊤ Q Ψ s -∗ stmt_wp ⊤ Q Ψ (Goto b) := by
  unfold stmt_wp
  iintro Hwp %Φ %rf %hQ HΨ
  subst Q
  iapply wp_goto ⊤ rf b s Φ hcode
  iintro !>
  iapply Hwp $$ %Φ %rf %rfl HΨ

end RefinedC.Iris
