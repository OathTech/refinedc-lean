import RefinedC.Iris.LiftingCore
import RefinedC.Caesium.notation

/-!
FOLLOWED: RefinedC 2e89846b, caesium/lifting.v:1209–1220,1237–1259 (BSD).
Integer and Boolean branching and switching use the port's cast and lookup
relations; return continuations remain abstract.
-/

namespace RefinedC.Iris
open RefinedC.Caesium _root_.Iris Iris.BI Iris.ProofMode Iris.ProgramLogic
variable {GF : BundledGFunctors} [RefinedCG GF]

theorem stmt_if_int (Q : gmap label stmt) (Ψ : val → IProp GF) (it : int_type)
    (join : Option label) (v : val) (s1 s2 : stmt) (n : Int) (hv : val_to_Z v it = some n) :
    (if n ≠ 0 then stmt_wp ⊤ Q Ψ s1 else stmt_wp ⊤ Q Ψ s2) ⊢
    stmt_wp ⊤ Q Ψ (IfS (IntOp it) join (Val v) s1 s2) := by
  unfold stmt_wp
  iintro H %Φ %rf %hQ Hret
  iapply wp_lift_stmt_step
  iintro %σ Hσ
  have hc : cast_to_bool (IntOp it) v σ.st_heap = some (decide (n ≠ 0)) := by
    simp only [cast_to_bool, hv]
    rfl
  imodintro
  isplit
  · ipureintro; exact ⟨[], _, σ, [], IfSS (IntOp it) join v s1 s2 rf σ _ hc⟩
  iintro !> %obs %e' %σ' %forks %hs _
  cases hs with
  | IfSS _ _ _ _ _ _ _ b hb =>
    have heq : b = decide (n ≠ 0) := Option.some.inj (hb.symm.trans hc)
    subst b
    imodintro
    isplit; exact pure_intro rfl
    iframe Hσ
    by_cases hn : n = 0
    · simp [hn]
      iapply H $$ %Φ %rf %hQ Hret
    · simp [hn]
      iapply H $$ %Φ %rf %hQ Hret

theorem stmt_if_bool (Q : gmap label stmt) (Ψ : val → IProp GF) (v : val)
    (s1 s2 : stmt) (b : Bool) (join : Option label) (hv : val_to_bool v = some b) :
    (if b then stmt_wp ⊤ Q Ψ s1 else stmt_wp ⊤ Q Ψ s2) ⊢
    stmt_wp ⊤ Q Ψ (IfS BoolOp join (Val v) s1 s2) := by
  unfold stmt_wp
  iintro H %Φ %rf %hQ Hret
  iapply wp_lift_stmt_step
  iintro %σ Hσ
  have hc : cast_to_bool BoolOp v σ.st_heap = some b := hv
  imodintro
  isplit
  · ipureintro; exact ⟨[], _, σ, [], IfSS BoolOp join v s1 s2 rf σ b hc⟩
  iintro !> %obs %e' %σ' %forks %hs _
  cases hs with
  | IfSS _ _ _ _ _ _ _ b' hb =>
    have heq : b' = b := Option.some.inj (hb.symm.trans hc)
    subst b'
    imodintro
    isplit; exact pure_intro rfl
    iframe Hσ
    cases b <;> simp
    all_goals iapply H $$ %Φ %rf %hQ Hret

theorem stmt_switch (Q : gmap label stmt) (Ψ : val → IProp GF) (v : val) (n : Int)
    (ss : List stmt) (default : stmt) (m : gmap Int Nat) (it : int_type)
    (hv : val_to_Z v it = some n) (hm : ∀ i, m !! n = some i → is_Some (ss !! i)) :
    stmt_wp ⊤ Q Ψ ((m !! n >>= fun i => ss !! i).getD default) ⊢
    stmt_wp ⊤ Q Ψ (Switch it (Val v) m ss default) := by
  unfold stmt_wp
  iintro H %Φ %rf %hQ Hret
  iapply wp_lift_stmt_step
  iintro %σ Hσ
  imodintro
  isplit
  · ipureintro; exact ⟨[], _, σ, [], SwitchS rf σ v n m ss default default it hv hm⟩
  iintro !> %obs %e' %σ' %forks %hs _
  cases hs with
  | SwitchS _ _ _ n' _ _ _ _ _ hv' _ =>
    have heq : n' = n := Option.some.inj (hv'.symm.trans hv)
    subst n'
    imodintro
    isplit; exact pure_intro rfl
    iframe Hσ
    iapply H $$ %Φ %rf %hQ Hret

end RefinedC.Iris
