import RefinedC.Iris.ControlLifting

/-!
FOLLOWED: RefinedC 2e89846b, caesium/lifting.v:1222–1235 (BSD).
The source map_Forall premise is an explicit lookup universal over the port map. The list-directed statement rule is named stmt_switch_cases.
-/

namespace RefinedC.Iris
open RefinedC.Caesium _root_.Iris Iris.BI Iris.ProofMode Iris.ProgramLogic
variable {GF : BundledGFunctors} [RefinedCG GF]

theorem stmt_switch_cases (Q : gmap label stmt) (Ψ : val → IProp GF) (v : val) (n : Int)
    (ss : List stmt) (default : stmt) (m : gmap Int Nat) (it : int_type)
    (hv : val_to_Z v it = some n) (hm : ∀ (k : Int) (i : Nat), m !! k = some i → is_Some (ss !! i)) :
    (([∧list] i ↦ s ∈ ss, ⌜m !! n = some i⌝ -∗ stmt_wp ⊤ Q Ψ s) ∧
      (⌜m !! n = none⌝ -∗ stmt_wp ⊤ Q Ψ default)) ⊢
      stmt_wp ⊤ Q Ψ (Switch it (Val v) m ss default) := by
  iintro H
  iapply stmt_switch Q Ψ v n ss default m it hv (hm n)
  cases hi : m !! n with
  | none =>
    have he : (m !! n >>= fun i => ss !! i).getD default = default := by simp [hi]
    rw [hi] at he
    rw [he]
    icases H with ⟨-, H⟩
    iapply H $$ %rfl
  | some i =>
    obtain ⟨s, hs⟩ := hm n i hi
    have he : (m !! n >>= fun i => ss !! i).getD default = s := by simp [hi, hs]
    rw [hi] at he
    rw [he]
    icases H with ⟨H, -⟩
    ihave Hs := BigAndL.bigAndL_lookup hs $$ H
    iapply Hs $$ %rfl

end RefinedC.Iris
