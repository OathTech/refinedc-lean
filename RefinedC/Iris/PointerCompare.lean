import RefinedC.Iris.OpLifting
import RefinedC.Iris.AliveFacts

/-!
FOLLOWED: RefinedC 2e89846b, caesium/lifting.v:656–695 (BSD).
The inline source operator match is named ptr_rel_result. The proof uses the deterministic operator rule with the same bounds and additive liveness premises.
-/

namespace RefinedC.Iris
open RefinedC.Caesium _root_.Iris Iris.BI Iris.ProofMode Iris.ProgramLogic

def ptr_rel_result (op : bin_op) (l1 l2 : loc) : Option (Bool × int_type) :=
  match op with
  | EqOp rit => some (decide (l1.2 = l2.2), rit)
  | NeOp rit => some (decide (l1.2 ≠ l2.2), rit)
  | LtOp rit => if l1.1 = l2.1 then some (decide (l1.2 < l2.2), rit) else none
  | GtOp rit => if l1.1 = l2.1 then some (decide (l1.2 > l2.2), rit) else none
  | LeOp rit => if l1.1 = l2.1 then some (decide (l1.2 ≤ l2.2), rit) else none
  | GeOp rit => if l1.1 = l2.1 then some (decide (l1.2 ≥ l2.2), rit) else none
  | _ => none

private theorem ptr_rel_eval (σ : state) (op : bin_op) (v1 v2 v : val) (l1 l2 : loc)
    (b : Bool) (rit : int_type) (h1 : val_to_loc v1 = some l1) (h2 : val_to_loc v2 = some l2)
    (hv : val_of_Z (bool_to_Z b) rit none = some v) (hop : ptr_rel_result op l1 l2 = some (b, rit))
    (ha1 : valid_ptr l1 σ.st_heap) (ha2 : valid_ptr l2 σ.st_heap) (w : val) :
    eval_bin_op op PtrOp PtrOp σ v1 v2 w ↔ w = v := by
  have heq := heap_loc_eq_alloc_alloc l1 l2 σ.st_heap ha1 ha2
  constructor
  · intro hs
    cases hs with
    | PtrDiffOpPP => cases hop
    | CmpOpPP _ _ _ l1' l2' _ _ e b' rit' h1' h2' he hm hw =>
      have hel1 := Option.some.inj (h1'.symm.trans h1)
      have hel2 := Option.some.inj (h2'.symm.trans h2)
      subst l1' l2'
      have hee := Option.some.inj (he.symm.trans heq)
      subst e
      have he : b' = b ∧ rit' = rit := by
        cases op <;> simp_all [ptr_rel_result]
      rcases he with ⟨rfl, rfl⟩
      exact Option.some.inj (hw.symm.trans hv)
    | RelOpPP _ _ _ l1' l2' p a1 a2 _ b' _ rit' h1' h2' hp1 hp2 _ _ hm hw =>
      have hel1 := Option.some.inj (h1'.symm.trans h1)
      have hel2 := Option.some.inj (h2'.symm.trans h2)
      rw [hel1] at hp1
      rw [hel2] at hp2
      rw [hp1, hp2] at hop
      subst l1' l2'
      have he : b' = b ∧ rit' = rit := by
        cases op <;> simp_all [ptr_rel_result]
      rcases he with ⟨rfl, rfl⟩
      exact Option.some.inj (hw.symm.trans hv)
    | CommaOp => cases hop
  · intro hw
    subst w
    cases op <;> simp only [ptr_rel_result] at hop
    all_goals try contradiction
    case EqOp it => exact CmpOpPP v1 v2 σ l1 l2 v (EqOp it) _ b rit h1 h2 heq hop hv
    case NeOp it =>
      apply CmpOpPP v1 v2 σ l1 l2 v (NeOp it) _ b rit h1 h2 heq ?_ hv
      simpa using hop
    all_goals
      split at hop
      next hp =>
        obtain ⟨id, hid⟩ := valid_ptr_has_alloc_id l1 σ.st_heap ha1
        have hp1 : l1 = (ProvAlloc (some id), l1.2) := Prod.ext hid rfl
        have hp2 : l2 = (ProvAlloc (some id), l2.2) := Prod.ext (hp.symm.trans hid) rfl
        exact RelOpPP v1 v2 σ l1 l2 (some id) l1.2 l2.2 v b _ rit h1 h2 hp1 hp2 ha1 ha2 hop hv
      next => contradiction

variable {GF : BundledGFunctors} [RefinedCG GF]

theorem wp_ptr_relop (Φ : val → IProp GF) (op : bin_op) (v1 v2 v : val) (l1 l2 : loc)
    (b : Bool) (rit : int_type) (h1 : val_to_loc v1 = some l1) (h2 : val_to_loc v2 = some l2)
    (hv : val_of_Z (bool_to_Z b) rit none = some v) (hop : ptr_rel_result op l1 l2 = some (b, rit)) :
    loc_in_bounds l1 0 ⊢ loc_in_bounds l2 0 -∗
      alloc_alive_loc l1 ∧ alloc_alive_loc l2 ∧ ▷ Φ v -∗
      WP (to_rtexpr (BinOp op PtrOp PtrOp (Val v1) (Val v2))) {{ Φ }} := by
  classical
  iintro Hb1 Hb2 H
  iapply wp_binop_det v
  iintro %σ Hσ
  by_cases ha1 : valid_ptr l1 σ.st_heap
  · by_cases ha2 : valid_ptr l2 σ.st_heap
    · icases H with ⟨-, ⟨-, H⟩⟩
      iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
      iintro HE
      isplit
      · exact pure_intro (ptr_rel_eval σ op v1 v2 v l1 l2 b rit h1 h2 hv hop ha1 ha2)
      iintro !>
      imod HE
      imodintro
      iframe Hσ H
    · icases H with ⟨-, ⟨Ha, -⟩⟩
      imod alloc_alive_loc_to_valid_ptr l2 σ $$ Hb2 Ha Hσ with %h
      exact False.elim (ha2 h)
  · icases H with ⟨Ha, -⟩
    imod alloc_alive_loc_to_valid_ptr l1 σ $$ Hb1 Ha Hσ with %h
    exact False.elim (ha1 h)

end RefinedC.Iris
