import RefinedC.Typing.TypeBase

/-!
# `typing/automation/simplification.v`: the simplification instances specific to RefinedC

FOLLOWED: RefinedC 2e89846b, typing/automation/simplification.v. The `SimplBoth`/`SimplAnd`/`SimplImplUnsafe`
instances over the port's `int_type`, `layout`, `aligned_to`, member offsets, `NULL` and `val_of_loc` — the side
conditions' normal forms the solvers expect (`simpl_it_elem_of` is upstream's choice at `add1`'s search 32).
Direct instances as upstream's `Global Instance`s, at `priority := 1001 - cost`; the
`_sym` definitions as instances at their `Existing Instance` priority. The ledger section is
`RefinedC/Typing/CORRESPONDENCE.md`'s `automation/simplification.v`.
-/
namespace RefinedC.Typing
open RefinedC.Lithium RefinedC.Caesium

/-! simplification.v:5: int_type -/

/-- simplification.v:6; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_it_elem_of (z : Int) (it : int_type) :
    SimplBoth (z ∈ it) (min_int it ≤ z ∧ z ≤ max_int it) := fun _ => ⟨Iff.rfl⟩

/-! simplification.v:10: layout -/

/-- simplification.v:11; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_layout_eq (ly1 ly2 : layout) :
    SimplAnd (ly1 = ly2) (ly1.ly_size = ly2.ly_size ∧ ly_align ly1 = ly_align ly2) :=
  ⟨⟨fun h => h ▸ ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ => by
    have h3 := (ly_align_log_ly_align_eq_iff ly1 ly2).mpr h2
    cases ly1; cases ly2
    dsimp only at h1 h3
    subst h1; subst h3; rfl⟩⟩

/-- simplification.v:15; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_layout_leq (ly1 ly2 : layout) :
    SimplBoth (ly1 ⊑ ly2) (ly1.ly_size ≤ ly2.ly_size ∧ ly_align ly1 ≤ ly_align ly2) := fun _ => ⟨by
    show (ly1.ly_size ≤ ly2.ly_size ∧ ly1.ly_align_log ≤ ly2.ly_align_log) ↔ _
    unfold ly_align
    rw [Nat.pow_le_pow_iff_right (by decide)]⟩

/-- simplification.v:19; cost 1 (the `CanSolve` premise counts: the oracle's table). -/
@[li_instance] instance (priority := 1001 - 1) ly_size_ly_offset_eq (ly : layout) (n m : Nat) [h : CanSolve (n ≤ ly.ly_size)] :
    SimplBoth ((ly_offset ly n).ly_size = m) (ly.ly_size = m + n) := fun _ => ⟨by
    have := h.can_solve_proof
    show ly.ly_size - n = m ↔ _
    omega⟩
/-- simplification.v:22: `simpl_both_sym (=) (ly_size_ly_offset_eq ly n m)`, `Existing Instance` at `| 5`. -/
@[li_instance] instance (priority := 1001 - 5) ly_size_ly_offset_eq_sym (ly : layout) (n m : Nat) [CanSolve (n ≤ ly.ly_size)] :
    SimplBoth (m = (ly_offset ly n).ly_size) (ly.ly_size = m + n) := simpl_both_sym Eq (ly_size_ly_offset_eq ly n m)

/-- simplification.v:26; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_is_power_of_two_align (ly : layout) :
    SimplAnd (is_power_of_two (ly_align ly)) True := ⟨⟨fun _ => trivial, fun _ => ⟨ly.ly_align_log, rfl⟩⟩⟩

/-! simplification.v:30: aligned_to -/

/-- simplification.v:31; cost 0 (upstream's `l +ₗ n` with `n : nat` under stdpp's `Z.of_nat` coercion). -/
@[li_instance] instance (priority := 1001 - 0) simpl_aligned_to_add1 (l : loc) (n : Nat) :
    SimplBoth (aligned_to (l +ₗ (n : Int)) n) (aligned_to l n) := fun _ => ⟨by
    have h := aligned_to_add l n 1
    rwa [Int.one_mul] at h⟩
/-- simplification.v:34; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_aligned_to_add (l : loc) (m : Int) (n : Nat) :
    SimplBoth (aligned_to (l +ₗ m * (n : Int)) n) (aligned_to l n) := fun _ => ⟨aligned_to_add l n m⟩

/-- simplification.v:38; `| 100`. -/
@[li_instance] instance (priority := 1001 - 100) simpl_learn_aligned_to_mult (l : loc) (o : Int) (n1 n2 : Nat)
    [hc : CaesiumConfigEnforceAlignment] [h1 : CanSolve (aligned_to l n2)] [h2 : CanSolve (0 ≤ o)] :
    SimplImplUnsafe false (aligned_to (l +ₗ o) (n1 * n2)) (∃ o' : Nat, o = (o' : Int) * (n2 : Int)) := ⟨fun halign => by
    obtain ⟨x, hx⟩ := aligned_to_mult_eq l n1 n2 o hc.caesium_config_enforce_alignment h1.can_solve_proof halign
    have ho := h2.can_solve_proof
    refine ⟨x.toNat, ?_⟩
    cases x with
    | ofNat k => rw [hx, Int.mul_comm]; rfl
    | negSucc k =>
      rw [Int.negSucc_eq, Int.mul_neg] at hx
      have : (0 : Int) ≤ (n2 : Int) * ((k : Int) + 1) := Int.mul_nonneg (by omega) (by omega)
      show o = ((0 : Nat) : Int) * (n2 : Int)
      omega⟩

/-! simplification.v:47: location offset -/

/-- simplification.v:48; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_offset_inj (l1 l2 : loc) (sl : struct_layout) (n : var_name) :
    SimplBoth (l1 at{sl}ₗ n = l2 at{sl}ₗ n) (l1 = l2) := fun _ => ⟨by
    unfold GetMemberLoc
    exact ⟨shift_loc_inj1 _ _ _, fun h => h ▸ rfl⟩⟩

/-- simplification.v:52; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_shift_loc_eq (l : loc) (n : Int) :
    SimplBoth (l = l +ₗ n) (n = 0) := fun _ =>
  ⟨⟨fun h => (shift_loc_inj2 l ((shift_loc_0 l).trans h)).symm, fun h => by subst h; exact (shift_loc_0 l).symm⟩⟩
/-- simplification.v:55: `simpl_both_sym (=) (simpl_shift_loc_eq l n)`, `Existing Instance` at `| 5`. -/
@[li_instance] instance (priority := 1001 - 5) simpl_shift_loc_eq_sym (l : loc) (n : Int) :
    SimplBoth (l +ₗ n = l) (n = 0) := simpl_both_sym Eq (simpl_shift_loc_eq l n)

/-! simplification.v:59: NULL -/

/-- simplification.v:61; cost 0 (upstream's `NULL = l` under its `val_of_loc` coercion). -/
@[li_instance] instance (priority := 1001 - 0) simpl_to_NULL_val_of_loc (l : loc) :
    SimplAnd (NULL = val_of_loc l) (l = NULL_loc) := ⟨⟨fun h => (val_of_loc_inj h).symm, fun h => h ▸ rfl⟩⟩
/-- simplification.v:64: `simpl_and_impl_sym (=) (simpl_to_NULL_val_of_loc l)`, `Existing Instance` at `| 5`. -/
@[li_instance] instance (priority := 1001 - 5) simpl_to_NULL_val_of_loc_sym (l : loc) :
    SimplAnd (val_of_loc l = NULL) (l = NULL_loc) := simpl_and_impl_sym Eq (simpl_to_NULL_val_of_loc l)

/-! simplification.v:68: value representation -/

/-- simplification.v:69; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_and_eq_val_of_loc (l1 l2 : loc) :
    SimplAnd (val_of_loc l1 = val_of_loc l2) (l1 = l2) := ⟨⟨fun h => val_of_loc_inj h, fun h => h ▸ rfl⟩⟩

end RefinedC.Typing
