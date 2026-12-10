import RefinedC.Typing.Array

/-!
FOLLOWED: RefinedC 2e89846b, typing/array.v:116–157 (BSD).
`array_alloc_alive` is upstream's instance over stdpp's `TCExists` (the counterpart in `RefinedC/Lithium/base.lean`).
Array pointer ownership retains the one-past endpoint.
-/

namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode
variable {GF : BundledGFunctors} [TypeG GF]

set_option synthInstance.checkSynthOrder false in
/-- array.v:116: `Global Instance array_alloc_alive` with upstream's class premise, stdpp's `TCExists` (the counterpart in
`RefinedC/Lithium/base.lean`); cost 1. As for `struct_alloc_alive`, `AllocAlive`'s out-parameter `P` is determined inside
the premise through the counterpart's predicate, which Lean's static synthesis-order check reads as an undetermined input,
so the check is off for this one declaration (listed in `AGENTS.md`). -/
@[li_instance] instance (priority := 1001 - 1) array_alloc_alive (ly : layout) (tys : List (RefinedType GF)) (β : OwnState) (P : IProp GF)
    [h : TCExists (fun ty => AllocAlive ty β P) tys] : AllocAlive (array ly tys) β P := by
  have hex : ∃ ty, ty ∈ tys ∧ AllocAlive ty β P := by
    induction h with
    | TCExists_cons_hd x l => exact ⟨x, List.mem_cons_self, ‹_›⟩
    | TCExists_cons_tl x l ih =>
      obtain ⟨ty, ht, hA⟩ := ih
      exact ⟨ty, List.mem_cons_of_mem x ht, hA⟩
  obtain ⟨ty, hm, hA⟩ := hex
  letI := hA
  obtain ⟨i, hi, hty⟩ := List.mem_iff_getElem.mp hm
  constructor
  intro l
  iintro HP Htys
  ihave ⟨Hty, _⟩ := array_get_type i ly tys ty l β (List.getElem?_eq_some_iff.mpr ⟨hi, hty⟩) $$ Htys
  ihave Ha := AllocAlive.alloc_alive_alive (ty := ty) (l offset{ly}ₗ (i : Int)) $$ HP Hty
  iapply alloc_alive_loc_mono (l offset{ly}ₗ (i : Int)) l rfl $$ Ha

def array_ptr (ly : layout) (base : loc) (idx : Int) (len : Nat) : RefinedType GF where
  ty_has_op_type _ _ := False
  ty_own _ l := iprop(⌜l = base offset{ly}ₗ idx⌝ ∗ ⌜has_layout_loc l ly⌝ ∗
    ⌜0 ≤ idx ∧ idx ≤ (len : Int)⌝ ∗ loc_in_bounds base (mk_array_layout ly len).ly_size)
  ty_own_val _ := iprop(True)
  ty_share _ _ _ := by iintro H; imodintro; iexact H
  ty_shr_pers _ := inferInstance
  ty_aligned _ _ _ h := h.elim
  ty_size_eq _ _ _ h := h.elim
  ty_deref _ _ _ h := h.elim
  ty_ref _ _ _ _ h := h.elim
  ty_memcast_compat _ _ _ _ h := h.elim

@[li_instance] instance (priority := 1001 - 0) array_ptr_loc_in_bounds (ly : layout) (base : loc) (idx : Int) (β : OwnState) (len : Nat) :
    LocInBounds (array_ptr (GF := GF) ly base idx len) β ((len - idx.toNat) * ly.ly_size) where
  loc_in_bounds_in_bounds l := by
    dsimp only [array_ptr]
    iintro ⟨%hl, _, %hi, Hb⟩
    subst l
    isimp only [mk_array_layout, ly_mult] at Hb
    iapply loc_in_bounds_offset base (base offset{ly}ₗ idx) (ly.ly_size * len)
      ((len - idx.toNat) * ly.ly_size) rfl ?_ ?_ $$ Hb
    · dsimp only [offset_loc, shift_loc]
      have hp := Int.mul_nonneg (Int.natCast_nonneg ly.ly_size) hi.1
      omega_loc
    · have hle : idx.toNat ≤ len := by omega
      have he : ((len - idx.toNat) * ly.ly_size : Nat) + idx.toNat * ly.ly_size = len * ly.ly_size := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hle]
      have hi' : (idx.toNat : Int) = idx := Int.toNat_of_nonneg hi.1
      have hc := congrArg (fun n : Nat => (n : Int)) he
      dsimp only [offset_loc, shift_loc]
      simp only [Int.natCast_add, Int.natCast_mul, hi'] at hc
      rw [Int.mul_comm (len : Int) (ly.ly_size : Int), Int.mul_comm idx (ly.ly_size : Int)] at hc
      omega_loc

end RefinedC.Typing
