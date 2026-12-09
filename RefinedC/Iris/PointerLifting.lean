import RefinedC.Iris.OpLifting
import RefinedC.Iris.AliveFacts
import RefinedC.Caesium.notation

/-!
FOLLOWED: RefinedC 2e89846b, caesium/lifting.v:697–815 (BSD).
Offsets, pointer difference and member access retain the source bounds,
alignment-independent offset rules, and live-allocation requirements.
-/

namespace RefinedC.Iris
open RefinedC.Caesium _root_.Iris Iris.BI Iris.ProofMode Iris.ProgramLogic
variable {GF : BundledGFunctors} [RefinedCG GF]

theorem wp_ptr_offset (Φ : val → IProp GF) (vl : val) (l : loc) (E : CoPset)
    (it : int_type) (o : Int) (ly : layout) (vo : val)
    (hl : val_to_loc vl = some l) (ho : val_to_Z vo it = some o) :
    loc_in_bounds (l offset{ly}ₗ o) 0 ⊢ ▷ Φ (val_of_loc (l offset{ly}ₗ o)) -∗
      WP (to_rtexpr (BinOp (PtrOffsetOp ly) (IntOp it) PtrOp (Val vo) (Val vl))) @ E {{ Φ }} := by
  iintro Hb H
  iapply wp_binop_det (val_of_loc (l offset{ly}ₗ o))
  iintro %σ Hσ
  ihave %hb := loc_in_bounds_to_heap_loc_in_bounds $$ Hb Hσ
  iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
  iintro HE
  isplit
  · ipureintro
    intro w
    constructor
    · intro hs; cases hs with
      | PtrOffsetOpIP _ _ _ o' l' _ _ ho' hl' _ =>
        have heo := Option.some.inj (ho'.symm.trans ho)
        have hel := Option.some.inj (hl'.symm.trans hl)
        subst o' l'
        rfl
    · intro hw; subst w; exact PtrOffsetOpIP vo vl σ o l ly it ho hl hb
  iintro !>
  imod HE
  imodintro
  iframe Hσ H

theorem wp_ptr_neg_offset (Φ : val → IProp GF) (vl : val) (l : loc) (E : CoPset)
    (it : int_type) (o : Int) (ly : layout) (vo : val)
    (hl : val_to_loc vl = some l) (ho : val_to_Z vo it = some o) :
    loc_in_bounds (l offset{ly}ₗ -o) 0 ⊢ ▷ Φ (val_of_loc (l offset{ly}ₗ -o)) -∗
      WP (to_rtexpr (BinOp (PtrNegOffsetOp ly) (IntOp it) PtrOp (Val vo) (Val vl))) @ E {{ Φ }} := by
  iintro Hb H
  iapply wp_binop_det (val_of_loc (l offset{ly}ₗ -o))
  iintro %σ Hσ
  ihave %hb := loc_in_bounds_to_heap_loc_in_bounds $$ Hb Hσ
  iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
  iintro HE
  isplit
  · ipureintro
    intro w
    constructor
    · intro hs; cases hs with
      | PtrNegOffsetOpIP _ _ _ o' l' _ _ ho' hl' _ =>
        have heo := Option.some.inj (ho'.symm.trans ho)
        have hel := Option.some.inj (hl'.symm.trans hl)
        subst o' l'
        rfl
    · intro hw; subst w; exact PtrNegOffsetOpIP vo vl σ o l ly it ho hl hb
  iintro !>
  imod HE
  imodintro
  iframe Hσ H

theorem wp_ptr_diff (Φ : val → IProp GF) (vl1 : val) (l1 : loc) (vl2 : val) (l2 : loc)
    (ly : layout) (vo : val) (hl1 : val_to_loc vl1 = some l1) (hl2 : val_to_loc vl2 = some l2)
    (ho : val_of_Z (Z.div (l1.2 - l2.2) ly.ly_size) ptrdiff_t none = some vo)
    (hp : l1.1 = l2.1) (hsize : 0 < ly.ly_size) :
    loc_in_bounds l1 0 ⊢ loc_in_bounds l2 0 -∗ alloc_alive_loc l1 ∧ ▷ Φ vo -∗
      WP (to_rtexpr (BinOp (PtrDiffOp ly) PtrOp PtrOp (Val vl1) (Val vl2))) {{ Φ }} := by
  classical
  iintro Hb1 Hb2 H
  iapply wp_binop_det vo
  iintro %σ Hσ
  by_cases ha1 : valid_ptr l1 σ.st_heap
  · by_cases ha2 : valid_ptr l2 σ.st_heap
    · icases H with ⟨-, H⟩
      iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
      iintro HE
      isplit
      · ipureintro
        intro w
        constructor
        · intro hs; cases hs with
          | PtrDiffOpPP _ _ _ l1' l2' _ _ hl1' hl2' _ _ _ _ hw =>
            have he1 := Option.some.inj (hl1'.symm.trans hl1)
            have he2 := Option.some.inj (hl2'.symm.trans hl2)
            subst l1' l2'
            exact Option.some.inj (hw.symm.trans ho)
          | CmpOpPP => contradiction
          | RelOpPP => contradiction
        · intro hw; subst w
          exact PtrDiffOpPP vl1 vl2 σ l1 l2 ly vo hl1 hl2 hp (by exact_mod_cast hsize) ha1 ha2 ho
      iintro !>
      imod HE
      imodintro
      iframe Hσ H
    · icases H with ⟨Ha, -⟩
      ihave Ha' := alloc_alive_loc_mono l1 l2 hp $$ Ha
      imod alloc_alive_loc_to_valid_ptr l2 σ $$ Hb2 Ha' Hσ with %h
      exact False.elim (ha2 h)
  · icases H with ⟨Ha, -⟩
    imod alloc_alive_loc_to_valid_ptr l1 σ $$ Hb1 Ha Hσ with %h
    exact False.elim (ha1 h)

theorem wp_get_member (Φ : val → IProp GF) (vl : val) (l : loc) (sl : struct_layout)
    (n : var_name) (E : CoPset) (hl : val_to_loc vl = some l)
    (hi : is_Some (index_of sl.sl_members n)) :
    loc_in_bounds l (ly_size sl) ⊢ ▷ Φ (val_of_loc (GetMemberLoc l sl n)) -∗
      WP (to_rtexpr (GetMember (Val vl) sl n)) @ E {{ Φ }} := by
  obtain ⟨i, hi⟩ := hi
  have hr : (offset_of_idx sl.sl_members i : Int) ∈ size_t := by
    constructor
    · change 0 ≤ (offset_of_idx sl.sl_members i : Int)
      omega
    · exact offset_of_bound i sl
  obtain ⟨v, hv⟩ := val_of_Z_is_Some none size_t _ hr
  have hz := val_to_of_Z _ size_t v none hv
  have hu : (it_layout u8).ly_size = 1 := rfl
  have hoff := offset_loc_sz1 (it_layout u8) l (offset_of_idx sl.sl_members i) hu
  have he : GetMember (Val vl) sl n = BinOp (PtrOffsetOp (it_layout u8))
      (IntOp size_t) PtrOp (Val v) (Val vl) := by
    simp [GetMember, offset_of, hi, hv]
  have hg : GetMemberLoc l sl n = l +ₗ (offset_of_idx sl.sl_members i : Int) := by
    simp [GetMemberLoc, offset_of, hi]
  rw [he, hg]
  have hb : loc_in_bounds (GF := GF) l (ly_size sl) ⊢
      loc_in_bounds (l offset{it_layout u8}ₗ (offset_of_idx sl.sl_members i : Int)) 0 := by
    rw [hoff]
    exact loc_in_bounds_offset l (l +ₗ (offset_of_idx sl.sl_members i : Int)) (ly_size sl) 0
      rfl (by dsimp [shift_loc]; omega_loc)
      (by have h := offset_of_idx_le_size sl i; dsimp [shift_loc]; omega_loc)
  iintro Hb H
  ihave Hb' := hb $$ Hb
  have hrule := wp_ptr_offset Φ vl l E size_t (offset_of_idx sl.sl_members i) (it_layout u8) v hl hz
  rw [hoff] at hrule
  isimp only [hoff] at Hb'
  iapply hrule $$ Hb' H

theorem wp_get_member_union (Φ : val → IProp GF) (vl : val) (l : loc)
    (ul : union_layout) (n : var_name) (E : CoPset) (hl : val_to_loc vl = some l) :
    loc_in_bounds l (ly_size ul) ⊢ Φ (val_of_loc (GetMemberUnionLoc l ul n)) -∗
      WP (to_rtexpr (GetMemberUnion (Val vl) ul n)) @ E {{ Φ }} := by
  iintro Hb H
  rcases val_of_to_loc vl l hl with he | ⟨_, he⟩
  · subst vl
    simp only [GetMemberUnion, GetMemberUnionLoc]
    iapply wp_value (v := val_of_loc l)
      ⟨by simp only [ToVal.ofVal, of_val, to_rtexpr]⟩
    iexact H
  · subst l
    ihave %⟨id, hp⟩ := loc_in_bounds_has_alloc_id $$ Hb
    cases hp

theorem wp_offset_of (Φ : val → IProp GF) (sl : struct_layout) (m : var_name)
    (i : Nat) (E : CoPset) (ho : offset_of sl.sl_members m = some i) :
    (∀ v, ⌜val_of_Z (i : Int) size_t none = some v⌝ -∗ Φ v) ⊢
      WP (to_rtexpr (OffsetOf sl m)) @ E {{ Φ }} := by
  have hr : (i : Int) ∈ size_t := by
    unfold offset_of at ho
    cases hi : index_of sl.sl_members m with
    | none => simp only [hi, Functor.map, Option.map_none, reduceCtorEq] at ho
    | some j =>
      simp only [hi, Functor.map, Option.map_some, Option.some.injEq] at ho
      subst i
      exact ⟨by change 0 ≤ (offset_of_idx sl.sl_members j : Int); omega, offset_of_bound j sl⟩
  obtain ⟨v, hv⟩ := val_of_Z_is_Some none size_t _ hr
  have he : OffsetOf sl m = Val v := by simp [OffsetOf, ho, hv]
  rw [he]
  iintro H
  iapply wp_value (v := v) ⟨by simp only [ToVal.ofVal, of_val, to_rtexpr]⟩
  iapply H $$ %v %hv

theorem wp_offset_of_union (Φ : val → IProp GF) (ul : union_layout) (m : var_name) (E : CoPset) :
    Φ (i2v 0 size_t) ⊢ WP (to_rtexpr (OffsetOfUnion ul m)) @ E {{ Φ }} := by
  iintro H
  iapply wp_value (v := i2v 0 size_t) ⟨by simp only [ToVal.ofVal, of_val, OffsetOfUnion, to_rtexpr]⟩
  iexact H

end RefinedC.Iris
