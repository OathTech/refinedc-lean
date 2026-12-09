import RefinedC.Typing.TypeOwnership
import RefinedC.Typing.TypeClasses
import RefinedC.Typing.TypeRelations

/-!
FOLLOWED: RefinedC 2e89846b, typing/array.v:9–114; typing/singleton.v:172–178 (BSD).
The array record retains its full layout and element-type conditions. array_val names its source value predicate; helpers factor the dereference/reference obligations. Forall uses list membership, and list insertion uses List.set. The place marker is the source singleton type used by array_get_type.
-/

namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode
variable {GF : BundledGFunctors} [TypeG GF]

def array_val (ly : layout) (tys : List (RefinedType GF)) (v : val) : IProp GF := iprop%
  ⌜has_layout_val v (mk_array_layout ly tys.length)⌝ ∗
    [∗list] v';ty ∈ reshape (List.replicate tys.length ly.ly_size) v;tys, ty.ty_own_val v'

private theorem array_deref (ly : layout) (tys : List (RefinedType GF)) (l : loc)
    (ht : ∀ ty ∈ tys, ty.ty_has_op_type (UntypedOp ly) .MCNone) :
    loc_in_bounds l (ly.ly_size * tys.length) ∗
      ([∗list] i ↦ ty ∈ tys, ty.ty_own .Own (l offset{ly}ₗ (i : Int))) ⊢
      ∃ v, heap_mapsto l 1 v ∗ array_val ly tys v := by
  have hoff (l : loc) : l offset{ly}ₗ 1 = l +ₗ (ly.ly_size : Int) := by
    simpa only [Int.natCast_one] using offset_loc_1 l ly
  induction tys generalizing l with
  | nil =>
    simp only [List.length_nil, Nat.mul_zero, BigSepL.bigSepL_nil.to_eq]
    iintro ⟨Hb, _⟩
    iexists []
    rw [(heap_mapsto_nil l 1).to_eq]
    iframe Hb
    unfold array_val
    simp only [List.length_nil, List.replicate_zero, reshape, BigSepL2.bigSepL2_nil.to_eq]
    isplit
    · exact pure_intro rfl
    · itrivial
  | cons ty tys ih =>
    simp only [List.length_cons, BigSepL.bigSepL_cons.to_eq, Int.natCast_zero, offset_loc_0,
      offset_loc_S]
    iintro ⟨#Hb, Hty, Htys⟩
    ihave ⟨%v, Hl, Hv⟩ := ty.ty_deref (UntypedOp ly) .MCNone l (ht ty (by simp)) $$ Hty
    ihave %hlen := ty.ty_size_eq (UntypedOp ly) .MCNone v (ht ty (by simp)) $$ Hv
    ihave Htail := ih (l offset{ly}ₗ 1) (fun t h => ht t (by simp [h])) $$ [Htys]
    · iframe Htys
      rw [hoff]
      isimp only [Nat.mul_succ, Nat.add_comm (ly.ly_size * tys.length),
        ← (loc_in_bounds_split l ly.ly_size (ly.ly_size * tys.length)).to_eq] at Hb
      icases Hb with ⟨_, Hb⟩; iexact Hb
    icases Htail with ⟨%vs, Hls, Hvs⟩
    isimp only [array_val] at Hvs
    icases Hvs with ⟨%hlenvs, Hvs⟩
    iexists (v ++ vs)
    change v.length = ly.ly_size at hlen
    rw [(heap_mapsto_app l v vs 1).to_eq, hlen, ← hoff]
    iframe Hl Hls
    unfold array_val
    simp only [List.length_cons, List.replicate_succ, reshape,
      List.take_left' hlen, List.drop_left' hlen, BigSepL2.bigSepL2_cons.to_eq]
    iframe Hv Hvs
    ipureintro
    change (v ++ vs).length = ly.ly_size * (tys.length + 1)
    change v.length = ly.ly_size at hlen
    change vs.length = ly.ly_size * tys.length at hlenvs
    rw [List.length_append, hlen, hlenvs, Nat.mul_succ, Nat.add_comm]

private theorem array_ref (ly : layout) (tys : List (RefinedType GF)) (l : loc) (v : val)
    (hwf : layout_wf ly) (hl : has_layout_loc l (mk_array_layout ly tys.length))
    (ht : ∀ ty ∈ tys, ty.ty_has_op_type (UntypedOp ly) .MCNone) :
    heap_mapsto l 1 v ⊢ array_val ly tys v -∗ loc_in_bounds l (ly.ly_size * tys.length) ∗
      [∗list] i ↦ ty ∈ tys, ty.ty_own .Own (l offset{ly}ₗ (i : Int)) := by
  have hoff (l : loc) : l offset{ly}ₗ 1 = l +ₗ (ly.ly_size : Int) := by
    simpa only [Int.natCast_one] using offset_loc_1 l ly
  induction tys generalizing l v with
  | nil =>
    unfold array_val
    simp only [List.length_nil, Nat.mul_zero, BigSepL.bigSepL_nil.to_eq]
    iintro Hl ⟨%hv, _⟩
    isplit
    · iapply heap_mapsto_loc_in_bounds_0 l 1 v $$ Hl
    · itrivial
  | cons ty tys ih =>
    unfold array_val
    simp only [List.length_cons, List.replicate_succ, reshape, BigSepL2.bigSepL2_cons.to_eq,
      BigSepL.bigSepL_cons.to_eq, Int.natCast_zero, offset_loc_0, offset_loc_S]
    iintro Hl ⟨%hv, Hty, Htys⟩
    have hlen : (v.take ly.ly_size).length = ly.ly_size := by
      rw [List.length_take, Nat.min_eq_left]
      change v.length = ly.ly_size * (tys.length + 1) at hv
      rw [hv, Nat.mul_succ]
      omega
    change v.length = ly.ly_size * (tys.length + 1) at hv
    ihave #Hb := heap_mapsto_loc_in_bounds l 1 v $$ Hl
    ihave Hsplit := (heap_mapsto_app l (v.take ly.ly_size) (v.drop ly.ly_size) 1).mp
    isimp only [List.take_append_drop, hlen] at Hsplit
    ihave ⟨Hl1, Hl2⟩ := Hsplit $$ Hl
    isplitl []
    · isimp only [hv] at Hb; iexact Hb
    isplitl [Hl1 Hty]
    · iapply ty.ty_ref (UntypedOp ly) .MCNone l (v.take ly.ly_size) (ht ty (by simp)) $$ %hl Hl1 Hty
    · rw [hoff]
      have hl' := has_layout_loc_ly_mult_offset l ly tys.length hwf hl
      ihave Htail := ih (l +ₗ (ly.ly_size : Int)) (v.drop ly.ly_size) hl'
        (fun t h => ht t (by simp [h])) $$ Hl2 [Htys]
      · unfold array_val
        iframe Htys
        ipureintro
        change (v.drop ly.ly_size).length = ly.ly_size * tys.length
        rw [List.length_drop]
        change v.length = ly.ly_size * (tys.length + 1) at hv
        rw [hv, Nat.mul_succ]
        omega
      · icases Htail with ⟨_, Htail⟩; iexact Htail

def array (ly : layout) (tys : List (RefinedType GF)) : RefinedType GF where
  ty_has_op_type ot mt := ot = UntypedOp (mk_array_layout ly tys.length) ∧ mt = .MCNone ∧ layout_wf ly ∧
    ∀ ty ∈ tys, ty.ty_has_op_type (UntypedOp ly) .MCNone
  ty_own β l := iprop(⌜has_layout_loc l ly⌝ ∗ loc_in_bounds l (ly.ly_size * tys.length) ∗
    [∗list] i ↦ ty ∈ tys, ty.ty_own β (l offset{ly}ₗ (i : Int)))
  ty_own_val := array_val ly tys
  ty_share l E hE := by
    iintro ⟨Hly, Hb, Htys⟩
    iframe Hly Hb
    iapply BigSepL2.bigSepL_fupd
    iapply BigSepL.bigSepL_impl $$ Htys
    iintro !> %i %ty %_ Hty
    iapply ty.ty_share _ E hE $$ Hty
  ty_shr_pers _ := inferInstance
  ty_aligned ot _ l h := by
    rw [h.1]
    iintro ⟨%hval, _⟩; exact pure_intro hval
  ty_size_eq ot _ v h := by
    rw [h.1]
    unfold array_val
    iintro ⟨%hval, _⟩; exact pure_intro hval
  ty_deref ot mt l h := by
    iintro ⟨_, H⟩
    iapply array_deref ly tys l h.2.2.2 $$ H
  ty_ref ot mt l v h := by
    rw [h.1]
    iintro %hl Hl Hv
    have hl0 : has_layout_loc l ly := hl
    iframe %hl0
    iapply array_ref ly tys l v h.2.2.1 hl h.2.2.2 $$ Hl Hv
  ty_memcast_compat _ _ mt _ h := by
    rw [h.2.1]
    iintro _; itrivial

def place (p : loc) : RefinedType GF where
  ty_has_op_type _ _ := False
  ty_own _ l := iprop(⌜p = l⌝)
  ty_own_val _ := iprop(True)
  ty_share _ _ _ := by iintro H; imodintro; iexact H
  ty_shr_pers _ := inferInstance
  ty_aligned _ _ _ h := h.elim
  ty_size_eq _ _ _ h := h.elim
  ty_deref _ _ _ h := h.elim
  ty_ref _ _ _ _ h := h.elim
  ty_memcast_compat _ _ _ _ h := h.elim

private theorem array_lengths {xs ys : List (RefinedType GF)} (h : Forall2 TypeLe xs ys) :
    xs.length = ys.length := by
  induction h with
  | nil => rfl
  | @cons x y xs ys h hs ih => simp only [List.length_cons, ih]

private theorem array_cells_le (ly : layout) (l : loc) (β : OwnState)
    {xs ys : List (RefinedType GF)} (h : Forall2 TypeLe xs ys) :
    ([∗list] i ↦ ty ∈ xs, ty.ty_own β (l offset{ly}ₗ (i : Int))) ⊢
      [∗list] i ↦ ty ∈ ys, ty.ty_own β (l offset{ly}ₗ (i : Int)) := by
  induction h generalizing l with
  | nil => exact .rfl
  | @cons x y xs ys h hs ih =>
    simp only [BigSepL.bigSepL_cons.to_eq, Int.natCast_zero, offset_loc_0, offset_loc_S]
    iintro ⟨H, Hs⟩
    isplitl [H]
    · iapply h.own β l $$ H
    · iapply ih (l offset{ly}ₗ 1) $$ Hs

private theorem array_values_le (ly : layout) (v : val) {xs ys : List (RefinedType GF)}
    (h : Forall2 TypeLe xs ys) : array_val ly xs v ⊢ array_val ly ys v := by
  induction h generalizing v with
  | nil => exact .rfl
  | @cons x y xs ys h hs ih =>
    unfold array_val
    have hlen := array_lengths hs
    simp only [List.length_cons, List.replicate_succ, reshape, BigSepL2.bigSepL2_cons.to_eq]
    iintro ⟨%hv, H, Hs⟩
    isplit
    · exact pure_intro (by rw [← hlen]; exact hv)
    isplitl [H]
    · iapply h.value (v.take ly.ly_size) $$ H
    · ihave Htail := ih (v.drop ly.ly_size) $$ [Hs]
      · unfold array_val
        iframe Hs
        ipureintro
        change (v.drop ly.ly_size).length = ly.ly_size * xs.length
        change v.length = ly.ly_size * (xs.length + 1) at hv
        rw [List.length_drop, hv, Nat.mul_succ]
        omega
      · isimp only [array_val] at Htail
        icases Htail with ⟨_, Htail⟩; iexact Htail

@[li_proper array] theorem array_le (ly : layout) {xs ys : List (RefinedType GF)} (h : Forall2 TypeLe xs ys) :
    TypeLe (array ly xs) (array ly ys) := by
  constructor
  · intro β l
    dsimp only [array]
    iintro ⟨Hly, Hb, Htys⟩
    rw [← array_lengths h]
    iframe Hly Hb
    iapply array_cells_le ly l β h $$ Htys
  · intro v
    exact array_values_le ly v h

@[li_proper array] theorem array_proper (ly : layout) {xs ys : List (RefinedType GF)} (h : Forall2 TypeEquiv xs ys) :
    TypeEquiv (array ly xs) (array ly ys) :=
  type_le_equiv_list (array ly) (fun _ _ h => array_le ly h) xs ys h

@[li_instance] instance (priority := 1001 - 0) array_loc_in_bounds (ly : layout) (β : OwnState) (tys : List (RefinedType GF)) :
    LocInBounds (array ly tys) β (ly.ly_size * tys.length) where
  loc_in_bounds_in_bounds _ := by dsimp only [array]; iintro ⟨_, Hb, _⟩; iexact Hb

theorem array_get_type (i : Nat) (ly : layout) (tys : List (RefinedType GF)) (ty : RefinedType GF)
    (l : loc) (β : OwnState) (hi : tys[i]? = some ty) :
    (array ly tys).ty_own β l ⊢ ty.ty_own β (l offset{ly}ₗ (i : Int)) ∗
      (array ly (tys.set i (place (l offset{ly}ₗ (i : Int))))).ty_own β l := by
  dsimp only [array]
  iintro ⟨Hly, Hb, Htys⟩
  ihave ⟨Hty, Hclose⟩ := BigSepL.bigSepL_insert_acc hi $$ Htys
  iframe Hty Hly
  rw [List.length_set]
  iframe Hb
  iapply Hclose
  dsimp only [place]
  exact pure_intro rfl

theorem array_put_type (i : Nat) (ly : layout) (tys : List (RefinedType GF)) (ty : RefinedType GF)
    (l : loc) (β : OwnState) :
    ty.ty_own β (l offset{ly}ₗ (i : Int)) ⊢ (array ly tys).ty_own β l -∗
      (array ly (tys.set i ty)).ty_own β l := by
  dsimp only [array]
  iintro Hty ⟨Hly, Hb, Htys⟩
  iframe Hly
  rw [List.length_set]
  iframe Hb
  by_cases hi : i < tys.length
  · ihave ⟨_, Hclose⟩ := BigSepL.bigSepL_insert_acc (List.getElem?_eq_some_iff.mpr ⟨hi, rfl⟩) $$ Htys
    iapply Hclose $$ Hty
  · rw [List.set_eq_of_length_le (by omega : tys.length ≤ i)]
    iexact Htys

end RefinedC.Typing
