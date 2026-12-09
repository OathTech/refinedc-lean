import RefinedC.Typing.Places
import RefinedC.Typing.Struct
import RefinedC.Typing.Array
import RefinedC.Iris.PointerLifting

/-!
FOLLOWED: RefinedC 2e89846b, typing/struct.v:337–358 and
 typing/array.v:329–358 (BSD). Syntax wrappers are expanded to their logical
premises. Selected-field/element replacement rebuilds the enclosing aggregate,
retaining bounds, alignment and all other ownership. List insertion is List.set.
-/

namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode Iris.ProgramLogic
variable {GF : BundledGFunctors} [TypeG GF]

-- Source struct.v place update.
theorem type_place_struct (K : List (place_ectx_item GF)) (β1 : OwnState)
    (tys : List (RefinedType GF)) (sl : struct_layout) (n : var_name) (l : loc)
    (T : loc → OwnState → RefinedType GF → (RefinedType GF → RefinedType GF) →
      (RefinedType GF → IProp GF) → IProp GF) :
    (∃ i ty1, ⌜field_index_of sl.sl_members n = some i⌝ ∗ ⌜tys[i]? = some ty1⌝ ∗
      typed_place K (GetMemberLoc l sl n) β1 ty1
        (fun l2 β ty2 typ R => T l2 β ty2 (fun t => struct sl (tys.set i (typ t))) R)) ⊢
    typed_place (.GetMemberPCtx sl n :: K) l β1 (struct sl tys) T := by
  unfold typed_place
  dsimp only [struct, place_to_wp, List.foldr_cons, place_item_to_wp]
  iintro ⟨%i, %ty1, %hi, %hty, HP⟩ %Φ ⟨%hly, %hlen, #Hb, Hs⟩ HΦ
  obtain ⟨j, hj⟩ := field_index_of_to_index_of n sl.sl_members i hi
  iapply wp_get_member _ (val_of_loc l) l sl n ⊤ (val_to_of_loc l) ⟨j, hj⟩ $$ [Hb] [HP Hs HΦ]
  · dsimp only [layout_of]; iexact Hb
  iintro !>
  iexists GetMemberLoc l sl n
  isplit; exact pure_intro rfl
  have hlookup := pad_struct_lookup_field sl.sl_members tys (uninit (GF := GF)) i j n ty1 hj hi hty
  ihave ⟨Hl, Hclose⟩ := BigSepL.bigSepL_insert_acc hlookup $$ Hs
  have hoff : GetMemberLoc l sl n = l +ₗ (offset_of_idx sl.sl_members j : Int) := by
    simp [GetMemberLoc, offset_of, hj]
  isimp only [← hoff] at Hl
  iapply HP $$ Hl [Hclose HΦ]
  iintro %l2 %β2 %ty2 %typ %R Hl Hc HT
  iapply HΦ $$ Hl [Hclose Hc] HT
  iintro %ty' Hl
  imod Hc $$ Hl with ⟨Hl, HR⟩
  imodintro
  dsimp only [struct]
  iframe HR %hly
  isplit
  · exact pure_intro (by rw [List.length_set]; exact hlen)
  iframe Hb
  have hins := pad_struct_insert_field sl.sl_members tys (uninit (GF := GF)) i j n (typ ty') hj hi
    (List.getElem?_eq_some_iff.mp hty).1
  change (pad_struct sl.sl_members tys uninit).set j (typ ty') =
    pad_struct sl.sl_members (tys.set i (typ ty')) uninit at hins
  rw [← hins]
  iapply Hclose
  isimp only [hoff] at Hl
  iexact Hl

-- Source array.v:329–358, in upstream's `:-` form.

/-- struct.v:357, `| 10`. -/
@[reducible] def type_place_struct_inst := [instance type_place_struct]
attribute [instance 1001 - 10, li_instance] type_place_struct_inst

/-- array.v:329, in upstream's `:-` form. -/
theorem type_place_array (l : loc) (β : OwnState) (ly1 : layout) (it : int_type) (v : val)
    (tyv : RefinedType GF) (tys : List (RefinedType GF)) (ly2 : layout) (K : List (place_ectx_item GF))
    (T : loc → OwnState → RefinedType GF → (RefinedType GF → RefinedType GF) →
      (RefinedType GF → IProp GF) → IProp GF) :
    typed_place (.BinOpPCtx (PtrOffsetOp ly1) (IntOp it) v tyv :: K) l β (array ly2 tys) T :-
      inhale tyv.ty_own_val v;
      ∃ i : Int,
      exhale ⌜ly1 = ly2⌝;
      exhale (i @@ int it).ty_own_val v;
      exhale ⌜0 ≤ i⌝;
      exhale ⌜i < (tys.length : Int)⌝;
      ∀ ty : RefinedType GF,
      inhale ⌜tys[i.toNat]? = some ty⌝;
      {typed_place K (l offset{ly2}ₗ i) β ty
        (fun l2 β2 ty2 typ => T l2 β2 ty2 (fun t => array ly2 (tys.set i.toNat (typ t))))} := by
  liFromSyntaxProof
  unfold typed_place
  dsimp only [array, place_to_wp, List.foldr_cons, place_item_to_wp]
  iintro HT %Φ ⟨%hly, #Hb, Hl⟩ HΦ Hv
  icases HT $$ Hv with ⟨%i, %hlyeq, Hv, %hi, %hlen, HP⟩
  subst ly1
  have hil : i.toNat < tys.length := by omega
  let ty := tys[i.toNat]
  have hty : tys[i.toNat]? = some ty := List.getElem?_eq_some_iff.mpr ⟨hil, rfl⟩
  isimp only [with_refinement_mk, int, int_inner_type] at Hv
  icases Hv with %hv
  iapply wp_ptr_offset _ (val_of_loc l) l ⊤ it i ly2 v (val_to_of_loc l) hv $$ [Hb] [HP Hl HΦ]
  · iapply loc_in_bounds_offset l (l offset{ly2}ₗ i) (ly2.ly_size * tys.length) 0 rfl ?_ ?_ $$ Hb
    · have hp := Int.mul_nonneg (Int.natCast_nonneg ly2.ly_size) hi
      dsimp only [offset_loc, shift_loc]; omega_loc
    · have hm := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hlen) (Int.natCast_nonneg ly2.ly_size)
      dsimp only [offset_loc, shift_loc]
      rw [Int.natCast_mul]
      omega_loc
  iintro !>
  iexists l offset{ly2}ₗ i
  isplit; exact pure_intro rfl
  ihave ⟨Hl, Hclose⟩ := BigSepL.bigSepL_insert_acc hty $$ Hl
  have hn : (i.toNat : Int) = i := Int.toNat_of_nonneg hi
  isimp only [hn] at Hl
  iapply HP $$ %ty %hty Hl [Hclose HΦ]
  iintro %l2 %β2 %ty2 %typ %R Hl Hc HT
  iapply HΦ $$ Hl [Hclose Hc] HT
  iintro %ty' Hl
  imod Hc $$ Hl with ⟨Hl, HR⟩
  imodintro
  dsimp only [array]
  iframe HR %hly
  rw [List.length_set]
  iframe Hb
  iapply Hclose
  rw [hn]
  iexact Hl
/-- array.v:357, `[instance type_place_array]`; cost 0. -/
@[reducible] def type_place_array_inst := [instance type_place_array]
attribute [instance 1001 - 0, li_instance] type_place_array_inst

end RefinedC.Typing
