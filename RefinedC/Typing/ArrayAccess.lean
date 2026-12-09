import RefinedC.Typing.ArrayStorage
import RefinedC.Typing.ProgramModal
import RefinedC.Typing.AggregatePlaces
/-!
FOLLOWED: RefinedC 2e89846b, typing/array.v:411–466,666–694,945–1006 (BSD).
Array-pointer and sized-array read/write rules preserve unselected elements
and reconstruct the source aggregate. Sized-array place access retains length
and bounds through arbitrary place reconstruction. The rules are stated in upstream's `:-` syntax (`liFromSyntax`
opens their proofs) and the `[instance …]` definitions are instances through `i2p` at upstream's costs.
-/
namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode
variable {GF : BundledGFunctors} [TypeG GF]
/-- array.v:411, in upstream's `:-` form. -/
theorem type_write_array_ptr (l base : loc) (β : OwnState) (ot : op_type) (v : val) (ty : RefinedType GF)
    (ly : layout) (idx : Int) (len : Nat) (T : RefinedType GF → IProp GF) :
    typed_write_end false ⊤ ot v ty l β (array_ptr ly base idx len) T :-
      ∃ tys : List (RefinedType GF),
      exhale (array ly tys).ty_own β base;
      exhale ⌜idx < (tys.length : Int)⌝;
      exhale ⌜len = tys.length⌝;
      ∀ tyl,
      inhale ⌜tys[idx.toNat]? = some tyl⌝;
      tyv ← {typed_write_end false ⊤ ot v ty l β tyl};
      inhale (array ly (tys.set idx.toNat tyv)).ty_own β base;
      {T (array_ptr ly base idx len)} := by
  liFromSyntaxProof
  iintro ⟨%tys,Harr,%hi,%hlen,HT⟩
  iapply typed_write_end_mono_strong false ⊤ ⊤ ot v ty l β (array_ptr ly base idx len) T rfl
  iintro Hv Hptr
  isimp only [array_ptr] at Hptr
  icases Hptr with ⟨%hl,%hly,%hidx,#Hb⟩
  subst l
  imodintro
  have hn : idx.toNat < tys.length := by omega
  let tyl := tys[idx.toNat]
  have hty : tys[idx.toNat]? = some tyl := List.getElem?_eq_some_iff.mpr ⟨hn,rfl⟩
  isimp only [array] at Harr
  icases Harr with ⟨%hbase,#Hbounds,Harr⟩
  ihave ⟨Hl,Hc⟩ := BigSepL.bigSepL_insert_acc hty $$ Harr
  have he : (idx.toNat : Int) = idx := Int.toNat_of_nonneg hidx.1
  isimp only [he] at Hl
  iexists ty,β,tyl,iprop(True); iframe Hv Hl
  isplit; inext; itrivial
  iapply typed_write_end_wand $$ [HT]
  · iapply HT $$ %tyl %hty
  iintro %ty' Hupdate _ Hl
  imodintro; iexists array_ptr ly base idx len
  isplitl []
  · dsimp only [array_ptr]; iframe Hb %hly %hidx; exact pure_intro rfl
  · iapply Hupdate
    dsimp only [array]; rw [List.length_set]; iframe Hbounds %hbase
    iapply Hc
    rw [he]; iexact Hl
/-- array.v:436–437, `[instance type_write_array_ptr]` at `| 10`. -/
@[reducible] def type_write_array_ptr_inst := [instance type_write_array_ptr]
attribute [instance 1001 - 10, li_instance] type_write_array_ptr_inst

/-- array.v:439, in upstream's `:-` form. -/
theorem type_read_array_ptr (l base : loc) (β : OwnState) (ot : op_type) (mc : Bool)
    (ly : layout) (idx : Int) (len : Nat) (T : val → RefinedType GF → RefinedType GF → IProp GF) :
    typed_read_end false ⊤ l β (array_ptr ly base idx len) ot mc T :-
      ∃ tys : List (RefinedType GF),
      exhale (array ly tys).ty_own β base;
      exhale ⌜idx < (tys.length : Int)⌝;
      exhale ⌜len = tys.length⌝;
      ∀ ty,
      inhale ⌜tys[idx.toNat]? = some ty⌝;
      v, tyl, tyv ← {typed_read_end false ⊤ l β ty ot mc};
      inhale (array ly (tys.set idx.toNat tyl)).ty_own β base;
      {T v (array_ptr ly base idx len) tyv} := by
  liFromSyntaxProof
  iintro ⟨%tys,Harr,%hi,%hlen,HT⟩
  iapply typed_read_end_mono_strong false ⊤ ⊤ l β (array_ptr ly base idx len) ot mc T rfl
  iintro Hptr
  isimp only [array_ptr] at Hptr
  icases Hptr with ⟨%hl,%hly,%hidx,#Hb⟩
  subst l
  imodintro
  have hn : idx.toNat < tys.length := by omega
  let ty := tys[idx.toNat]
  have hty : tys[idx.toNat]? = some ty := List.getElem?_eq_some_iff.mpr ⟨hn,rfl⟩
  isimp only [array] at Harr
  icases Harr with ⟨%hbase,#Hbounds,Harr⟩
  ihave ⟨Hl,Hc⟩ := BigSepL.bigSepL_insert_acc hty $$ Harr
  have he : (idx.toNat : Int) = idx := Int.toNat_of_nonneg hidx.1
  isimp only [he] at Hl
  iexists β,ty,iprop(True); iframe Hl
  isplit; inext; itrivial
  iapply typed_read_end_wand $$ [HT]
  · iapply HT $$ %ty %hty
  iintro %v %tyl %tyv Hupdate _ Hl Hv
  imodintro; iexists array_ptr ly base idx len,tyv; iframe Hv
  isplitl []
  · dsimp only [array_ptr]; iframe Hb %hly %hidx; exact pure_intro rfl
  · iapply Hupdate
    dsimp only [array]; rw [List.length_set]; iframe Hbounds %hbase
    iapply Hc
    rw [he]; iexact Hl
/-- array.v:465–466, `[instance type_read_array_ptr]` at `| 10`. -/
@[reducible] def type_read_array_ptr_inst := [instance type_read_array_ptr]
attribute [instance 1001 - 10, li_instance] type_read_array_ptr_inst

/-- array.v:945, in upstream's `:-` form (its `Z.to_nat 0` written `0`, its value). -/
theorem type_write_sized_array (l : loc) (β : OwnState) (ot : op_type) (v : val) (ty : RefinedType GF)
    (ly : layout) (tys : List (RefinedType GF)) (len : Nat) (T : RefinedType GF → IProp GF) :
    typed_write_end false ⊤ ot v ty l β (sized_array ly tys len) T :-
      exhale ⌜0 < len⌝;
      exhale ⌜len = tys.length⌝;
      ∀ tyl,
      inhale ⌜tys[0]? = some tyl⌝;
      tyv ← {typed_write_end false ⊤ ot v ty l β tyl};
      {T (sized_array ly (tys.set 0 tyv) len)} := by
  liFromSyntaxProof
  iintro ⟨%hn,%hlen,HT⟩
  iapply typed_write_end_mono_strong false ⊤ ⊤ ot v ty l β (sized_array ly tys len) T rfl
  iintro Hv Harr; imodintro
  have hi : 0 < tys.length := by omega
  let tyl := tys[0]
  have hty : tys[0]? = some tyl := List.getElem?_eq_some_iff.mpr ⟨hi,rfl⟩
  isimp only [sized_array] at Harr
  icases Harr with ⟨%hly,_,#Hb,Harr⟩
  ihave ⟨Hl,Hc⟩ := BigSepL.bigSepL_insert_acc hty $$ Harr
  isimp only [Int.natCast_zero,offset_loc_0] at Hl
  iexists ty,β,tyl,iprop(True); iframe Hv Hl
  isplit; inext; itrivial
  iapply typed_write_end_wand $$ [HT]
  · iapply HT $$ %tyl %hty
  iintro %ty' HT _ Hl
  imodintro; iexists sized_array ly (tys.set 0 ty') len; iframe HT
  dsimp only [sized_array]; rw [List.length_set]; iframe Hb %hly
  isplit; exact pure_intro hlen.symm
  iapply Hc
  simp only [Int.natCast_zero,offset_loc_0]; iexact Hl
/-- array.v:970–971, `[instance type_write_sized_array]` at `| 10`. -/
@[reducible] def type_write_sized_array_inst := [instance type_write_sized_array]
attribute [instance 1001 - 10, li_instance] type_write_sized_array_inst

/-- array.v:974, in upstream's `:-` form (its `Z.to_nat 0` written `0`, its value). -/
theorem type_read_sized_array (l : loc) (β : OwnState) (ot : op_type) (mc : Bool)
    (ly : layout) (len : Nat) (tys : List (RefinedType GF)) (T : val → RefinedType GF → RefinedType GF → IProp GF) :
    typed_read_end false ⊤ l β (sized_array ly tys len) ot mc T :-
      exhale ⌜0 < len⌝;
      exhale ⌜len = tys.length⌝;
      ∀ ty,
      inhale ⌜tys[0]? = some ty⌝;
      v, tyl, tyv ← {typed_read_end false ⊤ l β ty ot mc};
      {T v (sized_array ly (tys.set 0 tyl) len) tyv} := by
  liFromSyntaxProof
  iintro ⟨%hn,%hlen,HT⟩
  iapply typed_read_end_mono_strong false ⊤ ⊤ l β (sized_array ly tys len) ot mc T rfl
  iintro Harr; imodintro
  have hi : 0 < tys.length := by omega
  let ty := tys[0]
  have hty : tys[0]? = some ty := List.getElem?_eq_some_iff.mpr ⟨hi,rfl⟩
  isimp only [sized_array] at Harr
  icases Harr with ⟨%hly,_,#Hb,Harr⟩
  ihave ⟨Hl,Hc⟩ := BigSepL.bigSepL_insert_acc hty $$ Harr
  isimp only [Int.natCast_zero,offset_loc_0] at Hl
  iexists β,ty,iprop(True); iframe Hl
  isplit; inext; itrivial
  iapply typed_read_end_wand $$ [HT]
  · iapply HT $$ %ty %hty
  iintro %v %tyl %tyv HT _ Hl Hv
  imodintro; iexists sized_array ly (tys.set 0 tyl) len,tyv; iframe HT Hv
  dsimp only [sized_array]; rw [List.length_set]; iframe Hb %hly
  isplit; exact pure_intro hlen.symm
  iapply Hc
  simp only [Int.natCast_zero,offset_loc_0]; iexact Hl
/-- array.v:1001–1002, `[instance type_read_sized_array]` at `| 10`. -/
@[reducible] def type_read_sized_array_inst := [instance type_read_sized_array]
attribute [instance 1001 - 10, li_instance] type_read_sized_array_inst

/-- array.v:666, in upstream's `:-` form. -/
theorem type_place_sized_array (l : loc) (β : OwnState) (ly1 : layout) (it : int_type) (v : val)
    (tyv : RefinedType GF) (tys : List (RefinedType GF)) (ly2 : layout) (len : Nat) (K : List (place_ectx_item GF))
    (T : loc → OwnState → RefinedType GF → (RefinedType GF → RefinedType GF) →
      (RefinedType GF → IProp GF) → IProp GF) :
    typed_place (.BinOpPCtx (PtrOffsetOp ly1) (IntOp it) v tyv :: K) l β (sized_array ly2 tys len) T :-
      inhale tyv.ty_own_val v;
      ∃ i : Int,
      exhale ⌜ly1 = ly2⌝;
      exhale (i @@ int it).ty_own_val v;
      exhale ⌜0 ≤ i⌝;
      exhale ⌜i < (tys.length : Int)⌝;
      ∀ ty : RefinedType GF,
      inhale ⌜tys[i.toNat]? = some ty⌝;
      {typed_place K (l offset{ly2}ₗ i) β ty
        (fun l2 β2 ty2 typ => T l2 β2 ty2 (fun t => sized_array ly2 (tys.set i.toNat (typ t)) len))} := by
  liFromSyntaxProof
  unfold typed_place
  dsimp only [sized_array, place_to_wp, List.foldr_cons, place_item_to_wp]
  iintro HT %Φ ⟨%hly, %hlen0, #Hb, Hl⟩ HΦ Hv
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
  dsimp only [sized_array]
  iframe HR %hly
  rw [List.length_set]
  iframe Hb %hlen0
  iapply Hclose
  rw [hn]
  iexact Hl
/-- array.v:694, `[instance type_place_sized_array]`; cost 0. -/
@[reducible] def type_place_sized_array_inst := [instance type_place_sized_array]
attribute [instance 1001 - 0, li_instance] type_place_sized_array_inst

end RefinedC.Typing
