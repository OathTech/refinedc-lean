import RefinedC.Typing.TypeRelations
import RefinedC.Typing.TypeClasses

/-!
FOLLOWED: RefinedC 2e89846b, typing/optional.v:9–90 (BSD).
The optional record and Optionable classes retain both branches and all type obligations. Proper instances are named pointwise relation laws.
-/

namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode
variable {GF : BundledGFunctors} [TypeG GF]

class Optionable (ty optty : RefinedType GF) (ot1 ot2 : op_type) where
  opt_pre : val → val → IProp GF
  opt_bin_op (bty beq : Bool) (v1 v2 : val) (σ : state) (v : val) :
    ⊢ opt_pre v1 v2 -∗ (if bty then ty.ty_own_val v1 else optty.ty_own_val v1) -∗
      optty.ty_own_val v2 -∗ state_ctx σ -∗
      ⌜eval_bin_op (if beq then EqOp i32 else NeOp i32) ot1 ot2 σ v1 v2 v ↔
        val_of_Z (bool_to_Z (bty ^^ beq)) i32 none = some v⌝

class OptionableAgree (_ty1 _ty2 : RefinedType GF) : Prop where
  optionable_dist : True

@[li_instance] instance (priority := 1001 - 1) optionable_agree_wr1 {A : Type} (r : RType GF A) (p : A) (ty : RefinedType GF)
    [OptionableAgree (ty_of_rty r) ty] : OptionableAgree (p @@ r) ty := ⟨trivial⟩
@[li_instance] instance (priority := 1001 - 1) optionable_agree_wr2 {A : Type} (r : RType GF A) (p : A) (ty : RefinedType GF)
    [OptionableAgree ty (ty_of_rty r)] : OptionableAgree ty (p @@ r) := ⟨trivial⟩
@[li_instance] instance (priority := 1001 - 0) optionable_agree_id (ty : RefinedType GF) : OptionableAgree ty ty := ⟨trivial⟩

@[li_instance] instance (priority := 1001 - 2) optionable_ty_of_rty {A : Type} [Inhabited A] (r : RType GF A) (optty : RefinedType GF)
    (ot1 ot2 : op_type) [∀ x, Optionable (x @@ r) optty ot1 ot2] :
    Optionable (ty_of_rty r) optty ot1 ot2 where
  opt_pre v1 v2 := iprop(∀ x, Optionable.opt_pre (ty := x @@ r) (optty := optty) (ot1 := ot1) (ot2 := ot2) v1 v2)
  opt_bin_op bty beq v1 v2 σ v := by
    iintro Hpre Hv1 Hv2 Hσ
    cases bty with
    | true =>
      isimp only [ite_true, ty_of_rty] at Hv1
      icases Hv1 with ⟨%x, Hv1⟩
      have h := Optionable.opt_bin_op (ty := x @@ r) (optty := optty) (ot1 := ot1) (ot2 := ot2) true beq v1 v2 σ v
      simp only [ite_true] at h
      iapply h $$ [Hpre] Hv1 Hv2 Hσ
      iapply Hpre $$ %x
    | false =>
      have h := Optionable.opt_bin_op (ty := (default : A) @@ r) (optty := optty) (ot1 := ot1) (ot2 := ot2) false beq v1 v2 σ v
      simp only [Bool.false_eq_true, ite_false] at h
      isimp only [Bool.false_eq_true, ite_false] at Hv1
      iapply h $$ [Hpre] Hv1 Hv2 Hσ
      iapply Hpre $$ %(default : A)

def optional_type (ty optty : RefinedType GF) (b : Prop) : RefinedType GF where
  ty_has_op_type ot mt := ty.ty_has_op_type ot mt ∧ optty.ty_has_op_type ot mt
  ty_own β l := iprop((⌜b⌝ ∗ ty.ty_own β l) ∨ (⌜¬b⌝ ∗ optty.ty_own β l))
  ty_own_val v := iprop((⌜b⌝ ∗ ty.ty_own_val v) ∨ (⌜¬b⌝ ∗ optty.ty_own_val v))
  ty_share l E hE := by
    iintro (⟨%hb, H⟩ | ⟨%hb, H⟩)
    · imod ty.ty_share l E hE $$ H with H
      imodintro; ileft; iframe H %hb
    · imod optty.ty_share l E hE $$ H with H
      imodintro; iright; iframe H %hb
  ty_shr_pers _ := inferInstance
  ty_aligned ot mt l h := by
    iintro (⟨_, H⟩ | ⟨_, H⟩)
    · iapply ty.ty_aligned ot mt l h.1 $$ H
    · iapply optty.ty_aligned ot mt l h.2 $$ H
  ty_size_eq ot mt v h := by
    iintro (⟨_, H⟩ | ⟨_, H⟩)
    · iapply ty.ty_size_eq ot mt v h.1 $$ H
    · iapply optty.ty_size_eq ot mt v h.2 $$ H
  ty_deref ot mt l h := by
    iintro (⟨%hb, H⟩ | ⟨%hb, H⟩)
    · ihave ⟨%v, Hl, Hv⟩ := ty.ty_deref ot mt l h.1 $$ H
      iexists v; iframe Hl; ileft; iframe Hv %hb
    · ihave ⟨%v, Hl, Hv⟩ := optty.ty_deref ot mt l h.2 $$ H
      iexists v; iframe Hl; iright; iframe Hv %hb
  ty_ref ot mt l v h := by
    iintro Hly Hl (⟨%hb, Hv⟩ | ⟨%hb, Hv⟩)
    · ileft; iframe %hb
      iapply ty.ty_ref ot mt l v h.1 $$ Hly Hl Hv
    · iright; iframe %hb
      iapply optty.ty_ref ot mt l v h.2 $$ Hly Hl Hv
  ty_memcast_compat v ot mt st h := by
    iintro (⟨%hb, H⟩ | ⟨%hb, H⟩)
    · cases mt with
      | MCNone => itrivial
      | MCCopy =>
        ileft; iframe %hb
        iapply ty.ty_memcast_compat v ot .MCCopy st h.1 $$ H
      | MCId => iapply ty.ty_memcast_compat v ot .MCId st h.1 $$ H
    · cases mt with
      | MCNone => itrivial
      | MCCopy =>
        iright; iframe %hb
        iapply optty.ty_memcast_compat v ot .MCCopy st h.2 $$ H
      | MCId => iapply optty.ty_memcast_compat v ot .MCId st h.2 $$ H

/-- optional.v:83: `optional`. Refined by a proposition `b`: `b @@ optional ty optty` is `ty` when `b` holds and
`optty` when it does not. Its usual use is a pointer that may be null, `b @@ optional (&own ty) null`. -/
def optional (ty optty : RefinedType GF) : RType GF Prop := ⟨optional_type ty optty⟩

/-- optional.v:75: `Proper ((⊑) ==> (⊑) ==> (=) ==> (⊑)) optional_type` — the conclusion over the head `optional_type`
the instance names (the `b @@ optional ty1 ot1` spelling, the same
term up to δ, meets no goal under `f_equiv'`'s `apply` after `unfold_type_equiv`'s `@@` arm; the `(=)` premise folded
into the shared `b`). -/
@[li_proper optional_type] theorem optional_type_le {ty1 ty2 ot1 ot2 : RefinedType GF}
    (ht : TypeLe ty1 ty2) (ho : TypeLe ot1 ot2) (b : Prop) :
    TypeLe (optional_type ty1 ot1 b) (optional_type ty2 ot2 b) := by
  constructor
  · intro β l
    dsimp only [optional_type]
    iintro (⟨Hb, H⟩ | ⟨Hb, H⟩)
    · ileft; iframe Hb; iapply ht.own β l $$ H
    · iright; iframe Hb; iapply ho.own β l $$ H
  · intro v
    dsimp only [optional_type]
    iintro (⟨Hb, H⟩ | ⟨Hb, H⟩)
    · ileft; iframe Hb; iapply ht.value v $$ H
    · iright; iframe Hb; iapply ho.value v $$ H

/-- optional.v:77: `Proper ((≡) ==> (≡) ==> (=) ==> (≡)) optional_type` (the conclusion over the head, as above). -/
@[li_proper optional_type] theorem optional_type_proper {ty1 ty2 ot1 ot2 : RefinedType GF}
    (ht : TypeEquiv ty1 ty2) (ho : TypeEquiv ot1 ot2) (b : Prop) :
    TypeEquiv (optional_type ty1 ot1 b) (optional_type ty2 ot2 b) :=
  Iris.Std.antisymm (optional_type_le (type_le_of_equiv ht) (type_le_of_equiv ho) b)
    (optional_type_le (type_le_of_equiv (type_equiv_symm ht)) (type_le_of_equiv (type_equiv_symm ho)) b)

@[li_instance] instance (priority := 1001 - 2) optional_loc_in_bounds (ty optty : RefinedType GF) (b : Prop) (β : OwnState) (n : Nat)
    [LocInBounds ty β n] [LocInBounds optty β n] : LocInBounds (b @@ optional ty optty) β n where
  loc_in_bounds_in_bounds l := by
    dsimp only [with_refinement_mk, optional, optional_type]
    iintro (⟨_, H⟩ | ⟨_, H⟩)
    · iapply LocInBounds.loc_in_bounds_in_bounds l $$ H
    · iapply LocInBounds.loc_in_bounds_in_bounds l $$ H

end RefinedC.Typing
