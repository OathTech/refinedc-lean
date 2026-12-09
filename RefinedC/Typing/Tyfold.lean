import RefinedC.Typing.Singleton
import RefinedC.Typing.OptionalExtras
import RefinedC.Typing.Constrained
import RefinedC.Typing.Exist
/-!
FOLLOWED: RefinedC 2e89846b, typing/tyfold.v (BSD). The record, the five rules and their registrations through `i2p`
at upstream's costs. The dictionary: `default l (last ls)` ↦ `ls.getLast?.getD l`, stdpp's `maybe2 cons
tys` ↦ the counterpart `maybe2_cons tys` (`RefinedC/Lithium/base.lean`), `f <$> tys` ↦ `tys.map f`; upstream's `Local Typeclasses Transparent own_constrained
persistent_own_constraint` serves its proofs only (here `dsimp`). The private lemmas are proof tooling.
-/
namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode
variable {GF : BundledGFunctors} [TypeG GF]
def tyfold_type (tys : List (RefinedType GF → RefinedType GF)) (base : RefinedType GF) (ls : List loc) : RefinedType GF where
  ty_own β l := iprop(⌜ls.length = tys.length⌝ ∗
    ([∗list] i ↦ ty ∈ tys,∃ l1 l2,⌜(l :: ls)[i]? = some l1⌝ ∗ ⌜ls[i]? = some l2⌝ ∗ (ty (place l2)).ty_own β l1) ∗
    base.ty_own β (ls.getLast?.getD l))
  ty_has_op_type _ _ := False
  ty_own_val _ := iprop(True)
  ty_share l E hE := by
    iintro ⟨%hlen,Htys,Hb⟩
    imod base.ty_share _ E hE $$ Hb with Hb
    iframe Hb %hlen
    iapply BigSepL2.bigSepL_fupd
    iapply BigSepL.bigSepL_impl $$ Htys
    iintro !> %i %ty %_ ⟨%l1,%l2,%h1,%h2,H⟩
    imod (ty (place l2)).ty_share l1 E hE $$ H with H
    imodintro; iexists l1,l2; iframe H %h1 %h2
  ty_shr_pers _ := inferInstance
  ty_aligned _ _ _ h := h.elim
  ty_size_eq _ _ _ h := h.elim
  ty_deref _ _ _ h := h.elim
  ty_ref _ _ _ _ h := h.elim
  ty_memcast_compat _ _ _ _ h := h.elim

def tyfold (tys : List (RefinedType GF → RefinedType GF)) (base : RefinedType GF) : RType GF (List loc) :=
  ⟨tyfold_type tys base⟩
private theorem tyfold_last_cons (l l2 : loc) (ls : List loc) :
    ((l2 :: ls).getLast?).getD l = ls.getLast?.getD l2 := by
  cases ls with
  | nil => rfl
  | cons a ls => simp only [List.getLast?_cons,Option.getD_some]

private theorem tyfold_cons_own (l l2 : loc) (ls : List loc) (β : OwnState)
    (ty : RefinedType GF → RefinedType GF) (tys : List (RefinedType GF → RefinedType GF)) (b : RefinedType GF) :
    ((l2 :: ls) @@ tyfold (ty :: tys) b).ty_own β l ⊣⊢
      iprop((ty (place l2)).ty_own β l ∗ (ls @@ tyfold tys b).ty_own β l2) := by
  dsimp only [with_refinement_mk, tyfold, tyfold_type]
  simp only [List.length_cons,BigSepL.bigSepL_cons.to_eq,List.getElem?_cons_zero,List.getElem?_cons_succ,
    tyfold_last_cons,Nat.add_right_cancel_iff]
  constructor
  · iintro ⟨%hlen,⟨⟨%l1,%l2',%h1,%h2,H⟩,Htys⟩,Hb⟩
    cases Option.some.inj h1
    cases Option.some.inj h2
    iframe H Htys Hb %hlen
  · iintro ⟨H,%hlen,Htys,Hb⟩
    iframe Htys Hb %hlen
    iexists l,l2; iframe H
    isplit <;> exact pure_intro rfl

/-- tyfold.v:30: upstream's statement, the optional's refinement `maybe2 cons tys` over the counterpart `maybe2_cons`. -/
theorem simplify_hyp_place_tyfold_optional (l : loc) (β : OwnState) (ls : List loc)
    (tys : List (RefinedType GF → RefinedType GF)) (b : RefinedType GF) (M : LiModal GF) (T : IProp GF) :
    iprop(((maybe2_cons tys) @@ optionalO
      (fun (p : (RefinedType GF → RefinedType GF) × List (RefinedType GF → RefinedType GF)) =>
        ty_of_rty (tyexists (fun (l2 : loc) => ty_of_rty (tyexists (fun (ls2 : List loc) =>
          constrained (own_constrained (tyown_constraint l2 (ls2 @@ tyfold p.2 b)) (p.1 (place l2)))
            (iprop(⌜ls = l2 :: ls2⌝)))))))
      b).ty_own β l -∗ M.li_modal T) ⊢
      simplify_hyp ((ls @@ tyfold tys b).ty_own β l) M T := by
  unfold simplify_hyp
  iintro HT H
  have hlen : (ls @@ tyfold tys b).ty_own β l ⊢ ⌜ls.length = tys.length⌝ := by
    dsimp only [with_refinement_mk, tyfold, tyfold_type]; iintro ⟨H,_⟩; iexact H
  ihave %hlen := hlen $$ H
  iapply HT
  cases tys with
  | nil =>
    have he : ls = [] := by cases ls <;> simp_all
    subst ls
    dsimp only [with_refinement_mk, optionalO, optionalO_type,Option.elim,maybe2_cons]
    isimp only [with_refinement_mk, tyfold, tyfold_type,BigSepL.bigSepL_nil.to_eq,List.getLast?_nil,Option.getD_none] at H
    icases H with ⟨_,_,H⟩; iexact H
  | cons ty tys =>
    cases ls with
    | nil => simp only [List.length_nil,List.length_cons] at hlen; omega
    | cons l2 ls2 =>
      ihave ⟨H1,H2⟩ := (tyfold_cons_own l l2 ls2 β ty tys b).mp $$ H
      dsimp only [with_refinement_mk, optionalO, optionalO_type,Option.elim,maybe2_cons,ty_of_rty,tyexists,with_refinement_mk, tyexists, tyexists_type]
      simp only [ty_exists_rty_eq]
      dsimp only [ty_exists_rty_def,constrained,own_constrained,tyown_constraint,persistent_own_constraint]
      iexists l2,ls2; iframe H1 H2
      iintro !>; exact pure_intro rfl
/-- tyfold.v:43, `[instance simplify_hyp_place_tyfold_optional with 50%N]`; cost 0. -/
@[reducible] def simplify_hyp_place_tyfold_optional_inst := [instance simplify_hyp_place_tyfold_optional with 50]
attribute [instance 1001 - 0, li_instance] simplify_hyp_place_tyfold_optional_inst

theorem simplify_goal_place_tyfold_nil (l : loc) (β : OwnState) (ls : List loc) (b : RefinedType GF)
    (M : LiModal GF) (T : IProp GF) :
    iprop(⌜ls = []⌝ ∗ b.ty_own β l ∗ T) ⊢ simplify_goal M ((ls @@ tyfold [] b).ty_own β l) T := by
  unfold simplify_goal
  refine Entails.trans ?_ (M.li_modal_intro _)
  iintro ⟨%he,H,HT⟩; subst ls; iframe HT
  dsimp only [with_refinement_mk, tyfold, tyfold_type]
  simp only [List.length_nil,BigSepL.bigSepL_nil.to_eq,List.getLast?_nil,Option.getD_none,emp_sep.to_eq]
  iframe H
/-- tyfold.v:50, `[instance simplify_goal_place_tyfold_nil with 0%N]`; cost 0. -/
@[reducible] def simplify_goal_place_tyfold_nil_inst := [instance simplify_goal_place_tyfold_nil with 0]
attribute [instance 1001 - 0, li_instance] simplify_goal_place_tyfold_nil_inst

theorem simplify_goal_place_tyfold_cons (l : loc) (β : OwnState) (ls : List loc)
    (ty : RefinedType GF → RefinedType GF) (tys : List (RefinedType GF → RefinedType GF)) (b : RefinedType GF)
    (M : LiModal GF) (T : IProp GF) :
    iprop(∃ l2 ls2,⌜ls = l2 :: ls2⌝ ∗ (ty (place l2)).ty_own β l ∗ (ls2 @@ tyfold tys b).ty_own β l2 ∗ T) ⊢
      simplify_goal M ((ls @@ tyfold (ty :: tys) b).ty_own β l) T := by
  unfold simplify_goal
  refine Entails.trans ?_ (M.li_modal_intro _)
  iintro ⟨%l2,%ls2,%he,H1,H2,HT⟩; subst ls; iframe HT
  iapply (tyfold_cons_own l l2 ls2 β ty tys b).mpr $$ [H1 H2]
  iframe H1 H2
/-- tyfold.v:62, `[instance simplify_goal_place_tyfold_cons with 0%N]`; cost 0. -/
@[reducible] def simplify_goal_place_tyfold_cons_inst := [instance simplify_goal_place_tyfold_cons with 0]
attribute [instance 1001 - 0, li_instance] simplify_goal_place_tyfold_cons_inst

theorem subsume_tyfold_eq {A : Type} (M : LiModal GF) (l : loc) (β : OwnState) (ls1 : List loc)
    (ls2 : A → List loc) (tys : List (RefinedType GF → RefinedType GF)) (b1 : RefinedType GF)
    (b2 : A → RefinedType GF) (T : A → IProp GF) :
    iprop(b1.ty_own β (ls1.getLast?.getD l) -∗ M.li_modal (iprop(∃ x,⌜ls1 = ls2 x⌝ ∗
      (b2 x).ty_own β (ls1.getLast?.getD l) ∗ T x))) ⊢
      subsume ((ls1 @@ tyfold tys b1).ty_own β l) M (fun x => ((ls2 x) @@ tyfold tys (b2 x)).ty_own β l) T := by
  unfold subsume
  iintro HT H
  isimp only [with_refinement_mk, tyfold, tyfold_type] at H
  icases H with ⟨%hlen,Htys,Hb⟩
  ihave HM := HT $$ Hb
  iapply M.li_modal_bind; iframe HM
  iintro ⟨%x,%he,Hb,HT⟩
  iapply M.li_modal_intro; iexists x; iframe HT
  dsimp only; rw [← he]; dsimp only [with_refinement_mk, tyfold, tyfold_type]; iframe Htys Hb %hlen
/-- tyfold.v:72, `[instance subsume_tyfold_eq]`; cost 0. -/
@[reducible] def subsume_tyfold_eq_inst := [instance subsume_tyfold_eq]
attribute [instance 1001 - 0, li_instance] subsume_tyfold_eq_inst
end RefinedC.Typing

namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode
variable {GF : BundledGFunctors} [TypeG GF]
private theorem tyfold_snoc_intro (tys : List (RefinedType GF → RefinedType GF)) (ls : List loc)
    (l : loc) (β : OwnState) (ty : RefinedType GF → RefinedType GF) (b : RefinedType GF) (l2 : loc)
    (hlen : ls.length = tys.length) :
    iprop(([∗list] i ↦ t ∈ tys,∃ l1 l2,⌜(l :: ls)[i]? = some l1⌝ ∗ ⌜ls[i]? = some l2⌝ ∗ (t (place l2)).ty_own β l1) ∗
      (ty (place l2)).ty_own β (ls.getLast?.getD l) ∗ b.ty_own β l2) ⊢
      ((ls ++ [l2]) @@ tyfold (tys ++ [ty]) b).ty_own β l := by
  induction tys generalizing ls l with
  | nil =>
    have he : ls = [] := by cases ls <;> simp_all
    subst ls
    simp only [List.nil_append,List.getLast?_nil,Option.getD_none,BigSepL.bigSepL_nil.to_eq]
    iintro ⟨_,H,Hb⟩
    iapply (tyfold_cons_own l l2 [] β ty [] b).mpr $$ [H Hb]
    iframe H
    dsimp only [with_refinement_mk, tyfold, tyfold_type]
    simp only [BigSepL.bigSepL_nil.to_eq,List.getLast?_nil,Option.getD_none]
    iframe Hb
    exact pure_intro rfl
  | cons t tys ih =>
    cases ls with
    | nil => simp only [List.length_nil,List.length_cons] at hlen; omega
    | cons l' ls =>
      have hlen' : ls.length = tys.length := Nat.succ.inj hlen
      simp only [List.cons_append,BigSepL.bigSepL_cons.to_eq,List.getElem?_cons_zero,List.getElem?_cons_succ,tyfold_last_cons]
      iintro ⟨⟨⟨%l1,%l2',%h1,%h2,H⟩,Htys⟩,Hty,Hb⟩
      cases Option.some.inj h1
      cases Option.some.inj h2
      iapply (tyfold_cons_own l l' (ls ++ [l2]) β t (tys ++ [ty]) b).mpr $$ [H Htys Hty Hb]
      iframe H
      iapply ih ls l' hlen' $$ [Htys Hty Hb]
      iframe Htys Hty Hb

theorem subsume_tyfold_snoc {A B : Type} (M : LiModal GF) (l : loc) (β : OwnState)
    (f : A → RefinedType GF → RefinedType GF) (ls1 : List loc) (ls2 : B → List loc) (tys : List A)
    (ty : B → A) (b1 : RefinedType GF) (b2 : B → RefinedType GF) (T : B → IProp GF) :
    iprop(b1.ty_own β (ls1.getLast?.getD l) -∗ M.li_modal (iprop(∃ x l2,⌜ls2 x = ls1 ++ [l2]⌝ ∗
      (f (ty x) (place l2)).ty_own β (ls1.getLast?.getD l) ∗ (b2 x).ty_own β l2 ∗ T x))) ⊢
      subsume ((ls1 @@ tyfold (tys.map f) b1).ty_own β l) M
        (fun x => ((ls2 x) @@ tyfold ((tys ++ [ty x]).map f) (b2 x)).ty_own β l) T := by
  unfold subsume
  iintro HT H
  isimp only [with_refinement_mk, tyfold, tyfold_type] at H
  icases H with ⟨%hlen,Htys,Hb⟩
  ihave HM := HT $$ Hb
  iapply M.li_modal_bind; iframe HM
  iintro ⟨%x,%l2,%he,Hty,Hb,HT⟩
  iapply M.li_modal_intro; iexists x; iframe HT
  dsimp only
  rw [he,List.map_append,List.map_singleton]
  iapply tyfold_snoc_intro (tys.map f) ls1 l β (f (ty x)) (b2 x) l2 hlen $$ [Htys Hty Hb]
  iframe Htys Hty Hb
/-- tyfold.v:92, `[instance subsume_tyfold_snoc]`; cost 0. -/
@[reducible] def subsume_tyfold_snoc_inst := [instance subsume_tyfold_snoc]
attribute [instance 1001 - 0, li_instance] subsume_tyfold_snoc_inst
end RefinedC.Typing
