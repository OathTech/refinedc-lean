import RefinedC.Typing.ProgramContext
import RefinedC.Typing.Places
import RefinedC.Typing.TypeRelations
/-!
FOLLOWED: RefinedC 2e89846b, typing/programs.v:369–455,818–929 (BSD).
Pointwise TypeEquiv, arbitrary modalities and source existential/resource premises
are retained. Source instances become logical instances without Coq search priorities.
-/
namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode Iris.ProgramLogic
variable {GF : BundledGFunctors} [TypeG GF]

theorem simplify_hyp_place_eq (ty1 ty2 : RefinedType GF) (he : TypeEquiv ty1 ty2)
    (l : loc) (β : OwnState) (M : LiModal GF) (T : IProp GF) :
    iprop(ty2.ty_own β l -∗ M.li_modal T) ⊢ simplify_hyp (ty1.ty_own β l) M T := by
  unfold simplify_hyp
  rw [he.own]
theorem simplify_goal_place_eq (ty1 ty2 : RefinedType GF) (he : TypeEquiv ty1 ty2)
    (l : loc) (β : OwnState) (M : LiModal GF) (T : IProp GF) :
    iprop(ty2.ty_own β l ∗ T) ⊢ simplify_goal M (ty1.ty_own β l) T := by
  unfold simplify_goal
  refine Entails.trans ?_ (M.li_modal_intro _)
  rw [he.own]
theorem simplify_hyp_val_eq (ty1 ty2 : RefinedType GF) (he : TypeEquiv ty1 ty2)
    (v : val) (M : LiModal GF) (T : IProp GF) :
    iprop(ty2.ty_own_val v -∗ M.li_modal T) ⊢ simplify_hyp (ty1.ty_own_val v) M T := by
  unfold simplify_hyp
  rw [he.value]
theorem simplify_goal_val_eq (ty1 ty2 : RefinedType GF) (he : TypeEquiv ty1 ty2)
    (v : val) (M : LiModal GF) (T : IProp GF) :
    iprop(ty2.ty_own_val v ∗ T) ⊢ simplify_goal M (ty1.ty_own_val v) T := by
  unfold simplify_goal
  refine Entails.trans ?_ (M.li_modal_intro _)
  rw [he.value]

theorem typed_place_subsume (K : List (place_ectx_item GF)) (l : loc) (ty1 ty2 : RefinedType GF) (β : OwnState)
    (T : loc → OwnState → RefinedType GF → (RefinedType GF → RefinedType GF) → (RefinedType GF → IProp GF) → IProp GF) :
    subsume (ty1.ty_own β l) lm_id (fun _ : Unit => ty2.ty_own β l) (fun _ => typed_place K l β ty2 T) ⊢
      typed_place K l β ty1 T := by
  dsimp only [subsume,lm_id,id]
  iintro Hsub
  iapply typed_place_subsume'
  iintro Hl
  icases Hsub $$ Hl with ⟨%_,Hl,HT⟩
  iexists ty2; iframe Hl HT

theorem typed_val_expr_wand (e : expr) (T1 T2 : val → RefinedType GF → IProp GF) :
    typed_val_expr e T1 -∗ iprop(∀ v ty,T1 v ty -∗ T2 v ty) -∗ typed_val_expr e T2 := by
  unfold typed_val_expr
  iintro He HT %Φ HΦ
  iapply He
  iintro %v %ty Hv Hty
  iapply HΦ $$ Hv [HT Hty]
  iapply HT $$ Hty

theorem typed_if_wand (ot : op_type) (v : val) (P T1 T2 T1' T2' : IProp GF) :
    typed_if ot v P T1 T2 -∗ iprop((T1 -∗ T1') ∧ (T2 -∗ T2')) -∗ typed_if ot v P T1' T2' := by
  unfold typed_if
  iintro Hif HT Hv
  ihave Hif := Hif $$ Hv
  cases ot with
  | BoolOp =>
    imod Hif with ⟨%b,%hv,H⟩
    imodintro; iexists b; iframe %hv
    cases b with
    | true => simp only [ite_true]; ihave HT := and_elim_l $$ HT; iapply HT $$ H
    | false => simp only [Bool.false_eq_true, ite_false]; ihave HT := and_elim_r $$ HT; iapply HT $$ H
  | IntOp it =>
    imod Hif with ⟨%n,%hv,H⟩
    imodintro; iexists n; iframe %hv
    by_cases hn : n ≠ 0
    · simp only [ite_eq_left hn]
      ihave HT := and_elim_l $$ HT; iapply HT $$ H
    · simp only [ite_eq_right hn]
      ihave HT := and_elim_r $$ HT; iapply HT $$ H
  | PtrOp =>
    imod Hif with ⟨%l,%hv,Hpre,H⟩
    imodintro; iexists l; iframe %hv Hpre
    by_cases hl : l ≠ NULL_loc
    · simp only [ite_eq_left hl]
      ihave HT := and_elim_l $$ HT; iapply HT $$ H
    · simp only [ite_eq_right hl]
      ihave HT := and_elim_r $$ HT; iapply HT $$ H
  | StructOp _ _ => iexact Hif
  | UntypedOp _ => iexact Hif

theorem typed_bin_op_wand (v1 : val) (P1 Q1 : IProp GF) (v2 : val) (P2 Q2 : IProp GF)
    (op : bin_op) (ot1 ot2 : op_type) (T : val → RefinedType GF → IProp GF) :
    typed_bin_op v1 Q1 v2 Q2 op ot1 ot2 T -∗ iprop(P1 -∗ Q1) -∗ iprop(P2 -∗ Q2) -∗
      typed_bin_op v1 P1 v2 P2 op ot1 ot2 T := by
  unfold typed_bin_op
  iintro H Hw1 Hw2 H1 H2
  ihave H1 := Hw1 $$ H1
  ihave H2 := Hw2 $$ H2
  iapply H $$ H1 H2

theorem typed_un_op_wand (v : val) (P Q : IProp GF) (op : un_op) (ot : op_type)
    (T : val → RefinedType GF → IProp GF) :
    typed_un_op v Q op ot T -∗ iprop(P -∗ Q) -∗ typed_un_op v P op ot T := by
  unfold typed_un_op
  iintro H Hw HP
  ihave HQ := Hw $$ HP
  iapply H $$ HQ

theorem type_val_expr_mono_strong (e : expr) (T : val → RefinedType GF → IProp GF) :
    typed_val_expr e (fun v ty => iprop(∃ ty',subsume (ty.ty_own_val v) lm_id
      (fun _ : Unit => ty'.ty_own_val v) (fun _ => T v ty'))) ⊢ typed_val_expr e T := by
  unfold typed_val_expr
  dsimp only [subsume,lm_id,id]
  iintro HT %Φ HΦ
  iapply HT
  iintro %v %ty Hv ⟨%ty',HT⟩
  icases HT $$ Hv with ⟨%_,Hv,HT⟩
  iapply HΦ $$ Hv HT

theorem apply_subsume_place_true (l1 : loc) (β1 : OwnState) (ty1 : RefinedType GF)
    (l2 : loc) (β2 : OwnState) (ty2 : RefinedType GF) :
    ty1.ty_own β1 l1 -∗ subsume (ty1.ty_own β1 l1) lm_id (fun _ : Unit => ty2.ty_own β2 l2)
      (fun _ => iprop(True)) -∗ ty2.ty_own β2 l2 := by
  dsimp only [subsume,lm_id,id]
  iintro H Hsub
  icases Hsub $$ H with ⟨%_,H,_⟩; iexact H

theorem apply_subsume_place (l : loc) (ty2 : RefinedType GF) (T : IProp GF) :
    find_in_context (FindDirect (fun p : OwnState × RefinedType GF => p.2.ty_own p.1 l))
      (fun p => subsume (p.2.ty_own p.1 l) lm_id (fun _ : Unit => ty2.ty_own p.1 l)
        (fun _ => iprop(ty2.ty_own p.1 l -∗ T))) ⊢ T := by
  dsimp only [find_in_context,FindDirect,subsume,lm_id,id]
  iintro ⟨%p,H,Hsub⟩
  icases Hsub $$ H with ⟨%_,H,HT⟩
  iapply HT $$ H

theorem simplify_place_refine_l {A : Type} (ty : RType GF A) (l : loc) (β : OwnState)
    (M : LiModal GF) (T : IProp GF) :
    iprop(∀ x,(x @@ ty).ty_own β l -∗ M.li_modal T) ⊢ simplify_hyp ((ty_of_rty ty).ty_own β l) M T := by
  dsimp only [simplify_hyp,ty_of_rty]
  iintro HT ⟨%x,H⟩; iapply HT $$ %x H

theorem simplify_val_refine_l {A : Type} (ty : RType GF A) (v : val) (M : LiModal GF) (T : IProp GF) :
    iprop(∀ x,(x @@ ty).ty_own_val v -∗ M.li_modal T) ⊢ simplify_hyp ((ty_of_rty ty).ty_own_val v) M T := by
  dsimp only [simplify_hyp,ty_of_rty]
  iintro HT ⟨%x,H⟩; iapply HT $$ %x H

theorem simplify_goal_place_refine_r {A : Type} (ty : RType GF A) (l : loc) (β : OwnState)
    (M : LiModal GF) (T : IProp GF) :
    iprop(∃ x,(x @@ ty).ty_own β l ∗ T) ⊢ simplify_goal M ((ty_of_rty ty).ty_own β l) T := by
  unfold simplify_goal
  refine Entails.trans ?_ (M.li_modal_intro _)
  dsimp only [ty_of_rty]
  iintro ⟨%x,H,HT⟩; iframe HT; iexists x; iexact H

theorem simplify_goal_val_refine_r {A : Type} (ty : RType GF A) (v : val) (M : LiModal GF) (T : IProp GF) :
    iprop(∃ x,(x @@ ty).ty_own_val v ∗ T) ⊢ simplify_goal M ((ty_of_rty ty).ty_own_val v) T := by
  unfold simplify_goal
  refine Entails.trans ?_ (M.li_modal_intro _)
  dsimp only [ty_of_rty]
  iintro ⟨%x,H,HT⟩; iframe HT; iexists x; iexact H

theorem simplify_goal_NULL_loc_in_bounds (β : OwnState) (ty : RefinedType GF) (n : Nat)
    [LocInBounds ty β n] (M : LiModal GF) (T : IProp GF) :
    iprop(False) ⊢ simplify_goal M (ty.ty_own β NULL_loc) T := false_elim
theorem simple_subsume_place_to_subsume {A : Type} (M : LiModal GF) (l : loc) (β : OwnState)
    (ty1 : RefinedType GF) (ty2 : A → RefinedType GF) (P T : A → IProp GF)
    [∀ x,SimpleSubsumePlace ty1 (ty2 x) (P x)] :
    iprop(∃ x,P x ∗ T x) ⊢ subsume (ty1.ty_own β l) M (fun x => (ty2 x).ty_own β l) T := by
  unfold subsume
  iintro ⟨%x,HP,HT⟩ H
  iapply M.li_modal_intro; iexists x; iframe HT
  iapply SimpleSubsumePlace.simple_subsume_place (ty1 := ty1) (ty2 := ty2 x) (P := P x) l β $$ HP H

theorem simple_subsume_val_to_subsume {A : Type} (M : LiModal GF) (v : val)
    (ty1 : RefinedType GF) (ty2 : A → RefinedType GF) (P T : A → IProp GF)
    [∀ x,SimpleSubsumeVal ty1 (ty2 x) (P x)] :
    iprop(∃ x,P x ∗ T x) ⊢ subsume (ty1.ty_own_val v) M (fun x => (ty2 x).ty_own_val v) T := by
  unfold subsume
  iintro ⟨%x,HP,HT⟩ H
  iapply M.li_modal_intro; iexists x; iframe HT
  iapply SimpleSubsumeVal.simple_subsume_val (ty1 := ty1) (ty2 := ty2 x) (P := P x) v $$ HP H

theorem subsume_place_own_ex {A : Type} (M : LiModal GF) (ty1 : RefinedType GF) (ty2 : A → RefinedType GF)
    (l : loc) (β1 : OwnState) (β2 : A → OwnState) (T : A → IProp GF) :
    iprop(ty1.ty_own β1 l -∗ M.li_modal (iprop(∃ x,⌜β2 x = β1⌝ ∗ (ty2 x).ty_own (β2 x) l ∗ T x))) ⊢
    subsume (ty1.ty_own β1 l) M (fun x => (ty2 x).ty_own (β2 x) l) T := by
  unfold subsume
  iintro HT H
  ihave HM := HT $$ H
  iapply M.li_modal_bind; iframe HM
  iintro ⟨%x,_,H,HT⟩
  iapply M.li_modal_intro; iexists x; iframe H HT

theorem subsume_place_ty_ex {A : Type} (M : LiModal GF) (ty1 : RefinedType GF) (ty2 : A → RefinedType GF)
    (l : loc) (β : OwnState) (T : A → IProp GF) :
    iprop(∃ x,⌜ty2 x = ty1⌝ ∗ T x) ⊢ subsume (ty1.ty_own β l) M (fun x => (ty2 x).ty_own β l) T := by
  unfold subsume
  iintro ⟨%x,%he,HT⟩ H
  iapply M.li_modal_intro; iexists x; iframe HT
  dsimp only
  rw [he]; iexact H

theorem subtype_var {A B : Type} (M : LiModal GF) (ty : A → RefinedType GF) (x : A) (y : B → A)
    (l : loc) (β : OwnState) (T : B → IProp GF) :
    iprop(∃ z,⌜x = y z⌝ ∗ T z) ⊢ subsume ((ty x).ty_own β l) M (fun z => (ty (y z)).ty_own β l) T := by
  unfold subsume
  iintro ⟨%z,%he,HT⟩ H
  subst x
  iapply M.li_modal_intro; iexists z; iframe H HT

/-! programs.v:841–929: the registrations (`[instance … with 0%N]` for the simplifications). The three `Definition`s
without `Existing Instance` (`subsume_place_own_ex_inst`, `subsume_place_ty_ex_inst`, `subtype_var_inst`) are applied by
the `Hint Extern`s of programs.v:1611–1618 (the two of 1614 and 1617 registered below), not by instance search. -/

@[reducible] def simplify_place_refine_l_inst := [instance simplify_place_refine_l with 0]
attribute [instance 1001 - 0, li_instance] simplify_place_refine_l_inst
@[reducible] def simplify_val_refine_l_inst := [instance simplify_val_refine_l with 0]
attribute [instance 1001 - 0, li_instance] simplify_val_refine_l_inst
@[reducible] def simplify_goal_place_refine_r_inst := [instance simplify_goal_place_refine_r with 10]
attribute [instance 1001 - 0, li_instance] simplify_goal_place_refine_r_inst
@[reducible] def simplify_goal_val_refine_r_inst := [instance simplify_goal_val_refine_r with 10]
attribute [instance 1001 - 0, li_instance] simplify_goal_val_refine_r_inst
@[reducible] def simplify_goal_NULL_loc_in_bounds_inst := [instance simplify_goal_NULL_loc_in_bounds with 0]
attribute [instance 1001 - 2, li_instance] simplify_goal_NULL_loc_in_bounds_inst

@[li_instance] instance (priority := 1001 - 1) simple_subsume_place_id (ty : RefinedType GF) : SimpleSubsumePlace ty ty iprop(True) where
  simple_subsume_place _ _ := by iintro _ H; iexact H
@[li_instance] instance (priority := 1001 - 1) simple_subsume_val_id (ty : RefinedType GF) : SimpleSubsumeVal ty ty iprop(True) where
  simple_subsume_val _ := by iintro _ H; iexact H
@[li_instance] instance (priority := 1001 - 100) simple_subsume_place_refinement_id {A : Type} (ty : RType GF A) (x1 x2 : A) :
    SimpleSubsumePlace (x1 @@ ty) (x2 @@ ty) iprop(⌜x1 = x2⌝) where
  simple_subsume_place _ _ := by iintro %he H; subst x2; iexact H
@[li_instance] instance (priority := 1001 - 100) simple_subsume_val_refinement_id {A : Type} (ty : RType GF A) (x1 x2 : A) :
    SimpleSubsumeVal (x1 @@ ty) (x2 @@ ty) iprop(⌜x1 = x2⌝) where
  simple_subsume_val _ := by iintro %he H; subst x2; iexact H
@[li_instance] instance (priority := 1001 - 1) simple_subsume_place_rty_to_ty_l {A : Type} (ty1 : RType GF A) (ty2 : RefinedType GF) (P : IProp GF)
    [∀ x,SimpleSubsumePlace (x @@ ty1) ty2 P] : SimpleSubsumePlace (ty_of_rty ty1) ty2 P where
  simple_subsume_place l β := by
    dsimp only [ty_of_rty]
    iintro HP ⟨%x,H⟩
    iapply SimpleSubsumePlace.simple_subsume_place (ty1 := x @@ ty1) (ty2 := ty2) (P := P) l β $$ HP H
@[li_instance] instance (priority := 1001 - 1) simple_subsume_place_rty_to_ty_r {A : Type} (ty1 ty2 : RType GF A) (x : A) (P : IProp GF)
    [SimpleSubsumePlace (x @@ ty1) (x @@ ty2) P] : SimpleSubsumePlace (x @@ ty1) (ty_of_rty ty2) P where
  simple_subsume_place l β := by
    dsimp only [ty_of_rty]
    iintro HP H; iexists x
    iapply SimpleSubsumePlace.simple_subsume_place (ty1 := x @@ ty1) (ty2 := x @@ ty2) (P := P) l β $$ HP H

@[reducible] def simple_subsume_place_to_subsume_inst := [instance simple_subsume_place_to_subsume]
attribute [instance 1001 - 2, li_instance] simple_subsume_place_to_subsume_inst
@[reducible] def simple_subsume_val_to_subsume_inst := [instance simple_subsume_val_to_subsume]
attribute [instance 1001 - 2, li_instance] simple_subsume_val_to_subsume_inst
@[reducible] def subsume_place_own_ex_inst := [instance subsume_place_own_ex]
@[reducible] def subsume_place_ty_ex_inst := [instance subsume_place_ty_ex]
open Lean Elab Tactic in
/-- programs.v:1614: `Hint Extern 5 (Subsume (_ ◁ₗ{_} _) _ (λ _, _ ◁ₗ{_.1ₗ} _)) => (class_apply subsume_place_own_ex_inst)`
as a `li_hint_extern` registration whose tactic is `liClassApply` of the definition (the engine's apply). -/
@[li_hint_extern 5 (RefinedC.Lithium.Subsume (RefinedType.ty_own _ _ _) _ (fun _ => RefinedType.ty_own _ (li_fst _) _)) : typeclass_instances, li_extern_single_success]
def subsume_place_own_ex_hint : TacticM Unit := RefinedC.Lithium.liClassApply ``subsume_place_own_ex_inst
open Lean Elab Tactic in
/-- programs.v:1617: `Hint Extern 5 (Subsume (_ ◁ₗ{_} _) _ (λ _, _ ◁ₗ{_} _.1ₗ)) => (class_apply subsume_place_ty_ex_inst)`,
likewise. -/
@[li_hint_extern 5 (RefinedC.Lithium.Subsume (RefinedType.ty_own _ _ _) _ (fun _ => RefinedType.ty_own (li_fst _) _ _)) : typeclass_instances, li_extern_single_success]
def subsume_place_ty_ex_hint : TacticM Unit := RefinedC.Lithium.liClassApply ``subsume_place_ty_ex_inst
@[reducible] def subtype_var_inst := [instance subtype_var]

open Lean Elab Tactic in
/-- programs.v:1611: `Hint Extern 50 (Subsume (_ ◁ₗ{_} ?ty _) _ (λ _, _ ◁ₗ{_} ?ty2 _)) => match ty with | ty2 => is_var ty;
class_apply subtype_var_inst end` ("this must be an Hint Extern because an instance would be a big slowdown"): the
source's and the target's type functions the same term and a variable (`is_var` ↦ a local hypothesis), then
`class_apply`; single-success. -/
@[li_hint_extern 50 (RefinedC.Lithium.Subsume (RefinedType.ty_own ((_ : _ → RefinedType _) _) _ _) _ (fun _ => RefinedType.ty_own ((_ : _ → RefinedType _) _) _ _)) : typeclass_instances, li_extern_single_success]
def subtype_var_hint : TacticM Unit := withMainContext do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData
  unless t.isAppOfArity ``RefinedC.Lithium.Subsume 5 do liNoMatch m!"subtype_var_hint: the goal is not `Subsume _ _ _`"
  let P1 := (t.getArg! 2).consumeMData
  let P2 := (t.getArg! 4).consumeMData
  unless P1.isAppOfArity ``RefinedType.ty_own 5 && P2.isLambda do liNoMatch m!"subtype_var_hint: not two ownerships"
  let body := P2.bindingBody!.consumeMData
  unless body.isAppOfArity ``RefinedType.ty_own 5 do liNoMatch m!"subtype_var_hint: the target is not an ownership"
  let ty := (P1.getArg! 2).consumeMData
  let ty2 := (body.getArg! 2).consumeMData
  unless ty.isApp && ty2.isApp && ty.appFn! == ty2.appFn! do liNoMatch m!"subtype_var_hint: the type functions differ"
  unless ty.appFn!.isFVar do liNoMatch m!"subtype_var_hint: `is_var` fails on {ty.appFn!}"
  RefinedC.Lithium.liClassApply ``subtype_var_inst

end RefinedC.Typing
