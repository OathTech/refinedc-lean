import RefinedC.Typing.Memcast
import RefinedC.Typing.TypeOwnership
import RefinedC.Typing.ProgramJudgements
import RefinedC.Typing.TypeBase

/-!
FOLLOWED: RefinedC 2e89846b, typing/wand.v (BSD). The two wand type records, their rules, the two `simplify_goal`
rules in upstream's `:-` syntax, the registrations through `i2p` at upstream's costs and the two
notations as abbrevs.
-/
namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode
variable {GF : BundledGFunctors} [TypeG GF] {A : Type}

def wand_ex (P : A → IProp GF) (ty : A → RefinedType GF) : RefinedType GF where
  ty_has_op_type _ _ := False
  ty_own β l := match β with | .Own => iprop(∀ x,P x -∗ (ty x).ty_own .Own l) | .Shr => iprop(True)
  ty_own_val _ := iprop(True)
  ty_share _ _ _ := by iintro _; imodintro; itrivial
  ty_shr_pers _ := inferInstance
  ty_aligned _ _ _ h := False.elim h
  ty_size_eq _ _ _ h := False.elim h
  ty_deref _ _ _ h := False.elim h
  ty_ref _ _ _ _ h := False.elim h
  ty_memcast_compat _ _ _ _ h := False.elim h

theorem subsume_wand {B : Type} (M : LiModal GF) (l : loc) (P1 : A → IProp GF) (P2 : B → A → IProp GF)
    (ty1 : A → RefinedType GF) (ty2 : B → A → RefinedType GF) (T : B → IProp GF) :
    iprop(∃ z,T z ∗ ∀ x,P2 z x -∗ ∃ y,P1 y ∗ ((ty1 y).ty_own .Own l -∗ (ty2 z x).ty_own .Own l ∗ True)) ⊢
      subsume ((wand_ex P1 ty1).ty_own .Own l) M (fun z => (wand_ex (P2 z) (ty2 z)).ty_own .Own l) T := by
  unfold subsume; dsimp only [wand_ex]
  iintro ⟨%z,HT,Hw⟩ H2
  iapply M.li_modal_intro; iexists z; iframe HT
  iintro %x HP
  icases Hw $$ %x HP with ⟨%y,H1,Hty⟩
  ihave H1 := H2 $$ %y H1
  icases Hty $$ H1 with ⟨H,_⟩; iexact H
/-- wand.v:34, `[instance subsume_wand]`; cost 0. -/
@[reducible] def subsume_wand_inst := [instance subsume_wand]
attribute [instance 1001 - 0, li_instance] subsume_wand_inst

theorem simplify_hyp_resolve_wand (l : loc) (P : A → IProp GF) (ty : A → RefinedType GF) (M : LiModal GF) (T : IProp GF) :
    iprop(∃ x,P x ∗ ((ty x).ty_own .Own l -∗ M.li_modal T)) ⊢ simplify_hyp ((wand_ex P ty).ty_own .Own l) M T := by
  unfold simplify_hyp; dsimp only [wand_ex]
  iintro ⟨%x,HP,HT⟩ Hw
  iapply HT
  iapply Hw $$ %x HP
/-- wand.v:42, `[instance simplify_hyp_resolve_wand with 9%N]` (upstream's comment: before
`simplify_goal_place_refine_r`'s `10%N`, a Lithium simplification index); cost 0. -/
@[reducible] def simplify_hyp_resolve_wand_inst := [instance simplify_hyp_resolve_wand with 9]
attribute [instance 1001 - 0, li_instance] simplify_hyp_resolve_wand_inst

theorem simplify_goal_wand (l : loc) (P : A → IProp GF) (ty : A → RefinedType GF) (M : LiModal GF) (T : IProp GF) :
    simplify_goal M ((wand_ex P ty).ty_own .Own l) T :-
      and:
      | drop_spatial; ∀ x, inhale P x; exhale (ty x).ty_own .Own l; done
      | return T := by
  liFromSyntaxProof
  unfold simplify_goal
  refine Entails.trans ?_ (M.li_modal_intro _)
  dsimp only [wand_ex]
  iintro ⟨#Hw,HT⟩; iframe HT
  iintro %x HP
  icases Hw $$ %x HP with ⟨H,_⟩; iexact H
/-- wand.v:51, `[instance simplify_goal_wand with 50%N]` at `| 50`; cost 50. -/
@[reducible] def simplify_goal_wand_inst := [instance simplify_goal_wand with 50]
attribute [instance 1001 - 50, li_instance] simplify_goal_wand_inst

/-- wand.v:56: `Notation wand P ty := (wand_ex (A:=unit) (λ _, P) (λ _, ty))`, an abbrev as upstream's notation. -/
abbrev wand (P : IProp GF) (ty : RefinedType GF) : RefinedType GF := wand_ex (fun _ : Unit => P) (fun _ => ty)

def wand_val_ex (ly : layout) (P : A → IProp GF) (ty : A → RefinedType GF) : RefinedType GF where
  ty_has_op_type ot _ := ot = UntypedOp ly
  ty_own β l := iprop(∃ v,⌜has_layout_loc l ly⌝ ∗ ⌜has_layout_val v ly⌝ ∗ heap_mapsto_own_state l β v ∗
    (match β with | .Own => iprop(∀ x,P x -∗ (ty x).ty_own_val v) | .Shr => iprop(True)))
  ty_own_val v := iprop(⌜has_layout_val v ly⌝ ∗ ∀ x,P x -∗ (ty x).ty_own_val v)
  ty_share l E _ := by
    iintro ⟨%v,Hly,Hsz,Hl,_⟩
    imod heap_mapsto_own_state_share l v E $$ Hl with Hl
    imodintro; iexists v; iframe Hly Hsz Hl
  ty_shr_pers _ := inferInstance
  ty_aligned ot _ _ h := by subst ot; dsimp only [ot_layout]; iintro ⟨%v,H,_⟩; iexact H
  ty_size_eq ot _ _ h := by subst ot; dsimp only [ot_layout]; iintro ⟨H,_⟩; iexact H
  ty_deref _ _ _ _ := by
    dsimp only [heap_mapsto_own_state]
    iintro ⟨%v,_,Hsz,Hl,H⟩; iexists v; iframe Hl Hsz H
  ty_ref ot _ _ v hot := by
    subst ot
    dsimp only [heap_mapsto_own_state,ot_layout]
    iintro Hly Hl ⟨Hsz,H⟩; iexists v; iframe Hly Hl Hsz H
  ty_memcast_compat v ot mt st hot := by
    subst ot
    cases mt with
    | MCNone => iintro _; itrivial
    | MCCopy => simp only [mem_cast,Option.getD_some]; exact .rfl
    | MCId => iintro _; ipureintro; intro st; simp only [mem_cast,Option.getD_some]

@[li_instance] instance (priority := 1001 - 0) wand_val_loc_in_bounds (P : A → IProp GF) (ly : layout) (β : OwnState) (ty : A → RefinedType GF) :
    LocInBounds (wand_val_ex ly P ty) β ly.ly_size where
  loc_in_bounds_in_bounds l := by
    dsimp only [wand_val_ex]
    iintro ⟨%v,_,%hv,Hl,_⟩
    unfold has_layout_val at hv
    rw [← hv]
    iapply heap_mapsto_own_state_loc_in_bounds l β v $$ Hl

theorem subsume_wand_val {B : Type} (M : LiModal GF) (v : val) (ly1 : layout) (ly2 : B → layout)
    (P1 : A → IProp GF) (P2 : B → A → IProp GF) (ty1 : A → RefinedType GF) (ty2 : B → A → RefinedType GF)
    (T : B → IProp GF) :
    iprop(∃ z,⌜ly1 = ly2 z⌝ ∗ T z ∗ ∀ x,P2 z x -∗ ∃ y,P1 y ∗ ((ty1 y).ty_own_val v -∗ (ty2 z x).ty_own_val v ∗ True)) ⊢
      subsume ((wand_val_ex ly1 P1 ty1).ty_own_val v) M (fun z => (wand_val_ex (ly2 z) (P2 z) (ty2 z)).ty_own_val v) T := by
  unfold subsume; dsimp only [wand_val_ex]
  iintro ⟨%z,%he,HT,Hw⟩ ⟨%hv,H2⟩
  subst ly1
  iapply M.li_modal_intro; iexists z; iframe HT %hv
  iintro %x HP
  icases Hw $$ %x HP with ⟨%y,H1,Hty⟩
  ihave H1 := H2 $$ %y H1
  icases Hty $$ H1 with ⟨H,_⟩; iexact H
/-- wand.v:106, `[instance subsume_wand_val]`; cost 0. -/
@[reducible] def subsume_wand_val_inst := [instance subsume_wand_val]
attribute [instance 1001 - 0, li_instance] subsume_wand_val_inst

theorem simplify_hyp_resolve_wand_val (v : val) (ly : layout) (P : A → IProp GF)
    (ty : A → RefinedType GF) (M : LiModal GF) (T : IProp GF) :
    iprop(∃ x,P x ∗ ((ty x).ty_own_val v -∗ M.li_modal T)) ⊢ simplify_hyp ((wand_val_ex ly P ty).ty_own_val v) M T := by
  unfold simplify_hyp; dsimp only [wand_val_ex]
  iintro ⟨%x,HP,HT⟩ ⟨_,Hw⟩
  iapply HT
  iapply Hw $$ %x HP
/-- wand.v:117, `[instance simplify_hyp_resolve_wand_val with 9%N]` (upstream's comment as at line 42); cost 0. -/
@[reducible] def simplify_hyp_resolve_wand_val_inst := [instance simplify_hyp_resolve_wand_val with 9]
attribute [instance 1001 - 0, li_instance] simplify_hyp_resolve_wand_val_inst

theorem simplify_goal_wand_val (v : val) (P : A → IProp GF) (ly : layout)
    (ty : A → RefinedType GF) (M : LiModal GF) (T : IProp GF) :
    simplify_goal M ((wand_val_ex ly P ty).ty_own_val v) T :-
      and:
      | drop_spatial; ∀ x, inhale P x; exhale (ty x).ty_own_val v; done
      | exhale ⌜has_layout_val v ly⌝; return T := by
  liFromSyntaxProof
  unfold simplify_goal
  refine Entails.trans ?_ (M.li_modal_intro _)
  dsimp only [wand_val_ex]
  iintro ⟨#Hw,%hv,HT⟩; iframe HT
  iframe %hv
  iintro %x HP
  icases Hw $$ %x HP with ⟨H,_⟩; iexact H
/-- wand.v:129, `[instance simplify_goal_wand_val with 50%N]` at `| 50`; cost 50. -/
@[reducible] def simplify_goal_wand_val_inst := [instance simplify_goal_wand_val with 50]
attribute [instance 1001 - 50, li_instance] simplify_goal_wand_val_inst

/-- wand.v:134: `Notation wand_val ly P ty := (wand_val_ex (A:=unit) ly (λ _, P) (λ _, ty))`, an abbrev as upstream's
notation. -/
abbrev wand_val (ly : layout) (P : IProp GF) (ty : RefinedType GF) : RefinedType GF :=
  wand_val_ex ly (fun _ : Unit => P) (fun _ => ty)
end RefinedC.Typing
