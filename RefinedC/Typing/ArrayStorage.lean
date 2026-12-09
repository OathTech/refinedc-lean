import RefinedC.Typing.ArrayExtras
import RefinedC.Typing.Bytes
import RefinedC.Typing.ProgramSubsumption
/-!
FOLLOWED: RefinedC 2e89846b, typing/array.v:158–278,297–314,566–627,644–663 (BSD).
Complete sized-array record, owned/shared uninitialised-storage equivalences
and generic subsumption. Structural byte-range splitting/merging handles
empty and zero-size arrays without strengthening source premises.
-/
namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode
variable {GF : BundledGFunctors} [TypeG GF]
def sized_array (ly : layout) (tys : List (RefinedType GF)) (len : Nat) : RefinedType GF where
  ty_has_op_type ot mt := ot = UntypedOp (mk_array_layout ly tys.length) ∧ mt = .MCNone ∧ layout_wf ly ∧
    (∀ ty ∈ tys,ty.ty_has_op_type (UntypedOp ly) .MCNone) ∧ len = tys.length
  ty_own β l := iprop(⌜has_layout_loc l ly⌝ ∗ ⌜tys.length = len⌝ ∗ loc_in_bounds l (ly.ly_size * tys.length) ∗
    [∗list] i ↦ ty ∈ tys,ty.ty_own β (l offset{ly}ₗ (i : Int)))
  ty_own_val v := iprop(⌜has_layout_val v (mk_array_layout ly tys.length)⌝ ∗ ⌜tys.length = len⌝ ∗
    [∗list] v';ty ∈ reshape (List.replicate tys.length ly.ly_size) v;tys,ty.ty_own_val v')
  ty_share l E hE := by
    iintro ⟨Hly,Hlen,Hb,H⟩
    iframe Hly Hlen Hb
    iapply BigSepL2.bigSepL_fupd
    iapply BigSepL.bigSepL_impl $$ H
    iintro !> %i %ty %_ H
    iapply ty.ty_share _ E hE $$ H
  ty_shr_pers _ := inferInstance
  ty_aligned ot _ _ hot := by
    rw [hot.1]
    iintro ⟨%h,_⟩; exact pure_intro h
  ty_size_eq ot _ _ hot := by
    rw [hot.1]
    iintro ⟨%h,_⟩; exact pure_intro h
  ty_deref ot mt l hot := by
    iintro ⟨Hly,Hlen,Hb,H⟩
    ihave ⟨%v,Hm,Hv⟩ := (array ly tys).ty_deref ot mt l ⟨hot.1,hot.2.1,hot.2.2.1,hot.2.2.2.1⟩ $$ [Hly Hb H]
    · dsimp only [array]; iframe Hly Hb H
    iexists v; iframe Hm Hlen
    dsimp only [array,array_val]
    iexact Hv
  ty_ref ot mt l v hot := by
    iintro Hly Hm ⟨Hv,Hlen,H⟩
    ihave Ha := (array ly tys).ty_ref ot mt l v ⟨hot.1,hot.2.1,hot.2.2.1,hot.2.2.2.1⟩ $$ Hly Hm [Hv H]
    · dsimp only [array,array_val]; iframe Hv H
    isimp only [array] at Ha
    icases Ha with ⟨Hly,Hb,H⟩; iframe Hly Hlen Hb H
  ty_memcast_compat _ _ _ _ hot := by
    rw [hot.2.1]
    iintro _; itrivial

theorem sized_array_own (ly : layout) (tys : List (RefinedType GF)) (len : Nat) (β : OwnState) (l : loc) :
    (sized_array ly tys len).ty_own β l ⊣⊢ iprop((array ly tys).ty_own β l ∗ ⌜tys.length = len⌝) := by
  dsimp only [sized_array,array]
  constructor
  · iintro ⟨Hly,Hlen,Hb,H⟩; iframe Hly Hlen Hb H
  · iintro ⟨⟨Hly,Hb,H⟩,Hlen⟩; iframe Hly Hlen Hb H

private theorem uninit_array_from (ly : layout) (n : Nat) (l : loc) (β : OwnState) :
    iprop(loc_in_bounds (GF := GF) l (ly.ly_size * n) ∗
      [∗list] i ↦ ty ∈ List.replicate n (uninit ly),ty.ty_own β (l offset{ly}ₗ (i : Int))) ⊢
      iprop(∃ v,⌜v.length = ly.ly_size * n⌝ ∗ heap_mapsto_own_state l β v) := by
  induction n generalizing l with
  | zero =>
    simp only [Nat.mul_zero,List.replicate_zero,BigSepL.bigSepL_nil.to_eq]
    iintro ⟨Hb,_⟩; iexists []
    isplit; exact pure_intro rfl
    rw [(heap_mapsto_own_state_nil l β).to_eq]; iexact Hb
  | succ n ih =>
    simp only [List.replicate_succ,BigSepL.bigSepL_cons.to_eq,Int.natCast_zero,offset_loc_0,offset_loc_S]
    iintro ⟨Hb,H1,H2⟩
    have hoff : l offset{ly}ₗ 1 = l +ₗ (ly.ly_size : Int) := by simpa only [Int.natCast_one] using offset_loc_1 l ly
    have hsplit : loc_in_bounds (GF := GF) l (ly.ly_size * (n + 1)) ⊢
        iprop(loc_in_bounds l ly.ly_size ∗ loc_in_bounds (l +ₗ (ly.ly_size : Int)) (ly.ly_size * n)) := by
      rw [Nat.mul_succ,Nat.add_comm]
      exact (loc_in_bounds_split l ly.ly_size (ly.ly_size * n)).mpr
    ihave ⟨_,Hb⟩ := hsplit $$ Hb
    icases ih (l offset{ly}ₗ 1) $$ [Hb H2] with ⟨%v2,%hv2,H2⟩
    · rw [hoff]; iframe Hb H2
    isimp only [uninit,bytewise] at H1
    icases H1 with ⟨%v1,%hv1,_,_,H1⟩
    change v1.length = ly.ly_size at hv1
    iexists v1 ++ v2
    isplit; exact pure_intro (by rw [List.length_append,hv1,hv2,Nat.mul_succ,Nat.add_comm])
    rw [(heap_mapsto_own_state_app l v1 v2 β).to_eq,hv1,← hoff]; iframe H1 H2

private theorem uninit_array_to (ly : layout) (n : Nat) (l : loc) (β : OwnState) (v : val)
    (hwf : layout_wf ly) (hl : has_layout_loc l ly) (hv : v.length = ly.ly_size * n) :
    heap_mapsto_own_state (GF := GF) l β v ⊢
      iprop([∗list] i ↦ ty ∈ List.replicate n (uninit ly),ty.ty_own β (l offset{ly}ₗ (i : Int))) := by
  induction n generalizing l v with
  | zero => simp only [List.replicate_zero,BigSepL.bigSepL_nil.to_eq]; iintro _; itrivial
  | succ n ih =>
    simp only [List.replicate_succ,BigSepL.bigSepL_cons.to_eq,Int.natCast_zero,offset_loc_0,offset_loc_S]
    have hoff : l offset{ly}ₗ 1 = l +ₗ (ly.ly_size : Int) := by simpa only [Int.natCast_one] using offset_loc_1 l ly
    have ht : (v.take ly.ly_size).length = ly.ly_size := by rw [List.length_take,hv,Nat.mul_succ]; omega
    iintro H
    ihave ⟨H1,H2⟩ := (heap_mapsto_own_state_app l (v.take ly.ly_size) (v.drop ly.ly_size) β).mp $$ [H]
    · rw [List.take_append_drop]; iexact H
    isimp only [ht] at H2
    isplitl [H1]
    · dsimp only [uninit,bytewise]
      iexists v.take ly.ly_size; iframe H1
      isplit; exact pure_intro ht
      isplit; exact pure_intro hl
      exact pure_intro (fun _ _ => trivial)
    · rw [hoff]
      iapply ih _ _ (has_layout_loc_ly_mult_offset l ly n hwf hl) (by rw [List.length_drop,hv,Nat.mul_succ]; omega) $$ H2

theorem array_replicate_uninit_equiv (l : loc) (β : OwnState) (ly : layout) (n : Nat) (hwf : layout_wf ly) :
    (array (GF := GF) ly (List.replicate n (uninit ly))).ty_own β l ⊣⊢ (uninit (mk_array_layout ly n)).ty_own β l := by
  constructor
  · dsimp only [array]
    rw [List.length_replicate]
    iintro ⟨%hl,Hb,H⟩
    icases uninit_array_from ly n l β $$ [Hb H] with ⟨%v,%hv,H⟩
    · iframe Hb H
    dsimp only [uninit,bytewise]
    iexists v; iframe H
    isplit; exact pure_intro hv
    isplit; exact pure_intro hl
    exact pure_intro (fun _ _ => trivial)
  · dsimp only [array]
    rw [List.length_replicate]
    iintro H
    isimp only [uninit,bytewise] at H
    icases H with ⟨%v,%hv,%hl,_,H⟩
    change v.length = ly.ly_size * n at hv
    isplit; exact pure_intro hl
    ihave #Hb := heap_mapsto_own_state_loc_in_bounds l β v $$ H
    isplit
    · isimp only [hv] at Hb; iexact Hb
    · iapply uninit_array_to ly n l β v hwf hl hv $$ H

theorem sized_array_replicate_uninit_equiv (l : loc) (β : OwnState) (ly : layout) (n : Nat) (hwf : layout_wf ly) :
    (sized_array (GF := GF) ly (List.replicate n (uninit ly)) n).ty_own β l ⊣⊢ (uninit (mk_array_layout ly n)).ty_own β l := by
  rw [(sized_array_own ly _ n β l).to_eq,List.length_replicate]
  rw [(array_replicate_uninit_equiv l β ly n hwf).to_eq]
  constructor
  · iintro ⟨H,_⟩; iexact H
  · iintro H; iframe H; exact pure_intro rfl

theorem simplify_hyp_uninit_array (ly : layout) (l : loc) (β : OwnState) (n : Nat) (M : LiModal GF) (T : IProp GF) :
    iprop(⌜layout_wf ly⌝ ∗ ((array ly (List.replicate n (uninit ly))).ty_own β l -∗ M.li_modal T)) ⊢
      simplify_hyp ((uninit (mk_array_layout ly n)).ty_own β l) M T := by
  unfold simplify_hyp
  iintro ⟨%hw,H⟩ Hu
  iapply H
  iapply (array_replicate_uninit_equiv l β ly n hw).mpr $$ Hu

theorem simplify_goal_uninit_array (ly : layout) (l : loc) (β : OwnState) (n : Nat) (M : LiModal GF) (T : IProp GF) :
    iprop(⌜layout_wf ly⌝ ∗ (array ly (List.replicate n (uninit ly))).ty_own β l ∗ T) ⊢
      simplify_goal M ((uninit (mk_array_layout ly n)).ty_own β l) T := by
  unfold simplify_goal
  refine Entails.trans ?_ (M.li_modal_intro _)
  iintro ⟨%hw,H,HT⟩; iframe HT
  iapply (array_replicate_uninit_equiv l β ly n hw).mp $$ H

theorem subsume_uninit_array_replicate {A : Type} (M : LiModal GF) (l : loc) (β : OwnState) (n : Nat)
    (ly1 ly2 : layout) (T : A → IProp GF) :
    iprop(∃ x,⌜layout_wf ly2⌝ ∗ ⌜ly1 = mk_array_layout ly2 n⌝ ∗ T x) ⊢
      subsume ((uninit ly1).ty_own β l) M (fun _ : A => (array ly2 (List.replicate n (uninit ly2))).ty_own β l) T := by
  unfold subsume
  iintro ⟨%x,%hw,%he,HT⟩ H
  subst ly1
  iapply M.li_modal_intro; iexists x; iframe HT
  iapply (array_replicate_uninit_equiv l β ly2 n hw).mpr $$ H

theorem subsume_array_uninit {A : Type} (M : LiModal GF) (l : loc) (β : OwnState) (tys : List (RefinedType GF))
    (ly1 : A → layout) (ly2 : layout) (T : A → IProp GF) :
    iprop((array ly2 tys).ty_own β l -∗ M.li_modal (iprop(⌜layout_wf ly2⌝ ∗
      (array ly2 (List.replicate tys.length (uninit ly2))).ty_own β l ∗ ∃ x,⌜ly1 x = mk_array_layout ly2 tys.length⌝ ∗ T x))) ⊢
      subsume ((array ly2 tys).ty_own β l) M (fun x => (uninit (ly1 x)).ty_own β l) T := by
  unfold subsume
  iintro HT H
  ihave HM := HT $$ H
  iapply M.li_modal_bind; iframe HM
  iintro ⟨%hw,H,%x,%he,HT⟩
  iapply M.li_modal_intro; iexists x; iframe HT
  dsimp only; rw [he]
  iapply (array_replicate_uninit_equiv l β ly2 tys.length hw).mp $$ H

theorem subsume_uninit_sized_array_replicate {A : Type} (M : LiModal GF) (l : loc) (β : OwnState) (n : Nat)
    (ly1 ly2 : layout) (T : A → IProp GF) :
    iprop(∃ x,⌜layout_wf ly2⌝ ∗ ⌜ly1 = mk_array_layout ly2 n⌝ ∗ T x) ⊢
      subsume ((uninit ly1).ty_own β l) M (fun _ : A => (sized_array ly2 (List.replicate n (uninit ly2)) n).ty_own β l) T := by
  unfold subsume
  iintro ⟨%x,%hw,%he,HT⟩ H
  subst ly1
  iapply M.li_modal_intro; iexists x; iframe HT
  iapply (sized_array_replicate_uninit_equiv l β ly2 n hw).mpr $$ H

theorem subsume_sized_array_uninit {A : Type} (M : LiModal GF) (l : loc) (β : OwnState) (tys : List (RefinedType GF))
    (ly1 : A → layout) (ly2 : layout) (len : Nat) (T : A → IProp GF) :
    iprop((sized_array ly2 tys len).ty_own β l -∗ M.li_modal (iprop(⌜layout_wf ly2⌝ ∗
      (sized_array ly2 (List.replicate tys.length (uninit ly2)) len).ty_own β l ∗ ∃ x,⌜ly1 x = mk_array_layout ly2 tys.length⌝ ∗ T x))) ⊢
      subsume ((sized_array ly2 tys len).ty_own β l) M (fun x => (uninit (ly1 x)).ty_own β l) T := by
  unfold subsume
  iintro HT H
  ihave HM := HT $$ H
  iapply M.li_modal_bind; iframe HM
  iintro ⟨%hw,H,%x,%he,HT⟩
  iapply M.li_modal_intro; iexists x; iframe HT
  dsimp only; rw [he]
  ihave ⟨H,_⟩ := (sized_array_own ly2 _ len β l).mp $$ H
  iapply (array_replicate_uninit_equiv l β ly2 tys.length hw).mp $$ H

/-- array.v:270, `[instance simplify_hyp_uninit_array with 50%N]`; cost 0. -/
@[reducible] def simplify_hyp_uninit_array_inst := [instance simplify_hyp_uninit_array with 50]
attribute [instance 1001 - 0, li_instance] simplify_hyp_uninit_array_inst
/-- array.v:277, `[instance simplify_goal_uninit_array with 50%N]`; cost 0. -/
@[reducible] def simplify_goal_uninit_array_inst := [instance simplify_goal_uninit_array with 50]
attribute [instance 1001 - 0, li_instance] simplify_goal_uninit_array_inst
/-- array.v:301, `[instance subsume_uninit_array_replicate]`; cost 0. -/
@[reducible] def subsume_uninit_array_replicate_inst := [instance subsume_uninit_array_replicate]
attribute [instance 1001 - 0, li_instance] subsume_uninit_array_replicate_inst
/-- array.v:313, `[instance subsume_array_uninit]`; cost 0. -/
@[reducible] def subsume_array_uninit_inst := [instance subsume_array_uninit]
attribute [instance 1001 - 0, li_instance] subsume_array_uninit_inst
/-- array.v:648, `[instance subsume_uninit_sized_array_replicate]`; cost 0. -/
@[reducible] def subsume_uninit_sized_array_replicate_inst := [instance subsume_uninit_sized_array_replicate]
attribute [instance 1001 - 0, li_instance] subsume_uninit_sized_array_replicate_inst
/-- array.v:663, `[instance subsume_sized_array_uninit]`; cost 0. -/
@[reducible] def subsume_sized_array_uninit_inst := [instance subsume_sized_array_uninit]
attribute [instance 1001 - 0, li_instance] subsume_sized_array_uninit_inst
end RefinedC.Typing
