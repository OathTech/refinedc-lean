import RefinedC.Typing.Bytes
import RefinedC.Typing.StructUninit
import RefinedC.Typing.Places
import RefinedC.Typing.Annotations
/-!
FOLLOWED: RefinedC 2e89846b, typing/padded.v (BSD). Complete type record and
logical rules; the hypothesis rule's size-equality premise is upstream's `TCFastDone` class premise (stdpp's, the
counterpart in `RefinedC/Lithium/base.lean`). Generic modalities and ownership modes remain unchanged; Proper registrations
are pointwise laws; the `[instance …]` definitions are instances through `i2p` at upstream's costs.
-/
namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode
variable {GF : BundledGFunctors} [TypeG GF]
def padded (ty : RefinedType GF) (lyty ly : layout) : RefinedType GF where
  ty_has_op_type ot _ := ot = UntypedOp ly ∧ ty.ty_has_op_type (UntypedOp lyty) .MCNone
  ty_own β l := iprop(⌜lyty ⊑ ly⌝ ∗ ⌜has_layout_loc l ly⌝ ∗ loc_in_bounds l ly.ly_size ∗
    ty.ty_own β l ∗ (uninit (ly_offset ly lyty.ly_size)).ty_own β (l +ₗ (lyty.ly_size : Int)))
  ty_own_val v := iprop(∃ v1 v2,⌜lyty ⊑ ly⌝ ∗ ⌜v = v1 ++ v2⌝ ∗ ty.ty_own_val v1 ∗
    (uninit (ly_offset ly lyty.ly_size)).ty_own_val v2)
  ty_share l E hE := by
    iintro ⟨Hle,Hly,Hb,Hty,Hpad⟩
    imod ty.ty_share l E hE $$ Hty with Hty
    imod (uninit (ly_offset ly lyty.ly_size)).ty_share (l +ₗ (lyty.ly_size : Int)) E hE $$ Hpad with Hpad
    imodintro; iframe
  ty_shr_pers _ := inferInstance
  ty_aligned ot _ _ h := by rw [h.1]; dsimp only [ot_layout]; iintro ⟨_,H,_⟩; iexact H
  ty_size_eq ot _ _ h := by
    rw [h.1]; dsimp only [ot_layout]
    iintro ⟨%v1,%v2,%hle,%he,H1,H2⟩
    ihave %h1 := ty.ty_size_eq _ _ v1 h.2 $$ H1
    ihave %h2 := (uninit (ly_offset ly lyty.ly_size)).ty_size_eq (UntypedOp _) .MCNone v2 rfl $$ H2
    ipureintro
    change v1.length = lyty.ly_size at h1
    change v2.length = ly.ly_size - lyty.ly_size at h2
    change _ = ly.ly_size
    rw [he,List.length_append,h1,h2]
    have hn : lyty.ly_size ≤ ly.ly_size := hle.1
    omega
  ty_deref _ _ l h := by
    iintro ⟨%hle,%hly,_,H1,H2⟩
    icases ty.ty_deref _ _ l h.2 $$ H1 with ⟨%v1,Hmt1,H1⟩
    ihave %h1 := ty.ty_size_eq _ _ v1 h.2 $$ H1
    change v1.length = lyty.ly_size at h1
    icases (uninit (ly_offset ly lyty.ly_size)).ty_deref (UntypedOp _) .MCNone (l +ₗ (lyty.ly_size : Int)) rfl $$ H2 with ⟨%v2,Hmt2,H2⟩
    iexists v1 ++ v2
    isplitl [Hmt1 Hmt2]
    · rw [(heap_mapsto_app l v1 v2 1).to_eq,h1]; iframe Hmt1 Hmt2
    · iexists v1,v2; iframe H1 H2 %hle; exact pure_intro rfl
  ty_ref ot _ l v h := by
    rw [h.1]; dsimp only [ot_layout]
    iintro %hly Hmt ⟨%v1,%v2,%hle,%he,H1,H2⟩
    subst v
    ihave %h1 := ty.ty_size_eq _ _ v1 h.2 $$ H1
    ihave %h2 := (uninit (ly_offset ly lyty.ly_size)).ty_size_eq (UntypedOp _) .MCNone v2 rfl $$ H2
    change v1.length = lyty.ly_size at h1
    change v2.length = ly.ly_size - lyty.ly_size at h2
    ihave #Hb := heap_mapsto_loc_in_bounds l 1 (v1 ++ v2) $$ Hmt
    have hs : (v1 ++ v2).length = ly.ly_size := by
      simp only [List.length_append,h1,h2]; have hn := hle.1; omega
    isimp only [hs] at Hb
    ihave ⟨Hmt1,Hmt2⟩ := (heap_mapsto_app l v1 v2 1).mp $$ Hmt
    isimp only [h1] at Hmt2
    iframe Hb %hle %hly
    isplitl [Hmt1 H1]
    · iapply ty.ty_ref (UntypedOp lyty) .MCNone l v1 h.2 $$ [ ] Hmt1 H1
      exact pure_intro (has_layout_loc_trans l lyty ly hly hle.2)
    · iapply (uninit (ly_offset ly lyty.ly_size)).ty_ref (UntypedOp _) .MCNone (l +ₗ (lyty.ly_size : Int)) v2 rfl $$ [ ] Hmt2 H2
      exact pure_intro (has_layout_ly_offset l lyty.ly_size ly hly)
  ty_memcast_compat v ot mt st h := by
    rcases h with ⟨rfl,_⟩
    cases mt with
    | MCNone => iintro _; itrivial
    | MCCopy => simp only [mem_cast,Option.getD_some]; exact .rfl
    | MCId => iintro _; exact pure_intro (fun _ => by simp only [mem_cast,Option.getD_some])
end RefinedC.Typing

namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode
variable {GF : BundledGFunctors} [TypeG GF]
@[li_proper padded] theorem padded_le (ty1 ty2 : RefinedType GF) (h : TypeLe ty1 ty2) (lyty ly : layout) :
    TypeLe (padded ty1 lyty ly) (padded ty2 lyty ly) := by
  constructor
  · intro β l; dsimp only [padded]
    iintro ⟨H1,H2,H3,Hty,H4⟩; iframe H1 H2 H3 H4
    iapply h.own β l $$ Hty
  · intro v; dsimp only [padded]
    iintro ⟨%v1,%v2,H1,H2,Hty,H3⟩; iexists v1,v2; iframe H1 H2 H3
    iapply h.value v1 $$ Hty

@[li_proper padded] theorem padded_proper (ty1 ty2 : RefinedType GF) (h : TypeEquiv ty1 ty2) (lyty ly : layout) :
    TypeEquiv (padded ty1 lyty ly) (padded ty2 lyty ly) :=
  Iris.Std.antisymm (padded_le _ _ (type_le_of_equiv h) _ _)
    (padded_le _ _ (type_le_of_equiv (type_equiv_symm h)) _ _)
@[li_instance] instance (priority := 1001 - 0) loc_in_bounds_padded (ty : RefinedType GF) (lyty ly : layout) (β : OwnState) :
    LocInBounds (padded ty lyty ly) β ly.ly_size where
  loc_in_bounds_in_bounds _ := by dsimp only [padded]; iintro ⟨_,_,H,_⟩; iexact H
@[li_instance] instance (priority := 1001 - 0) learn_align_padded (β : OwnState) (ty : RefinedType GF) (ly lyty : layout) :
    LearnAlignment β (padded ty lyty ly) (some (ly_align ly)) where
  learnalign_learn _ := by dsimp only [padded]; iintro ⟨_,%h,_⟩; exact pure_intro h

theorem simpl_padded_hyp_eq_layout (l : loc) (β : OwnState) (ty : RefinedType GF) (ly1 ly2 : layout)
    [TCFastDone (ly1.ly_size = ly2.ly_size)] (M : LiModal GF) (T : IProp GF) :
    iprop(ty.ty_own β l -∗ M.li_modal T) ⊢ simplify_hyp ((padded ty ly1 ly2).ty_own β l) M T := by
  dsimp only [simplify_hyp,padded]
  iintro HT ⟨_,_,_,H,_⟩; iapply HT $$ H
/-- padded.v:67, `[instance simpl_padded_hyp_eq_layout with 0%N]`; cost 1 (the `TCFastDone` premise). -/
@[reducible] def simpl_padded_hyp_eq_layout_inst := [instance simpl_padded_hyp_eq_layout with 0]
attribute [instance 1001 - 1, li_instance] simpl_padded_hyp_eq_layout_inst

theorem simpl_padded_goal_eq_layout (l : loc) (ty : RefinedType GF) (ly : layout) (M : LiModal GF) (T : IProp GF) :
    iprop(⌜ty.ty_has_op_type (UntypedOp ly) .MCNone⌝ ∗ ty.ty_own .Own l ∗ T) ⊢
      simplify_goal M ((padded ty ly ly).ty_own .Own l) T := by
  unfold simplify_goal
  refine Entails.trans ?_ (M.li_modal_intro _)
  iintro ⟨%hot,H,HT⟩; iframe HT
  ihave %hl := ty.ty_aligned _ _ l hot $$ H
  change has_layout_loc l ly at hl
  ihave #Hb := movable_loc_in_bounds ty l (UntypedOp ly) .MCNone hot $$ H
  isimp only [ot_layout] at Hb
  dsimp only [padded]
  iframe H Hb %hl
  isplit; · exact pure_intro ⟨Nat.le_refl _,Nat.le_refl _⟩
  dsimp only [uninit,bytewise]
  iexists []
  isplit; · exact pure_intro (by change 0 = ly.ly_size - ly.ly_size; omega)
  isplit; · exact pure_intro (has_layout_ly_offset l ly.ly_size ly hl)
  isplit; · exact pure_intro (fun _ h => False.elim (List.not_mem_nil h))
  rw [(heap_mapsto_own_state_nil _ .Own).to_eq]
  have hb : loc_in_bounds (GF := GF) l ly.ly_size ⊢ iprop(loc_in_bounds l ly.ly_size ∗ loc_in_bounds (l +ₗ (ly.ly_size : Int)) 0) := by
    simpa only [Nat.add_zero] using (loc_in_bounds_split (GF := GF) l ly.ly_size 0).mpr
  ihave ⟨_,Hb⟩ := hb $$ Hb
  iexact Hb
/-- padded.v:82, `[instance simpl_padded_goal_eq_layout with 0%N]`; cost 0. -/
@[reducible] def simpl_padded_goal_eq_layout_inst := [instance simpl_padded_goal_eq_layout with 0]
attribute [instance 1001 - 0, li_instance] simpl_padded_goal_eq_layout_inst

theorem type_place_padded (K : List (place_ectx_item GF)) (l : loc) (β1 : OwnState)
    (ty : RefinedType GF) (lyty ly : layout)
    (T : loc → OwnState → RefinedType GF → (RefinedType GF → RefinedType GF) → (RefinedType GF → IProp GF) → IProp GF) :
    iprop(∀ l',typed_place K l' β1 ty (fun l2 β ty2 typ R => T l2 β ty2 (fun t => padded (typ t) lyty ly) R)) ⊢
      typed_place K l β1 (padded ty lyty ly) T := by
  unfold typed_place
  iintro HP %Φ H HΦ
  isimp only [padded] at H
  icases H with ⟨Hle,Hly,Hb,H,Hpad⟩
  iapply HP $$ %l %Φ H [Hle Hly Hb Hpad HΦ]
  iintro %l2 %β2 %ty2 %typ %R Hl Hc HT
  iapply HΦ $$ %l2 %β2 %ty2 %(fun t => padded (typ t) lyty ly) %R Hl [Hle Hly Hb Hpad Hc] HT
  iintro %ty' Hl
  imod Hc $$ Hl with ⟨Hl,HR⟩
  imodintro; iframe HR
  dsimp only [padded]; iframe
/-- padded.v:99–100, `[instance type_place_padded]` at `| 50` ("a lower priority than `type_place_id`", cost 20). -/
@[reducible] def type_place_padded_inst := [instance type_place_padded]
attribute [instance 1001 - 50, li_instance] type_place_padded_inst

theorem subsume_padded_uninit {A : Type} (M : LiModal GF) (l : loc) (ly1 : layout) (ly2 : A → layout)
    (lyty : layout) (ty : RefinedType GF) (T : A → IProp GF) :
    iprop(⌜ty.ty_has_op_type (UntypedOp lyty) .MCNone⌝ ∗ ∀ v,ty.ty_own_val v -∗
      subsume ((uninit ly1).ty_own .Own l) M (fun x => (uninit (ly2 x)).ty_own .Own l) T) ⊢
      subsume ((padded ty lyty ly1).ty_own .Own l) M (fun x => (uninit (ly2 x)).ty_own .Own l) T := by
  unfold subsume
  dsimp only [padded]
  iintro ⟨%hot,HT⟩ ⟨%hle,%hl,_,H1,H2⟩
  icases ty.ty_deref _ _ l hot $$ H1 with ⟨%v1,Hm1,Hv1⟩
  ihave %hs1 := ty.ty_size_eq _ _ v1 hot $$ Hv1
  icases (uninit (ly_offset ly1 lyty.ly_size)).ty_deref (UntypedOp _) .MCNone (l +ₗ (lyty.ly_size : Int)) rfl $$ H2 with ⟨%v2,Hm2,Hv2⟩
  ihave %hs2 := (uninit (ly_offset ly1 lyty.ly_size)).ty_size_eq (UntypedOp _) .MCNone v2 rfl $$ Hv2
  iapply HT $$ %v1 Hv1 [Hm1 Hm2]
  dsimp only [uninit,bytewise,heap_mapsto_own_state]
  iexists v1 ++ v2
  change v1.length = lyty.ly_size at hs1
  change v2.length = ly1.ly_size - lyty.ly_size at hs2
  isplit; · exact pure_intro (by change (v1 ++ v2).length = ly1.ly_size; rw [List.length_append,hs1,hs2]; have hn := hle.1; omega)
  iframe %hl
  isplit; · exact pure_intro (fun _ _ => trivial)
  rw [(heap_mapsto_app l v1 v2 1).to_eq,hs1]; iframe Hm1 Hm2
/-- padded.v:119, `[instance subsume_padded_uninit]`; cost 0. -/
@[reducible] def subsume_padded_uninit_inst := [instance subsume_padded_uninit]
attribute [instance 1001 - 0, li_instance] subsume_padded_uninit_inst

theorem subsume_uninit_padded {A : Type} (M : LiModal GF) (l : loc) (β : OwnState) (ly : layout)
    (lyty : A → layout) (T : A → IProp GF) :
    iprop(∃ x,⌜lyty x ⊑ ly⌝ ∗ T x) ⊢ subsume ((uninit ly).ty_own β l) M
      (fun x => (padded (uninit (lyty x)) (lyty x) ly).ty_own β l) T := by
  unfold subsume
  iintro ⟨%x,%hle,HT⟩ H
  isimp only [uninit] at H
  ihave #Hb := bytewise_loc_in_bounds l β (fun _ => True) ly $$ H
  ihave ⟨H1,H2⟩ := split_bytewise (lyty x).ly_size l β (fun _ => True) ly hle.1 $$ H
  iapply M.li_modal_intro; iexists x; iframe HT
  dsimp only [padded,uninit]
  iframe Hb H2 %hle
  isimp only [bytewise] at H1
  icases H1 with ⟨%v,%hv,%hl,HP,H⟩
  change has_layout_loc l ly at hl
  iframe %hl
  dsimp only [uninit,bytewise]
  iexists v; iframe H HP
  isplit; · exact pure_intro hv
  exact pure_intro (has_layout_loc_trans l (lyty x) ly hl hle.2)
/-- padded.v:134, `[instance subsume_uninit_padded]`; cost 0. -/
@[reducible] def subsume_uninit_padded_inst := [instance subsume_uninit_padded]
attribute [instance 1001 - 0, li_instance] subsume_uninit_padded_inst

theorem type_place_padded_uninit_struct (K : List (place_ectx_item GF)) (l : loc) (β : OwnState)
    (sl : struct_layout) (n : var_name) (ly : layout)
    (T : loc → OwnState → RefinedType GF → (RefinedType GF → RefinedType GF) → (RefinedType GF → IProp GF) → IProp GF) :
    iprop(⌜layout_of sl ⊑ ly⌝ ∗ typed_place (.GetMemberPCtx sl n :: K) l β
      (padded (struct sl ((sl.sl_members.filterMap (fun m => m.1.map (fun _ => m.2))).map uninit)) (layout_of sl) ly) T) ⊢
      typed_place (.GetMemberPCtx sl n :: K) l β (uninit ly) T := by
  unfold typed_place
  iintro ⟨%hle,HT⟩ %Φ H HΦ
  ihave Hsub := subsume_uninit_padded (A := Unit) lm_id l β ly (fun _ => layout_of sl) (fun _ => iprop(True)) $$ [ ]
  · iexists (); iframe %hle
  isimp only [subsume,lm_id,id] at Hsub
  icases Hsub $$ H with ⟨%x,H,_⟩
  iapply HT $$ %Φ [H] HΦ
  isimp only [padded] at H
  dsimp only [padded]
  icases H with ⟨H1,H2,H3,H,H4⟩; iframe H1 H2 H3 H4
  iapply (uninit_struct_equiv l β sl).mp $$ H
/-- padded.v:147, `[instance type_place_padded_uninit_struct]`; cost 0. -/
@[reducible] def type_place_padded_uninit_struct_inst := [instance type_place_padded_uninit_struct]
attribute [instance 1001 - 0, li_instance] type_place_padded_uninit_struct_inst

theorem padded_focus (l : loc) (β : OwnState) (ty1 : RefinedType GF) (ly lyty : layout) :
    (padded ty1 lyty ly).ty_own β l ⊢ iprop(ty1.ty_own β l ∗
      (∀ ty2,ty2.ty_own β l -∗ (padded ty2 lyty ly).ty_own β l)) := by
  dsimp only [padded]
  iintro ⟨H1,H2,H3,Hty,H4⟩; iframe Hty
  iintro %ty2 Hty; iframe

theorem padded_mono {A : Type} (M : LiModal GF) (l : loc) (β : OwnState) (ty1 : RefinedType GF)
    (ty2 : A → RefinedType GF) (ly1 : layout) (ly2 : A → layout) (lyty : layout) (T : A → IProp GF) :
    iprop(ty1.ty_own β l -∗ M.li_modal (iprop(∃ x,⌜ly1 = ly2 x⌝ ∗ (ty2 x).ty_own β l ∗ T x))) ⊢
      subsume ((padded ty1 lyty ly1).ty_own β l) M (fun x => (padded (ty2 x) lyty (ly2 x)).ty_own β l) T := by
  unfold subsume
  iintro HT H
  ihave ⟨H,Hpad⟩ := padded_focus l β ty1 ly1 lyty $$ H
  ihave HM := HT $$ H
  iapply M.li_modal_bind; iframe HM
  iintro ⟨%x,%he,H,HT⟩
  iapply M.li_modal_intro; iexists x; iframe HT
  dsimp only; rw [← he]; iapply Hpad $$ H
/-- padded.v:165, `[instance padded_mono]`; cost 0. -/
@[reducible] def padded_mono_inst := [instance padded_mono]
attribute [instance 1001 - 0, li_instance] padded_mono_inst
end RefinedC.Typing

namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode
variable {GF : BundledGFunctors} [TypeG GF]
theorem split_padded (n : Nat) (l : loc) (β : OwnState) (ly1 lyty : layout) (ty : RefinedType GF)
    (hn : n ≤ ly1.ly_size) (ht : lyty.ly_size ≤ n) :
    (padded ty lyty ly1).ty_own β l ⊢ iprop((padded ty lyty (ly_set_size ly1 n)).ty_own β l ∗
      (uninit (ly_offset ly1 n)).ty_own β (l +ₗ (n : Int))) := by
  dsimp only [padded]
  iintro ⟨%hle,%hl,#Hb,Hty,Hpad⟩
  isimp only [uninit,bytewise] at Hpad
  icases Hpad with ⟨%v,%hv,_,_,Hmt⟩
  have hlen : v.length = ly1.ly_size - lyty.ly_size := hv
  have htake : (v.take (n - lyty.ly_size)).length = n - lyty.ly_size := by
    rw [List.length_take,hlen]; omega
  ihave ⟨Hm1,Hm2⟩ := (heap_mapsto_own_state_app (l +ₗ (lyty.ly_size : Int))
    (v.take (n - lyty.ly_size)) (v.drop (n - lyty.ly_size)) β).mp $$ [Hmt]
  · rw [List.take_append_drop]; iexact Hmt
  isplitl [Hty Hm1]
  · iframe Hty
    isplit; · exact pure_intro ⟨ht,hle.2⟩
    isplit; · exact pure_intro hl
    isplit
    · dsimp only [ly_set_size]
      iapply loc_in_bounds_shorten l ly1.ly_size n hn $$ Hb
    dsimp only [uninit,bytewise]
    iexists v.take (n - lyty.ly_size)
    iframe Hm1
    isplit; · exact pure_intro htake
    isplit; · exact pure_intro (has_layout_ly_offset l lyty.ly_size (ly_set_size ly1 n) hl)
    exact pure_intro (fun _ _ => trivial)
  · have he : (l +ₗ (lyty.ly_size : Int)) +ₗ ((v.take (n - lyty.ly_size)).length : Int) = l +ₗ (n : Int) := by
      rw [shift_loc_assoc,htake]; congr 1; omega
    isimp only [he] at Hm2
    dsimp only [uninit,bytewise]
    iexists v.drop (n - lyty.ly_size); iframe Hm2
    isplit; · exact pure_intro (by change (v.drop (n - lyty.ly_size)).length = ly1.ly_size - n; rw [List.length_drop,hlen]; omega)
    isplit; · exact pure_intro (has_layout_ly_offset l n ly1 hl)
    exact pure_intro (fun _ _ => trivial)

theorem type_add_padded (v2 : val) (β : OwnState) (ly lyty : layout) (ty : RefinedType GF) (p : loc)
    (n : Int) (it : int_type) (T : val → RefinedType GF → IProp GF) :
    iprop(⌜n ∈ it⌝ -∗ ⌜0 ≤ n⌝ ∗ ⌜n.toNat ≤ ly.ly_size⌝ ∗ ⌜lyty.ly_size ≤ n.toNat⌝ ∗
      ((padded ty lyty (ly_set_size ly n.toNat)).ty_own β p -∗ (n @@ int it).ty_own_val v2 -∗
        T (val_of_loc (p +ₗ n)) ((p +ₗ n) @@ frac_ptr β (uninit (ly_offset ly n.toNat))))) ⊢
      typed_bin_op v2 ((n @@ int it).ty_own_val v2) (val_of_loc p) ((padded ty lyty ly).ty_own β p)
        (PtrOffsetOp (it_layout u8)) (IntOp it) PtrOp T := by
  unfold typed_bin_op typed_val_expr
  iintro HT Hv Hp %Φ HΦ
  isimp only [with_refinement_mk, int, int_inner_type] at Hv
  icases Hv with %hv
  icases HT $$ %(val_to_Z_in_range v2 it n hv) with ⟨%hn,%hsize,%ht,HT⟩
  ihave ⟨H1,H2⟩ := split_padded n.toNat p β ly lyty ty hsize ht $$ Hp
  have hnat : (n.toNat : Int) = n := Int.toNat_of_nonneg hn
  isimp only [hnat] at H2
  have hb : (uninit (GF := GF) (ly_offset ly n.toNat)).ty_own β (p +ₗ n) ⊢ loc_in_bounds (p +ₗ n) (ly_offset ly n.toNat).ly_size := bytewise_loc_in_bounds _ β (fun _ => True) _
  ihave #Hb := hb $$ H2
  have hoff : p offset{it_layout u8}ₗ n = p +ₗ n := offset_loc_sz1 _ _ _ rfl
  iapply wp_ptr_offset _ (val_of_loc p) p ⊤ it n (it_layout u8) v2 (val_to_of_loc p) hv $$ [Hb] [H1 H2 HT HΦ]
  · rw [hoff]; iapply loc_in_bounds_shorten (p +ₗ n) _ 0 (Nat.zero_le _) $$ Hb
  · iintro !>; rw [hoff]
    iapply HΦ $$ %(val_of_loc (p +ₗ n)) %((p +ₗ n) @@ frac_ptr β (uninit (ly_offset ly n.toNat))) [H2] [H1 HT]
    · dsimp only [with_refinement_mk, frac_ptr, frac_ptr_type]; iframe H2; exact pure_intro rfl
    · iapply HT $$ H1 [ ]
      exact pure_intro hv
/-- padded.v:209, `[instance type_add_padded]`; cost 0. -/
@[reducible] def type_add_padded_inst := [instance type_add_padded]
attribute [instance 1001 - 0, li_instance] type_add_padded_inst

theorem annot_to_uninit_padded (l : loc) (ty : RefinedType GF) (ly lyty : layout) (T : IProp GF) :
    iprop(⌜ty.ty_has_op_type (UntypedOp lyty) .MCNone⌝ ∗ ((uninit ly).ty_own .Own l -∗ T)) ⊢
      typed_annot_stmt to_uninit_annot.ToUninit l ((padded ty lyty ly).ty_own .Own l) T := by
  unfold typed_annot_stmt
  iintro ⟨%hot,HT⟩ H
  iapply step_fupd_intro Iris.Std.LawfulSet.empty_subset
  iintro !>
  have hpad : (padded ty lyty ly).ty_has_op_type (UntypedOp ly) .MCNone := ⟨rfl,hot⟩
  ihave %hl := (padded ty lyty ly).ty_aligned _ _ l hpad $$ H
  icases (padded ty lyty ly).ty_deref _ _ l hpad $$ H with ⟨%v,Hm,Hv⟩
  ihave %hs := (padded ty lyty ly).ty_size_eq _ _ v hpad $$ Hv
  change has_layout_loc l ly at hl
  change has_layout_val v ly at hs
  iapply HT
  dsimp only [uninit,bytewise,heap_mapsto_own_state]
  iexists v; iframe Hm %hl %hs
  exact pure_intro (fun _ _ => trivial)
/-- padded.v:224, `[instance annot_to_uninit_padded]`; cost 0. -/
@[reducible] def annot_to_uninit_padded_inst := [instance annot_to_uninit_padded]
attribute [instance 1001 - 0, li_instance] annot_to_uninit_padded_inst
end RefinedC.Typing
