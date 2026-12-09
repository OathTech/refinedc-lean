import RefinedC.Typing.Struct
import RefinedC.Typing.Bytes
/-!
FOLLOWED: RefinedC 2e89846b, typing/struct.v:410–468 (BSD).
Named field layouts use filterMap, as the port's omap; uninit_field_types names
that source expression. Structural helpers retain unnamed padding and rebuild
arbitrary owned/shared byte ranges. No execution result enters the proof.
-/
namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode
variable {GF : BundledGFunctors} [TypeG GF]
/-- Proof tooling (not an item): upstream's `uninit <$> omap (λ '(n, ly), const ly <$> n) ms`, which the statements
spell out. -/
private def uninit_field_types (ms : field_list) : List (RefinedType GF) :=
  (ms.filterMap (fun m => m.1.map (fun _ => m.2))).map uninit
private theorem uninit_field_length (ms : field_list) :
    (field_names ms).length = (uninit_field_types (GF := GF) ms).length := by
  induction ms with
  | nil => rfl
  | cons m ms ih => cases m with | mk n ly => cases n <;> simpa [uninit_field_types,field_names,omap] using ih
private theorem pad_uninit_fields (ms : field_list) :
    pad_struct ms (uninit_field_types (GF := GF) ms) uninit = ms.map (fun m => uninit m.2) := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    cases m with | mk n ly => cases n <;> simp [uninit_field_types,pad_struct,head,tail] at ih ⊢ <;> exact ih
private theorem uninit_fields_to (ms : field_list) (l : loc) (β : OwnState) (v : val)
    (hl : check_fields_aligned_alt ms l) (hv : v.length = sum_list ((ms.map Prod.snd).map ly_size)) :
    heap_mapsto_own_state (GF := GF) l β v ⊢ iprop([∗list] i ↦ ty ∈ ms.map (fun m => uninit m.2),
      ty.ty_own β (l +ₗ (offset_of_idx ms i : Int))) := by
  induction ms generalizing l v with
  | nil => simp only [List.map_nil,BigSepL.bigSepL_nil.to_eq]; iintro _; itrivial
  | cons m ms ih =>
    have hz : offset_of_idx (m :: ms) 0 = 0 := rfl
    have hsucc : ∀ i,offset_of_idx (m :: ms) (i + 1) = m.2.ly_size + offset_of_idx ms i := fun _ => rfl
    simp only [List.map_cons,BigSepL.bigSepL_cons.to_eq,hz,Int.natCast_zero,shift_loc_0,hsucc,← shift_loc_assoc_nat]
    have hlen : v.length = m.2.ly_size + sum_list ((ms.map Prod.snd).map ly_size) := hv
    have ht : (v.take m.2.ly_size).length = m.2.ly_size := by rw [List.length_take,hlen]; omega
    iintro H
    ihave ⟨H1,H2⟩ := (heap_mapsto_own_state_app l (v.take m.2.ly_size) (v.drop m.2.ly_size) β).mp $$ [H]
    · rw [List.take_append_drop]; iexact H
    isimp only [ht] at H2
    isplitl [H1]
    · dsimp only [uninit,bytewise]
      iexists v.take m.2.ly_size; iframe H1
      isplit; · exact pure_intro ht
      isplit; · exact pure_intro hl.1
      exact pure_intro (fun _ _ => trivial)
    · iapply ih _ _ hl.2 (by rw [List.length_drop,hlen]; omega) $$ H2
private theorem uninit_fields_from (ms : field_list) (l : loc) (β : OwnState) :
    iprop(loc_in_bounds (GF := GF) l (sum_list ((ms.map Prod.snd).map ly_size)) ∗
      [∗list] i ↦ ty ∈ ms.map (fun m => uninit m.2),ty.ty_own β (l +ₗ (offset_of_idx ms i : Int))) ⊢
      iprop(∃ v,⌜v.length = sum_list ((ms.map Prod.snd).map ly_size)⌝ ∗ heap_mapsto_own_state l β v) := by
  induction ms generalizing l with
  | nil =>
    simp only [List.map_nil,BigSepL.bigSepL_nil.to_eq,sum_list,List.sum_nil]
    iintro ⟨Hb,_⟩; iexists []
    isplit; · exact pure_intro rfl
    rw [(heap_mapsto_own_state_nil l β).to_eq]; iexact Hb
  | cons m ms ih =>
    have hz : offset_of_idx (m :: ms) 0 = 0 := rfl
    have hsucc : ∀ i,offset_of_idx (m :: ms) (i + 1) = m.2.ly_size + offset_of_idx ms i := fun _ => rfl
    simp only [List.map_cons,BigSepL.bigSepL_cons.to_eq,hz,Int.natCast_zero,shift_loc_0,hsucc,← shift_loc_assoc_nat]
    iintro ⟨Hb,H1,H2⟩
    have hsplit : loc_in_bounds (GF := GF) l (sum_list (m.2.ly_size :: (ms.map Prod.snd).map ly_size)) ⊢ iprop(loc_in_bounds l m.2.ly_size ∗ loc_in_bounds (l +ₗ (m.2.ly_size : Int)) (sum_list ((ms.map Prod.snd).map ly_size))) := (loc_in_bounds_split l m.2.ly_size _).mpr
    ihave ⟨_,Hb⟩ := hsplit $$ Hb
    icases ih _ $$ [Hb H2] with ⟨%v2,%hv2,H2⟩
    · iframe Hb H2
    isimp only [uninit,bytewise] at H1
    icases H1 with ⟨%v1,%hv1,_,_,H1⟩
    change v1.length = m.2.ly_size at hv1
    iexists v1 ++ v2
    isplit; · exact pure_intro (by rw [List.length_append,hv1,hv2]; rfl)
    rw [(heap_mapsto_own_state_app l v1 v2 β).to_eq,hv1]; iframe H1 H2

theorem uninit_struct_equiv (l : loc) (β : OwnState) (sl : struct_layout) :
    (uninit (GF := GF) (layout_of sl)).ty_own β l ⊣⊢ (struct sl ((sl.sl_members.filterMap (fun m => m.1.map (fun _ => m.2))).map uninit)).ty_own β l := by
  show _ ⊣⊢ (struct sl (uninit_field_types sl.sl_members)).ty_own β l
  constructor
  · dsimp only [uninit,bytewise,struct]
    iintro ⟨%v,%hv,%hl,_,H⟩
    iframe %hl
    isplit; · exact pure_intro (uninit_field_length sl.sl_members)
    ihave #Hb := heap_mapsto_own_state_loc_in_bounds l β v $$ H
    isplit
    · have he : v.length = sum_list ((sl.sl_members.map Prod.snd).map ly_size) := hv
      isimp only [he] at Hb; iexact Hb
    · rw [pad_uninit_fields]
      iapply uninit_fields_to sl.sl_members l β v (check_fields_aligned_alt_correct sl l hl) hv $$ H
  · dsimp only [struct]
    rw [pad_uninit_fields]
    iintro ⟨%hl,_,Hb,H⟩
    icases uninit_fields_from sl.sl_members l β $$ [Hb H] with ⟨%v,%hv,H⟩
    · iframe Hb H
    dsimp only [uninit,bytewise]
    iexists v; iframe H %hl
    isplit; · exact pure_intro hv
    exact pure_intro (fun _ _ => trivial)

theorem uninit_struct_simpl_hyp (l : loc) (β : OwnState) (sl : struct_layout) (M : LiModal GF) (T : IProp GF) :
    iprop((struct sl ((sl.sl_members.filterMap (fun m => m.1.map (fun _ => m.2))).map uninit)).ty_own β l -∗ M.li_modal T) ⊢
      simplify_hyp ((uninit (layout_of sl)).ty_own β l) M T := by
  unfold simplify_hyp
  rw [(uninit_struct_equiv l β sl).to_eq]


/-- struct.v:447: `[instance uninit_struct_simpl_hyp with 0%N]`. -/
@[reducible] def uninit_struct_simpl_hyp_inst := [instance uninit_struct_simpl_hyp with 0]
attribute [instance 1001 - 0, li_instance] uninit_struct_simpl_hyp_inst

theorem uninit_struct_simpl_goal (l : loc) (β : OwnState) (sl : struct_layout) (M : LiModal GF) (T : IProp GF) :
    iprop((struct sl ((sl.sl_members.filterMap (fun m => m.1.map (fun _ => m.2))).map uninit)).ty_own β l ∗ T) ⊢
      simplify_goal M ((uninit (layout_of sl)).ty_own β l) T := by
  unfold simplify_goal
  refine Entails.trans ?_ (M.li_modal_intro _)
  rw [(uninit_struct_equiv l β sl).to_eq]


/-- struct.v:454: `[instance uninit_struct_simpl_goal with 50%N]`. -/
@[reducible] def uninit_struct_simpl_goal_inst := [instance uninit_struct_simpl_goal with 50]
attribute [instance 1001 - 0, li_instance] uninit_struct_simpl_goal_inst

/-- struct.v:457, in upstream's syntax. -/
theorem subsume_struct_uninit {A : Type} (M : LiModal GF) (β : OwnState) (sl : struct_layout) (ly : layout)
    (tys : List (RefinedType GF)) (l : loc) (T : A → IProp GF) :
    subsume ((struct sl tys).ty_own β l) M (fun _ : A => (uninit ly).ty_own β l) T :-
      exhale ⌜ly = layout_of sl⌝;
      x ← {subsume ((struct sl tys).ty_own β l) M (fun _ : A =>
             (struct sl ((sl.sl_members.filterMap (fun m => m.1.map (fun _ => m.2))).map uninit)).ty_own β l)};
      return T x := by
  liFromSyntaxProof
  iintro ⟨%he,H⟩
  subst ly
  unfold subsume
  rw [(uninit_struct_equiv l β sl).to_eq]
  iexact H

/-- struct.v:467. -/
@[reducible] def subsume_struct_uninit_inst := [instance subsume_struct_uninit]
attribute [instance 1001 - 0, li_instance] subsume_struct_uninit_inst

end RefinedC.Typing
