import RefinedC.Typing.TypeOwnership
import RefinedC.Typing.TypeClasses
import RefinedC.Typing.TypeBase
import RefinedC.Iris.ByteType
import RefinedC.Typing.OwnedPointer
import RefinedC.Typing.ProgramJudgements
import RefinedC.Iris.PointerLifting
/-!
FOLLOWED: RefinedC 2e89846b, typing/bytes.v (BSD). The bytewise record and `uninit` are `RefinedC.Iris.ByteType`'s;
here the split/merge, subsumption, pointer-addition and zeroed rules with upstream's class premises (`ContainsEx`,
`CanSolve`, `TCDone`: `RefinedC.Lithium`'s `pure_definitions`/`base`), `subsume_bytewise_ex` in upstream's `:-` form,
and the registrations (`[instance …]` ↦ `def … := [instance …]` with `attribute [instance …]`, the port's elaborator, upstream's costs as
`(priority := 1001 - cost)`; `uninit_mono_inst` a `def` applied by upstream's `Hint Extern`). Forall is pointwise
membership.
-/
namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode
variable {GF : BundledGFunctors} [TypeG GF]

theorem bytewise_weaken (l : loc) (β : OwnState) (P1 P2 : mbyte → Prop) (ly : layout)
    (h : ∀ b,P1 b → P2 b) : (bytewise (GF := GF) P1 ly).ty_own β l ⊢ (bytewise P2 ly).ty_own β l := by
  dsimp only [bytewise]
  iintro ⟨%v,%hv,%hl,%hP,H⟩; iexists v; iframe H %hv %hl
  exact pure_intro (fun b hb => h b (hP b hb))

theorem split_bytewise (n : Nat) (l : loc) (β : OwnState) (P : mbyte → Prop) (ly : layout) (hn : n ≤ ly.ly_size) :
    (bytewise (GF := GF) P ly).ty_own β l ⊢ iprop((bytewise P (ly_set_size ly n)).ty_own β l ∗
      (bytewise P (ly_offset ly n)).ty_own β (l +ₗ (n : Int))) := by
  dsimp only [bytewise]
  iintro ⟨%v,%hv,%hl,%hP,H⟩
  have hlen : v.length = ly.ly_size := hv
  have ht : (v.take n).length = n := by simp only [List.length_take,hlen,Nat.min_eq_left hn]
  ihave ⟨H1,H2⟩ := (heap_mapsto_own_state_app l (v.take n) (v.drop n) β).mp $$ [H]
  · rw [List.take_append_drop]; iexact H
  isimp only [ht] at H2
  isplitl [H1]
  · iexists v.take n; iframe H1
    isplit; · exact pure_intro ht
    isplit; · exact pure_intro hl
    exact pure_intro (fun b hb => hP b (List.mem_of_mem_take hb))
  · iexists v.drop n; iframe H2
    isplit; · exact pure_intro (by change (v.drop n).length = ly.ly_size - n; simp only [List.length_drop,hlen])
    isplit; · exact pure_intro (has_layout_ly_offset l n ly hl)
    exact pure_intro (fun b hb => hP b (List.mem_of_mem_drop hb))

theorem merge_bytewise (l : loc) (β : OwnState) (P : mbyte → Prop) (ly1 ly2 : layout)
    (hn : ly1.ly_size ≤ ly2.ly_size) (ha : ly_align ly2 ≤ ly_align ly1) :
    (bytewise (GF := GF) P ly1).ty_own β l -∗
    (bytewise P (ly_offset ly2 ly1.ly_size)).ty_own β (l +ₗ (ly1.ly_size : Int)) -∗
    (bytewise P ly2).ty_own β l := by
  dsimp only [bytewise]
  iintro ⟨%v1,%hv1,%hl1,%hp1,H1⟩ ⟨%v2,%hv2,_,%hp2,H2⟩
  iexists v1 ++ v2
  have hlen1 : v1.length = ly1.ly_size := hv1
  have hlen2 : v2.length = ly2.ly_size - ly1.ly_size := hv2
  isplit; · exact pure_intro (by change (v1 ++ v2).length = ly2.ly_size; simp only [List.length_append,hlen1,hlen2]; omega)
  isplit; · exact pure_intro (has_layout_loc_trans' l ly2 ly1 hl1 ha)
  isplit; · exact pure_intro (fun b hb => (List.mem_append.mp hb).elim (hp1 b) (hp2 b))
  rw [(heap_mapsto_own_state_app l v1 v2 β).to_eq,hlen1]; iframe H1 H2

theorem bytewise_loc_in_bounds (l : loc) (β : OwnState) (P : mbyte → Prop) (ly : layout) :
    (bytewise (GF := GF) P ly).ty_own β l ⊢ loc_in_bounds l ly.ly_size := by
  dsimp only [bytewise]
  iintro ⟨%v,%hv,_,_,H⟩
  rw [← hv]
  iapply heap_mapsto_own_state_loc_in_bounds l β v $$ H
@[li_instance] instance (priority := 1001 - 0) loc_in_bounds_bytewise (β : OwnState) (P : mbyte → Prop) (ly : layout) :
    LocInBounds (bytewise (GF := GF) P ly) β ly.ly_size := ⟨fun l => bytewise_loc_in_bounds l β P ly⟩

/-- bytes.v:86: upstream's `where \`{!∀ x, ContainsEx (ly2 x)} :-` form, the class premise bound before the colon (the
same term; `syntax.lean` provides `:-` alone). -/
theorem subsume_bytewise_ex {A : Type} (M : LiModal GF) (l : loc) (β : OwnState) (P1 P2 : mbyte → Prop)
    (ly1 : layout) (ly2 : A → layout) (T : A → IProp GF) [∀ x, ContainsEx (ly2 x)] :
    subsume ((bytewise P1 ly1).ty_own β l) M (fun x => (bytewise P2 (ly2 x)).ty_own β l) T :-
      exhale ⌜∀ b, P1 b → P2 b⌝; ∃ x, exhale ⌜ly1 = ly2 x⌝; return T x := by
  liFromSyntaxProof
  unfold subsume
  iintro ⟨%hp,%x,%he,HT⟩ H
  iapply M.li_modal_intro; iexists x; iframe HT
  dsimp only; rw [← he]; iapply bytewise_weaken l β P1 P2 ly1 hp $$ H


/-- bytes.v:94, `| 50`. -/
@[reducible] def subsume_bytewise_ex_inst := [instance subsume_bytewise_ex]
attribute [instance 1001 - 50, li_instance] subsume_bytewise_ex_inst

theorem subsume_bytewise_eq {A : Type} (M : LiModal GF) (l : loc) (β : OwnState) (P1 P2 : mbyte → Prop)
    (ly1 ly2 : layout) [hc : CanSolve (ly1.ly_size = ly2.ly_size)] (T : A → IProp GF) :
    iprop(⌜∀ b,P1 b → P2 b⌝ ∗ (⌜has_layout_loc l ly1⌝ -∗ M.li_modal (iprop(⌜has_layout_loc l ly2⌝ ∗ ∃ x,T x)))) ⊢
      subsume ((bytewise P1 ly1).ty_own β l) M (fun _ : A => (bytewise P2 ly2).ty_own β l) T := by
  have hsz : ly1.ly_size = ly2.ly_size := hc.can_solve_proof
  unfold subsume
  dsimp only [bytewise]
  iintro ⟨%hp,HT⟩ ⟨%v,%hv,%hl,%hP,H⟩
  ihave HM := HT $$ %hl
  iapply M.li_modal_bind; iframe HM
  iintro ⟨%hl2,%x,HT⟩
  iapply M.li_modal_intro; iexists x; iframe HT
  iexists v; iframe H %hl2
  isplit; · exact pure_intro (hv.trans hsz)
  exact pure_intro (fun b hb => hp b (hP b hb))


/-- bytes.v:108, `| 5`. -/
@[reducible] def subsume_bytewise_eq_inst := [instance subsume_bytewise_eq]
attribute [instance 1001 - 5, li_instance] subsume_bytewise_eq_inst

theorem subsume_bytewise_merge {A : Type} (M : LiModal GF) (l : loc) (β : OwnState) (P1 P2 : mbyte → Prop)
    (ly1 ly2 : layout) [hc : CanSolve (ly1.ly_size ≤ ly2.ly_size)] (T : A → IProp GF) :
    iprop(⌜∀ b,P1 b → P2 b⌝ ∗ ⌜ly_align ly2 ≤ ly_align ly1⌝ ∗
      (bytewise P2 (ly_offset ly2 ly1.ly_size)).ty_own β (l +ₗ (ly1.ly_size : Int)) ∗ ∃ x,T x) ⊢
      subsume ((bytewise P1 ly1).ty_own β l) M (fun _ : A => (bytewise P2 ly2).ty_own β l) T := by
  have hn : ly1.ly_size ≤ ly2.ly_size := hc.can_solve_proof
  unfold subsume
  iintro ⟨%hp,%ha,H2,%x,HT⟩ H1
  iapply M.li_modal_intro; iexists x; iframe HT
  iapply merge_bytewise l β P2 ly1 ly2 hn ha $$ [H1] H2
  iapply bytewise_weaken l β P1 P2 ly1 hp $$ H1


/-- bytes.v:123, `| 10`. -/
@[reducible] def subsume_bytewise_merge_inst := [instance subsume_bytewise_merge]
attribute [instance 1001 - 10, li_instance] subsume_bytewise_merge_inst

theorem subsume_bytewise_split {A : Type} (M : LiModal GF) (l : loc) (β : OwnState) (P1 P2 : mbyte → Prop)
    (ly1 ly2 : layout) [hc : CanSolve (ly2.ly_size ≤ ly1.ly_size)] (T : A → IProp GF) :
    iprop(⌜∀ b,P1 b → P2 b⌝ ∗ ⌜ly_align ly2 ≤ ly_align ly1⌝ ∗
      ((bytewise P1 (ly_offset ly1 ly2.ly_size)).ty_own β (l +ₗ (ly2.ly_size : Int)) -∗ M.li_modal (iprop(∃ x,T x)))) ⊢
      subsume ((bytewise P1 ly1).ty_own β l) M (fun _ : A => (bytewise P2 ly2).ty_own β l) T := by
  have hn : ly2.ly_size ≤ ly1.ly_size := hc.can_solve_proof
  unfold subsume
  iintro ⟨%hp,%ha,HT⟩ H
  ihave ⟨H1,H2⟩ := split_bytewise ly2.ly_size l β P1 ly1 hn $$ H
  ihave H1 := bytewise_weaken l β P1 P2 (ly_set_size ly1 ly2.ly_size) hp $$ H1
  ihave HM := HT $$ H2
  iapply M.li_modal_bind; iframe HM
  iintro ⟨%x,HT⟩
  iapply M.li_modal_intro; iexists x; iframe HT
  dsimp only [bytewise]
  icases H1 with ⟨%v,%hv,%hl,%hP,H⟩
  change has_layout_val v ly2 at hv
  iexists v; iframe H %hv %hP
  exact pure_intro (has_layout_loc_trans' l ly2 ly1 hl ha)


/-- bytes.v:142, `| 10`. -/
@[reducible] def subsume_bytewise_split_inst := [instance subsume_bytewise_split]
attribute [instance 1001 - 10, li_instance] subsume_bytewise_split_inst

theorem uninit_mono {A : Type} (M : LiModal GF) (l : loc) (ty : RefinedType GF) (ly : layout)
    [hd : TCDone (ty.ty_has_op_type (UntypedOp ly) .MCNone)] (T : A → IProp GF) :
    iprop(∀ v,ty.ty_own_val v -∗ M.li_modal (iprop(∃ x,T x))) ⊢
      subsume (ty.ty_own .Own l) M (fun _ : A => (uninit ly).ty_own .Own l) T := by
  have hot : ty.ty_has_op_type (UntypedOp ly) .MCNone := hd.done_proof
  unfold subsume
  iintro HT H
  ihave %hl := ty.ty_aligned _ _ l hot $$ H
  icases ty.ty_deref _ _ l hot $$ H with ⟨%v,Hl,Hv⟩
  ihave %hv := ty.ty_size_eq _ _ v hot $$ Hv
  ihave HM := HT $$ %v Hv
  iapply M.li_modal_bind; iframe HM
  iintro ⟨%x,HT⟩
  iapply M.li_modal_intro; iexists x; iframe HT
  dsimp only [uninit,bytewise,heap_mapsto_own_state]
  iexists v; iframe Hl
  isplit; · exact pure_intro hv
  isplit; · exact pure_intro hl
  exact pure_intro (fun _ _ => trivial)


/-- bytes.v:204: `[instance uninit_mono]` without `Existing Instance`, applied by upstream's `Hint Extern 5`
(bytes.v:248, guarded against `ty` being `uninit _`: the interpreter's, item 2). -/
@[reducible] def uninit_mono_inst := [instance uninit_mono]

open Lean Elab Tactic in
/-- bytes.v:248: `Hint Extern 5 (Subsume (_ ◁ₗ ?ty) _ (λ _, _ ◁ₗ (uninit _))) => lazymatch ty with | uninit _ => fail |
_ => unshelve notypeclasses refine (uninit_mono_inst _ _ _ _ _ _) end` ("this hint should only apply if `ty` is not
`uninit`, as this case is covered by the rules for bytes"): the guard on the source type, then the refinement with its
`TCDone` premise unshelved as a goal of the search; single-success; `_ ◁ₗ ty` is `ty_own ty Own _`
(type.v:438), so the ownership mode is `Own` on both sides of the pattern. -/
@[li_hint_extern 5 (RefinedC.Lithium.Subsume (RefinedType.ty_own _ .Own _) _ (fun _ => RefinedType.ty_own (uninit _) .Own _)) : typeclass_instances, li_extern_single_success]
def uninit_mono_hint : TacticM Unit := withMainContext do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData
  unless t.isAppOfArity ``RefinedC.Lithium.Subsume 5 do liNoMatch m!"uninit_mono_hint: the goal is not `Subsume _ _ _`"
  let P1 := (t.getArg! 2).consumeMData
  unless P1.isAppOfArity ``RefinedType.ty_own 5 do liNoMatch m!"uninit_mono_hint: the source is not an ownership"
  -- `_ ◁ₗ ?ty` is `ty_own ?ty Own _` (type.v:438): `Own` on both sides
  unless (P1.getArg! 3).consumeMData.isConstOf ``OwnState.Own do liNoMatch m!"uninit_mono_hint: the source is not owned"
  let P2 := (t.getArg! 4).consumeMData
  unless P2.isLambda && P2.bindingBody!.consumeMData.isAppOfArity ``RefinedType.ty_own 5
      && (P2.bindingBody!.consumeMData.getArg! 3).consumeMData.isConstOf ``OwnState.Own do
    liNoMatch m!"uninit_mono_hint: the target is not an owned `uninit _`"
  if (P1.getArg! 2).consumeMData.isAppOf ``uninit then liNoMatch m!"uninit_mono_hint: the source is `uninit _`"
  let (c, holes) ← RefinedC.Lithium.liLemmaApp ``uninit_mono_inst
  RefinedC.Lithium.liUnshelve (discard <| RefinedC.Lithium.liNotypeclassesRefine c (inner := holes))

abbrev zeroed (ly : layout) : RefinedType GF := bytewise (fun b => b = MByte byte0 none) ly

theorem subsume_uninit_zeroed {A : Type} (M : LiModal GF) (p : loc) (ly1 ly2 : layout) (T : A → IProp GF) :
    iprop(⌜ly_align ly1 = ly_align ly2⌝ ∗ ⌜ly2.ly_size = 0⌝ ∗ ((uninit ly1).ty_own .Own p -∗ ∃ x,T x)) ⊢
      subsume ((uninit ly1).ty_own .Own p) M (fun _ : A => (zeroed ly2).ty_own .Own p) T := by
  unfold subsume
  iintro ⟨%ha,%hs,HT⟩ H
  ihave %hl := (uninit ly1).ty_aligned (UntypedOp ly1) .MCNone p rfl $$ H
  have hb : (uninit (GF := GF) ly1).ty_own .Own p ⊢ loc_in_bounds p ly1.ly_size := bytewise_loc_in_bounds p .Own (fun _ => True) ly1
  ihave #Hb := hb $$ H
  icases HT $$ H with ⟨%x,HT⟩
  iapply M.li_modal_intro; iexists x; iframe HT
  dsimp only [zeroed,bytewise,heap_mapsto_own_state]
  iexists []
  isplit; · exact pure_intro hs.symm
  isplit; · exact pure_intro (has_layout_loc_trans' p ly2 ly1 hl (Nat.le_of_eq ha.symm))
  isplit; · exact pure_intro (fun _ h => False.elim (List.not_mem_nil h))
  rw [(heap_mapsto_nil p 1).to_eq]
  iapply loc_in_bounds_shorten p ly1.ly_size 0 (Nat.zero_le _) $$ Hb


/-- bytes.v:284, `| 3`. -/
@[reducible] def subsume_uninit_zeroed_inst := [instance subsume_uninit_zeroed]
attribute [instance 1001 - 3, li_instance] subsume_uninit_zeroed_inst

theorem type_add_bytewise (v2 : val) (β : OwnState) (P : mbyte → Prop) (ly : layout) (p : loc)
    (n : Int) (it : int_type) (T : val → RefinedType GF → IProp GF) :
    iprop(⌜n ∈ it⌝ -∗ ⌜0 ≤ n⌝ ∗ ⌜n.toNat ≤ ly.ly_size⌝ ∗
      ((bytewise P (ly_set_size ly n.toNat)).ty_own β p -∗ (n @@ int it).ty_own_val v2 -∗
        T (val_of_loc (p +ₗ n)) ((p +ₗ n) @@ frac_ptr β (bytewise P (ly_offset ly n.toNat))))) ⊢
      typed_bin_op v2 ((n @@ int it).ty_own_val v2) (val_of_loc p) ((bytewise P ly).ty_own β p)
        (PtrOffsetOp (it_layout u8)) (IntOp it) PtrOp T := by
  unfold typed_bin_op typed_val_expr
  iintro HT Hv Hp %Φ HΦ
  isimp only [with_refinement_mk, int, int_inner_type] at Hv
  icases Hv with %hv
  icases HT $$ %(val_to_Z_in_range v2 it n hv) with ⟨%hn,%hsize,HT⟩
  ihave ⟨H1,H2⟩ := split_bytewise n.toNat p β P ly hsize $$ Hp
  have hnat : (n.toNat : Int) = n := Int.toNat_of_nonneg hn
  isimp only [hnat] at H2
  ihave #Hb := bytewise_loc_in_bounds (p +ₗ n) β P (ly_offset ly n.toNat) $$ H2
  have hoff : p offset{it_layout u8}ₗ n = p +ₗ n := offset_loc_sz1 _ _ _ rfl
  iapply wp_ptr_offset _ (val_of_loc p) p ⊤ it n (it_layout u8) v2 (val_to_of_loc p) hv $$ [Hb] [H1 H2 HT HΦ]
  · rw [hoff]; iapply loc_in_bounds_shorten (p +ₗ n) _ 0 (Nat.zero_le _) $$ Hb
  · iintro !>; rw [hoff]
    iapply HΦ $$ %(val_of_loc (p +ₗ n)) %((p +ₗ n) @@ frac_ptr β (bytewise P (ly_offset ly n.toNat))) [H2] [H1 HT]
    · dsimp only [with_refinement_mk, frac_ptr, frac_ptr_type]; iframe H2; exact pure_intro rfl
    · iapply HT $$ H1 [ ]
      exact pure_intro hv

/-- bytes.v:166. -/
@[reducible] def type_add_bytewise_inst := [instance type_add_bytewise]
attribute [instance 1001 - 0, li_instance] type_add_bytewise_inst

end RefinedC.Typing
