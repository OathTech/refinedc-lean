import RefinedC.Typing.Memcast
import RefinedC.Typing.HeapTyping
import RefinedC.Typing.Array
import RefinedC.Typing.TypeBase
import RefinedC.Typing.ProgramContext
import RefinedC.Typing.Places
/-!
FOLLOWED: RefinedC 2e89846b, typing/singleton.v (BSD). Full value/at_value
records and all logical rules. The already transcribed Array.place is reused.
SimplifyHyp-generated premise packages are explicit assertions with entailment
certificates, preserving the original continuation. Search priority n remains
an unused argument; no search interpreter is supplied.
-/
namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode
variable {GF : BundledGFunctors} [TypeG GF]
private theorem value_memcast_id (v : val) (ot ot' : op_type) (h : is_value_ot ot ot') (hv : mem_cast_id v ot) :
    mem_cast_id v ot' := by
  cases ot' <;> dsimp only [is_value_ot] at h
  all_goals first | (subst ot; exact hv) | (intro st; simp only [mem_cast,Option.getD_some])
def value (ot : op_type) (v : val) : RefinedType GF where
  ty_has_op_type ot' _ := is_value_ot ot ot'
  ty_own β l := iprop(⌜has_layout_loc l (ot_layout ot)⌝ ∗ ⌜has_layout_val v (ot_layout ot)⌝ ∗
    ⌜mem_cast_id v ot⌝ ∗ heap_mapsto_own_state l β v)
  ty_own_val v' := iprop(⌜mem_cast_id v ot⌝ ∗ ⌜has_layout_val v (ot_layout ot)⌝ ∗ ⌜v' = v⌝)
  ty_share l E _ := by
    iintro ⟨H1,H2,H3,H⟩
    imod heap_mapsto_own_state_share l v E $$ H with H
    imodintro; iframe
  ty_shr_pers _ := inferInstance
  ty_aligned ot' _ l h := by
    rw [is_value_ot_layout ot ot' h]
    iintro ⟨H,_,_,_⟩; iexact H
  ty_size_eq ot' _ v' h := by
    rw [is_value_ot_layout ot ot' h]
    iintro ⟨_,%hv,%he⟩; subst v'; exact pure_intro hv
  ty_deref _ _ _ _ := by
    dsimp only [heap_mapsto_own_state]
    iintro ⟨_,%hv,%hid,H⟩; iexists v; iframe H %hv %hid; exact pure_intro rfl
  ty_ref ot' _ _ _ h := by
    dsimp only [heap_mapsto_own_state]
    rw [is_value_ot_layout ot ot' h]
    iintro Hly Hl ⟨Hid,Hv,%he⟩; subst_vars; iframe
  ty_memcast_compat v' ot' mt st h := by
    iintro ⟨%hid,%hv,%he⟩; subst v'
    cases mt with
    | MCNone => itrivial
    | MCCopy =>
      dsimp only
      rw [value_memcast_id v ot ot' h hid st]
      iframe %hid %hv; exact pure_intro rfl
    | MCId => exact pure_intro (value_memcast_id v ot ot' h hid)

theorem value_simplify (v : val) (ot : op_type) (p : val) (M : LiModal GF) (T : IProp GF) :
    iprop(⌜v = p⌝ -∗ ⌜has_layout_val v (ot_layout ot)⌝ -∗ ⌜mem_cast_id v ot⌝ -∗ M.li_modal T) ⊢
      simplify_hyp ((value ot p).ty_own_val v) M T := by
  unfold simplify_hyp; dsimp only [value]
  iintro HT ⟨%hid,%hv,%he⟩; subst p; iapply HT $$ %rfl %hv %hid


/-- singleton.v:26: `[instance value_simplify with 0%N]`. -/
@[reducible] def value_simplify_inst := [instance value_simplify with 0]
attribute [instance 1001 - 0, li_instance] value_simplify_inst

theorem value_subsume_goal {A : Type} (M : LiModal GF) (v : val) (v' : A → val) (ot : op_type)
    (ty : RefinedType GF) (T : A → IProp GF) :
    iprop(⌜ty.ty_has_op_type ot .MCId⌝ ∗ (ty.ty_own_val v -∗ M.li_modal (iprop(∃ x,⌜v = v' x⌝ ∗ T x)))) ⊢
      subsume (ty.ty_own_val v) M (fun x => (value ot (v' x)).ty_own_val v) T := by
  unfold subsume
  iintro ⟨%hot,HT⟩ H
  ihave %hv := ty.ty_size_eq ot .MCId v hot $$ H
  ihave %hid := ty_memcast_compat_id v ot ty hot $$ H
  ihave HM := HT $$ H
  iapply M.li_modal_bind; iframe HM
  iintro ⟨%x,%he,HT⟩
  iapply M.li_modal_intro; iexists x; dsimp only [value]
  rw [← he]; iframe HT %hv %hid; exact pure_intro rfl


/-- singleton.v:37. -/
@[reducible] def value_subsume_goal_inst := [instance value_subsume_goal]
attribute [instance 1001 - 0, li_instance] value_subsume_goal_inst

theorem value_subsume_goal_loc {A : Type} (M : LiModal GF) (l : loc) (v' : A → val) (ot : op_type)
    (ty : RefinedType GF) (T : A → IProp GF) :
    iprop(⌜ty.ty_has_op_type ot .MCId⌝ ∗ ∀ v,ty.ty_own_val v -∗ M.li_modal (iprop(∃ x,⌜v = v' x⌝ ∗ T x))) ⊢
      subsume (ty.ty_own .Own l) M (fun x => (value ot (v' x)).ty_own .Own l) T := by
  unfold subsume
  iintro ⟨%hot,HT⟩ H
  ihave %hl := ty.ty_aligned ot .MCId l hot $$ H
  icases ty.ty_deref ot .MCId l hot $$ H with ⟨%v,Hl,H⟩
  ihave %hv := ty.ty_size_eq ot .MCId v hot $$ H
  ihave %hid := ty_memcast_compat_id v ot ty hot $$ H
  ihave HM := HT $$ %v H
  iapply M.li_modal_bind; iframe HM
  iintro ⟨%x,%he,HT⟩
  iapply M.li_modal_intro; iexists x; dsimp only [value,heap_mapsto_own_state]
  rw [← he]; iframe HT Hl %hl %hv %hid


/-- singleton.v:51. -/
@[reducible] def value_subsume_goal_loc_inst := [instance value_subsume_goal_loc]
attribute [instance 1001 - 0, li_instance] value_subsume_goal_loc_inst

theorem value_subsume_own_ptrop {A : Type} (M : LiModal GF) (l : loc) (β : OwnState) (v' : A → val)
    (ty : RefinedType GF) (T : A → IProp GF) :
    iprop(ty.ty_own β l -∗ M.li_modal (iprop(∃ x,⌜v' x = val_of_loc l⌝ ∗ T x))) ⊢
      subsume (ty.ty_own β l) M (fun x => (value PtrOp (v' x)).ty_own_val (val_of_loc l)) T := by
  unfold subsume
  iintro HT H
  ihave HM := HT $$ H
  iapply M.li_modal_bind; iframe HM
  iintro ⟨%x,%he,HT⟩
  iapply M.li_modal_intro; iexists x; dsimp only [value]; rw [he]; iframe HT
  isplit; · exact pure_intro (mem_cast_id_loc l)
  isplit; · exact pure_intro (val_to_loc_length _ ⟨l,val_to_of_loc l⟩)
  exact pure_intro rfl


/-- singleton.v:61. -/
@[reducible] def value_subsume_own_ptrop_inst := [instance value_subsume_own_ptrop]
attribute [instance 1001 - 0, li_instance] value_subsume_own_ptrop_inst

theorem value_merge (v : val) (l : loc) (ot : op_type) (M : LiModal GF) (T : IProp GF) :
    find_in_context (FindVal v) (fun ty => iprop(⌜ty.ty_has_op_type (UntypedOp (ot_layout ot)) .MCNone⌝ ∗
      (ty.ty_own .Own l -∗ M.li_modal T))) ⊢ simplify_hyp ((value ot v).ty_own .Own l) M T := by
  dsimp only [find_in_context,FindVal,simplify_hyp,value,heap_mapsto_own_state]
  iintro ⟨%ty,Hv,%hot,HT⟩ ⟨%hly,_,_,Hl⟩
  iapply HT
  iapply ty.ty_ref (UntypedOp (ot_layout ot)) .MCNone l v hot $$ %hly Hl Hv


/-- singleton.v:71: `[instance value_merge with 50%N]`, `| 20`. -/
@[reducible] def value_merge_inst := [instance value_merge with 50]
attribute [instance 1001 - 20, li_instance] value_merge_inst

/-- singleton.v:74, with upstream's `TCDone` class premise. -/
theorem type_read_move (l : loc) (ty : RefinedType GF) (ot : op_type) (a : Bool) (E : CoPset) (mc : Bool)
    [hd : TCDone (ty.ty_has_op_type ot .MCId)] (T : val → RefinedType GF → RefinedType GF → IProp GF) :
    iprop(∀ v,T v (value ot v) ty) ⊢ typed_read_end a E l .Own ty ot mc T := by
  have hot : ty.ty_has_op_type ot .MCId := hd.done_proof
  unfold typed_read_end
  iintro HT Hl
  ihave %hl := ty.ty_aligned ot .MCId l hot $$ Hl
  icases ty.ty_deref ot .MCId l hot $$ Hl with ⟨%v,Hl,Hv⟩
  ihave %hv := ty.ty_size_eq ot .MCId v hot $$ Hv
  ihave %hid := ty_memcast_compat_id v ot ty hot $$ Hv
  iapply fupd_mask_intro (show (if a then ∅ else E) ⊆ E from by
    cases a <;> simp only [Bool.false_eq_true,↓reduceIte]
    exact Iris.Std.LawfulSet.subset_refl
    exact Iris.Std.LawfulSet.empty_subset)
  iintro Hclose
  iexists 1,v,ty; iframe Hl %hl %hv
  isplitl [Hv]; · inext; iexact Hv
  inext; iintro %st Hl Hv
  imod Hclose
  imodintro; rw [hid st]
  have he : (if mc then v else v) = v := by cases mc <;> rfl
  rw [he]
  iexists value ot v,ty
  iframe Hv
  isplitl [Hl]
  · dsimp only [value,heap_mapsto_own_state]; iframe Hl %hl %hv %hid
  · iapply HT


/-- singleton.v:89, `| 50`. -/
@[reducible] def type_read_move_inst := [instance type_read_move]
attribute [instance 1001 - 50, li_instance] type_read_move_inst

/-- singleton.v:94, in upstream's `:-` form, its `where` clause (the `TCDone` premise) bound before the colon. -/
theorem type_write_own (a : Bool) (ty : RefinedType GF) (E : CoPset) (l : loc) (ty2 : RefinedType GF)
    (v : val) (ot : op_type) (T : RefinedType GF → IProp GF)
    [hd : TCDone (ty.ty_has_op_type ot .MCId ∧ ty2.ty_has_op_type (UntypedOp (ot_layout ot)) .MCNone)] :
    typed_write_end a E ot v ty l .Own ty2 T :-
      ∀ v', inhale ty.ty_own_val v; inhale ty2.ty_own_val v'; return T (value ot v) := by
  liFromSyntaxProof
  have hot : ty.ty_has_op_type ot .MCId := hd.done_proof.1
  have h2 : ty2.ty_has_op_type (UntypedOp (ot_layout ot)) .MCNone := hd.done_proof.2
  unfold typed_write_end
  iintro HT Hl Hv
  ihave %hl := ty2.ty_aligned _ _ l h2 $$ Hl
  icases ty2.ty_deref _ _ l h2 $$ Hl with ⟨%v',Hl,Hv'⟩
  ihave %hv := ty.ty_size_eq _ _ v hot $$ Hv
  ihave %hv' := ty2.ty_size_eq _ _ v' h2 $$ Hv'
  ihave %hid := ty_memcast_compat_id v ot ty hot $$ Hv
  change has_layout_loc l (ot_layout ot) at hl
  change has_layout_val v' (ot_layout ot) at hv'
  iapply fupd_mask_intro (show (if a then ∅ else E) ⊆ E from by
    cases a <;> simp only [Bool.false_eq_true,↓reduceIte]
    exact Iris.Std.LawfulSet.subset_refl
    exact Iris.Std.LawfulSet.empty_subset)
  iintro Hclose
  isplit; · exact pure_intro hv
  isplitl [Hl]
  · unfold heap_mapsto_layout; iexists v'; iframe Hl %hl %hv'
  · inext; iintro Hl; imod Hclose; imodintro
    iexists value ot v
    isplitl [Hl]
    · dsimp only [value,heap_mapsto_own_state]; iframe Hl %hl %hv %hid
    · iapply HT $$ %v' Hv Hv'

/-- singleton.v:111, `| 50`. -/
@[reducible] def type_write_own_inst := [instance type_write_own]
attribute [instance 1001 - 50, li_instance] type_write_own_inst

def at_value (v : val) (ty : RefinedType GF) : RefinedType GF where
  ty_has_op_type ot _ := is_value_ot PtrOp ot
  ty_own β l := match β with | .Own => iprop((value PtrOp v).ty_own .Own l ∗ ty.ty_own_val v) | .Shr => iprop(True)
  ty_own_val v' := iprop((value PtrOp v).ty_own_val v' ∗ ty.ty_own_val v)
  ty_share _ _ _ := by iintro _; imodintro; itrivial
  ty_shr_pers _ := inferInstance
  ty_aligned ot mt l h := by iintro ⟨H,_⟩; iapply (value PtrOp v).ty_aligned ot mt l h $$ H
  ty_size_eq ot mt v' h := by iintro ⟨H,_⟩; iapply (value PtrOp v).ty_size_eq ot mt v' h $$ H
  ty_deref ot mt l h := by
    iintro ⟨H,Hty⟩
    icases (value PtrOp v).ty_deref ot mt l h $$ H with ⟨%v',Hl,H⟩
    iexists v'; iframe Hl H Hty
  ty_ref ot mt l v' h := by
    dsimp only
    iintro Hly Hl ⟨H,Hty⟩; iframe Hty
    iapply (value PtrOp v).ty_ref ot mt l v' h $$ Hly Hl H
  ty_memcast_compat v' ot mt st h := by
    iintro ⟨H,Hty⟩
    cases mt with
    | MCNone => itrivial
    | MCCopy =>
      dsimp only; iframe Hty
      iapply (value PtrOp v).ty_memcast_compat v' ot .MCCopy st h $$ H
    | MCId => iapply (value PtrOp v).ty_memcast_compat v' ot .MCId st h $$ H
theorem at_value_simplify_hyp_val (v : val) (v' : val) (ty : RefinedType GF) (M : LiModal GF) (T : IProp GF) :
    iprop((value PtrOp v').ty_own_val v -∗ ty.ty_own_val v' -∗ M.li_modal T) ⊢ simplify_hyp ((at_value v' ty).ty_own_val v) M T := by
  unfold simplify_hyp; dsimp only [at_value]
  iintro HT ⟨H1,H2⟩; iapply HT $$ H1 H2

/-- singleton.v:141: `[instance at_value_simplify_hyp_val with 0%N]`. -/
@[reducible] def at_value_simplify_hyp_val_inst := [instance at_value_simplify_hyp_val with 0]
attribute [instance 1001 - 0, li_instance] at_value_simplify_hyp_val_inst

theorem at_value_simplify_goal_val (v : val) (v' : val) (ty : RefinedType GF) (M : LiModal GF) (T : IProp GF) :
    iprop((value PtrOp v').ty_own_val v ∗ ty.ty_own_val v' ∗ T) ⊢ simplify_goal M ((at_value v' ty).ty_own_val v) T := by
  unfold simplify_goal
  refine Entails.trans ?_ (M.li_modal_intro _)
  dsimp only [at_value]
  iintro ⟨H1,H2,HT⟩; iframe HT; iframe H1 H2

/-- singleton.v:148: `[instance at_value_simplify_goal_val with 0%N]`. -/
@[reducible] def at_value_simplify_goal_val_inst := [instance at_value_simplify_goal_val with 0]
attribute [instance 1001 - 0, li_instance] at_value_simplify_goal_val_inst

theorem at_value_simplify_hyp_loc (l : loc) (v' : val) (ty : RefinedType GF) (M : LiModal GF) (T : IProp GF) :
    iprop((value PtrOp v').ty_own .Own l -∗ ty.ty_own_val v' -∗ M.li_modal T) ⊢ simplify_hyp ((at_value v' ty).ty_own .Own l) M T := by
  unfold simplify_hyp; dsimp only [at_value]
  iintro HT ⟨H1,H2⟩; iapply HT $$ H1 H2

/-- singleton.v:155: `[instance at_value_simplify_hyp_loc with 0%N]`. -/
@[reducible] def at_value_simplify_hyp_loc_inst := [instance at_value_simplify_hyp_loc with 0]
attribute [instance 1001 - 0, li_instance] at_value_simplify_hyp_loc_inst

theorem at_value_simplify_goal_loc (l : loc) (v' : val) (ty : RefinedType GF) (M : LiModal GF) (T : IProp GF) :
    iprop((value PtrOp v').ty_own .Own l ∗ ty.ty_own_val v' ∗ T) ⊢ simplify_goal M ((at_value v' ty).ty_own .Own l) T := by
  unfold simplify_goal
  refine Entails.trans ?_ (M.li_modal_intro _)
  dsimp only [at_value]
  iintro ⟨H1,H2,HT⟩; iframe HT; iframe H1 H2


/-- singleton.v:162: `[instance at_value_simplify_goal_loc with 0%N]`. -/
@[reducible] def at_value_simplify_goal_loc_inst := [instance at_value_simplify_goal_loc with 0]
attribute [instance 1001 - 0, li_instance] at_value_simplify_goal_loc_inst

theorem place_simplify (l : loc) (β : OwnState) (p : loc) (M : LiModal GF) (T : IProp GF) :
    iprop(⌜l = p⌝ -∗ M.li_modal T) ⊢ simplify_hyp ((place p).ty_own β l) M T := by
  unfold simplify_hyp; dsimp only [place]
  iintro HT %he; iapply HT $$ %he.symm


/-- singleton.v:184: `[instance place_simplify with 0%N]`. -/
@[reducible] def place_simplify_inst := [instance place_simplify with 0]
attribute [instance 1001 - 0, li_instance] place_simplify_inst

theorem place_simplify_goal (l : loc) (β : OwnState) (p : loc) (M : LiModal GF) (T : IProp GF) :
    iprop(⌜l = p⌝ ∗ T) ⊢ simplify_goal M ((place p).ty_own β l) T := by
  unfold simplify_goal
  refine Entails.trans ?_ (M.li_modal_intro _)
  dsimp only [place]
  iintro ⟨%he,HT⟩; iframe HT; exact pure_intro he.symm


/-- singleton.v:191: `[instance place_simplify_goal with 0%N]`. -/
@[reducible] def place_simplify_goal_inst := [instance place_simplify_goal with 0]
attribute [instance 1001 - 0, li_instance] place_simplify_goal_inst

/-- singleton.v:194, in upstream's `:-` form. -/
theorem simplify_goal_ex_place (l : loc) (β : OwnState) (ty : RefinedType GF) (M : LiModal GF) (T : IProp GF) :
    simplify_goal M (ty.ty_own β l) T :- exhale ⌜ty = place l⌝; return T := by
  liFromSyntaxProof
  unfold simplify_goal
  refine Entails.trans ?_ (M.li_modal_intro _)
  iintro ⟨%he,HT⟩; subst ty; iframe HT
  exact pure_intro rfl


/-- singleton.v:198: `[instance simplify_goal_ex_place with 99%N]` without `Existing Instance`, applied by upstream's
`Hint Extern 99 (SimplifyGoal _ (_ ◁ₗ{_} _.1ₗ) _)` (line 257; `.1ₗ` is `pure_definitions.v`'s `li_prod`). -/
@[reducible] def simplify_goal_ex_place_inst := [instance simplify_goal_ex_place with 99]
open Lean Elab Tactic in
/-- singleton.v:257: `Hint Extern 99 (SimplifyGoal _ (_ ◁ₗ{_} _.1ₗ) _) => (class_apply simplify_goal_ex_place_inst)` as a
`li_hint_extern` registration whose tactic is `liClassApply` of the definition (the engine's apply). -/
@[li_hint_extern 99 (RefinedC.Lithium.SimplifyGoal _ (RefinedType.ty_own (li_fst _) _ _) _) : typeclass_instances, li_extern_single_success]
def simplify_goal_ex_place_hint : TacticM Unit := RefinedC.Lithium.liClassApply ``simplify_goal_ex_place_inst

theorem type_addr_of_singleton (l : loc) (β : OwnState) (ty : RefinedType GF)
    (T : OwnState → RefinedType GF → RefinedType GF → IProp GF) :
    T β ty (place l) ⊢ typed_addr_of_end l β ty T := by
  unfold typed_addr_of_end
  iintro HT Hl; imodintro; iexists β,ty,place l; iframe Hl HT
  exact pure_intro rfl


/-- singleton.v:204. -/
@[reducible] def type_addr_of_singleton_inst := [instance type_addr_of_singleton]
attribute [instance 1001 - 0, li_instance] type_addr_of_singleton_inst

end RefinedC.Typing
namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode
variable {GF : BundledGFunctors} [TypeG GF]

/-- singleton.v:207, with upstream's `SimplifyHyp` class premise, its instance applied in the statement
(`(SH (…)).(i2p_P)` ↦ `(SH.simplify_hyp_proof (…)).i2p_P`; the modality `(={⊤}=)` is `lm_fupd ⊤`). -/
theorem typed_place_simpl (P : List (place_ectx_item GF)) (l : loc) (ty1 : RefinedType GF) (β1 : OwnState)
    (n : Nat) [SH : SimplifyHyp (ty1.ty_own β1 l) (lm_fupd ⊤) (some n)]
    (T : loc → OwnState → RefinedType GF → (RefinedType GF → RefinedType GF) →
      (RefinedType GF → IProp GF) → IProp GF) :
    (SH.simplify_hyp_proof (find_in_context (FindLoc l) (fun (β2,ty2) =>
      typed_place P l β2 ty2 (fun l3 β3 ty3 typ R =>
        T l3 β3 ty3 (fun _ => place l) (fun ty' => iprop((typ ty').ty_own β2 l ∗ R ty')))))).i2p_P ⊢
    typed_place P l β1 ty1 T := by
  have h := (SH.simplify_hyp_proof (find_in_context (FindLoc l) (fun (β2,ty2) =>
      typed_place P l β2 ty2 (fun l3 β3 ty3 typ R =>
        T l3 β3 ty3 (fun _ => place l) (fun ty' => iprop((typ ty').ty_own β2 l ∗ R ty')))))).i2p_proof
  dsimp only [simplify_hyp, lm_fupd] at h
  refine Entails.trans h ?_
  iintro H
  unfold typed_place
  iintro %Φ Hl HΦ
  iapply place_to_wp_fupd
  · iintro H; imod H with H; iexact H
  · imod H $$ Hl with H
    isimp only [find_in_context,FindLoc] at H
    icases H with ⟨%bt,Hl,HP⟩
    rcases bt with ⟨β2,ty2⟩
    imodintro
    isimp only [typed_place] at HP
    iapply HP $$ Hl [HΦ]
    iintro %l3 %β3 %ty3 %typ %R Hl Hc HT
    iapply HΦ $$ Hl [Hc] HT
    iintro %ty' Hl
    imod Hc $$ Hl with ⟨H1,H2⟩
    imodintro; dsimp only [place]
    iframe H1 H2; exact pure_intro rfl


/-- singleton.v:222, `| 1000`. -/
@[reducible] def typed_place_simpl_inst := [instance typed_place_simpl]
attribute [instance 1001 - 1000, li_instance] typed_place_simpl_inst

/-- singleton.v:225, as `typed_place_simpl`. -/
theorem typed_read_end_simpl (E : CoPset) (l : loc) (β : OwnState) (ty : RefinedType GF) (ot : op_type)
    (n : Nat) (mc : Bool) [SH : SimplifyHyp (ty.ty_own β l) (lm_fupd E) (some n)] (a : Bool)
    (T : val → RefinedType GF → RefinedType GF → IProp GF) :
    (SH.simplify_hyp_proof (find_in_context (FindLoc l) (fun (β2,ty2) =>
      typed_read_end a E l β2 ty2 ot mc (fun v ty' ty3 => iprop(ty'.ty_own β2 l -∗ T v (place l) ty3))))).i2p_P ⊢
    typed_read_end a E l β ty ot mc T := by
  have h := (SH.simplify_hyp_proof (find_in_context (FindLoc l) (fun (β2,ty2) =>
      typed_read_end a E l β2 ty2 ot mc (fun v ty' ty3 => iprop(ty'.ty_own β2 l -∗ T v (place l) ty3))))).i2p_proof
  dsimp only [simplify_hyp, lm_fupd] at h
  refine Entails.trans h ?_
  iintro H
  unfold typed_read_end
  iintro Hl
  imod H $$ Hl with H
  isimp only [find_in_context,FindLoc] at H
  icases H with ⟨%bt,Hl,HP⟩
  rcases bt with ⟨β2,ty2⟩
  isimp only [typed_read_end] at HP
  imod HP $$ Hl with ⟨%q,%v,%ty3,Hly,Hv,Hmt,Hty,HT⟩
  imodintro; iexists q,v,ty3; iframe Hly Hv Hmt Hty
  inext; iintro %st Hmt Hty
  imod HT $$ %st Hmt Hty with ⟨%ty',%ty3',Hret,Hloc,HT⟩
  imodintro; iexists place l,ty3'; iframe Hret
  dsimp only [place]
  isplit; · exact pure_intro rfl
  iapply HT $$ Hloc


/-- singleton.v:236, `| 1000`. -/
@[reducible] def typed_read_end_simpl_inst := [instance typed_read_end_simpl]
attribute [instance 1001 - 1000, li_instance] typed_read_end_simpl_inst

/-- singleton.v:239, as `typed_place_simpl`. -/
theorem typed_write_end_simpl (b : Bool) (E : CoPset) (ot : op_type) (v : val) (ty1 : RefinedType GF)
    (l : loc) (β : OwnState) (ty2 : RefinedType GF) (n : Nat) [SH : SimplifyHyp (ty2.ty_own β l) (lm_fupd E) (some n)]
    (T : RefinedType GF → IProp GF) :
    (SH.simplify_hyp_proof (find_in_context (FindLoc l) (fun (β3,ty3) =>
      typed_write_end b E ot v ty1 l β3 ty3 (fun ty' => iprop(ty'.ty_own β3 l -∗ T (place l)))))).i2p_P ⊢
    typed_write_end b E ot v ty1 l β ty2 T := by
  have h := (SH.simplify_hyp_proof (find_in_context (FindLoc l) (fun (β3,ty3) =>
      typed_write_end b E ot v ty1 l β3 ty3 (fun ty' => iprop(ty'.ty_own β3 l -∗ T (place l)))))).i2p_proof
  dsimp only [simplify_hyp, lm_fupd] at h
  refine Entails.trans h ?_
  iintro H
  unfold typed_write_end
  iintro Hl Hv
  imod H $$ Hl with H
  isimp only [find_in_context,FindLoc] at H
  icases H with ⟨%bt,Hl,HP⟩
  rcases bt with ⟨β3,ty3⟩
  isimp only [typed_write_end] at HP
  imod HP $$ Hl Hv with ⟨Hly,Hmt,HT⟩
  imodintro; iframe Hly Hmt
  inext; iintro Hmt
  imod HT $$ Hmt with ⟨%ty',Hloc,HT⟩
  imodintro; iexists place l
  dsimp only [place]
  isplit; · exact pure_intro rfl
  iapply HT $$ Hloc

/-- singleton.v:250, `| 1000`. -/
@[reducible] def typed_write_end_simpl_inst := [instance typed_write_end_simpl]
attribute [instance 1001 - 1000, li_instance] typed_write_end_simpl_inst

end RefinedC.Typing
