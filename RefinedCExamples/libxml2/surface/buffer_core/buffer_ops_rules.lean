import RefinedCExamples.libxml2.surface.buffer_core.buffer_model

/- Ownership rules, c6abac5d; project application code, BSD-3-Clause.
`storage_frac_agree` and `storage_close` were in buffer_create_rules.lean (a file of the earlier development). -/
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing Iris Iris.BI Iris.ProofMode
open RefinedCExamples.libxml2.surface.buffer_core.generated_code
open RefinedCExamples.libxml2.surface.buffer_core.buffer_storage
open RefinedCExamples.libxml2.surface.buffer_core.buffer_model
namespace RefinedCExamples.libxml2.surface.buffer_core.buffer_ops_rules
variable {GF : BundledGFunctors} [TypeG GF]

@[li_instance] instance (priority := 1001 - 0) storage_frac_agree (ty1 ty2 : RefinedType GF) (β1 β2 : OwnState) :
    OptionableAgree (ty_of_rty (frac_ptr β1 ty1)) (ty_of_rty (frac_ptr β2 ty2)) := ⟨trivial⟩

section storage_close
variable [MallocG GF]
-- This proof precedes the upstream seal; the split module imports it sealed.
unseal bufStorage in
theorem storage_close (m : Option loc) (flags : Int) (bs : List (Option Int))
    (M : LiModal GF) (T : IProp GF) :
    case_destruct m (fun m _ => match m with
      | none => iprop(⌜bs = []⌝ ∗ T)
      | some base => case_if (Z.land flags 4 ≠ 0)
        iprop(base ◁ₗ{OwnState.Shr} array u8 (byteCells bs) ∗ T)
        iprop(base ◁ₗ malloced bs.length (array u8 (byteCells bs)) ∗ T)) ⊢
      simplify_goal M (bufStorage m flags bs) T := by
  unfold case_destruct simplify_goal
  iintro ⟨%b, HT⟩
  iapply M.li_modal_intro
  cases m with
  | none => exact .rfl
  | some base =>
    by_cases h : Z.land flags 4 ≠ 0
    · dsimp only [bufStorage]
      rw [decide_eq_true h, ite_eq_left rfl]
      isimp only [case_if] at HT
      ihave HT := and_elim_l $$ HT
      iapply HT $$ %h
    · dsimp only [bufStorage]
      rw [decide_eq_false h, ite_eq_right Bool.false_ne_true]
      isimp only [case_if] at HT
      ihave HT := and_elim_r $$ HT
      iapply HT $$ %h
@[reducible] def storage_close_inst := [instance storage_close with 0]
attribute [instance 1001 - 0, li_instance] storage_close_inst
end storage_close

-- This proof precedes the upstream seal; the split module imports it sealed.
unseal optionalOwned in
theorem optionalOwned_some_goal (p : loc) (ty : RefinedType GF) (M : LiModal GF) (T : IProp GF) :
    iprop(p ◁ₗ ty ∗ T) ⊢ simplify_goal M (optionalOwned (some p) ty) T := by
  unfold simplify_goal optionalOwned
  exact M.li_modal_intro _
-- This proof precedes the upstream seal; the split module imports it sealed.
unseal optionalOwned in
theorem optionalOwned_none_goal (ty : RefinedType GF) (M : LiModal GF) (T : IProp GF) :
    T ⊢ simplify_goal M (optionalOwned none ty) T := by
  unfold simplify_goal optionalOwned
  refine Entails.trans ?_ (M.li_modal_intro _)
  iintro HT
  iframe
@[reducible] def optionalOwned_some_goal_inst := [instance optionalOwned_some_goal with 0]
@[reducible] def optionalOwned_none_goal_inst := [instance optionalOwned_none_goal with 0]
attribute [instance 1001 - 0, li_instance] optionalOwned_some_goal_inst optionalOwned_none_goal_inst

theorem storage_alias_rebind {A : Type} (M : LiModal GF) (l : loc) (β : OwnState)
    (ly : layout) (base : loc) (idx : Int) (len : Nat) (base' : A → loc)
    (idx' : A → Int) (len' : A → Nat) (T : A → IProp GF) :
    iprop(∃ x, ⌜base' x = base⌝ ∗ ⌜idx' x = idx⌝ ∗ ⌜len' x = len⌝ ∗ T x) ⊢
      subsume iprop(l ◁ₗ{β} array_ptr ly base idx len) M
        (fun x => iprop(l ◁ₗ{β} array_ptr ly (base' x) (idx' x) (len' x))) T := by
  unfold subsume
  iintro ⟨%x, %hb, %hi, %hlen, HT⟩ Hl
  iapply M.li_modal_intro
  iexists x
  dsimp only
  rw [hb, hi, hlen]
  iframe
@[reducible] def storage_alias_rebind_inst := [instance storage_alias_rebind]
attribute [instance 1001 - 0, li_instance] storage_alias_rebind_inst

@[li_instance] instance (priority := 1001 - 0) storage_alias_copyable (p : loc) (ly : layout)
    (base : loc) (idx : Int) (len : Nat) : Copyable (p @@ frac_ptr .Own (array_ptr (GF := GF) ly base idx len)) where
  copy_own_persistent _ := by dsimp only [with_refinement_mk, frac_ptr, frac_ptr_type]; infer_instance
  copy_shr_acc E ot l hE hot := by
    dsimp only [with_refinement_mk, frac_ptr, frac_ptr_type, own_state_min] at hot ⊢
    rw [is_ptr_ot_layout ot hot]
    iintro ⟨Hly, #Hm, #Hty⟩
    imod heap_mapsto_own_state_to_mt l (val_of_loc p) E .Shr hE $$ Hm with ⟨%q, _, H⟩
    imodintro
    iframe Hly
    iexists q, (val_of_loc p)
    iframe H
    isplit
    · inext
      isimp only [array_ptr] at Hty
      dsimp only [array_ptr]
      iframe Hty
      exact pure_intro rfl
    · iintro _; imodintro; itrivial

/-- storage_extra.v:223. Reveal the cell type selected from the opaque buffer model. -/
@[li_instance] instance storage_lookup (bs : List (Option Int)) (i : Nat) (ty : RefinedType GF) :
    SimplBoth ((byteCells bs)[i]? = some ty) (∃ b, ty = byteCell b ∧ bs[i]? = some b) :=
  simpl_fmap_lookup bs i byteCell ty

/-- storage_extra.v:374. Both initialized and unknown bytes own live storage. -/
@[li_instance] instance storage_cell_alive (b : Option Int) (β : OwnState) :
    AllocAlive (byteCell (GF := GF) b) β iprop(True) := by
  cases b with
  | some z => exact alloc_alive_int z u8 β
  | none =>
    constructor
    intro l
    change iprop(True) ⊢ (uninit u8).ty_own β l -∗ alloc_alive_loc l
    dsimp only [uninit, bytewise]
    iintro _ ⟨%v, %hv, _, _, H⟩
    have hlen : v.length = 1 := hv
    iapply heap_mapsto_own_state_alloc l β v (by omega) $$ H

section allocated
variable [MallocG GF]
theorem bcBuffer_unfold (s : bcView) : TypeEquiv (GF := GF) (bcBuffer s)
    (∃ₜ (m : Option loc), ∃ₜ (raw : List (Option Int)), ∃ₜ (start : Int), ∃ₜ (flags : Int),
      malloced (layout_of struct__xmlBuf).ly_size (bufOwned m flags raw (bcHeader s m raw start flags))) := type_equiv_refl _
@[reducible] def bcBuffer_open_inst (s : bcView) :=
  [instance simplify_hyp_place_eq _ _ (bcBuffer_unfold (GF := GF) s) with 100]
@[reducible] def bcBuffer_close_inst (s : bcView) :=
  [instance simplify_goal_place_eq _ _ (bcBuffer_unfold (GF := GF) s) with 100]
attribute [instance 1001 - 0, li_instance] bcBuffer_open_inst bcBuffer_close_inst

-- This proof precedes the upstream seal; the split module imports it sealed.
unseal bufStorage in
theorem storage_open (m : Option loc) (flags : Int) (bs : List (Option Int))
    (M : LiModal GF) (T : IProp GF) :
    case_destruct m (fun m _ => match m with
      | none => iprop(⌜bs = []⌝ -∗ M.li_modal T)
      | some base => case_if (Z.land flags 4 ≠ 0)
        iprop(base ◁ₗ{OwnState.Shr} array u8 (byteCells bs) -∗ M.li_modal T)
        iprop(base ◁ₗ malloced bs.length (array u8 (byteCells bs)) -∗ M.li_modal T)) ⊢
      simplify_hyp (bufStorage m flags bs) M T := by
  unfold case_destruct simplify_hyp
  iintro ⟨%b, HT⟩ H
  cases m with
  | none =>
    isimp only [bufStorage] at H
    isimp only [] at HT
    iapply HT $$ H
  | some base =>
    by_cases h : Z.land flags 4 ≠ 0
    · have hs : bufStorage (GF := GF) (some base) flags bs =
          iprop(base ◁ₗ{OwnState.Shr} array u8 (byteCells bs)) := by
        dsimp only [bufStorage]
        rw [decide_eq_true h, ite_eq_left rfl]
      isimp only [hs] at H
      isimp only [case_if] at HT
      ihave HT := and_elim_l $$ HT
      iapply HT $$ %h H
    · have hs : bufStorage (GF := GF) (some base) flags bs =
          iprop(base ◁ₗ malloced bs.length (array u8 (byteCells bs))) := by
        dsimp only [bufStorage]
        rw [decide_eq_false h, ite_eq_right Bool.false_ne_true]
      isimp only [hs] at H
      isimp only [case_if] at HT
      ihave HT := and_elim_r $$ HT
      iapply HT $$ %h H
@[reducible] def storage_open_inst := [instance storage_open with 0]
attribute [instance 1001 - 0, li_instance] storage_open_inst
end allocated
end RefinedCExamples.libxml2.surface.buffer_core.buffer_ops_rules
