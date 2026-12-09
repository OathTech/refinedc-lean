import RefinedC.Typing.ProgramModal
import RefinedC.Typing.BooleanExtras
import RefinedC.Typing.TypeBase
import RefinedC.Typing.HeapTyping
import RefinedC.Typing.ProgramControl
/-!
FOLLOWED: RefinedC 2e89846b, typing/atomic_bool.v (BSD). The record, its liveness instance, the two subsumptions,
the read and write rules in upstream's `:-` syntax and the CAS rule, the registrations through `i2p` at upstream's
costs. The private lemmas are proof tooling; upstream's `iInv` steps are `inv_acc` here.
-/
namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode

def atomic_boolN : Namespace := ndot nroot "atomic_boolN"
variable {GF : BundledGFunctors} [TypeG GF]
def atomic_bool (it : int_type) (PT PF : IProp GF) : RefinedType GF where
  ty_has_op_type ot _ := is_bool_ot ot it .StrictBool
  ty_own β l := match β with
    | .Own => iprop(∃ b,(b @@ boolean it).ty_own .Own l ∗ if b then PT else PF)
    | .Shr => iprop(⌜has_layout_loc l (it_layout it)⌝ ∗ inv atomic_boolN
        (iprop(∃ b,(b @@ boolean it).ty_own .Own l ∗ if b then PT else PF)))
  ty_own_val v := iprop(∃ b,(b @@ boolean it).ty_own_val v ∗ if b then PT else PF)
  ty_share l E _ := by
    iintro ⟨%b,Hb,H⟩
    ihave %hl := (b @@ boolean it).ty_aligned (IntOp it) .MCNone l rfl $$ Hb
    change has_layout_loc l (it_layout it) at hl
    imod inv_alloc (N := atomic_boolN) (E := E) (iprop(∃ b,(b @@ boolean it).ty_own .Own l ∗ if b then PT else PF)) $$ [Hb H] with Hinv
    · iintro !>; iexists b; iframe Hb H
    imodintro; dsimp only
    iframe Hinv %hl
  ty_shr_pers _ := inferInstance
  ty_aligned ot mt l hot := by
    iintro ⟨%b,H,_⟩; iapply (b @@ boolean it).ty_aligned ot mt l hot $$ H
  ty_size_eq ot mt v hot := by
    iintro ⟨%b,H,_⟩; iapply (b @@ boolean it).ty_size_eq ot mt v hot $$ H
  ty_deref ot mt l hot := by
    iintro ⟨%b,Hb,H⟩
    icases (b @@ boolean it).ty_deref ot mt l hot $$ Hb with ⟨%v,Hm,Hv⟩
    iexists v; iframe Hm
    iexists b; iframe Hv H
  ty_ref ot mt l v hot := by
    iintro Hly Hm ⟨%b,Hv,H⟩
    iexists b; iframe H
    iapply (b @@ boolean it).ty_ref ot mt l v hot $$ Hly Hm Hv
  ty_memcast_compat v ot mt st hot := by
    iintro ⟨%b,Hv,H⟩
    ihave Hv := (b @@ boolean it).ty_memcast_compat v ot mt st hot $$ Hv
    cases mt with
    | MCNone => itrivial
    | MCId => iexact Hv
    | MCCopy => iexists b; iframe Hv H

@[li_instance] instance (priority := 1001 - 0) alloc_alive_atomic_bool (it : int_type) (β : OwnState) (PT PF : IProp GF) :
    AllocAlive (atomic_bool it PT PF) β iprop(True) where
  alloc_alive_alive l := by
    cases β with
    | Own =>
      dsimp only [atomic_bool]
      iintro _ ⟨%b,H,_⟩
      iapply AllocAlive.alloc_alive_alive (ty := b @@ boolean it) (β := .Own) (P := iprop(True)) l $$ [ ] H
      itrivial
    | Shr =>
      dsimp only [atomic_bool]
      iintro _ ⟨_,#Hinv⟩
      iapply heap_mapsto_alive_strong l
      imod inv_acc CoPset.subseteq_top $$ Hinv with ⟨H,_⟩
      icases H with ⟨%b,>H,_⟩
      iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
      iintro _
      isimp only [with_refinement_mk, generic_boolean, generic_boolean_type,heap_mapsto_own_state] at H
      icases H with ⟨%v,%n,%hv,_,_,H⟩
      iexists (1 : Qp),v; iframe H
      have hs := val_to_Z_length v it n hv
      have hp := bytes_per_int_gt_0 it
      exact pure_intro (by rw [hs]; omega_loc)

theorem subsume_atomic_bool_own_int {A : Type} (M : LiModal GF) (l : loc) (n : Int) (it : int_type)
    (PT PF T : A → IProp GF) :
    iprop((n @@ int it).ty_own .Own l -∗ M.li_modal (iprop(∃ x b,
      (b @@ boolean it).ty_own .Own l ∗ (if b then PT x else PF x) ∗ T x))) ⊢
      subsume ((n @@ int it).ty_own .Own l) M (fun x => (atomic_bool it (PT x) (PF x)).ty_own .Own l) T := by
  unfold subsume
  iintro HT H
  ihave HM := HT $$ H
  iapply M.li_modal_bind; iframe HM
  iintro ⟨%x,%b,H,Hif,HT⟩
  iapply M.li_modal_intro; iexists x; iframe HT
  dsimp only [atomic_bool]; iexists b; iframe H Hif
/-- atomic_bool.v:69, `[instance subsume_atomic_bool_own_int]`; cost 0. -/
@[reducible] def subsume_atomic_bool_own_int_inst := [instance subsume_atomic_bool_own_int]
attribute [instance 1001 - 0, li_instance] subsume_atomic_bool_own_int_inst

theorem subsume_atomic_bool_own_bool {A : Type} (M : LiModal GF) (l : loc) (b : Bool) (it : int_type)
    (PT PF T : A → IProp GF) :
    iprop(∃ x,(if b then PT x else PF x) ∗ T x) ⊢
      subsume ((b @@ boolean it).ty_own .Own l) M
        (fun x => (atomic_bool it (PT x) (PF x)).ty_own .Own l) T := by
  unfold subsume
  iintro ⟨%x,Hif,HT⟩ H
  iapply M.li_modal_intro; iexists x; iframe HT
  dsimp only [atomic_bool]; iexists b; iframe H Hif
/-- atomic_bool.v:76, `[instance subsume_atomic_bool_own_bool]`; cost 0. -/
@[reducible] def subsume_atomic_bool_own_bool_inst := [instance subsume_atomic_bool_own_bool]
attribute [instance 1001 - 0, li_instance] subsume_atomic_bool_own_bool_inst
end RefinedC.Typing

namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode
variable {GF : BundledGFunctors} [TypeG GF]
private theorem atomic_bool_mt_mask : mtE ⊆ (⊤ : CoPset) \ ↑atomic_boolN := by
  have hd : Iris.Std.Disjoint.disjoint mtN atomic_boolN := ndot_ne_disjoint nroot (by decide)
  intro p hp
  exact Iris.Std.LawfulSet.mem_diff.mpr ⟨CoPset.mem_full,fun hn => hd p ⟨hp,hn⟩⟩
private theorem atomic_bool_op_type (it : int_type) (ot : op_type)
    (h : match ot with | BoolOp => it = u8 | IntOp it' => it = it' | _ => False) :
    is_bool_ot ot it .StrictBool := by
  cases ot <;> simp_all only [is_bool_ot,and_true]

private theorem read_boolean_copy (l : loc) (b : Bool) (it : int_type) (ot : op_type) (mc : Bool)
    (E : CoPset) (hE : mtE ⊆ E) (hot : is_bool_ot ot it .StrictBool)
    (T : val → RefinedType GF → RefinedType GF → IProp GF) :
    iprop(∀ v,T v (b @@ boolean it) (b @@ boolean it)) ⊢
      typed_read_end true E l .Own (b @@ boolean it) ot mc T := by
  iintro HT
  iapply type_read_copy (HC := copy_as_id_inst l .Own (b @@ boolean it))
  iapply (.rfl : iprop(⌜(b @@ generic_boolean (GF := GF) .StrictBool it).ty_has_op_type ot .MCCopy⌝ ∗
    ⌜mtE ⊆ E⌝ ∗ ∀ v, _) ⊢ _)
  isplit; · exact pure_intro hot
  isplit; · exact pure_intro hE
  iexact HT

/-- atomic_bool.v:79, in upstream's `:-` syntax (`b0, _ ← destruct b` is `case_destruct`, not unfolded to
`∃ _ : Bool, …`). -/
theorem type_read_atomic_bool (l : loc) (β : OwnState) (it : int_type) (ot : op_type) (PT PF : IProp GF)
    (mc : Bool) (T : val → RefinedType GF → RefinedType GF → IProp GF) :
    typed_read_end true ⊤ l β (atomic_bool it PT PF) ot mc T :-
      exhale ⌜match ot with | BoolOp => it = u8 | IntOp it' => it = it' | _ => False⌝;
      ∀ (b : Bool) (v : val), b0, _ ← destruct b;
      inhale if b0 then PT else PF;
      exhale if b0 then PT else PF;
      {T v (atomic_bool it PT PF) (b0 @@ boolean it)} := by
  liFromSyntaxProof
  dsimp only [case_destruct]
  iintro ⟨%hot,HT⟩
  cases β with
  | Own =>
    iapply typed_read_end_mono_strong true ⊤ ⊤ l .Own (atomic_bool it PT PF) ot mc T rfl
    iintro H
    isimp only [atomic_bool] at H
    icases H with ⟨%b,Hb,Hif⟩
    imodintro; iexists OwnState.Own,(b @@ boolean it),iprop(True)
    iframe Hb
    isplit; · iintro !>; itrivial
    iapply read_boolean_copy l b it ot mc ⊤ CoPset.subseteq_top (atomic_bool_op_type it ot hot)
    iintro %v _ Hb Hv
    icases HT $$ %b %v with ⟨%_,HT⟩
    icases HT $$ Hif with ⟨Hif,HT⟩
    imodintro; iexists atomic_bool it PT PF,(b @@ boolean it)
    iframe Hv HT
    dsimp only [atomic_bool]; iexists b; iframe Hb Hif
  | Shr =>
    iapply typed_read_end_mono_strong true ⊤ (⊤ \ ↑atomic_boolN) l .Shr (atomic_bool it PT PF) ot mc T rfl
    iintro H
    isimp only [atomic_bool] at H
    icases H with ⟨%hl,#Hinv⟩
    imod inv_acc CoPset.subseteq_top $$ Hinv with ⟨⟨%b,>Hb,Hif⟩,Hclose⟩
    imodintro; iexists OwnState.Own,(b @@ boolean it),(if b then PT else PF)
    iframe Hb Hif
    iapply read_boolean_copy l b it ot mc (⊤ \ ↑atomic_boolN) atomic_bool_mt_mask (atomic_bool_op_type it ot hot)
    iintro %v Hif Hb Hv
    icases HT $$ %b %v with ⟨%_,HT⟩
    icases HT $$ Hif with ⟨Hif,HT⟩
    imod Hclose $$ [Hb Hif] with -
    · iintro !>; iexists b; iframe Hb Hif
    imodintro; iexists atomic_bool it PT PF,(b @@ boolean it)
    iframe Hv HT
    dsimp only [atomic_bool]; iframe Hinv %hl
/-- atomic_bool.v:109, `[instance type_read_atomic_bool]` at `| 10`; cost 10. -/
@[reducible] def type_read_atomic_bool_inst := [instance type_read_atomic_bool]
attribute [instance 1001 - 10, li_instance] type_read_atomic_bool_inst
end RefinedC.Typing

namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode
variable {GF : BundledGFunctors} [TypeG GF]
/-- atomic_bool.v:112, in upstream's `:-` syntax. -/
theorem type_write_atomic_bool (l : loc) (β : OwnState) (it : int_type) (ot : op_type) (PT PF : IProp GF)
    (v : val) (ty : RefinedType GF) (T : RefinedType GF → IProp GF) :
    typed_write_end true ⊤ ot v ty l β (atomic_bool it PT PF) T :-
      inhale ty.ty_own_val v;
      exhale ⌜match ot with | BoolOp => it = u8 | IntOp it' => it = it' | _ => False⌝;
      ∃ b : Bool, exhale (b @@ boolean it).ty_own_val v;
      exhale if b then PT else PF;
      {T (atomic_bool it PT PF)} := by
  liFromSyntaxProof
  iintro HT
  cases β with
  | Own =>
    iapply typed_write_end_mono_strong true ⊤ ⊤ ot v ty l .Own (atomic_bool it PT PF) T rfl
    iintro Hv H
    icases HT $$ Hv with ⟨%hot,%b,#Hnew,Hif,HT⟩
    have hly := is_bool_ot_layout ot it .StrictBool (atomic_bool_op_type it ot hot)
    isimp only [atomic_bool] at H
    icases H with ⟨%bold,H,_⟩
    imodintro; iexists b @@ boolean it,OwnState.Own,(bold @@ boolean it),iprop(True)
    iframe Hnew H
    isplit; · iintro !>; itrivial
    haveI : TCDone ((bold @@ generic_boolean (GF := GF) .StrictBool it).ty_has_op_type
      (UntypedOp (ot_layout ot)) .MCNone) := ⟨hly⟩
    iapply type_write_own_copy true ⊤ (b @@ boolean it) l
      (bold @@ boolean it) v ot
    liFromSyntaxProof
    isplit; · exact pure_intro hly
    iintro _ _ H
    imodintro; iexists atomic_bool it PT PF; iframe HT
    dsimp only [atomic_bool]; iexists b; iframe H Hif
  | Shr =>
    iapply typed_write_end_mono_strong true ⊤ (⊤ \ ↑atomic_boolN) ot v ty l .Shr (atomic_bool it PT PF) T rfl
    iintro Hv H
    icases HT $$ Hv with ⟨%hot,%b,#Hnew,Hif,HT⟩
    have hly := is_bool_ot_layout ot it .StrictBool (atomic_bool_op_type it ot hot)
    isimp only [atomic_bool] at H
    icases H with ⟨%hl,#Hinv⟩
    imod inv_acc CoPset.subseteq_top $$ Hinv with ⟨⟨%bold,>H,_⟩,Hclose⟩
    imodintro; iexists b @@ boolean it,OwnState.Own,(bold @@ boolean it),iprop(True)
    iframe Hnew H
    isplit; · iintro !>; itrivial
    haveI : TCDone ((bold @@ generic_boolean (GF := GF) .StrictBool it).ty_has_op_type
      (UntypedOp (ot_layout ot)) .MCNone) := ⟨hly⟩
    iapply type_write_own_copy true (⊤ \ ↑atomic_boolN) (b @@ boolean it) l
      (bold @@ boolean it) v ot
    liFromSyntaxProof
    isplit; · exact pure_intro hly
    iintro _ _ H
    imod Hclose $$ [H Hif] with -
    · iintro !>; iexists b; iframe H Hif
    imodintro; iexists atomic_bool it PT PF; iframe HT
    dsimp only [atomic_bool]; iframe Hinv %hl
/-- atomic_bool.v:140, `[instance type_write_atomic_bool]` at `| 10`; cost 10. -/
@[reducible] def type_write_atomic_bool_inst := [instance type_write_atomic_bool]
attribute [instance 1001 - 10, li_instance] type_write_atomic_bool_inst
end RefinedC.Typing

namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode Iris.ProgramLogic
variable {GF : BundledGFunctors} [TypeG GF]
private theorem atomic_bool_result (b : Bool) : ⊢@{IProp GF} (b @@ builtin_boolean).ty_own_val (val_of_bool b) := by
  dsimp only [with_refinement_mk, builtin_boolean, generic_boolean, generic_boolean_type]
  iexists bool_to_Z b
  isplit
  · exact pure_intro ((val_to_bool_iff_val_to_Z _ _).mp (val_to_of_bool b))
  · exact pure_intro rfl

theorem type_cas_atomic_bool (l : loc) (β : OwnState) (ot : op_type) (it : int_type) (PT PF : IProp GF)
    (lexp : loc) (Pexp : IProp GF) (vnew : val) (Pnew : IProp GF) (T : val → RefinedType GF → IProp GF) :
    iprop(Pexp -∗ Pnew -∗ ⌜match ot with | BoolOp => it = u8 | IntOp it' => it = it' | _ => False⌝ ∗
      ∃ bexp bnew,(bexp @@ boolean it).ty_own .Own lexp ∗
        (bnew @@ boolean it).ty_own_val vnew ∗ ⌜(ot_layout ot).ly_size ≤ bytes_per_addr⌝ ∗
        (((if bexp then PT else PF) -∗ (if bnew then PT else PF) ∗
            ((atomic_bool it PT PF).ty_own β l -∗ (bexp @@ boolean it).ty_own .Own lexp -∗
              T (val_of_bool true) (true @@ builtin_boolean))) ∧
          ((atomic_bool it PT PF).ty_own β l -∗ ((!bexp) @@ boolean it).ty_own .Own lexp -∗
              T (val_of_bool false) (false @@ builtin_boolean)))) ⊢
      typed_cas ot (val_of_loc l) ((atomic_bool it PT PF).ty_own β l) (val_of_loc lexp) Pexp vnew Pnew T := by
  unfold typed_cas typed_val_expr
  iintro HT Hl Hexp Hnew %Φ HΦ
  icases HT $$ Hexp Hnew with ⟨%hot,%bexp,%bnew,Hexp,#Hnew,%hsize,Hsub⟩
  cases β with
  | Own =>
    isimp only [atomic_bool] at Hl
    icases Hl with ⟨%b,Hb,Hif⟩
    by_cases he : b = bexp
    · subst b
      iapply wp_cas_suc_boolean it ot bexp bexp bnew l lexp vnew Φ ⊤ hot hsize rfl $$ Hb Hexp Hnew [Hif Hsub HΦ]
      iintro !> Hb Hexp
      ihave Hsub := and_elim_l $$ Hsub
      icases Hsub $$ Hif with ⟨Hif,HT⟩
      iapply HΦ $$ %(val_of_bool true) %(true @@ builtin_boolean) [ ] [HT Hb Hif Hexp]
      · iapply atomic_bool_result (GF := GF) true
      · iapply HT $$ [Hb Hif] Hexp
        dsimp only [atomic_bool]; iexists bnew; iframe Hb Hif
    · have he' : b = !bexp := by cases b <;> cases bexp <;> simp_all
      iapply wp_cas_fail_boolean ot it b bexp bnew l lexp vnew Φ ⊤ hot hsize he $$ Hb Hexp Hnew [Hif Hsub HΦ]
      iintro !> Hb Hexp
      ihave HT := and_elim_r $$ Hsub
      iapply HΦ $$ %(val_of_bool false) %(false @@ builtin_boolean) [ ] [HT Hb Hif Hexp]
      · iapply atomic_bool_result (GF := GF) false
      · iapply HT $$ [Hb Hif] [Hexp]
        · dsimp only [atomic_bool]; iexists b; iframe Hb Hif
        · rw [← he']; iexact Hexp
  | Shr =>
    isimp only [atomic_bool] at Hl
    icases Hl with ⟨%hl,#Hinv⟩
    iapply wp_atomic (E2 := ⊤ \ ↑atomic_boolN)
    imod inv_acc CoPset.subseteq_top $$ Hinv with ⟨⟨%b,>Hb,Hif⟩,Hclose⟩
    imodintro
    by_cases he : b = bexp
    · subst b
      iapply wp_cas_suc_boolean it ot bexp bexp bnew l lexp vnew _ (⊤ \ ↑atomic_boolN) hot hsize rfl $$ Hb Hexp Hnew [Hif Hsub HΦ Hclose]
      iintro !> Hb Hexp
      ihave Hsub := and_elim_l $$ Hsub
      icases Hsub $$ Hif with ⟨Hif,HT⟩
      imod Hclose $$ [Hb Hif] with -
      · iintro !>; iexists bnew; iframe Hb Hif
      imodintro
      iapply HΦ $$ %(val_of_bool true) %(true @@ builtin_boolean) [ ] [HT Hexp]
      · iapply atomic_bool_result (GF := GF) true
      · iapply HT $$ [ ] Hexp
        dsimp only [atomic_bool]; iframe Hinv %hl
    · have he' : b = !bexp := by cases b <;> cases bexp <;> simp_all
      iapply wp_cas_fail_boolean ot it b bexp bnew l lexp vnew _ (⊤ \ ↑atomic_boolN) hot hsize he $$ Hb Hexp Hnew [Hif Hsub HΦ Hclose]
      iintro !> Hb Hexp
      ihave HT := and_elim_r $$ Hsub
      imod Hclose $$ [Hb Hif] with -
      · iintro !>; iexists b; iframe Hb Hif
      imodintro
      iapply HΦ $$ %(val_of_bool false) %(false @@ builtin_boolean) [ ] [HT Hexp]
      · iapply atomic_bool_result (GF := GF) false
      · iapply HT $$ [ ] [Hexp]
        · dsimp only [atomic_bool]; iframe Hinv %hl
        · rw [← he']; iexact Hexp
/-- atomic_bool.v:193, `[instance type_cas_atomic_bool]`; cost 0. -/
@[reducible] def type_cas_atomic_bool_inst := [instance type_cas_atomic_bool]
attribute [instance 1001 - 0, li_instance] type_cas_atomic_bool_inst
end RefinedC.Typing
