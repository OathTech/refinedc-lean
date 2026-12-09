import RefinedC.Typing.ProgramJudgements
import RefinedC.Typing.TypeOwnership
import RefinedC.Iris.ByteType
import RefinedC.Iris.Atomic
import RefinedC.Iris.HeapLifting

/-!
FOLLOWED: RefinedC 2e89846b, typing/programs.v:1381–1397,1418–1449,1465–1507; bytes.v:227–242 (BSD).
Full copy/move reads and writes retain masks and closing continuations. The CopyAs registration premise is expanded to its logical copy_as judgment; TCDone premises are explicit propositions.
-/

namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode Iris.ProgramLogic
variable {GF : BundledGFunctors} [TypeG GF]

theorem type_write_own_copy (a : Bool) (E : CoPset) (ty : RefinedType GF)
    (l : loc) (ty2 : RefinedType GF) (v : val) (ot : op_type)
    (T : RefinedType GF → IProp GF) [Copyable ty]
    [hd : TCDone (ty2.ty_has_op_type (UntypedOp (ot_layout ot)) .MCNone)] :
    typed_write_end a E ot v ty l .Own ty2 T :-
      exhale ⌜ty.ty_has_op_type (UntypedOp (ot_layout ot)) .MCNone⌝;
      inhale ty.ty_own_val v;
      return T ty := by
  liFromSyntaxProof
  have h2 : ty2.ty_has_op_type (UntypedOp (ot_layout ot)) .MCNone := hd.done_proof
  unfold typed_write_end
  iintro ⟨%ht, HT⟩ Hl #Hv
  ihave %hl := ty2.ty_aligned _ _ l h2 $$ Hl
  ihave ⟨%vo, Hl, Hvo⟩ := ty2.ty_deref _ _ l h2 $$ Hl
  ihave %hvo := ty2.ty_size_eq _ _ vo h2 $$ Hvo
  simp only [ot_layout] at hvo
  ihave %hv := ty.ty_size_eq _ _ v ht $$ Hv
  simp only [ot_layout] at hl hv
  iapply fupd_mask_intro (show (if a then ∅ else E) ⊆ E from by cases a <;> simp only [Bool.false_eq_true, ↓reduceIte]; exact Iris.Std.LawfulSet.subset_refl; exact Iris.Std.LawfulSet.empty_subset)
  iintro Hmask
  isplit; exact pure_intro hv
  isplitl [Hl]
  · unfold heap_mapsto_layout
    iexists vo
    isplit; exact pure_intro hvo
    isplit; exact pure_intro hl
    iexact Hl
  · inext; iintro Hl
    imod Hmask
    imodintro; iexists ty
    isplitl [Hl]
    · iapply ty.ty_ref _ _ l v ht $$ %hl Hl Hv
    · iapply HT $$ Hv

theorem type_write_own_move (a : Bool) (E : CoPset) (ty : RefinedType GF)
    (l : loc) (ty2 : RefinedType GF) (v : val) (ot : op_type)
    [hd : TCDone (ty2.ty_has_op_type (UntypedOp (ot_layout ot)) .MCNone)]
    (T : RefinedType GF → IProp GF) :
    typed_write_end a E ot v ty l .Own ty2 T :-
      exhale ⌜ty.ty_has_op_type (UntypedOp (ot_layout ot)) .MCNone⌝;
      ∀ v', inhale ty2.ty_own_val v'; return T ty := by
  liFromSyntaxProof
  have h2 : ty2.ty_has_op_type (UntypedOp (ot_layout ot)) .MCNone := hd.done_proof
  unfold typed_write_end
  iintro ⟨%ht, HT⟩ Hl Hv
  ihave %hl := ty2.ty_aligned _ _ l h2 $$ Hl
  ihave ⟨%vo, Hl, Hvo⟩ := ty2.ty_deref _ _ l h2 $$ Hl
  ihave %hvo := ty2.ty_size_eq _ _ vo h2 $$ Hvo
  simp only [ot_layout] at hvo
  ihave %hv := ty.ty_size_eq _ _ v ht $$ Hv
  simp only [ot_layout] at hl hv
  iapply fupd_mask_intro (show (if a then ∅ else E) ⊆ E from by cases a <;> simp only [Bool.false_eq_true, ↓reduceIte]; exact Iris.Std.LawfulSet.subset_refl; exact Iris.Std.LawfulSet.empty_subset)
  iintro Hmask
  isplit; exact pure_intro hv
  isplitl [Hl]
  · unfold heap_mapsto_layout
    iexists vo
    isplit; exact pure_intro hvo
    isplit; exact pure_intro hl
    iexact Hl
  · inext; iintro Hl
    imod Hmask
    imodintro; iexists ty
    isplitl [Hl Hv]
    · iapply ty.ty_ref _ _ l v ht $$ %hl Hl Hv
    · iapply HT $$ %vo Hvo

theorem type_read_move_copy (E : CoPset) (l : loc) (ty : RefinedType GF)
    (ot : op_type) (mc a : Bool) [hd : TCDone (ty.ty_has_op_type ot .MCCopy)]
    (T : val → RefinedType GF → RefinedType GF → IProp GF) :
    (∀ v, T v (uninit (ot_layout ot)) ty) ⊢ typed_read_end a E l .Own ty ot mc T := by
  have ht : ty.ty_has_op_type ot .MCCopy := hd.done_proof
  unfold typed_read_end
  iintro HT Hl
  ihave %hl := ty.ty_aligned ot .MCCopy l ht $$ Hl
  ihave ⟨%v, Hl, Hv⟩ := ty.ty_deref ot .MCCopy l ht $$ Hl
  ihave %hv := ty.ty_size_eq ot .MCCopy v ht $$ Hv
  iapply fupd_mask_intro (show (if a then ∅ else E) ⊆ E from by cases a <;> simp only [Bool.false_eq_true, ↓reduceIte]; exact Iris.Std.LawfulSet.subset_refl; exact Iris.Std.LawfulSet.empty_subset)
  iintro Hclose
  iexists 1, v, ty; iframe Hl %hl %hv
  isplitl [Hv]
  · inext; iexact Hv
  · inext; iintro %st Hl Hv
    imod Hclose
    imodintro; iexists uninit (ot_layout ot), ty
    isplitl [Hv]
    · cases mc with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; iexact Hv
      | true => simp only [↓reduceIte]; iapply ty.ty_memcast_compat v ot .MCCopy st ht $$ Hv
    · isplitl [Hl]
      · rw [(uninit_own_spec l (ot_layout ot)).to_eq]
        unfold heap_mapsto_layout
        iexists v; iframe Hl %hv %hl
      · iapply HT

theorem type_read_copy (a : Bool) (β : OwnState) (l : loc) (ty : RefinedType GF)
    (ot : op_type) (E : CoPset) (mc : Bool) [HC : CopyAs l β ty]
    (T : val → RefinedType GF → RefinedType GF → IProp GF) :
    (HC.copy_as_proof (fun ty' => iprop(⌜ty'.ty_has_op_type ot .MCCopy⌝ ∗ ⌜mtE ⊆ E⌝ ∗
      ∀ v, T v ty' ty'))).i2p_P ⊢ typed_read_end a E l β ty ot mc T :=
  (HC.copy_as_proof _).i2p_proof.trans (by
  unfold copy_as typed_read_end
  iintro H Hl
  ihave ⟨%ty', Hl, %hc, %hot, %hE, HT⟩ := H $$ Hl
  letI := hc
  cases β with
  | Own =>
    ihave %hl := ty'.ty_aligned ot .MCCopy l hot $$ Hl
    ihave ⟨%v, Hl, #Hv⟩ := ty'.ty_deref ot .MCCopy l hot $$ Hl
    ihave %hv := ty'.ty_size_eq ot .MCCopy v hot $$ Hv
    iapply fupd_mask_intro (show (if a then ∅ else E) ⊆ E from by
      cases a <;> simp only [Bool.false_eq_true, ↓reduceIte]
      exact Iris.Std.LawfulSet.subset_refl
      exact Iris.Std.LawfulSet.empty_subset)
    iintro Hclose
    iexists 1, v, ty'; iframe Hl %hl %hv
    isplit; inext; iexact Hv
    inext; iintro %st Hl _
    imod Hclose
    imodintro; iexists ty', ty'
    isplit
    · cases mc with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; iexact Hv
      | true => simp only [↓reduceIte]; iapply ty'.ty_memcast_compat v ot .MCCopy st hot $$ Hv
    · isplitl [Hl]
      · iapply ty'.ty_ref ot .MCCopy l v hot $$ %hl Hl Hv
      · iapply HT
  | Shr =>
    icases Hl with #Hl
    imod Copyable.copy_shr_acc E ot l hE hot $$ Hl with ⟨%hl, %q, %v, Hmt, #Hv, _⟩
    ihave Hsize := later_mono (ty'.ty_size_eq ot .MCCopy v hot) $$ Hv
    icases Hsize with >%hv
    iapply fupd_mask_intro (show (if a then ∅ else E) ⊆ E from by
      cases a <;> simp only [Bool.false_eq_true, ↓reduceIte]
      exact Iris.Std.LawfulSet.subset_refl
      exact Iris.Std.LawfulSet.empty_subset)
    iintro Hclose
    iexists q, v, ty'; iframe Hmt Hv %hl %hv
    inext; iintro %st _ Hv
    imod Hclose
    imodintro; iexists ty', ty'; iframe Hl
    isplitl [Hv]
    · cases mc with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; iexact Hv
      | true => simp only [↓reduceIte]; iapply ty'.ty_memcast_compat v ot .MCCopy st hot $$ Hv
    · iapply HT)

theorem type_use (ot : op_type) (T : val → RefinedType GF → IProp GF) (e : expr)
    (o : order) (mc : Bool) :
    ⌜match o with | Na2Ord => False | _ => True⌝ ∗
      typed_read (match o with | ScOrd => true | _ => false) e ot mc T ⊢
      typed_val_expr (Use o ot mc e) T := by
  unfold typed_val_expr typed_read Use
  iintro ⟨%ho, Hr⟩ %Φ HΦ
  have hb : WP (to_rtexpr e) {{ v, WP (to_rtexpr (Deref o ot mc (Val v))) {{ Φ }} }} ⊢
      WP (to_rtexpr (Deref o ot mc e)) {{ Φ }} := by
    have h := wp_bind (EvContext.fill [ExprCtx (DerefCtx o ot mc)]) (e := to_rtexpr e)
      (s := .NotStuck) (E := ⊤) (Φ := Φ)
    simpa only [fill_agrees, RefinedC.Caesium.fill, List.foldl_cons, List.foldl_nil,
      lang_fill_item, expr_fill_item, to_rtexpr, ToVal.ofVal, of_val] using h
  iapply hb
  iapply Hr
  iintro %l Hl
  cases o with
  | Na2Ord => exact ho.elim
  | ScOrd =>
    iapply wp_atomic (E2 := ∅)
    imod Hl with ⟨%v, %q, %ty, %hl, %hv, Hl, Hv, HT⟩
    simp only [↓reduceIte]
    imodintro
    iapply wp_deref v _ (val_of_loc l) l ot q ∅ ScOrd mc (Or.inl rfl) (val_to_of_loc l) hl hv $$ Hl
    inext; iintro %st Hl
    imod HT $$ %st Hl Hv with ⟨%ty', Hv, HT⟩
    imodintro; iapply HΦ $$ Hv HT
  | Na1Ord =>
    iapply fupd_wp
    iapply wp_fupd
    imod Hl with ⟨%v, %q, %ty, %hl, %hv, Hl, Hv, HT⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    imodintro
    iapply wp_deref v _ (val_of_loc l) l ot q ⊤ Na1Ord mc (Or.inr rfl) (val_to_of_loc l) hl hv $$ Hl
    inext; iintro %st Hl
    imod HT $$ %st Hl Hv with ⟨%ty', Hv, HT⟩
    imodintro; iapply HΦ $$ Hv HT

/-! programs.v:1443, 1484, 1505 and bytes.v:240: the registrations, with their costs. -/

/-- bytes.v:240, `| 70`. -/
@[reducible] def type_read_move_copy_inst := [instance type_read_move_copy]
attribute [instance 1001 - 70, li_instance] type_read_move_copy_inst

@[reducible] def type_read_copy_inst := [instance type_read_copy]
attribute [instance 1001 - 10, li_instance] type_read_copy_inst
@[reducible] def type_write_own_copy_inst := [instance type_write_own_copy]
attribute [instance 1001 - 20, li_instance] type_write_own_copy_inst
@[reducible] def type_write_own_move_inst := [instance type_write_own_move]
attribute [instance 1001 - 70, li_instance] type_write_own_move_inst

end RefinedC.Typing
