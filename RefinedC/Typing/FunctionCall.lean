import RefinedC.Typing.ProgramJudgements
import RefinedC.Typing.TypeOwnership
import RefinedC.Typing.Memcast
import RefinedC.Typing.FunctionTyping
import RefinedC.Iris.CallLifting

/-
FOLLOWED: RefinedC 2e89846b, theories/typing/function.v:5–190.
Function-pointer type and full call rule, including arguments, locals and cleanup.
LocVec carries the source vector lengths; concrete map lookup replaces stdpp lookup.
-/

namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode Iris.ProgramLogic
variable {GF : BundledGFunctors} [TypeG GF]

def mk_FR (ty : RefinedType GF) (R : IProp GF) : FnRet GF := ⟨ty, R⟩
def FP_wf {B : Type} (tys : List (RefinedType GF)) (Pa : IProp GF) (fr : B → FnRet GF) : FnParams GF :=
  ⟨tys, Pa, B, fr⟩

theorem introduce_typed_stmt_wand (R1 R2 : val → RefinedType GF → IProp GF) (fn : function)
    (ls : List loc) : introduce_typed_stmt fn ls R1 ⊢
      (∀ v ty, R1 v ty -∗ R2 v ty) -∗ introduce_typed_stmt fn ls R2 := by
  unfold introduce_typed_stmt typed_stmt
  iintro H Hw %hlen
  iapply stmt_wand $$ [H] [Hw]
  · iapply H $$ %hlen
  · unfold typed_stmt_post_cond
    iintro %v ⟨%ty, Hv, Hslots, HR⟩
    iexists ty; iframe Hv Hslots
    iapply Hw $$ %v %ty HR

def function_ptr_type {A : Type} (fp : A → FnParams GF) (f : loc) : RefinedType GF where
  ty_has_op_type ot _ := is_ptr_ot ot
  ty_own β l := iprop(∃ fn, ⌜has_layout_loc l void_ptr⌝ ∗ heap_mapsto_own_state l β (val_of_loc f) ∗
    fntbl_entry f fn ∗ ▷ typed_function fn fp)
  ty_own_val v := iprop(∃ fn, ⌜v = val_of_loc f⌝ ∗ fntbl_entry f fn ∗ ▷ typed_function fn fp)
  ty_share l E _ := by
    iintro ⟨%fn, Hly, Hl, Hf, Hty⟩
    imod heap_mapsto_own_state_share l (val_of_loc f) E $$ Hl with Hl
    imodintro; iexists fn; iframe Hly Hl Hf Hty
  ty_shr_pers _ := inferInstance
  ty_aligned ot _ l hot := by
    rw [is_ptr_ot_layout ot hot]
    iintro ⟨%fn, H, _⟩; iexact H
  ty_size_eq ot _ v hot := by
    rw [is_ptr_ot_layout ot hot]
    iintro ⟨%fn, %hv, _⟩
    subst v
    exact pure_intro (val_to_loc_length _ ⟨f, val_to_of_loc f⟩)
  ty_deref _ _ _ _ := by
    dsimp only [heap_mapsto_own_state]
    iintro ⟨%fn, _, Hl, Hf, Hty⟩
    iexists (val_of_loc f); iframe Hl
    iexists fn; iframe Hf Hty; exact pure_intro rfl
  ty_ref ot _ l v hot := by
    rw [is_ptr_ot_layout ot hot]
    dsimp only [heap_mapsto_own_state]
    iintro Hly Hl ⟨%fn, %hv, Hf, Hty⟩
    subst v
    iexists fn; iframe Hly Hl Hf Hty
  ty_memcast_compat v ot mt st hot := by
    apply mem_cast_compat_loc _ v ot st mt hot
    iintro ⟨%fn, %hv, _⟩
    exact pure_intro ⟨f, hv⟩

/-- function.v:121: `function_ptr`. Refined by the function's location `f`: a pointer to `f`, where the function
table holds at `f` a function that satisfies the specification `fp` (`typed_function`, under a later). The call rule
`type_call_fnptr` consumes it. -/
def function_ptr {A : Type} (fp : A → FnParams GF) : RType GF loc := ⟨function_ptr_type fp⟩

@[li_instance] instance (priority := 1001 - 0) copyable_function_ptr {A : Type} (p : loc) (fp : A → FnParams GF) :
    Copyable (p @@ function_ptr fp) where
  copy_own_persistent _ := by dsimp only [with_refinement_mk, function_ptr, function_ptr_type]; infer_instance
  copy_shr_acc E ot l hE hot := by
    dsimp only [with_refinement_mk, function_ptr, function_ptr_type] at hot ⊢
    rw [is_ptr_ot_layout ot hot]
    iintro ⟨%fn, Hly, Hl, Hf, Hty⟩
    imod heap_mapsto_own_state_to_mt l (val_of_loc p) E .Shr hE $$ Hl with ⟨%q, _, Hl⟩
    imodintro; iframe Hly; iexists q, (val_of_loc p); iframe Hl
    isplitl [Hf Hty]
    · iintro !>; iexists fn; iframe Hf Hty; exact pure_intro rfl
    · iintro _; imodintro; itrivial

theorem typed_args_layouts (tys : List (RefinedType GF)) (ps : List (var_name × layout))
    (ht : Forall2 (fun ty p => ty.ty_has_op_type (UntypedOp p.2) .MCNone) tys ps) (vs : List val) :
    ([∗list] v;ty ∈ vs;tys, ty.ty_own_val v) ⊢ ⌜Forall2 has_layout_val vs (ps.map Prod.snd)⌝ := by
  induction ht generalizing vs with
  | nil =>
    iintro H
    ihave %hlen := BigSepL2.bigSepL2_length $$ H
    have he : vs = [] := by cases vs <;> simp_all
    subst vs
    exact pure_intro .nil
  | @cons ty p tys ps ht hts ih =>
    cases vs with
    | nil =>
      iintro H
      ihave %hlen := BigSepL2.bigSepL2_length $$ H
      simp only [List.length_nil, List.length_cons] at hlen
      omega
    | cons v vs =>
      rw [BigSepL2.bigSepL2_cons.to_eq]
      iintro ⟨Hv, Hvs⟩
      ihave %hv := ty.ty_size_eq (UntypedOp p.2) .MCNone v ht $$ Hv
      ihave %hvs := ih vs $$ Hvs
      exact pure_intro (.cons hv hvs)

theorem args_owned (tys : List (RefinedType GF)) (ps : List (var_name × layout))
    (ht : Forall2 (fun ty p => ty.ty_has_op_type (UntypedOp p.2) .MCNone) tys ps)
    (ls : List loc) (hs : Forall2 has_layout_loc ls (ps.map Prod.snd)) (vs : List val) :
    ([∗list] l;v ∈ ls;vs, heap_mapsto l 1 v) ⊢
      ([∗list] v;ty ∈ vs;tys, ty.ty_own_val v) -∗ [∗list] l;ty ∈ ls;tys, ty.ty_own .Own l := by
  induction ht generalizing ls vs with
  | nil => cases hs; rw [BigSepL2.bigSepL2_nil.to_eq]; iintro _ _; itrivial
  | @cons ty p tys ps ht hts ih =>
    cases hs with
    | @cons l ly ls lys hl hs =>
      cases vs with
      | nil =>
        iintro H _
        ihave %hlen := BigSepL2.bigSepL2_length $$ H
        simp only [List.length_nil, List.length_cons] at hlen
        omega
      | cons v vs =>
        simp only [BigSepL2.bigSepL2_cons.to_eq]
        iintro ⟨Hl, Hls⟩ ⟨Hv, Hvs⟩
        isplitl [Hl Hv]
        · iapply ty.ty_ref (UntypedOp p.2) .MCNone l v ht $$ %hl Hl Hv
        · iapply ih ls hs vs $$ Hls Hvs

private theorem forall2_lengths {A B : Type} {R : A → B → Prop} {xs : List A} {ys : List B}
    (h : Forall2 R xs ys) : xs.length = ys.length := by
  induction h with
  | nil => rfl
  | @cons x y xs ys h hs ih => simp only [List.length_cons, ih]

theorem local_uninit (ls : List loc) (ps : List (var_name × layout)) :
    ([∗list] l;p ∈ ls;ps, heap_mapsto_layout (GF := GF) l 1 p.2) ⊢
      [∗list] l;p ∈ ls;ps, (uninit p.2).ty_own .Own l := by
  apply BigSepL2.bigSepL2_mono
  intro k l p hl hp
  exact (uninit_own_spec l p.2).mpr

theorem type_call_fnptr {A : Type} (l : loc) (v : val) (vl : List val)
    (tys : List (RefinedType GF)) (fp : A → FnParams GF)
    (T : val → RefinedType GF → IProp GF) :
    (([∗list] v;ty ∈ vl;tys, ty.ty_own_val v) -∗ ‖={⊤}=‖ ∃ x,
      ([∗list] v;ty ∈ vl;(fp x).fp_atys, ty.ty_own_val v) ∗ (fp x).fp_Pa ∗
      ∀ v x', ((fp x).fp_fr x').fr_R -∗ T v ((fp x).fp_fr x').fr_rty) ⊢
      typed_call v ((l @@ function_ptr fp).ty_own_val v) vl tys T := by
  unfold typed_call typed_val_expr
  dsimp only [with_refinement_mk, function_ptr, function_ptr_type]
  iintro HT ⟨%fn, %hv, He, Hfn⟩ Htys %Φ HΦ
  subst v
  iapply fupd_wp
  imod HT $$ Htys with ⟨%x, Hvl, HPa, Hr⟩
  isimp only [typed_function] at Hfn
  ihave Hfn := Hfn $$ %x
  icases Hfn with ⟨>%ht, #Hfn⟩
  ihave %hly := typed_args_layouts (fp x).fp_atys fn.f_args ht vl $$ Hvl
  iapply wp_fupd
  iapply wp_call (val_of_loc l) vl l fn _ (val_to_of_loc l) hly $$ He
  imodintro
  inext
  iintro %lsa %lsv %hla Ha Hv
  ihave %hlen1 := BigSepL2.bigSepL2_length $$ Ha
  ihave %hlen2 := BigSepL2.bigSepL2_length $$ Hv
  ihave %hlen3 := BigSepL2.bigSepL2_length $$ Hvl
  have hlenargs := forall2_lengths ht
  let lsa' : LocVec (fp x).fp_atys.length := ⟨lsa, hlen1.trans hlen3⟩
  let lsv' : LocVec fn.f_local_vars.length := ⟨lsv, hlen2⟩
  ihave Hbody := Hfn $$ %lsa' %lsv'
  iexists typed_stmt_post_cond fn (lsa ++ lsv) (fn_ret_prop (fp x).fp_fr)
  isplitl [Hbody Ha Hv Hvl HPa]
  · isimp only [introduce_typed_stmt, typed_stmt] at Hbody
    iapply Hbody $$ [Ha Hv Hvl HPa] %_
    · iframe HPa
      isplitl [Ha Hvl]
      · iapply args_owned (fp x).fp_atys fn.f_args ht lsa hla vl $$ Ha Hvl
      · iapply local_uninit lsv fn.f_local_vars $$ Hv
    · simp only [lsa', lsv', List.length_append, hlen1, hlen2, hlen3, hlenargs]
  · unfold typed_stmt_post_cond
    iintro %v ⟨%ty, Hv, Hslots, Hret⟩
    have hslen : lsa.length = fn.f_args.length := hlen1.trans (hlen3.trans hlenargs)
    isimp only [(BigSepL2.bigSepL2_append (l1a := lsa) (l2a := fn.f_args) (Or.inl hslen)).to_eq] at Hslots
    icases Hslots with ⟨Ha, Hlocals⟩
    iframe Ha Hlocals
    isimp only [fn_ret_prop] at Hret
    imod Hret $$ Hv with ⟨%y, Hty, HR, _⟩
    imodintro
    iapply HΦ $$ Hty [Hr HR]
    iapply Hr $$ %v %y HR

end RefinedC.Typing
