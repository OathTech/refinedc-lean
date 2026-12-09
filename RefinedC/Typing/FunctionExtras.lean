import RefinedC.Typing.FunctionCall
import RefinedC.Typing.TypeRelations
import RefinedC.Typing.TypeBase
import RefinedC.Typing.DirectAccess

/-!
FOLLOWED: RefinedC 2e89846b, typing/function.v:70–104, 188–308, 313–416 (BSD).
`typed_function_equiv`, the function-pointer subsumption rules in upstream's Lithium form (`subsume_fnptr_no_ex` with
its `iterate:` loops, proved through `iterate_elim1`/`iterate_elim0` as upstream proves it), the inline function
pointer and its call rule, the registrations (`[instance …]` ↦ `def … := [instance …]` with `attribute [instance …]`, the port's elaborator, upstream's
costs as `(priority := 1001 - cost)`), the `fn(∀ …) → ∃ …` specification notations and the `Section test`
fixtures.
-/
namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode Iris.ProgramLogic
variable {GF : BundledGFunctors} [TypeG GF]

private theorem equivalent_args {xs ys : List (RefinedType GF)}
    (h : Forall2 TypeEquiv xs ys) (ls : List loc) :
    ([∗list] l;ty ∈ ls;xs, ty.ty_own .Own l) =
    iprop([∗list] l;ty ∈ ls;ys, ty.ty_own .Own l) := by
  induction h generalizing ls with
  | nil => rfl
  | @cons x y xs ys h _ ih =>
    cases ls with
    | nil => rfl
    | cons l ls => simp only [BigSepL2.bigSepL2_cons.to_eq, h.own, ih]

private theorem forall2_length_eq {A B : Type} {R : A → B → Prop} {xs : List A} {ys : List B}
    (h : Forall2 R xs ys) : xs.length = ys.length := by
  induction h with
  | nil => rfl
  | @cons _ _ _ _ _ _ ih => simp only [List.length_cons, ih]

theorem typed_function_equiv {A : Type} (fn1 fn2 : function) (fp1 fp2 : A → FnParams GF)
    (hfn : fn1 = fn2)
    (hly : ∀ x, Forall2 (fun ty p => ty.ty_has_op_type (UntypedOp p.2) .MCNone)
      (fp2 x).fp_atys fn2.f_args)
    (hfp : ∀ x, ∃ he : (fp1 x).fp_rtype = (fp2 x).fp_rtype,
      Forall2 TypeEquiv (fp1 x).fp_atys (fp2 x).fp_atys ∧
      (fp1 x).fp_Pa = (fp2 x).fp_Pa ∧
      ∀ y, TypeEquiv ((fp1 x).fp_fr y).fr_rty ((fp2 x).fp_fr (cast he y)).fr_rty ∧
        ((fp1 x).fp_fr y).fr_R = ((fp2 x).fp_fr (cast he y)).fr_R) :
    typed_function fn1 fp1 ⊢ typed_function fn2 fp2 := by
  subst fn2
  unfold typed_function
  iintro H %x
  icases H $$ %x with ⟨_, #H⟩
  obtain ⟨he, hatys, hPa, hret⟩ := hfp x
  isplit
  · exact pure_intro (hly x)
  · iintro !> %lsa %lsv ⟨Ha, Hl, HP⟩
    let lsa' : LocVec (fp1 x).fp_atys.length := ⟨lsa.val, lsa.property.trans (forall2_length_eq hatys).symm⟩
    ihave Hbody := H $$ %lsa' %lsv [Ha Hl HP]
    · dsimp only [lsa']
      rw [equivalent_args hatys, hPa]
      iframe Ha Hl HP
    iapply introduce_typed_stmt_wand $$ Hbody
    unfold fn_ret_prop
    iintro %v %ty HR Hv
    imod HR $$ Hv with ⟨%y, Hty, HR, _⟩
    imodintro; iexists (cast he y)
    rw [← (hret y).1.value v, ← (hret y).2]
    iframe Hty HR

/-! function.v:188: the registration. -/

@[reducible] def type_call_fnptr_inst := [instance type_call_fnptr]
attribute [instance 1001 - 0, li_instance] type_call_fnptr_inst

theorem subsume_fnptr_val_ex {A B : Type} (M : LiModal GF) (v : val)
    (l1 : loc) (l2 : B → loc) (fnty1 : A → FnParams GF) (fnty2 : B → A → FnParams GF)
    [∀ x, ContainsEx (fnty2 x)] (T : B → IProp GF) :
    (∃ x, ⌜l1 = l2 x⌝ ∗ ⌜fnty1 = fnty2 x⌝ ∗ T x) ⊢
    subsume ((l1 @@ function_ptr fnty1).ty_own_val v) M
      (fun x => ((l2 x) @@ function_ptr (fnty2 x)).ty_own_val v) T := by
  unfold subsume
  iintro ⟨%x, %hl, %hf, HT⟩ H
  subst l1; subst fnty1
  iapply M.li_modal_intro
  iexists x; iframe H HT

@[reducible] def subsume_fnptr_val_ex_inst := [instance subsume_fnptr_val_ex]
attribute [instance 1001 - 5, li_instance] subsume_fnptr_val_ex_inst

theorem subsume_fnptr_loc {A B : Type} (M : LiModal GF) (l l1 : loc) (l2 : B → loc)
    (fnty1 : A → FnParams GF) (fnty2 : B → A → FnParams GF) (T : B → IProp GF) :
    (∃ x, ⌜l1 = l2 x⌝ ∗ ⌜fnty1 = fnty2 x⌝ ∗ T x) ⊢
    subsume ((l1 @@ function_ptr fnty1).ty_own .Own l) M
      (fun x => ((l2 x) @@ function_ptr (fnty2 x)).ty_own .Own l) T := by
  unfold subsume
  iintro ⟨%x, %hl, %hf, HT⟩ H
  subst l1; subst fnty1
  iapply M.li_modal_intro
  iexists x; iframe H HT

@[reducible] def subsume_fnptr_loc_inst := [instance subsume_fnptr_loc]
attribute [instance 1001 - 5, li_instance] subsume_fnptr_loc_inst

private theorem fn_layouts_transfer {tys1 tys2 : List (RefinedType GF)} {ps : List (var_name × layout)}
    (h1 : Forall2 (fun ty p => ty.ty_has_op_type (UntypedOp p.2) .MCNone) tys1 ps)
    (h2 : Forall2 (fun ty1 ty2 => ∀ p,ty1.ty_has_op_type (UntypedOp p) .MCNone →
      ty2.ty_has_op_type (UntypedOp p) .MCNone) tys1 tys2) :
    Forall2 (fun ty p => ty.ty_has_op_type (UntypedOp p.2) .MCNone) tys2 ps := by
  induction h2 generalizing ps with
  | nil => cases h1; exact .nil
  | @cons ty1 ty2 tys1 tys2 h _ ih =>
    cases h1 with
    | @cons _ p _ ps hp hs => exact .cons (h p.2 hp) (ih hs)

/-- function.v:212: `Section function_extra`'s rule, in upstream's syntax (`inhabitant` ↦ `default`). -/
theorem subsume_fnptr_no_ex {A A1 A2 : Type} (M : LiModal GF) (v : val) (l1 : loc) (l2 : A → loc)
    (fnty1 : A1 → FnParams GF) (fnty2 : A2 → FnParams GF) [Inhabited A1] (T : A → IProp GF) :
    subsume ((l1 @@ function_ptr fnty1).ty_own_val v) M
      (fun x => ((l2 x) @@ function_ptr fnty2).ty_own_val v) T :-
      and:
      | drop_spatial;
        ∀ a2,
        exhale ⌜Forall2 (fun ty1 ty2 =>
                    ∀ p, ty1.ty_has_op_type (UntypedOp p) .MCNone →
                         ty2.ty_has_op_type (UntypedOp p) .MCNone)
                  (fnty1 default).fp_atys (fnty2 a2).fp_atys⌝;
        inhale (fnty2 a2).fp_Pa;
        ls ← iterate: (fnty2 a2).fp_atys with [] {{ ty T ls,
               ∀ l, inhale (ty.ty_own .Own l); return T (ls ++ [l]) }};
        ∃ a1,
        exhale ⌜(fnty1 a1).fp_atys.length = (fnty2 a2).fp_atys.length⌝;
        iterate: (ls.zip (fnty1 a1).fp_atys) {{ e T, exhale (e.2.ty_own .Own e.1); return T }};
        exhale (fnty1 a1).fp_Pa;
        ∀ ret1 ret_val,
        inhale (((fnty1 a1).fp_fr ret1).fr_rty.ty_own_val ret_val);
        inhale ((fnty1 a1).fp_fr ret1).fr_R;
        ∃ ret2,
        exhale (((fnty2 a2).fp_fr ret2).fr_rty.ty_own_val ret_val);
        exhale ((fnty2 a2).fp_fr ret2).fr_R; done
      | ∃ x, exhale ⌜l1 = l2 x⌝; return T x := by
  liFromSyntaxProof
  unfold subsume
  dsimp only [with_refinement_mk, function_ptr, function_ptr_type]
  iintro ⟨#Hsub, %x, %hl, HT⟩ ⟨%fn, %hv, #Hfn, #Htyp⟩
  subst l1; subst v
  iapply M.li_modal_intro
  iexists x; iframe HT
  iexists fn; iframe Hfn
  isplit; · exact pure_intro rfl
  iintro !>
  unfold typed_function
  iintro %a2
  icases Htyp $$ %(default : A1) with ⟨%hl1, _⟩
  icases Hsub $$ %a2 with ⟨%hl2, Hsub⟩
  isplit
  · exact pure_intro (fn_layouts_transfer hl1 hl2)
  · iintro !> %lsa %lsv ⟨Ha, Hlocals, HP⟩
    ihave Hsub := Hsub $$ HP
    -- function.v:259: the first loop, eliminated with upstream's invariant (the lemma's syntax unfolded first:
    -- iris-lean's `$$` matches syntactically).
    have hiter := fun (G : List loc → IProp GF) => iterate_elim1 (GF := GF)
        (fun i ls' => iprop(⌜ls' = lsa.val.take i⌝ ∗
          [∗list] l;t ∈ lsa.val.drop i;(fnty2 a2).fp_atys.drop i, t.ty_own .Own l))
        (fnty2 a2).fp_atys (fun ty T ls => iprop(∀ l, ty.ty_own .Own l -∗ T (ls ++ [l]))) G []
    simp only [li.bind1, li.iterate, li.ret] at hiter
    ihave ⟨%ls', ⟨%hls', _⟩, %a1, %hlen, Hsub⟩ := hiter _ $$ Hsub [Ha] [#]
    · simp only [List.take_zero, List.drop_zero]
      iframe Ha
    · imodintro
      iintro %i %ty %T' %ls' %hl ⟨%hls', Hinv⟩ HT
      have hi2 := (List.getElem?_eq_some_iff.mp hl).1
      have hi : i < lsa.val.length := by rw [lsa.property]; exact hi2
      isimp only [List.drop_eq_getElem_cons hi, List.drop_eq_getElem_cons hi2,
        (List.getElem?_eq_some_iff.mp hl).2, BigSepL2.bigSepL2_cons.to_eq] at Hinv
      icases Hinv with ⟨Hl, Hinv⟩
      ihave HT := HT $$ %(lsa.val[i]'hi) Hl
      iexists (ls' ++ [lsa.val[i]'hi])
      iframe Hinv HT
      exact pure_intro (by rw [List.take_succ_eq_append_getElem hi, hls'])
    have hls : ls' = lsa.val := by rw [hls']; exact List.take_of_length_le (Nat.le_of_eq lsa.property)
    subst hls
    -- function.v:270: the second loop.
    have hiter0 := fun (G : IProp GF) => iterate_elim0 (GF := GF)
        (fun i => iprop([∗list] l;t ∈ lsa.val.take i;(fnty1 a1).fp_atys.take i, t.ty_own .Own l))
        (lsa.val.zip (fnty1 a1).fp_atys) (fun e T => iprop(e.2.ty_own .Own e.1 ∗ T)) G
    simp only [li.bind0, li.iterate, li.ret] at hiter0
    ihave ⟨Hinv, HP1, Hret⟩ := hiter0 _ $$ Hsub [] [#]
    · simp only [List.take_zero]
      iapply BigSepL2.bigSepL2_nil.mpr; itrivial
    · imodintro
      iintro %i %e %T' %hl Hinv ⟨He, HT⟩
      obtain ⟨hl1, hl2⟩ := List.getElem?_zip_eq_some.mp hl
      obtain ⟨hi1, he1⟩ := List.getElem?_eq_some_iff.mp hl1
      obtain ⟨hi2, he2⟩ := List.getElem?_eq_some_iff.mp hl2
      rw [List.take_succ_eq_append_getElem hi1, List.take_succ_eq_append_getElem hi2,
        BigSepL2.bigSepL2_snoc.to_eq, he1, he2]
      iframe Hinv HT He
    have hla : lsa.val.length = (fnty1 a1).fp_atys.length := lsa.property.trans hlen.symm
    have hz : (lsa.val.zip (fnty1 a1).fp_atys).length = (fnty1 a1).fp_atys.length := by
      rw [List.length_zip, lsa.property, hlen, Nat.min_self]
    isimp only [hz, List.take_of_length_le (Nat.le_of_eq hla), List.take_length] at Hinv
    icases Htyp $$ %a1 with ⟨_, #Htyp1⟩
    let lsa' : LocVec (fnty1 a1).fp_atys.length := ⟨lsa.val, hla⟩
    ihave Hbody := Htyp1 $$ %lsa' %lsv [Hinv Hlocals HP1]
    · dsimp only [lsa']; iframe Hinv Hlocals HP1
    iapply introduce_typed_stmt_wand $$ Hbody
    unfold fn_ret_prop
    iintro %v %ty HR Hv
    imod HR $$ Hv with ⟨%ret1, Hty, HP, _⟩
    imodintro
    icases Hret $$ %ret1 %v Hty HP with ⟨%ret2, Hty, HP, _⟩
    iexists ret2; iframe Hty HP

@[reducible] def subsume_fnptr_no_ex_inst := [instance subsume_fnptr_no_ex]
attribute [instance 1001 - 10, li_instance] subsume_fnptr_no_ex_inst

/-! function.v:296–304: the specification notations `fn(∀ x : A; T1, .., TN; Pa) → ∃ y : B, rty; Pr` and its
argument-less form (Coq level 99; `x` and `y` are patterns, `Pa`, `Pr` and the argument types in `bi_scope`):
`(fun x => FP_wf (B := B) [T1, .., TN] Pa (fun y => mk_FR rty Pr) : A → fn_params)`. The existential binder `()` — the
upstream's unit pattern `∃ () : (), …`, which Coq elaborates to `λ '(), FR rty Pr`, a `match` on the binder that stays
in the term — has its own rule below. -/

scoped syntax:lead (name := fn_spec) "fn(∀ " term " : " term " ; " term,+ " ; " term ")" " → " "∃ " term " : " term
  ", " term " ; " term : term
scoped syntax:lead (name := fn_spec_noargs) "fn(∀ " term " : " term " ; " term ")" " → " "∃ " term " : " term ", " term
  " ; " term : term

macro_rules (kind := fn_spec)
  | `(fn(∀ $x : $A ; $Ts,* ; $Pa) → ∃ $y : $B, $rty ; $Pr) =>
    `((fun ($x : $A) => FP_wf (B := $B) [$Ts,*] iprop($Pa) (fun ($y : $B) => mk_FR $rty iprop($Pr)) :
      $A → FnParams _))
macro_rules (kind := fn_spec_noargs)
  | `(fn(∀ $x : $A ; $Pa) → ∃ $y : $B, $rty ; $Pr) =>
    `((fun ($x : $A) => FP_wf (B := $B) [] iprop($Pa) (fun ($y : $B) => mk_FR $rty iprop($Pr)) :
      $A → FnParams _))

/-! The unit pattern `∃ () : B, …`. Lean-forced: the host's elaborator erases a unit
`match` whose body ignores the discriminant (`isMatchUnit?`, Lean/Elab/Match.lean:1070), so the general rules' `fun
(() : B) => mk_FR rty Pr` would be the plain lambda of a genuinely unused binder — the shape the typing rules write
(`∃ _ : (), …`), which upstream's `liExist` resolves `Inhabited ()` — where Coq keeps the pattern's `match`, so
`fn_ret_prop`'s `∃ x, (fr x).fr_rty … ∗ (fr x).fr_R ∗ True` depends on `x` and upstream's `liExist` resolves
`SimplExist ()` (`simpl_exist_unit`). The literal `()` binder is realised as the explicit `PUnit.casesOn` on a
hygienic binder — upstream's `λ '(), …` binds no name a postcondition could capture — which elaboration keeps; the
motive is inferred (a `casesOn` is elaborated as an eliminator). Where it is stuck: under the counterparts' passes and the
port's evaluator (`etaStruct := .none`), as Coq's `match x` is, and ι-reduced on `()` as
Coq's `match ()` is; the host's own `isDefEq`, `whnf` and `dsimp` see through it by structure eta
(`toCtorWhenStructure`), the engine's `applyHint` unification included — a departure from Coq, which has no eta for
a `match`, established unobservable on the ten tutorial functions by the differential (the `∃ x, …` goal is consumed
by `liExist` at once, both traces agreeing at every return site), not by this construction.
Declared after the general rules, so tried first; every other pattern
(`x`, `(a, b)` — a matcher the host keeps) is the general rules'. -/
macro_rules (kind := fn_spec)
  | `(fn(∀ $x : $A ; $Ts,* ; $Pa) → ∃ () : $B, $rty ; $Pr) =>
    `((fun ($x : $A) => FP_wf (B := $B) [$Ts,*] iprop($Pa) (fun (u : $B) => PUnit.casesOn u (mk_FR $rty iprop($Pr))) :
      $A → FnParams _))
macro_rules (kind := fn_spec_noargs)
  | `(fn(∀ $x : $A ; $Pa) → ∃ () : $B, $rty ; $Pr) =>
    `((fun ($x : $A) => FP_wf (B := $B) [] iprop($Pa) (fun (u : $B) => PUnit.casesOn u (mk_FR $rty iprop($Pr))) :
      $A → FnParams _))

def inline_function_ptr_type (fn : function) (f : loc) : RefinedType GF where
  ty_has_op_type ot _ := is_ptr_ot ot
  ty_own β l := iprop(⌜has_layout_loc l void_ptr⌝ ∗ heap_mapsto_own_state l β (val_of_loc f) ∗ fntbl_entry f fn)
  ty_own_val v := iprop(⌜v = val_of_loc f⌝ ∗ fntbl_entry f fn)
  ty_share l E _ := by
    iintro ⟨Hly, Hl, Hf⟩
    imod heap_mapsto_own_state_share l (val_of_loc f) E $$ Hl with Hl
    imodintro; iframe Hly Hl Hf
  ty_shr_pers _ := inferInstance
  ty_aligned ot _ l hot := by
    rw [is_ptr_ot_layout ot hot]
    iintro ⟨H, _⟩; iexact H
  ty_size_eq ot _ v hot := by
    rw [is_ptr_ot_layout ot hot]
    iintro ⟨%hv, _⟩
    subst v
    exact pure_intro (val_to_loc_length _ ⟨f, val_to_of_loc f⟩)
  ty_deref _ _ _ _ := by
    dsimp only [heap_mapsto_own_state]
    iintro ⟨_, Hl, Hf⟩
    iexists (val_of_loc f); iframe Hl Hf
    exact pure_intro rfl
  ty_ref ot _ l v hot := by
    rw [is_ptr_ot_layout ot hot]
    dsimp only [heap_mapsto_own_state]
    iintro Hly Hl ⟨%hv, Hf⟩
    subst v
    iframe Hly Hl Hf
  ty_memcast_compat v ot mt st hot := by
    apply mem_cast_compat_loc _ v ot st mt hot
    iintro ⟨%hv, _⟩
    exact pure_intro ⟨f, hv⟩

def inline_function_ptr (fn : function) : RType GF loc := ⟨inline_function_ptr_type fn⟩

@[li_instance] instance (priority := 1001 - 0) copyable_inline_function_ptr (p : loc) (fn : function) :
    Copyable (p @@ inline_function_ptr (GF := GF) fn) where
  copy_own_persistent _ := by dsimp only [with_refinement_mk, inline_function_ptr, inline_function_ptr_type]; infer_instance
  copy_shr_acc E ot l hE hot := by
    dsimp only [with_refinement_mk, inline_function_ptr, inline_function_ptr_type] at hot ⊢
    rw [is_ptr_ot_layout ot hot]
    iintro ⟨Hly, Hl, Hf⟩
    imod heap_mapsto_own_state_to_mt l (val_of_loc p) E .Shr hE $$ Hl with ⟨%q, _, Hl⟩
    imodintro; iframe Hly; iexists q, (val_of_loc p); iframe Hl
    isplitl [Hf]
    · iintro !>; iframe Hf; exact pure_intro rfl
    · iintro _; imodintro; itrivial

private theorem foldr_intro_slots (tys : List (RefinedType GF)) (T : List loc → IProp GF) (acc ls : List loc)
    (hlen : ls.length = tys.length) :
    tys.foldr (fun ty cont ls => iprop(∀ l, ty.ty_own .Own l -∗ cont (ls ++ [l]))) T acc ⊢
      ([∗list] l;ty ∈ ls;tys, ty.ty_own .Own l) -∗ T (acc ++ ls) := by
  induction tys generalizing ls acc with
  | nil =>
    have he : ls = [] := by cases ls <;> simp_all
    subst ls
    dsimp only [List.foldr_nil]
    rw [List.append_nil]
    iintro HT _; iexact HT
  | cons ty tys ih =>
    cases ls with
    | nil => simp only [List.length_nil,List.length_cons] at hlen; omega
    | cons l ls =>
      dsimp only [List.foldr_cons]
      rw [BigSepL2.bigSepL2_cons.to_eq]
      iintro HT ⟨Hl,Hls⟩
      ihave HT := HT $$ %l Hl
      have hlen' : ls.length = tys.length := by simpa only [List.length_cons, Nat.add_right_cancel_iff] using hlen
      have he : (acc ++ [l]) ++ ls = acc ++ l :: ls := by simp only [List.append_assoc,List.cons_append,List.nil_append]
      rw [← he]
      iapply ih (acc ++ [l]) ls hlen' $$ HT Hls

private theorem foldr_slots_zip (vl : List val) (tys : List (RefinedType GF))
    (T : List loc → IProp GF) (acc : List loc) (hlen : vl.length = tys.length) :
    (vl.zip tys).foldr (fun p cont ls => iprop(∀ l, p.2.ty_own .Own l -∗ cont (ls ++ [l]))) T acc =
    tys.foldr (fun ty cont ls => iprop(∀ l, ty.ty_own .Own l -∗ cont (ls ++ [l]))) T acc := by
  induction vl generalizing tys acc with
  | nil => cases tys <;> simp_all
  | cons v vs ih =>
    cases tys with
    | nil => simp at hlen
    | cons ty tys =>
      dsimp only [List.zip_cons_cons,List.foldr_cons]
      congr 1; funext l
      congr 1
      exact ih tys (acc ++ [l]) (by simpa only [List.length_cons, Nat.add_right_cancel_iff] using hlen)

private theorem foldr_locals_slots (ps : List (var_name × layout)) (T : List loc → IProp GF) (acc : List loc) :
    (ps.map Prod.snd).foldr (fun ly cont ls => iprop(∀ l, (uninit ly).ty_own .Own l -∗ cont (ls ++ [l]))) T acc =
    (ps.map (fun p => uninit p.2)).foldr (fun ty cont ls => iprop(∀ l, ty.ty_own .Own l -∗ cont (ls ++ [l]))) T acc := by
  induction ps generalizing acc with
  | nil => rfl
  | cons p ps ih =>
    -- by the definitions' own equations: core's `List.map_cons`/`foldr_cons` are `id rfl` since Lean 4.35.0, no `dsimp` lemmas
    dsimp only [List.map,List.foldr]
    congr 1; funext l
    congr 1
    exact ih (acc ++ [l])

theorem type_call_inline_fnptr (l : loc) (v : val) (vl : List val) (tys : List (RefinedType GF))
    (fn : function) (T : val → RefinedType GF → IProp GF) :
    (⌜Forall2 (fun ty p => ty.ty_has_op_type (UntypedOp p.2) .MCNone) tys fn.f_args⌝ ∗
      (vl.zip tys).foldr (fun p cont ls => iprop(∀ l, p.2.ty_own .Own l -∗ cont (ls ++ [l])))
        (fun lsa => (fn.f_local_vars.map Prod.snd).foldr
          (fun ly cont ls => iprop(∀ l, (uninit ly).ty_own .Own l -∗ cont (ls ++ [l])))
          (fun lsv => introduce_typed_stmt fn (lsa ++ lsv) T) []) []) ⊢
    typed_call v ((l @@ inline_function_ptr fn).ty_own_val v) vl tys T := by
  unfold typed_call typed_val_expr
  dsimp only [with_refinement_mk, inline_function_ptr, inline_function_ptr_type]
  iintro ⟨%ht, HT⟩ ⟨%hv, Hfn⟩ Htys %Φ HΦ
  subst v
  ihave %hly := typed_args_layouts tys fn.f_args ht vl $$ Htys
  ihave %hlen3 := BigSepL2.bigSepL2_length $$ Htys
  isimp only [foldr_slots_zip vl tys _ [] hlen3] at HT
  iapply wp_call (val_of_loc l) vl l fn _ (val_to_of_loc l) hly $$ Hfn
  inext
  iintro %lsa %lsv %hla Ha Hv
  ihave %hlen1 := BigSepL2.bigSepL2_length $$ Ha
  ihave %hlen2 := BigSepL2.bigSepL2_length $$ Hv
  ihave Ha := args_owned tys fn.f_args ht lsa hla vl $$ Ha Htys
  ihave HT := foldr_intro_slots tys _ [] lsa (hlen1.trans hlen3) $$ HT Ha
  isimp only [List.nil_append,foldr_locals_slots] at HT
  ihave Hv := local_uninit lsv fn.f_local_vars $$ Hv
  have he : iprop([∗list] l;p ∈ lsv;fn.f_local_vars, (uninit (GF := GF) p.2).ty_own .Own l) =
      iprop([∗list] l;ty ∈ lsv;fn.f_local_vars.map (fun p => uninit p.2),ty.ty_own .Own l) := by
    rw [(BigSepL2.bigSepL2_map_right (fun p : var_name × layout => uninit (GF := GF) p.2)).to_eq]
  isimp only [he] at Hv
  ihave HT := foldr_intro_slots (fn.f_local_vars.map (fun p => uninit p.2)) _ [] lsv
    (by simpa only [List.length_map] using hlen2) $$ HT Hv
  isimp only [List.nil_append,introduce_typed_stmt,typed_stmt] at HT
  have hlenargs := forall2_length_eq ht
  iexists typed_stmt_post_cond fn (lsa ++ lsv) T
  isplitl [HT]
  · iapply HT $$ %_
    simp only [List.length_append,hlen1,hlen2,hlen3,hlenargs]
  · unfold typed_stmt_post_cond
    iintro %v ⟨%ty,Hv,Hslots,HR⟩
    isimp only [(BigSepL2.bigSepL2_append (l1a := lsa) (l2a := fn.f_args)
      (Or.inl (hlen1.trans (hlen3.trans hlenargs)))).to_eq] at Hslots
    icases Hslots with ⟨Ha,Hlocals⟩
    iframe Ha Hlocals
    iapply HΦ $$ Hv HR

@[reducible] def type_call_inline_fnptr_inst := [instance type_call_inline_fnptr]
attribute [instance 1001 - 0, li_instance] type_call_inline_fnptr_inst

/-! function.v:411–420: `Section test`'s `Local Definition`s (its `Goal … Abort` is not an item). -/

private def test_fn : Unit → FnParams GF :=
  fn(∀ () : Unit; (uninit size_t); True) → ∃ () : Unit, void; True
private def test_fn2 : Unit → FnParams GF :=
  fn(∀ () : Unit; True) → ∃ () : Unit, void; True
private def test_fn3 : Int × Int × Int × Int × Int × Int × Int → FnParams GF :=
  fn(∀ (_n1, _n2, _n3, _n4, _n5, _n6, _n7) : Int × Int × Int × Int × Int × Int × Int; uninit size_t, uninit size_t,
    uninit size_t, uninit size_t, uninit size_t, uninit size_t, uninit size_t, uninit size_t;
    True ∗ True ∗ True ∗ True ∗ True ∗ True ∗ True ∗ True ∗ True ∗ True ∗ True ∗ True ∗ True) →
    ∃ (_n1, _n2, _n3, _n4, _n5, _n6, _n7) : Int × Int × Int × Int × Int × Int × Int, uninit size_t; True

end RefinedC.Typing
