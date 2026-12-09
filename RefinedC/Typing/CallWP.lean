import RefinedC.Typing.InstalledFunction

/-!
Derived whole-call WP. FOLLOWED: RefinedC 2e89846b, typing/function.v:78–99,
via the full type_call_fnptr rule and caesium/lifting.v:1046–1106 wp_call.
Arguments are value resources before allocation; the source rule installs
argument/local slots, supplies their types, and frees them at return.
-/

namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode Iris.ProgramLogic
variable {GF : BundledGFunctors} [TypeG GF]

theorem typed_call_wp {A : Type} (fn : function) (fp : A → FnParams GF) (x : A) (f : loc) (vs : List val) :
    typed_function fn fp -∗ fntbl_entry f fn -∗
    ([∗list] v;ty ∈ vs;(fp x).fp_atys, ty.ty_own_val v) -∗ (fp x).fp_Pa -∗
    WP (to_rtexpr (Call (Val (val_of_loc f)) (vs.map Val))) {{ functionPost fp x }} := by
  iintro Hfn Hf Hargs HPa
  let T : val → RefinedType GF → IProp GF := fun v ty => iprop(ty.ty_own_val v -∗ functionPost fp x v)
  ihave Hcall : typed_call (val_of_loc f) ((f @@ function_ptr fp).ty_own_val (val_of_loc f))
      vs (fp x).fp_atys T $$ [HPa]
  · iapply type_call_fnptr
    iintro Hv
    imodintro; iexists x
    iframe Hv HPa
    iintro %v %y HR
    dsimp only [T]
    iintro Hv
    unfold functionPost
    iexists y; iframe Hv HR
  ihave Hfv : (f @@ function_ptr fp).ty_own_val (val_of_loc f) $$ [Hfn Hf]
  · dsimp only [with_refinement_mk, function_ptr, function_ptr_type]
    iexists fn
    iframe Hf
    isplit; exact pure_intro rfl
    inext; iexact Hfn
  isimp only [typed_call,typed_val_expr] at Hcall
  iapply Hcall $$ Hfv Hargs %(functionPost fp x) [ ]
  iintro %v %ty Hv HT
  dsimp only [T]
  iapply HT $$ Hv
end RefinedC.Typing

