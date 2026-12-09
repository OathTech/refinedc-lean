import RefinedC.Iris.ByteType
import RefinedC.Lithium.definitions

/-!
FOLLOWED: RefinedC 2e89846b, typing/function.v:5–9, 29–65 (BSD).
Coq vectors are represented by lists with their length proof. `fn_ret_prop` carries upstream's Lithium modality
`‖={⊤}=‖` (`lm_fupd ⊤`); these items sit in the typing package, where upstream's file sits and where
`lithium/definitions.v` is in scope.
-/

namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI
variable {GF : BundledGFunctors} [TypeG GF]

abbrev LocVec (n : Nat) := { ls : List loc // ls.length = n }

def introduce_typed_stmt (fn : function) (ls : List loc)
    (R : val → RefinedType GF → IProp GF) : IProp GF :=
  let Q := Functor.map (subst_stmt ((fn.f_args.map Prod.fst ++ fn.f_local_vars.map Prod.fst).zip
    (ls.map val_of_loc))) fn.f_code
  typed_stmt (Goto fn.f_init) fn ls R Q

/-- function.v:29: `Record fn_ret`. The result part of a function specification: the return type (`rc::returns`) and
the postcondition (`rc::ensures`). -/
structure FnRet (GF : BundledGFunctors) [TypeG GF] where
  fr_rty : RefinedType GF
  fr_R : IProp GF

/-- function.v:42: `Record fn_params`. A function specification at one choice of its parameters: the argument types
(`rc::args`), the precondition (`rc::requires`), the type of the existentially quantified results (`rc::exists`) and,
for each of them, the return type and postcondition (`FnRet`). A specification is a function `A → FnParams GF` from
the universally quantified parameters (`rc::parameters`); generated modules write it
`fn(∀ x : A; tys; P) → ∃ y : B, rty; Q`. -/
structure FnParams (GF : BundledGFunctors) [TypeG GF] where
  fp_atys : List (RefinedType GF)
  fp_Pa : IProp GF
  fp_rtype : Type
  fp_fr : fp_rtype → FnRet GF

def fn_ret_prop {B : Type} (fr : B → FnRet GF) (v : val) (ty : RefinedType GF) : IProp GF := iprop%
  ty.ty_own_val v -∗ ‖={⊤}=‖ ∃ x, (fr x).fr_rty.ty_own_val v ∗ (fr x).fr_R ∗ True

/-! function.v:206: `Arguments fn_ret_prop _ _ _ /` — "the reduction tactics unfold fn_ret_prop when applied to 3 arguments"
(its `About`: the three are `{Σ typeG0} {B}`, here `GF`, the `TypeG` instance and `B`); the `simpl` counterpart's directive
table. -/
simpl_arguments fn_ret_prop _ _ _ /

/-- function.v:59: `typed_function`. The function `fn` meets the specification `fp`: for every parameter `x`, the
argument types fit the layouts of `fn`'s parameters, and, persistently, from ownership of the argument slots at the
argument types, of the local slots as `uninit` and of the precondition, the body is typed from its entry block with
the return type and postcondition as continuation (`introduce_typed_stmt`, `fn_ret_prop`). A proof module proves
`⊢ typed_function impl_f type_of_f`, beginning with the tactic `start_function`. -/
def typed_function {A : Type} (fn : function) (fp : A → FnParams GF) : IProp GF := iprop%
  ∀ x, ⌜Forall2 (fun (ty : RefinedType GF) (p : var_name × layout) =>
      ty.ty_has_op_type (UntypedOp p.2) .MCNone) (fp x).fp_atys fn.f_args⌝ ∗
    □ ∀ (lsa : LocVec (fp x).fp_atys.length) (lsv : LocVec fn.f_local_vars.length),
      (([∗list] l;t ∈ lsa.val;(fp x).fp_atys, t.ty_own .Own l) ∗
       ([∗list] l;p ∈ lsv.val;fn.f_local_vars, (uninit p.2).ty_own .Own l) ∗ (fp x).fp_Pa) -∗
      introduce_typed_stmt fn (lsa.val ++ lsv.val) (fn_ret_prop (fp x).fp_fr)

@[li_instance] instance (priority := 1001 - 0) typed_function_persistent {A : Type} (fn : function) (fp : A → FnParams GF) :
    Persistent (typed_function fn fp) := by unfold typed_function; infer_instance

end RefinedC.Typing
