import RefinedC.Typing.FunctionCall
import RefinedC.Typing.ProgramContext
import RefinedC.Iris.ExprBind

/-!
FOLLOWED: RefinedC 2e89846b, typing/programs.v:1214–1221,1252–1270 (BSD).
`type_call_syn` in upstream's Lithium syntax, `type_call` as `[type_from_syntax type_call_syn]`, and the
registrations.
-/
namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode Iris.ProgramLogic
variable {GF : BundledGFunctors} [TypeG GF]

-- The fold of `type_call_syn`'s `iterate`, as a proof-local name (nothing states it).
private def typed_call_args (es : List expr) (T : List val → List (RefinedType GF) → IProp GF) :
    List val → List (RefinedType GF) → IProp GF :=
  es.foldr (fun e cont vs tys => typed_val_expr e (fun v ty => cont (vs++[v]) (tys++[ty]))) T

private theorem typed_call_args_wp (es : List expr) (T : List val → List (RefinedType GF) → IProp GF)
    (post : List val → IProp GF) (vs : List val) (tys : List (RefinedType GF)) :
    ([∗list] v;ty ∈ vs;tys,ty.ty_own_val v) -∗ typed_call_args es T vs tys -∗
    (∀ vs tys,([∗list] v;ty ∈ vs;tys,ty.ty_own_val v) -∗ T vs tys -∗ post vs) -∗
      expr_list_wp ⊤ es post vs := by
  induction es generalizing vs tys with
  | nil =>
    dsimp only [typed_call_args,expr_list_wp,List.foldr_nil]
    iintro Htys HT Hpost
    iapply Hpost $$ Htys HT
  | cons e es ih =>
    dsimp only [typed_call_args,expr_list_wp,List.foldr_cons,typed_val_expr]
    iintro Htys HT Hpost
    iapply HT
    iintro %v %ty Hv Hnext
    have hh := ih (vs++[v]) (tys++[ty])
    dsimp only [typed_call_args,expr_list_wp,typed_val_expr] at hh
    iapply hh $$ [Htys Hv] Hnext Hpost
    ihave %hlen := BigSepL2.bigSepL2_length $$ Htys
    rw [(BigSepL2.bigSepL2_append (Or.inl hlen)).to_eq]
    simp only [BigSepL2.bigSepL2_cons.to_eq,BigSepL2.bigSepL2_nil.to_eq]
    iframe Htys Hv

theorem type_call_syn (T : val → RefinedType GF → IProp GF) (ef : expr) (es : List expr) :
    typed_val_expr (Call ef es) T :-
      vf, tyf ← {typed_val_expr ef};
      vl, tys ← iterate: es with [], [] {{e T vl tys,
                  v, ty ← {typed_val_expr e};
                  return T (vl ++ [v]) (tys ++ [ty])}};
      {typed_call vf (tyf.ty_own_val vf) vl tys T} := by
  liFromSyntaxProof
  change typed_val_expr ef (fun vf tyf =>
    typed_call_args es (fun vl tys => typed_call vf (tyf.ty_own_val vf) vl tys T) [] []) ⊢ _
  unfold typed_val_expr
  iintro Hef %Φ HΦ
  iapply wp_call_bind
  iapply Hef
  iintro %vf %tyf Hvf Hargs
  iapply typed_call_args_wp es _ _ [] [] $$ [ ] Hargs [Hvf HΦ]
  · simp only [BigSepL2.bigSepL2_nil.to_eq]; itrivial
  · iintro %vs %tys Htys Hcall
    isimp only [typed_call,typed_val_expr] at Hcall
    iapply Hcall $$ Hvf Htys %Φ HΦ

/-- programs.v:1269: `Lemma type_call : [type_from_syntax type_call_syn]`. -/
theorem type_call : [type_from_syntax type_call_syn] := @type_call_syn

/-- programs.v:1214: `type_val_context` (stated as upstream's, over `find_in_context (FindVal v) T`:
stated on the unfolded existential, `init_int_test` goes down the existential's path). -/
theorem type_val_context (v : val) (T : RefinedType GF → IProp GF) :
    find_in_context (FindVal v) T ⊢ typed_value v T := .rfl

/-- programs.v:1221: `[instance type_val_context]`, `| 100`. -/
@[reducible] def type_val_context_inst := [instance type_val_context]
attribute [instance 1001 - 100, li_instance] type_val_context_inst
end RefinedC.Typing
