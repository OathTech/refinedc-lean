import RefinedC.Typing
import RefinedC.Tactics

/-! The place producer must expose the entire continuation, including the host's
mutually recursive list and field encoders. Equalities below also check payloads
and argument order against the original, unreflected expressions. -/
namespace RefinedC.Typing.Tests.PlaceContext
open Lean Elab Meta Tactic RefinedC.Lithium RefinedC.Caesium RefinedC.Iris _root_.Iris Iris.BI

elab "expose_place" : tactic => withMainContext do
  let target ← whnfR (← instantiateMVars (← getMainTarget))
  let_expr IntoPlaceCtx _ _ _ continuation := target
    | throwError "expected IntoPlaceCtx"
  evalTactic (← `(tactic| solve_into_place_ctx))
  let continuation ← instantiateMVars continuation
  for name in [``W.to_expr, ``W.to_expr_list, ``W.to_expr_fields] do
    if (continuation.find? (·.isConstOf name)).isSome then
      throwError "place continuation still contains {name}"

variable {GF : BundledGFunctors} [TypeG GF]

private def valuePlace (e : RefinedC.Caesium.expr)
    (T : List (place_ectx_item GF) → loc → IProp GF) : IProp GF :=
  typed_val_expr e (fun v ty => iprop(ty.ty_own_val v -∗ ∃ l, ⌜v = val_of_loc l⌝ ∗ T [] l))

theorem mixed_call (f : RefinedC.Caesium.expr) (l : loc) (info : location_info) :
    ∃ T, IntoPlaceCtx (GF := GF)
      (LValue (Call f [LocInfo info (AddrOf (Val (val_of_loc l))),
        BinOp AddOp (IntOp i32) (IntOp i32) (Val (i2v 1 i32)) (Val (i2v 2 i32))])) T ∧
      T = valuePlace (Call f [LocInfo info (AddrOf (Val (val_of_loc l))),
        BinOp AddOp (IntOp i32) (IntOp i32) (Val (i2v 1 i32)) (Val (i2v 2 i32))]) := by
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · expose_place
  · rfl

theorem literal_call (f a b : RefinedC.Caesium.expr) :
    ∃ T, IntoPlaceCtx (GF := GF) (LValue (Call f [a, b])) T ∧
      T = valuePlace (Call f [a, b]) := by
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · expose_place
  · rfl

theorem concat (a b : RefinedC.Caesium.expr) :
    ∃ T, IntoPlaceCtx (GF := GF) (LValue (Concat [a, b])) T ∧
      T = valuePlace (Concat [a, b]) := by
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · expose_place
  · rfl

theorem fields (ly : struct_layout) (a b : RefinedC.Caesium.expr) :
    ∃ T, IntoPlaceCtx (GF := GF) (LValue (StructInit ly [("a", a), ("b", b)])) T ∧
      T = valuePlace (StructInit ly [("a", a), ("b", b)]) := by
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · expose_place
  · rfl

elab "assert_reify_refuses " e:term : tactic => withMainContext do
  let e ← elabTerm e (some (mkConst ``RefinedC.Caesium.expr))
  let failure? ← try
    discard <| W.of_expr (← instantiateMVars e)
    pure none
  catch ex => pure (some (← ex.toMessageData.toString))
  match failure? with
  | some message =>
    unless message.startsWith "of_expr: the expression list" &&
        message.endsWith "is not a list literal" do
      throwError "unexpected reifier failure: {message}"
  | none => throwError "expected an unsupported-list refusal"

example (f : RefinedC.Caesium.expr) (es : List RefinedC.Caesium.expr) : f = f ∧ es = es := by
  assert_reify_refuses (Call f es)
  exact ⟨rfl, rfl⟩

end RefinedC.Typing.Tests.PlaceContext
