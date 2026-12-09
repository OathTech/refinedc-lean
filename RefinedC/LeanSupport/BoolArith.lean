import RefinedC.Typing.IntExtras

/-! Extension: typing rules for unary `-` and `~` on an integer typed as a strict boolean.

No upstream counterpart. Upstream RefinedC reads a `boolean it` operand of a binary
operator as the integer `bool_to_Z b` (`type_binop_boolean_int`, `type_binop_int_boolean`,
`type_binop_boolean_boolean`, `theories/typing/int.v:342–373`) and has no such rule for a
unary operator. The rules here do the same for `NegOp` and `NotIntOp`, in the shape of
upstream's `typed_un_op_intptr` (`theories/typing/intptr.v:160`): the operand is retyped
and the `int` rules (`type_neg_int`, `type_not_int`) take over.

The C clauses: the operand of unary `-` or `~` is promoted (C17 6.5.3.3), a `_Bool`
promotes to `int` (6.3.1.1p2), and its value is 0 or 1 (6.3.1.2). The frontend's default
mode translates the promotion as a cast, which upstream's `type_cast_builtin_boolean_boolean`
types as `b @ boolean i32`; that is the operand these rules meet. Casts are not covered
here: upstream's cast rules for `boolean` apply to them. -/

namespace RefinedC.LeanSupport.BoolArith
open RefinedC.Caesium RefinedC.Iris RefinedC.Typing RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode
variable {GF : BundledGFunctors} [TypeG GF]

private theorem strict_bool_value_int (it : int_type) (b : Bool) (v : val) :
    (b @@ boolean (GF := GF) it).ty_own_val v ⊢ ((bool_to_Z b) @@ int it).ty_own_val v := by
  dsimp only [with_refinement_mk, boolean, generic_boolean, generic_boolean_type, represents_boolean, int, int_inner_type]
  iintro ⟨%n, %hv, %hn⟩
  exact pure_intro (hn ▸ hv)

/-- A unary operator on a strict boolean of integer type `it` is typed as that operator on
    the integer `bool_to_Z b`. -/
theorem type_unop_boolean (op : un_op) (it : int_type) (v : val) (b : Bool)
    (T : val → RefinedType GF → IProp GF) :
    typed_un_op v (((bool_to_Z b) @@ int it).ty_own_val v) op (IntOp it) T ⊢
      typed_un_op v ((b @@ boolean it).ty_own_val v) op (IntOp it) T := by
  unfold typed_un_op
  iintro HT H; ihave H := strict_bool_value_int it b v $$ H; iapply HT $$ H

@[reducible] def type_neg_boolean_inst := [instance type_unop_boolean (GF := GF) NegOp]
attribute [instance 1001 - 0, li_instance] type_neg_boolean_inst

@[reducible] def type_not_boolean_inst := [instance type_unop_boolean (GF := GF) NotIntOp]
attribute [instance 1001 - 0, li_instance] type_not_boolean_inst

end RefinedC.LeanSupport.BoolArith
