import RefinedC.Caesium.notation
import RefinedC.Iris.Language
import Lean

/-!
FOLLOWED: RefinedC 2e89846b, caesium/tactics.v (BSD, docs/licenses/RefinedC-BSD.txt): the `W` module — the reflected syntax
of expressions and statements, its evaluation into the port's `expr`/`stmt`, the reifiers (`Ltac of_expr`/`of_stmt`
↦ `MetaM` functions with upstream's branches), the evaluation contexts, the fill functions and their relation to the
port's runtime contexts (`ectx_item_correct`, `stmt_fill_correct`; Iris's `ectxi_language.fill` ↦ iris-lean's
`EvContext.fill` through `RefinedC.Iris.Language`), the substitutions and their lemmas — one Lean module for the one Coq
file, in the Iris package because the typing theories' `find_place_ctx` consumes it. The Ltac at the file's end (`simpl_subst`, `inv_stmt_step`, `inv_expr_step`,
`solve_struct_obligations`) belongs to the automation. The dictionary: `list` ↦ `List`, `<$>` ↦ `List.map`, `prod_map id f` ↦
`Prod.map id f`, `foldl (flip f)` ↦ `List.foldl (flip f)`, `gmap Z nat` ↦ `gmap Int Nat`, stdpp's `Forall P l` ↦ `∀ x ∈ l, P x` (the
port's `Forall` is fixed at `Type`; the extensional form is the dictionary's, as the port's `bytes` rows); the reflected types live in `Type 1` (Lean-forced: the annotation payload's type is a constructor
field, which Coq's universe cumulativity hides).
-/

namespace RefinedC.Iris
namespace W
open RefinedC.Caesium Iris.ProgramLogic

/-! ### Expressions (tactics.v:5–195) -/

/-- tactics.v:9: `Inductive expr` (`Local Unset Elimination Schemes`: the induction principle is `expr_ind` below).
The reflected syntax of expressions (`W.expr`), not Caesium's `expr`: it has as constructors the forms that
Caesium's notation defines (`Use`, `AddrOf`, `GetMember`, `LocInfoE`, annotations, macros). The reifiers and the
evaluation contexts of this module work on it; `to_expr` maps it back. -/
inductive expr : Type 1
  | Var (x : var_name)
  | Loc (l : loc)
  | Val (v : val)
  | UnOp (op : un_op) (ot : op_type) (e : expr)
  | BinOp (op : bin_op) (ot1 ot2 : op_type) (e1 e2 : expr)
  | CopyAllocId (ot1 : op_type) (e1 e2 : expr)
  | Deref (o : order) (ot : op_type) (memcast : Bool) (e : expr)
  | CAS (ot : op_type) (e1 e2 e3 : expr)
  | Call (f : expr) (args : List expr)
  | Concat (es : List expr)
  | IfE (op : op_type) (e1 e2 e3 : expr)
  | Alloc (ly : layout) (e : expr)
  | SkipE (e : expr)
  | StuckE
  | LogicalAnd (ot1 ot2 : op_type) (rit : int_type) (e1 e2 : expr)
  | LogicalOr (ot1 ot2 : op_type) (rit : int_type) (e1 e2 : expr)
  | Use (o : order) (ot : op_type) (memcast : Bool) (e : expr)
  | AddrOf (e : expr)
  | LValue (e : expr)
  | GetMember (e : expr) (s : struct_layout) (m : var_name)
  | GetMemberUnion (e : expr) (ul : union_layout) (m : var_name)
  | OffsetOf (s : struct_layout) (m : var_name)
  | OffsetOfUnion (ul : union_layout) (m : var_name)
  | AnnotExpr (n : Nat) {A : Type} (a : A) (e : expr)
  | LocInfoE (a : location_info) (e : expr)
  | StructInit (ly : struct_layout) (fs : List (String × expr))
  | MacroE (m : List RefinedC.Caesium.expr → RefinedC.Caesium.expr) (es : List expr) (wf : MacroWfSubst m)
  | Expr (e : RefinedC.Caesium.expr)

/-- tactics.v:43: the induction principle with `Forall` on the list arguments. -/
theorem expr_ind (P : W.expr → Prop)
    (hVar : ∀ (x : var_name), P (.Var x))
    (hLoc : ∀ (l : loc), P (.Loc l))
    (hVal : ∀ (v : val), P (.Val v))
    (hUnOp : ∀ (op : un_op) (ot : op_type) (e : expr), P e → P (.UnOp op ot e))
    (hBinOp : ∀ (op : bin_op) (ot1 ot2 : op_type) (e1 e2 : expr), P e1 → P e2 → P (.BinOp op ot1 ot2 e1 e2))
    (hCopyAllocId : ∀ (ot1 : op_type) (e1 e2 : expr), P e1 → P e2 → P (.CopyAllocId ot1 e1 e2))
    (hDeref : ∀ (o : order) (ot : op_type) (memcast : Bool) (e : expr), P e → P (.Deref o ot memcast e))
    (hCAS : ∀ (ot : op_type) (e1 e2 e3 : expr), P e1 → P e2 → P e3 → P (.CAS ot e1 e2 e3))
    (hCall : ∀ (f : expr) (args : List expr), P f → (∀ x ∈ args, P x) → P (.Call f args))
    (hConcat : ∀ (es : List expr), (∀ x ∈ es, P x) → P (.Concat es))
    (hIfE : ∀ (ot : op_type) (e1 e2 e3 : expr), P e1 → P e2 → P e3 → P (.IfE ot e1 e2 e3))
    (hAlloc : ∀ (ly : layout) (e : expr), P e → P (.Alloc ly e))
    (hSkipE : ∀ (e : expr), P e → P (.SkipE e))
    (hStuckE : P .StuckE)
    (hLogicalAnd : ∀ (ot1 ot2 : op_type) (rit : int_type) (e1 e2 : expr), P e1 → P e2 →
      P (.LogicalAnd ot1 ot2 rit e1 e2))
    (hLogicalOr : ∀ (ot1 ot2 : op_type) (rit : int_type) (e1 e2 : expr), P e1 → P e2 →
      P (.LogicalOr ot1 ot2 rit e1 e2))
    (hUse : ∀ (o : order) (ot : op_type) (memcast : Bool) (e : expr), P e → P (.Use o ot memcast e))
    (hAddrOf : ∀ (e : expr), P e → P (.AddrOf e))
    (hLValue : ∀ (e : expr), P e → P (.LValue e))
    (hGetMember : ∀ (e : expr) (s : struct_layout) (m : var_name), P e → P (.GetMember e s m))
    (hGetMemberUnion : ∀ (e : expr) (ul : union_layout) (m : var_name), P e → P (.GetMemberUnion e ul m))
    (hOffsetOf : ∀ (s : struct_layout) (m : var_name), P (.OffsetOf s m))
    (hOffsetOfUnion : ∀ (ul : union_layout) (m : var_name), P (.OffsetOfUnion ul m))
    (hAnnotExpr : ∀ (n : Nat) (A : Type) (a : A) (e : expr), P e → P (.AnnotExpr n a e))
    (hLocInfoE : ∀ (a : location_info) (e : expr), P e → P (.LocInfoE a e))
    (hStructInit : ∀ (ly : struct_layout) (fs : List (String × expr)), (∀ x ∈ fs.map Prod.snd, P x) →
      P (.StructInit ly fs))
    (hMacroE : ∀ (m : List RefinedC.Caesium.expr → RefinedC.Caesium.expr) (es : List expr) (wf : MacroWfSubst m), (∀ x ∈ es, P x) →
      P (.MacroE m es wf))
    (hExpr : ∀ (e : RefinedC.Caesium.expr), P (.Expr e)) :
    ∀ (e : W.expr), P e := go
where
  go : ∀ e, P e
    | .Var x => hVar x
    | .Loc l => hLoc l
    | .Val v => hVal v
    | .UnOp op ot e => hUnOp op ot e (go e)
    | .BinOp op ot1 ot2 e1 e2 => hBinOp op ot1 ot2 e1 e2 (go e1) (go e2)
    | .CopyAllocId ot1 e1 e2 => hCopyAllocId ot1 e1 e2 (go e1) (go e2)
    | .Deref o ot mc e => hDeref o ot mc e (go e)
    | .CAS ot e1 e2 e3 => hCAS ot e1 e2 e3 (go e1) (go e2) (go e3)
    | .Call f args => hCall f args (go f) (goList args)
    | .Concat es => hConcat es (goList es)
    | .IfE ot e1 e2 e3 => hIfE ot e1 e2 e3 (go e1) (go e2) (go e3)
    | .Alloc ly e => hAlloc ly e (go e)
    | .SkipE e => hSkipE e (go e)
    | .StuckE => hStuckE
    | .LogicalAnd ot1 ot2 rit e1 e2 => hLogicalAnd ot1 ot2 rit e1 e2 (go e1) (go e2)
    | .LogicalOr ot1 ot2 rit e1 e2 => hLogicalOr ot1 ot2 rit e1 e2 (go e1) (go e2)
    | .Use o ot mc e => hUse o ot mc e (go e)
    | .AddrOf e => hAddrOf e (go e)
    | .LValue e => hLValue e (go e)
    | .GetMember e s m => hGetMember e s m (go e)
    | .GetMemberUnion e ul m => hGetMemberUnion e ul m (go e)
    | .OffsetOf s m => hOffsetOf s m
    | .OffsetOfUnion ul m => hOffsetOfUnion ul m
    | .AnnotExpr n a e => hAnnotExpr n _ a e (go e)
    | .LocInfoE a e => hLocInfoE a e (go e)
    | .StructInit ly fs => hStructInit ly fs (goFields fs)
    | .MacroE m es wf => hMacroE m es wf (goList es)
    | .Expr e => hExpr e
  goList : ∀ es, ∀ x ∈ es, P x
    | [], _, h => (List.not_mem_nil h).elim
    | e :: es, x, h => (List.mem_cons.mp h).elim (fun hx => hx ▸ go e) (goList es x)
  goFields : ∀ fs : List (String × W.expr), ∀ x ∈ fs.map Prod.snd, P x
    | [], _, h => (List.not_mem_nil h).elim
    | (_, e) :: fs, x, h => (List.mem_cons.mp h).elim (fun hx => hx ▸ go e) (goFields fs x)

mutual
/-- tactics.v:90. The recursion through `to_expr <$> args` and the field pairs goes through the auxiliaries
`to_expr_list`/`to_expr_fields` of one mutual block, so that the function is structural and reduces by `rfl`;
the auxiliaries are the encoding of that recursion, not items, and `to_expr_list_eq_map`/
`to_expr_fields_eq_map` give upstream's `<$>` form back to the proofs. -/
def to_expr (e : W.expr) : RefinedC.Caesium.expr :=
  match e with
  | .Val v => RefinedC.Caesium.Val v
  | .Loc l => RefinedC.Caesium.Val (val_of_loc l)
  | .Var x => RefinedC.Caesium.Var x
  | .UnOp op ot e => RefinedC.Caesium.UnOp op ot (to_expr e)
  | .BinOp op ot1 ot2 e1 e2 => RefinedC.Caesium.BinOp op ot1 ot2 (to_expr e1) (to_expr e2)
  | .CopyAllocId ot1 e1 e2 => RefinedC.Caesium.CopyAllocId ot1 (to_expr e1) (to_expr e2)
  | .Deref o ot mc e => RefinedC.Caesium.Deref o ot mc (to_expr e)
  | .CAS ot e1 e2 e3 => RefinedC.Caesium.CAS ot (to_expr e1) (to_expr e2) (to_expr e3)
  | .Call f args => RefinedC.Caesium.Call (to_expr f) (to_expr_list args)
  | .Concat es => RefinedC.Caesium.Concat (to_expr_list es)
  | .IfE ot e1 e2 e3 => RefinedC.Caesium.IfE ot (to_expr e1) (to_expr e2) (to_expr e3)
  | .Alloc ly e => RefinedC.Caesium.Alloc ly (to_expr e)
  | .SkipE e => RefinedC.Caesium.SkipE (to_expr e)
  | .StuckE => RefinedC.Caesium.StuckE
  | .LogicalAnd ot1 ot2 rit e1 e2 => LogicalAnd ot1 ot2 rit (to_expr e1) (to_expr e2)
  | .LogicalOr ot1 ot2 rit e1 e2 => LogicalOr ot1 ot2 rit (to_expr e1) (to_expr e2)
  | .Use o ot mc e => Use o ot mc (to_expr e)
  | .AddrOf e => AddrOf (to_expr e)
  | .LValue e => LValue (to_expr e)
  | .AnnotExpr n a e => AnnotExpr n a (to_expr e)
  | .LocInfoE a e => LocInfo a (to_expr e)
  | .StructInit ly fs => StructInit ly (to_expr_fields fs)
  | .GetMember e s m => GetMember (to_expr e) s m
  | .GetMemberUnion e ul m => GetMemberUnion (to_expr e) ul m
  | .OffsetOf s m => OffsetOf s m
  | .OffsetOfUnion ul m => OffsetOfUnion ul m
  | .MacroE m es _ => MacroE m (to_expr_list es)
  | .Expr e => e
termination_by structural e
def to_expr_list (es : List W.expr) : List RefinedC.Caesium.expr :=
  match es with
  | [] => []
  | e :: es => to_expr e :: to_expr_list es
termination_by structural es
def to_expr_fields (fs : List (String × W.expr)) : List (String × RefinedC.Caesium.expr) :=
  match fs with
  | [] => []
  | (f, e) :: fs => (f, to_expr e) :: to_expr_fields fs
termination_by structural fs
end

theorem to_expr_list_eq_map : ∀ es : List W.expr, to_expr_list es = es.map to_expr
  | [] => rfl
  | e :: es => by simp only [to_expr_list, List.map_cons, to_expr_list_eq_map es]
theorem to_expr_fields_eq_map : ∀ fs : List (String × W.expr), to_expr_fields fs = fs.map (fun p => (p.1, to_expr p.2))
  | [] => rfl
  | (f, e) :: fs => by simp only [to_expr_fields, List.map_cons, to_expr_fields_eq_map fs]

/-! ### The reifier (tactics.v:122): `Ltac of_expr` ↦ a `MetaM` function with upstream's branches, matching the
port's constructors and notation constants syntactically (no unfolding); a term of no listed shape is `Expr e`; the
upstream's `[]`/`e :: es` branches are the private `of_expr_list`, its `of_field_expr` the function of that name. -/
open Lean.Meta in
mutual
/-- tactics.v:122: `Ltac of_expr`. -/
partial def of_expr (e : Lean.Expr) : MetaM Lean.Expr := do
  match_expr e with
  | RefinedC.Caesium.expr.Val x =>
    match_expr x with
    | RefinedC.Caesium.val_of_loc l => mkAppM ``W.expr.Loc #[l]
    | _ => mkAppM ``W.expr.Val #[x]
  | RefinedC.Caesium.AddrOf e => do mkAppM ``W.expr.AddrOf #[← of_expr e]
  | RefinedC.Caesium.LValue e => do mkAppM ``W.expr.LValue #[← of_expr e]
  | RefinedC.Caesium.AnnotExpr n _ a e => do mkAppM ``W.expr.AnnotExpr #[n, a, ← of_expr e]
  | RefinedC.Caesium.CheckedMacroE m es _ _ => do of_expr (← mkAppM ``RefinedC.Caesium.MacroE #[m, es])
  | RefinedC.Caesium.MacroE m es => do
    let wf ← synthInstance (← mkAppM ``RefinedC.Caesium.MacroWfSubst #[m])
    mkAppM ``W.expr.MacroE #[m, ← of_expr_list es, wf]
  | RefinedC.Caesium.LocInfoE a e => do mkAppM ``W.expr.LocInfoE #[a, ← of_expr e]
  | RefinedC.Caesium.LocInfo _ a e => do mkAppM ``W.expr.LocInfoE #[a, ← of_expr e]
  | RefinedC.Caesium.StructInit ly fs => do mkAppM ``W.expr.StructInit #[ly, ← of_field_expr fs]
  | RefinedC.Caesium.GetMember e s m => do mkAppM ``W.expr.GetMember #[← of_expr e, s, m]
  | RefinedC.Caesium.GetMemberUnion e ul m => do mkAppM ``W.expr.GetMemberUnion #[← of_expr e, ul, m]
  | RefinedC.Caesium.OffsetOf s m => mkAppM ``W.expr.OffsetOf #[s, m]
  | RefinedC.Caesium.OffsetOfUnion ul m => mkAppM ``W.expr.OffsetOfUnion #[ul, m]
  | RefinedC.Caesium.LogicalAnd ot1 ot2 rit e1 e2 => do
    mkAppM ``W.expr.LogicalAnd #[ot1, ot2, rit, ← of_expr e1, ← of_expr e2]
  | RefinedC.Caesium.LogicalOr ot1 ot2 rit e1 e2 => do
    mkAppM ``W.expr.LogicalOr #[ot1, ot2, rit, ← of_expr e1, ← of_expr e2]
  | RefinedC.Caesium.Use o ot mc e => do mkAppM ``W.expr.Use #[o, ot, mc, ← of_expr e]
  | RefinedC.Caesium.expr.Var x => mkAppM ``W.expr.Var #[x]
  | RefinedC.Caesium.expr.UnOp op ot e => do mkAppM ``W.expr.UnOp #[op, ot, ← of_expr e]
  | RefinedC.Caesium.expr.BinOp op ot1 ot2 e1 e2 => do mkAppM ``W.expr.BinOp #[op, ot1, ot2, ← of_expr e1, ← of_expr e2]
  | RefinedC.Caesium.expr.CopyAllocId ot1 e1 e2 => do mkAppM ``W.expr.CopyAllocId #[ot1, ← of_expr e1, ← of_expr e2]
  | RefinedC.Caesium.expr.Deref o ot mc e => do mkAppM ``W.expr.Deref #[o, ot, mc, ← of_expr e]
  | RefinedC.Caesium.expr.CAS ot e1 e2 e3 => do mkAppM ``W.expr.CAS #[ot, ← of_expr e1, ← of_expr e2, ← of_expr e3]
  | RefinedC.Caesium.expr.Call f args => do mkAppM ``W.expr.Call #[← of_expr f, ← of_expr_list args]
  | RefinedC.Caesium.expr.Concat es => do mkAppM ``W.expr.Concat #[← of_expr_list es]
  | RefinedC.Caesium.expr.IfE ot e1 e2 e3 => do mkAppM ``W.expr.IfE #[ot, ← of_expr e1, ← of_expr e2, ← of_expr e3]
  | RefinedC.Caesium.expr.Alloc ly e => do mkAppM ``W.expr.Alloc #[ly, ← of_expr e]
  | RefinedC.Caesium.expr.SkipE e => do mkAppM ``W.expr.SkipE #[← of_expr e]
  | RefinedC.Caesium.expr.StuckE => return Lean.mkConst ``W.expr.StuckE
  | _ => mkAppM ``W.expr.Expr #[e]

/-- tactics.v:123–128: the `[]` and `e :: es` branches of `of_expr`. -/
private partial def of_expr_list (es : Lean.Expr) : MetaM Lean.Expr := do
  match_expr es with
  | List.nil _ => mkAppOptM ``List.nil #[some (Lean.mkConst ``W.expr)]
  | List.cons _ e es => do mkAppM ``List.cons #[← of_expr e, ← of_expr_list es]
  | _ => throwError "of_expr: the expression list {es} is not a list literal"

/-- tactics.v:187: `of_field_expr`. -/
partial def of_field_expr (fs : Lean.Expr) : MetaM Lean.Expr := do
  match_expr fs with
  | List.nil _ => mkAppOptM ``List.nil #[some (← mkAppM ``Prod #[Lean.mkConst ``String, Lean.mkConst ``W.expr])]
  | List.cons _ p fs =>
    match_expr p with
    | Prod.mk _ _ id e => do mkAppM ``List.cons #[← mkAppM ``Prod.mk #[id, ← of_expr e], ← of_field_expr fs]
    | _ => throwError "of_field_expr: the field {p} is not a pair literal"
  | _ => throwError "of_field_expr: the field list {fs} is not a list literal"
end

/-- tactics.v:197: the evaluation contexts of the reflected syntax. -/
inductive ectx_item : Type 1
  | UnOpCtx (op : un_op) (ot : op_type)
  | BinOpLCtx (op : bin_op) (ot1 ot2 : op_type) (e2 : expr)
  | BinOpRCtx (op : bin_op) (ot1 ot2 : op_type) (v1 : val)
  | CopyAllocIdLCtx (ot1 : op_type) (e2 : expr)
  | CopyAllocIdRCtx (ot1 : op_type) (v1 : val)
  | DerefCtx (o : order) (ot : op_type) (memcast : Bool)
  | CASLCtx (ot : op_type) (e2 e3 : expr)
  | CASMCtx (ot : op_type) (v1 : val) (e3 : expr)
  | CASRCtx (ot : op_type) (v1 v2 : val)
  | CallLCtx (args : List expr)
  | CallRCtx (f : val) (vl : List val) (el : List expr)
  | ConcatCtx (vs : List val) (es : List expr)
  | IfECtx (ot : op_type) (e2 e3 : expr)
  | AllocCtx (ly : layout)
  | SkipECtx
  | UseCtx (o : order) (ot : op_type) (memcast : Bool)
  | AddrOfCtx
  | LValueCtx
  | AnnotExprCtx (n : Nat) {A : Type} (a : A)
  | LocInfoECtx (a : location_info)
  | GetMemberCtx (s : struct_layout) (m : var_name)
  | GetMemberUnionCtx (ul : union_layout) (m : var_name)

/-- tactics.v:225. -/
def fill_item (Ki : ectx_item) (e : W.expr) : W.expr :=
  match Ki with
  | .UnOpCtx op ot => .UnOp op ot e
  | .BinOpLCtx op ot1 ot2 e2 => .BinOp op ot1 ot2 e e2
  | .BinOpRCtx op ot1 ot2 v1 => .BinOp op ot1 ot2 (.Val v1) e
  | .CopyAllocIdLCtx ot1 e2 => .CopyAllocId ot1 e e2
  | .CopyAllocIdRCtx ot1 v1 => .CopyAllocId ot1 (.Val v1) e
  | .DerefCtx o ot mc => .Deref o ot mc e
  | .CASLCtx ot e2 e3 => .CAS ot e e2 e3
  | .CASMCtx ot v1 e3 => .CAS ot (.Val v1) e e3
  | .CASRCtx ot v1 v2 => .CAS ot (.Val v1) (.Val v2) e
  | .CallLCtx args => .Call e args
  | .CallRCtx f vl el => .Call (.Val f) ((vl.map .Val) ++ e :: el)
  | .ConcatCtx vs es => .Concat ((vs.map .Val) ++ e :: es)
  | .IfECtx ot e2 e3 => .IfE ot e e2 e3
  | .AllocCtx ly => .Alloc ly e
  | .SkipECtx => .SkipE e
  | .UseCtx o ot mc => .Use o ot mc e
  | .AddrOfCtx => .AddrOf e
  | .LValueCtx => .LValue e
  | .AnnotExprCtx n a => .AnnotExpr n a e
  | .LocInfoECtx a => .LocInfoE a e
  | .GetMemberCtx s m => .GetMember e s m
  | .GetMemberUnionCtx ul m => .GetMemberUnion e ul m

/-- tactics.v:251. -/
def fill (K : List ectx_item) (e : W.expr) : W.expr := K.foldl (flip fill_item) e

/-- tactics.v:252. -/
theorem fill_app (K1 K2 : List ectx_item) (e : W.expr) : fill (K1 ++ K2) e = fill K2 (fill K1 e) :=
  List.foldl_append

/-- tactics.v:255. -/
def find_expr_fill (e : W.expr) (bind_val : Bool) : Option (List ectx_item × W.expr) :=
  match e with
  | .Var _ => none
  | .Val v => if bind_val then some ([], .Val v) else none
  | .Loc l => if bind_val then some ([], .Loc l) else none
  | .Expr e => some ([], .Expr e)
  | .StuckE => some ([], .StuckE)
  | .UnOp op ot e1 =>
    match find_expr_fill e1 bind_val with
    | some (Ks, e') => some (Ks ++ [.UnOpCtx op ot], e')
    | none => some ([], e)
  | .BinOp op ot1 ot2 e1 e2 =>
    match find_expr_fill e1 bind_val with
    | some (Ks, e') => some (Ks ++ [.BinOpLCtx op ot1 ot2 e2], e')
    | none =>
      match find_expr_fill e2 bind_val with
      | some (Ks, e') => match e1 with | .Val v => some (Ks ++ [.BinOpRCtx op ot1 ot2 v], e') | _ => none
      | none => some ([], e)
  | .CopyAllocId ot1 e1 e2 =>
    match find_expr_fill e1 bind_val with
    | some (Ks, e') => some (Ks ++ [.CopyAllocIdLCtx ot1 e2], e')
    | none =>
      match find_expr_fill e2 bind_val with
      | some (Ks, e') => match e1 with | .Val v => some (Ks ++ [.CopyAllocIdRCtx ot1 v], e') | _ => none
      | none => some ([], e)
  | .CAS ot e1 e2 e3 =>
    match find_expr_fill e1 bind_val with
    | some (Ks, e') => some (Ks ++ [.CASLCtx ot e2 e3], e')
    | none =>
      match find_expr_fill e2 bind_val with
      | some (Ks, e') => match e1 with | .Val v1 => some (Ks ++ [.CASMCtx ot v1 e3], e') | _ => none
      | none =>
        match find_expr_fill e3 bind_val with
        | some (Ks, e') =>
          match e1 with
          | .Val v1 => match e2 with | .Val v2 => some (Ks ++ [.CASRCtx ot v1 v2], e') | _ => none
          | _ => none
        | none => some ([], e)
  | .Call f args =>
    match find_expr_fill f bind_val with
    | some (Ks, e') => some (Ks ++ [.CallLCtx args], e')
    | none => none
  | .Concat _ | .MacroE _ _ _ | .OffsetOf _ _ | .OffsetOfUnion _ _ | .LogicalAnd _ _ _ _ _ | .LogicalOr _ _ _ _ _ =>
    none
  | .IfE ot e1 e2 e3 =>
    match find_expr_fill e1 bind_val with
    | some (Ks, e') => some (Ks ++ [.IfECtx ot e2 e3], e')
    | none => some ([], e)
  | .Alloc ly e1 =>
    match find_expr_fill e1 bind_val with
    | some (Ks, e') => some (Ks ++ [.AllocCtx ly], e')
    | none => some ([], e)
  | .SkipE e1 =>
    match find_expr_fill e1 bind_val with
    | some (Ks, e') => some (Ks ++ [.SkipECtx], e')
    | none => some ([], e)
  | .Deref o ot mc e1 =>
    match find_expr_fill e1 bind_val with
    | some (Ks, e') => some (Ks ++ [.DerefCtx o ot mc], e')
    | none => some ([], e)
  | .Use o ot mc e1 =>
    match find_expr_fill e1 bind_val with
    | some (Ks, e') => some (Ks ++ [.UseCtx o ot mc], e')
    | none => some ([], e)
  | .AddrOf e1 =>
    match find_expr_fill e1 bind_val with
    | some (Ks, e') => some (Ks ++ [.AddrOfCtx], e')
    | none => some ([], e)
  | .LValue e1 =>
    match find_expr_fill e1 bind_val with
    | some (Ks, e') => some (Ks ++ [.LValueCtx], e')
    | none => some ([], e)
  | .AnnotExpr n a e1 =>
    match find_expr_fill e1 bind_val with
    | some (Ks, e') => some (Ks ++ [.AnnotExprCtx n a], e')
    | none => some ([], e)
  | .LocInfoE a e1 =>
    match find_expr_fill e1 bind_val with
    | some (Ks, e') => some (Ks ++ [.LocInfoECtx a], e')
    | none => some ([], e)
  | .StructInit _ _ => none
  | .GetMember e1 s m =>
    match find_expr_fill e1 bind_val with
    | some (Ks, e') => some (Ks ++ [.GetMemberCtx s m], e')
    | none => some ([], e)
  | .GetMemberUnion e1 ul m =>
    match find_expr_fill e1 bind_val with
    | some (Ks, e') => some (Ks ++ [.GetMemberUnionCtx ul m], e')
    | none => some ([], e)

/-- tactics.v:318. -/
theorem find_expr_fill_correct (b : Bool) (e : W.expr) (Ks : List ectx_item) (e' : W.expr) :
    find_expr_fill e b = some (Ks, e') → e = fill Ks e' := by
  induction e using expr_ind generalizing Ks e' with
  | hVar x => intro h; simp [find_expr_fill] at h
  | hLoc l => intro h; simp only [find_expr_fill] at h; split at h <;> simp_all [fill]
  | hVal v => intro h; simp only [find_expr_fill] at h; split at h <;> simp_all [fill]
  | hExpr e => intro h; simp_all [find_expr_fill, fill]
  | hStuckE => intro h; simp_all [find_expr_fill, fill]
  | hConcat es _ => intro h; simp [find_expr_fill] at h
  | hMacroE m es wf _ => intro h; simp [find_expr_fill] at h
  | hOffsetOf s m => intro h; simp [find_expr_fill] at h
  | hOffsetOfUnion ul m => intro h; simp [find_expr_fill] at h
  | hLogicalAnd ot1 ot2 rit e1 e2 _ _ => intro h; simp [find_expr_fill] at h
  | hLogicalOr ot1 ot2 rit e1 e2 _ _ => intro h; simp [find_expr_fill] at h
  | hStructInit ly fs _ => intro h; simp [find_expr_fill] at h
  | hCall f args ih _ =>
    intro h; simp only [find_expr_fill] at h
    split at h
    · next Ks0 e0 heq =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      rw [fill_app, ih _ _ heq]; rfl
    · simp at h
  | hBinOp op ot1 ot2 e1 e2 ih1 ih2 =>
    intro h; simp only [find_expr_fill] at h
    split at h
    · next Ks0 e0 heq =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      rw [fill_app, ih1 _ _ heq]; rfl
    · split at h
      · next Ks0 e0 heq =>
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          rw [fill_app, ih2 _ _ heq]; rfl
        · simp at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | hCopyAllocId ot1 e1 e2 ih1 ih2 =>
    intro h; simp only [find_expr_fill] at h
    split at h
    · next Ks0 e0 heq =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      rw [fill_app, ih1 _ _ heq]; rfl
    · split at h
      · next Ks0 e0 heq =>
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          rw [fill_app, ih2 _ _ heq]; rfl
        · simp at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | hCAS ot e1 e2 e3 ih1 ih2 ih3 =>
    intro h; simp only [find_expr_fill] at h
    split at h
    · next Ks0 e0 heq =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      rw [fill_app, ih1 _ _ heq]; rfl
    · split at h
      · next Ks0 e0 heq =>
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          rw [fill_app, ih2 _ _ heq]; rfl
        · simp at h
      · split at h
        · next Ks0 e0 heq =>
          split at h
          · split at h
            · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
              rw [fill_app, ih3 _ _ heq]; rfl
            · simp at h
          · simp at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | hUnOp op ot e1 ih | hDeref o ot mc e1 ih | hIfE ot e1 e2 e3 ih _ _ | hAlloc ly e1 ih | hSkipE e1 ih
  | hUse o ot mc e1 ih | hAddrOf e1 ih | hLValue e1 ih | hGetMember e1 s m ih | hGetMemberUnion e1 ul m ih
  | hAnnotExpr n A a e1 ih | hLocInfoE a e1 ih =>
    intro h; simp only [find_expr_fill] at h
    split at h
    · next Ks0 e0 heq =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      rw [fill_app, ih _ _ heq]; rfl
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl

/-! Proof tooling (not an item): the rewrite set of the runtime-context relation. -/
local macro "fill_simp" : tactic => `(tactic| simp only [fill_item, to_expr, to_expr_list_eq_map, to_rtexpr, Use, AddrOf, LValue, LocInfo, GetMember,
  GetMemberUnion, fill_agrees, RefinedC.Caesium.fill, List.foldl_cons, List.foldl_nil, lang_fill_item, expr_fill_item, coerce_rtexpr,
  List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def])
/-- Proof tooling (not an item): `ectx_item_correct` for one item, the list its singleton contributes. -/
private theorem ectx_item_correct_item (K : ectx_item) :
    ∃ Ks' : List lang_ectx, ∀ e,
      to_rtexpr (to_expr (fill_item K e)) = EvContext.fill Ks' (to_rtexpr (to_expr e)) := by
  cases K with
  | AnnotExprCtx n a =>
    refine ⟨List.replicate n (ExprCtx SkipECtx), fun e => ?_⟩
    simp only [fill_item, to_expr, AnnotExpr, fill_agrees]
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ', RefinedC.Caesium.fill_append]
      simp only [Nat.repeat, to_rtexpr, ih]
      rfl
  | UnOpCtx op ot => refine ⟨[ExprCtx (UnOpCtx op ot)], fun e => ?_⟩; fill_simp
  | BinOpLCtx op ot1 ot2 e2 => refine ⟨[ExprCtx (BinOpLCtx op ot1 ot2 (to_rtexpr (to_expr e2)))], fun e => ?_⟩; fill_simp
  | BinOpRCtx op ot1 ot2 v1 => refine ⟨[ExprCtx (BinOpRCtx op ot1 ot2 v1)], fun e => ?_⟩; fill_simp
  | CopyAllocIdLCtx ot1 e2 => refine ⟨[ExprCtx (CopyAllocIdLCtx ot1 (to_rtexpr (to_expr e2)))], fun e => ?_⟩; fill_simp
  | CopyAllocIdRCtx ot1 v1 => refine ⟨[ExprCtx (CopyAllocIdRCtx ot1 v1)], fun e => ?_⟩; fill_simp
  | DerefCtx o ot mc => refine ⟨[ExprCtx (DerefCtx o ot mc)], fun e => ?_⟩; fill_simp
  | CASLCtx ot e2 e3 =>
    refine ⟨[ExprCtx (CASLCtx ot (to_rtexpr (to_expr e2)) (to_rtexpr (to_expr e3)))], fun e => ?_⟩; fill_simp
  | CASMCtx ot v1 e3 => refine ⟨[ExprCtx (CASMCtx ot v1 (to_rtexpr (to_expr e3)))], fun e => ?_⟩; fill_simp
  | CASRCtx ot v1 v2 => refine ⟨[ExprCtx (CASRCtx ot v1 v2)], fun e => ?_⟩; fill_simp
  | CallLCtx args => refine ⟨[ExprCtx (CallLCtx (args.map (fun a => to_rtexpr (to_expr a))))], fun e => ?_⟩; fill_simp
  | CallRCtx f vl el => refine ⟨[ExprCtx (CallRCtx f vl (el.map (fun a => to_rtexpr (to_expr a))))], fun e => ?_⟩; fill_simp
  | ConcatCtx vs es => refine ⟨[ExprCtx (ConcatCtx vs (es.map (fun a => to_rtexpr (to_expr a))))], fun e => ?_⟩; fill_simp
  | IfECtx ot e2 e3 =>
    refine ⟨[ExprCtx (IfECtx ot (to_rtexpr (to_expr e2)) (to_rtexpr (to_expr e3)))], fun e => ?_⟩; fill_simp
  | AllocCtx ly => refine ⟨[ExprCtx (AllocCtx ly)], fun e => ?_⟩; fill_simp
  | SkipECtx => refine ⟨[ExprCtx SkipECtx], fun e => ?_⟩; fill_simp
  | UseCtx o ot mc => refine ⟨[ExprCtx (DerefCtx o ot mc)], fun e => ?_⟩; fill_simp
  | AddrOfCtx => refine ⟨[], fun e => ?_⟩; fill_simp
  | LValueCtx => refine ⟨[], fun e => ?_⟩; fill_simp
  | LocInfoECtx a => refine ⟨[], fun e => ?_⟩; fill_simp
  | GetMemberCtx s m =>
    refine ⟨[ExprCtx (BinOpRCtx (PtrOffsetOp u8) (IntOp size_t) PtrOp
      ((offset_of s.sl_members m >>= fun m => val_of_Z (m : Int) size_t none).getD [MPoison]))], fun e => ?_⟩
    fill_simp
  | GetMemberUnionCtx ul m => refine ⟨[], fun e => ?_⟩; fill_simp

/-- tactics.v:326. -/
theorem ectx_item_correct (Ks : List ectx_item) :
    ∃ Ks' : List lang_ectx, ∀ e, to_rtexpr (to_expr (fill Ks e)) = EvContext.fill Ks' (to_rtexpr (to_expr e)) := by
  induction Ks with
  | nil => exact ⟨[], fun e => rfl⟩
  | cons K Ks ih =>
    obtain ⟨Ks1, h1⟩ := ectx_item_correct_item K
    obtain ⟨Ks2, h2⟩ := ih
    refine ⟨Ks1 ++ Ks2, fun e => ?_⟩
    rw [fill_agrees, RefinedC.Caesium.fill_append, ← fill_agrees, ← fill_agrees, ← h1, ← h2]
    rfl

/-- tactics.v:370. -/
theorem to_expr_val_list (vl : List val) : (vl.map expr.Val).map to_expr = vl.map RefinedC.Caesium.Val := by
  induction vl with
  | nil => rfl
  | cons v vl ih => simp only [List.map, to_expr, ih]

/-! ### Statements (tactics.v:376–543) -/

/-- tactics.v:378: `Inductive stmt`. The reflected syntax of statements (`W.stmt`), not Caesium's `stmt`: with
`Assert`, annotations and location information as constructors; `to_stmt` maps it back. -/
inductive stmt : Type 1
  | Goto (b : label)
  | Return (e : expr)
  | IfS (ot : op_type) (join : Option label) (e : expr) (s1 s2 : stmt)
  | Switch (it : int_type) (e : expr) (m : gmap Int Nat) (bs : List stmt) («def» : stmt)
  | Assign (o : order) (ot : op_type) (e1 e2 : expr) (s : stmt)
  | Free (ly : layout) (e : expr) (s : stmt)
  | SkipS (s : stmt)
  | StuckS
  | ExprS (e : expr) (s : stmt)
  | Assert (ot : op_type) (e : expr) (s : stmt)
  | AnnotStmt (n : Nat) {A : Type} (a : A) (s : stmt)
  | LocInfoS (a : location_info) (s : stmt)
  | Stmt (s : RefinedC.Caesium.stmt)

/-- tactics.v:396. -/
theorem stmt_ind (P : W.stmt → Prop)
    (hGoto : ∀ b : label, P (.Goto b))
    (hReturn : ∀ e : expr, P (.Return e))
    (hIfS : ∀ (ot : op_type) (join : Option label) (e : expr) (s1 : stmt), P s1 → ∀ s2 : stmt, P s2 →
      P (.IfS ot join e s1 s2))
    (hSwitch : ∀ (it : int_type) (e : expr) (m : gmap Int Nat) (bs : List stmt) («def» : stmt), P «def» →
      (∀ x ∈ bs, P x) → P (.Switch it e m bs «def»))
    (hAssign : ∀ (o : order) (ot : op_type) (e1 e2 : expr) (s : stmt), P s → P (.Assign o ot e1 e2 s))
    (hFree : ∀ (ly : layout) (e : expr) (s : stmt), P s → P (.Free ly e s))
    (hSkipS : ∀ s : stmt, P s → P (.SkipS s))
    (hStuckS : P .StuckS)
    (hExprS : ∀ (e : expr) (s : stmt), P s → P (.ExprS e s))
    (hAssert : ∀ (ot : op_type) (e : expr) (s : stmt), P s → P (.Assert ot e s))
    (hAnnotStmt : ∀ (n : Nat) (A : Type) (a : A) (s : stmt), P s → P (.AnnotStmt n a s))
    (hLocInfoS : ∀ (a : location_info) (s : stmt), P s → P (.LocInfoS a s))
    (hStmt : ∀ s : RefinedC.Caesium.stmt, P (.Stmt s)) :
    ∀ s : W.stmt, P s := go
where
  go : ∀ s, P s
    | .Goto b => hGoto b
    | .Return e => hReturn e
    | .IfS ot join e s1 s2 => hIfS ot join e s1 (go s1) s2 (go s2)
    | .Switch it e m bs d => hSwitch it e m bs d (go d) (goList bs)
    | .Assign o ot e1 e2 s => hAssign o ot e1 e2 s (go s)
    | .Free ly e s => hFree ly e s (go s)
    | .SkipS s => hSkipS s (go s)
    | .StuckS => hStuckS
    | .ExprS e s => hExprS e s (go s)
    | .Assert ot e s => hAssert ot e s (go s)
    | .AnnotStmt n a s => hAnnotStmt n _ a s (go s)
    | .LocInfoS a s => hLocInfoS a s (go s)
    | .Stmt s => hStmt s
  goList : ∀ bs, ∀ x ∈ bs, P x
    | [], _, h => (List.not_mem_nil h).elim
    | s :: bs, x, h => (List.mem_cons.mp h).elim (fun hx => hx ▸ go s) (goList bs x)

mutual
/-- tactics.v:419 (structural through `to_stmt_list`, as `to_expr`). -/
def to_stmt (s : W.stmt) : RefinedC.Caesium.stmt :=
  match s with
  | .Goto b => RefinedC.Caesium.Goto b
  | .Return e => RefinedC.Caesium.Return (to_expr e)
  | .IfS ot join e s1 s2 => RefinedC.Caesium.IfS ot join (to_expr e) (to_stmt s1) (to_stmt s2)
  | .Switch it e m bs d => RefinedC.Caesium.Switch it (to_expr e) m (to_stmt_list bs) (to_stmt d)
  | .Assign o ot e1 e2 s => RefinedC.Caesium.Assign o ot (to_expr e1) (to_expr e2) (to_stmt s)
  | .Free ly e s => RefinedC.Caesium.Free ly (to_expr e) (to_stmt s)
  | .SkipS s => RefinedC.Caesium.SkipS (to_stmt s)
  | .StuckS => RefinedC.Caesium.StuckS
  | .ExprS e s => RefinedC.Caesium.ExprS (to_expr e) (to_stmt s)
  | .Assert ot e s => Assert ot (to_expr e) (to_stmt s)
  | .AnnotStmt n a s => AnnotStmt n a (to_stmt s)
  | .LocInfoS a s => LocInfo a (to_stmt s)
  | .Stmt s => s
termination_by structural s
def to_stmt_list (bs : List W.stmt) : List RefinedC.Caesium.stmt :=
  match bs with
  | [] => []
  | s :: bs => to_stmt s :: to_stmt_list bs
termination_by structural bs
end

theorem to_stmt_list_eq_map : ∀ bs : List W.stmt, to_stmt_list bs = bs.map to_stmt
  | [] => rfl
  | s :: bs => by simp only [to_stmt_list, List.map_cons, to_stmt_list_eq_map bs]

open Lean.Meta in
mutual
/-- tactics.v:436: `Ltac of_stmt`; upstream's list branches are `of_stmt_list`. -/
partial def of_stmt (s : Lean.Expr) : MetaM Lean.Expr := do
  match_expr s with
  | RefinedC.Caesium.AnnotStmt n _ a s => do mkAppM ``W.stmt.AnnotStmt #[n, a, ← of_stmt s]
  | RefinedC.Caesium.LocInfo _ a s => do mkAppM ``W.stmt.LocInfoS #[a, ← of_stmt s]
  | RefinedC.Caesium.Assert ot e s => do mkAppM ``W.stmt.Assert #[ot, ← of_expr e, ← of_stmt s]
  | RefinedC.Caesium.stmt.IfS ot join e s1 s2 => do mkAppM ``W.stmt.IfS #[ot, join, ← of_expr e, ← of_stmt s1, ← of_stmt s2]
  | RefinedC.Caesium.stmt.Goto b => mkAppM ``W.stmt.Goto #[b]
  | RefinedC.Caesium.stmt.Return e => do mkAppM ``W.stmt.Return #[← of_expr e]
  | RefinedC.Caesium.stmt.Switch it e m bs d => do
    mkAppM ``W.stmt.Switch #[it, ← of_expr e, m, ← of_stmt_list bs, ← of_stmt d]
  | RefinedC.Caesium.stmt.Assign o ot e1 e2 s => do mkAppM ``W.stmt.Assign #[o, ot, ← of_expr e1, ← of_expr e2, ← of_stmt s]
  | RefinedC.Caesium.stmt.Free ly e s => do mkAppM ``W.stmt.Free #[ly, ← of_expr e, ← of_stmt s]
  | RefinedC.Caesium.stmt.SkipS s => do mkAppM ``W.stmt.SkipS #[← of_stmt s]
  | RefinedC.Caesium.stmt.StuckS => return Lean.mkConst ``W.stmt.StuckS
  | RefinedC.Caesium.stmt.ExprS e s => do mkAppM ``W.stmt.ExprS #[← of_expr e, ← of_stmt s]
  | _ => mkAppM ``W.stmt.Stmt #[s]

/-- tactics.v:437–442: the `[]` and `s :: ss` branches of `of_stmt`. -/
private partial def of_stmt_list (ss : Lean.Expr) : MetaM Lean.Expr := do
  match_expr ss with
  | List.nil _ => mkAppOptM ``List.nil #[some (Lean.mkConst ``W.stmt)]
  | List.cons _ s ss => do mkAppM ``List.cons #[← of_stmt s, ← of_stmt_list ss]
  | _ => throwError "of_stmt: the statement list {ss} is not a list literal"
end

/-- tactics.v:487. -/
inductive stmt_ectx : Type 1
  | AssignRCtx (o : order) (ot : op_type) (e1 : expr) (s : stmt)
  | AssignLCtx (o : order) (ot : op_type) (v2 : val) (s : stmt)
  | ReturnCtx
  | IfSCtx (ot : op_type) (join : Option label) (s1 s2 : stmt)
  | SwitchCtx (it : int_type) (m : gmap Int Nat) (bs : List stmt) («def» : stmt)
  | ExprSCtx (s : stmt)
  | AssertCtx (ot : op_type) (s : stmt)
  | FreeCtx (ly : layout) (s : stmt)

/-- tactics.v:498. -/
def stmt_fill (Ki : stmt_ectx) (e : W.expr) : W.stmt :=
  match Ki with
  | .AssignRCtx o ot e1 s => .Assign o ot e1 e s
  | .AssignLCtx o ot v2 s => .Assign o ot e (.Val v2) s
  | .ReturnCtx => .Return e
  | .ExprSCtx s => .ExprS e s
  | .IfSCtx ot join s1 s2 => .IfS ot join e s1 s2
  | .SwitchCtx it m bs d => .Switch it e m bs d
  | .AssertCtx ot s => .Assert ot e s
  | .FreeCtx ly s => .Free ly e s

/-- tactics.v:510. -/
def find_stmt_fill (s : W.stmt) : Option (stmt_ectx × W.expr) :=
  match s with
  | .Goto _ | .Stmt _ | .AnnotStmt _ _ _ | .LocInfoS _ _ | .SkipS _ | .StuckS => none
  | .Return e => match e with | .Val _ => none | _ => some (.ReturnCtx, e)
  | .ExprS e s => match e with | .Val _ => none | _ => some (.ExprSCtx s, e)
  | .IfS ot join e s1 s2 => match e with | .Val _ => none | _ => some (.IfSCtx ot join s1 s2, e)
  | .Switch it e m bs d => match e with | .Val _ => none | _ => some (.SwitchCtx it m bs d, e)
  | .Assign o ot e1 e2 s =>
    match e2 with
    | .Val v => match e1 with | .Val _ => none | _ => some (.AssignLCtx o ot v s, e1)
    | _ => some (.AssignRCtx o ot e1 s, e2)
  | .Assert ot e s => match e with | .Val _ => none | _ => some (.AssertCtx ot s, e)
  | .Free ly e s => match e with | .Val _ => none | _ => some (.FreeCtx ly s, e)

/-- tactics.v:522. -/
theorem find_stmt_fill_correct (s : W.stmt) (Ks : stmt_ectx) (e : W.expr) :
    find_stmt_fill s = some (Ks, e) → s = stmt_fill Ks e := by
  intro h
  cases s <;> simp only [find_stmt_fill] at h <;> (repeat split at h) <;>
    simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;> obtain ⟨rfl, rfl⟩ := h <;> rfl

/-! Proof tooling (not an item): the rewrite set of the statement relation. -/
local macro "stmt_simp" : tactic => `(tactic| simp only [stmt_fill, to_stmt, to_stmt_list_eq_map, to_expr, to_rtstmt, Assert, fill_agrees, RefinedC.Caesium.fill,
  List.foldl_cons, List.foldl_nil, lang_fill_item, stmt_fill_item, coerce_rtexpr, to_rtexpr])

/-- tactics.v:528. -/
theorem stmt_fill_correct (Ks : stmt_ectx) (rf : runtime_function) :
    ∃ Ks' : List lang_ectx, ∀ e,
      to_rtstmt rf (to_stmt (stmt_fill Ks e)) = EvContext.fill Ks' (to_rtexpr (to_expr e)) := by
  cases Ks with
  | AssignRCtx o ot e1 s => refine ⟨[StmtCtx (AssignRCtx o ot (to_expr e1) (to_stmt s)) rf], fun e => ?_⟩; stmt_simp
  | AssignLCtx o ot v2 s => refine ⟨[StmtCtx (AssignLCtx o ot v2 (to_stmt s)) rf], fun e => ?_⟩; stmt_simp
  | ReturnCtx => refine ⟨[StmtCtx ReturnCtx rf], fun e => ?_⟩; stmt_simp
  | IfSCtx ot join s1 s2 => refine ⟨[StmtCtx (IfSCtx ot join (to_stmt s1) (to_stmt s2)) rf], fun e => ?_⟩; stmt_simp
  | SwitchCtx it m bs d => refine ⟨[StmtCtx (SwitchCtx it m (bs.map to_stmt) (to_stmt d)) rf], fun e => ?_⟩; stmt_simp
  | ExprSCtx s => refine ⟨[StmtCtx (ExprSCtx (to_stmt s)) rf], fun e => ?_⟩; stmt_simp
  | AssertCtx ot s => refine ⟨[StmtCtx (IfSCtx ot none (to_stmt s) StuckS) rf], fun e => ?_⟩; stmt_simp
  | FreeCtx ly s => refine ⟨[StmtCtx (FreeCtx ly (to_stmt s)) rf], fun e => ?_⟩; stmt_simp

/-! ### Substitution (tactics.v:543–679) -/

/-- tactics.v:544 (its `Params` instance is an elaboration artefact). -/
def list_find_fast {A : Type} (P : A → Prop) [∀ x, Decidable (P x)] : List A → Option A
  | [] => none
  | x :: l => if P x then some x else list_find_fast P l

mutual
/-- tactics.v:552 (structural through `subst_l_list`/`subst_l_fields`, as `to_expr`). -/
def subst_l (xs : List (var_name × val)) (e : W.expr) : W.expr :=
  match e with
  | .Var y => match list_find_fast (fun x => x.1 = y) xs with | some (_, v) => .Val v | none => .Var y
  | .Loc l => .Loc l
  | .Val v => .Val v
  | .UnOp op ot e => .UnOp op ot (subst_l xs e)
  | .BinOp op ot1 ot2 e1 e2 => .BinOp op ot1 ot2 (subst_l xs e1) (subst_l xs e2)
  | .CopyAllocId ot1 e1 e2 => .CopyAllocId ot1 (subst_l xs e1) (subst_l xs e2)
  | .Deref o ot mc e => .Deref o ot mc (subst_l xs e)
  | .CAS ot e1 e2 e3 => .CAS ot (subst_l xs e1) (subst_l xs e2) (subst_l xs e3)
  | .Call f args => .Call (subst_l xs f) (subst_l_list xs args)
  | .Concat es => .Concat (subst_l_list xs es)
  | .IfE ot e1 e2 e3 => .IfE ot (subst_l xs e1) (subst_l xs e2) (subst_l xs e3)
  | .Alloc ly e => .Alloc ly (subst_l xs e)
  | .SkipE e => .SkipE (subst_l xs e)
  | .StuckE => .StuckE
  | .LogicalAnd ot1 ot2 rit e1 e2 => .LogicalAnd ot1 ot2 rit (subst_l xs e1) (subst_l xs e2)
  | .LogicalOr ot1 ot2 rit e1 e2 => .LogicalOr ot1 ot2 rit (subst_l xs e1) (subst_l xs e2)
  | .Use o ot mc e => .Use o ot mc (subst_l xs e)
  | .AddrOf e => .AddrOf (subst_l xs e)
  | .LValue e => .LValue (subst_l xs e)
  | .AnnotExpr n a e => .AnnotExpr n a (subst_l xs e)
  | .LocInfoE a e => .LocInfoE a (subst_l xs e)
  | .StructInit ly fs => .StructInit ly (subst_l_fields xs fs)
  | .GetMember e s m => .GetMember (subst_l xs e) s m
  | .GetMemberUnion e ul m => .GetMemberUnion (subst_l xs e) ul m
  | .OffsetOf s m => .OffsetOf s m
  | .OffsetOfUnion ul m => .OffsetOfUnion ul m
  | .MacroE m es wf => .MacroE m (subst_l_list xs es) wf
  | .Expr e => .Expr (RefinedC.Caesium.subst_l xs e)
termination_by structural e
def subst_l_list (xs : List (var_name × val)) (es : List W.expr) : List W.expr :=
  match es with
  | [] => []
  | e :: es => subst_l xs e :: subst_l_list xs es
termination_by structural es
def subst_l_fields (xs : List (var_name × val)) (fs : List (String × W.expr)) : List (String × W.expr) :=
  match fs with
  | [] => []
  | (f, e) :: fs => (f, subst_l xs e) :: subst_l_fields xs fs
termination_by structural fs
end

theorem subst_l_list_eq_map (xs : List (var_name × val)) : ∀ es : List W.expr, subst_l_list xs es = es.map (subst_l xs)
  | [] => rfl
  | e :: es => by simp only [subst_l_list, List.map_cons, subst_l_list_eq_map xs es]
theorem subst_l_fields_eq_map (xs : List (var_name × val)) :
    ∀ fs : List (String × W.expr), subst_l_fields xs fs = fs.map (fun p => (p.1, subst_l xs p.2))
  | [] => rfl
  | (f, e) :: fs => by simp only [subst_l_fields, List.map_cons, subst_l_fields_eq_map xs fs]

/-- Proof tooling (not an item): stdpp's `list_to_map_fmap` with `lookup_fmap`, for the port's `list_to_map`. -/
private theorem list_to_map_map_lookup {V V' : Type} (g : V → V') (fs : List (String × V)) (f : String) :
    (list_to_map (fs.map (fun p => (p.1, g p.2))) : gmap String V') !! f =
      ((list_to_map fs : gmap String V) !! f).map g := by
  induction fs with
  | nil =>
    show (∅ : Std.ExtTreeMap String V' compare)[f]? = ((∅ : Std.ExtTreeMap String V compare)[f]?).map g
    rw [Std.ExtTreeMap.getElem?_empty, Std.ExtTreeMap.getElem?_empty]
    rfl
  | cons p fs ih =>
    show ((list_to_map (fs.map (fun p => (p.1, g p.2)))).alter p.1 (fun _ => some (g p.2)))[f]? =
      (((list_to_map fs).alter p.1 (fun _ => some p.2))[f]?).map g
    rw [Std.ExtTreeMap.getElem?_alter, Std.ExtTreeMap.getElem?_alter]
    by_cases h : compare p.1 f = Ordering.eq
    · simp only [h, ↓reduceIte, Option.map_some]
    · simp only [h, ↓reduceIte]; exact ih

/-- Proof tooling (not an item): `subst` through `StructInit` substitutes the field expressions. -/
private theorem subst_StructInit (x : var_name) (v : val) (ly : struct_layout) (fs : List (String × RefinedC.Caesium.expr)) :
    RefinedC.Caesium.subst x v (StructInit ly fs) = StructInit ly (fs.map (fun p => (p.1, RefinedC.Caesium.subst x v p.2))) := by
  simp only [StructInit, RefinedC.Caesium.subst, List.map_map, Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro idly _
  obtain ⟨f, ly'⟩ := idly
  cases f with
  | none => simp only [Option.bind_eq_bind, Option.bind_none, Option.getD_none, RefinedC.Caesium.subst]
  | some f =>
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [list_to_map_map_lookup (g := RefinedC.Caesium.subst x v)]
    generalize (list_to_map fs : gmap String RefinedC.Caesium.expr) !! f = o
    cases o <;> simp only [Option.map_none, Option.map_some, Option.getD_none, Option.getD_some, RefinedC.Caesium.subst]

/-- tactics.v:584. -/
theorem to_expr_subst (x : var_name) (v : val) (e : W.expr) :
    to_expr (subst_l [(x, v)] e) = RefinedC.Caesium.subst x v (to_expr e) := by
  induction e using expr_ind with
  | hVar y =>
    by_cases h : x = y
    · subst h; simp only [subst_l, list_find_fast, to_expr, RefinedC.Caesium.subst, decide_true, ↓reduceIte]
    · simp only [subst_l, list_find_fast, to_expr, RefinedC.Caesium.subst, h, decide_eq_true_eq, ↓reduceIte]
  | hLoc l => simp only [subst_l, to_expr, RefinedC.Caesium.subst]
  | hVal v' => simp only [subst_l, to_expr, RefinedC.Caesium.subst]
  | hUnOp op ot e ih => simp only [subst_l, to_expr, RefinedC.Caesium.subst, ih]
  | hBinOp op ot1 ot2 e1 e2 ih1 ih2 => simp only [subst_l, to_expr, RefinedC.Caesium.subst, ih1, ih2]
  | hCopyAllocId ot1 e1 e2 ih1 ih2 => simp only [subst_l, to_expr, RefinedC.Caesium.subst, ih1, ih2]
  | hDeref o ot mc e ih => simp only [subst_l, to_expr, RefinedC.Caesium.subst, ih]
  | hCAS ot e1 e2 e3 ih1 ih2 ih3 => simp only [subst_l, to_expr, RefinedC.Caesium.subst, ih1, ih2, ih3]
  | hCall f args ihf ihargs =>
    simp only [subst_l, subst_l_list_eq_map, to_expr, to_expr_list_eq_map, RefinedC.Caesium.subst, ihf, List.map_map, Function.comp_def]
    congr 1
    exact List.map_congr_left ihargs
  | hConcat es ih =>
    simp only [subst_l, subst_l_list_eq_map, to_expr, to_expr_list_eq_map, RefinedC.Caesium.subst, List.map_map, Function.comp_def]
    congr 1
    exact List.map_congr_left ih
  | hIfE ot e1 e2 e3 ih1 ih2 ih3 => simp only [subst_l, to_expr, RefinedC.Caesium.subst, ih1, ih2, ih3]
  | hAlloc ly e ih => simp only [subst_l, to_expr, RefinedC.Caesium.subst, ih]
  | hSkipE e ih => simp only [subst_l, to_expr, RefinedC.Caesium.subst, ih]
  | hStuckE => simp only [subst_l, to_expr, RefinedC.Caesium.subst]
  | hLogicalAnd ot1 ot2 rit e1 e2 ih1 ih2 => simp only [subst_l, to_expr, LogicalAnd, RefinedC.Caesium.subst, ih1, ih2]
  | hLogicalOr ot1 ot2 rit e1 e2 ih1 ih2 => simp only [subst_l, to_expr, LogicalOr, RefinedC.Caesium.subst, ih1, ih2]
  | hUse o ot mc e ih => simp only [subst_l, to_expr, Use, RefinedC.Caesium.subst, ih]
  | hAddrOf e ih => simp only [subst_l, to_expr, AddrOf, ih]
  | hLValue e ih => simp only [subst_l, to_expr, LValue, ih]
  | hGetMember e s m ih => simp only [subst_l, to_expr, GetMember, RefinedC.Caesium.subst, ih]
  | hGetMemberUnion e ul m ih => simp only [subst_l, to_expr, GetMemberUnion, ih]
  | hOffsetOf s m =>
    simp only [subst_l, to_expr, OffsetOf]
    generalize (offset_of s.sl_members m >>= fun m => val_of_Z (m : Int) size_t none) = o
    cases o <;> simp only [Option.map_eq_map, Option.map_none, Option.map_some, Option.getD_none, Option.getD_some,
      RefinedC.Caesium.subst]
  | hOffsetOfUnion ul m => simp only [subst_l, to_expr, OffsetOfUnion, RefinedC.Caesium.subst]
  | hAnnotExpr n A a e ih =>
    simp only [subst_l, to_expr, AnnotExpr]
    induction n with
    | zero => exact ih
    | succ n ihn => simp only [Nat.repeat, RefinedC.Caesium.subst, ihn]
  | hLocInfoE a e ih => simp only [subst_l, to_expr, LocInfo, ih]
  | hStructInit ly fs ih =>
    simp only [subst_l, subst_l_fields_eq_map, to_expr, to_expr_fields_eq_map, subst_StructInit, List.map_map, Function.comp_def]
    congr 1
    apply List.map_congr_left
    intro p hp
    rw [ih p.2 (List.mem_map_of_mem hp)]
  | hMacroE m es wf ih =>
    simp only [subst_l, subst_l_list_eq_map, to_expr, to_expr_list_eq_map, MacroE, wf.macro_wf_subst, List.map_map, Function.comp_def]
    congr 1
    exact List.map_congr_left ih
  | hExpr e => simp only [subst_l, to_expr]; rfl

/-- tactics.v:627. -/
theorem Forall_eq_fmap {A B : Type} (xs : List A) (f1 f2 : A → B) :
    (∀ x ∈ xs, f1 x = f2 x) → xs.map f1 = xs.map f2 := by
  intro h
  induction xs with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map, h x (List.mem_cons_self), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

/-- tactics.v:631. -/
theorem fmap_snd_prod_map {A B C : Type} (l : List (A × B)) (f1 f2 : B → C) :
    (l.map Prod.snd).map f1 = (l.map Prod.snd).map f2 → l.map (Prod.map id f1) = l.map (Prod.map id f2) := by
  induction l with
  | nil => intro; rfl
  | cons p l ih =>
    rcases p with ⟨a, b⟩
    intro h
    simp only [List.map, Prod.map] at h ⊢
    obtain ⟨h1, h2⟩ := List.cons.inj h
    rw [h1, ih h2]

/-- Proof tooling (not an item): `subst_l []` is the identity (upstream's first inline induction in
`to_expr_subst_l`). -/
private theorem subst_l_nil (e : W.expr) : subst_l [] e = e := by
  induction e using expr_ind with
  | hVar y => simp only [subst_l, list_find_fast]
  | hLoc l => simp only [subst_l]
  | hVal v => simp only [subst_l]
  | hUnOp op ot e ih => simp only [subst_l, ih]
  | hBinOp op ot1 ot2 e1 e2 ih1 ih2 => simp only [subst_l, ih1, ih2]
  | hCopyAllocId ot1 e1 e2 ih1 ih2 => simp only [subst_l, ih1, ih2]
  | hDeref o ot mc e ih => simp only [subst_l, ih]
  | hCAS ot e1 e2 e3 ih1 ih2 ih3 => simp only [subst_l, ih1, ih2, ih3]
  | hCall f args ihf ihargs => simp only [subst_l, subst_l_list_eq_map, ihf]; congr 1; exact (List.map_congr_left ihargs).trans (List.map_id' _)
  | hConcat es ih => simp only [subst_l, subst_l_list_eq_map]; congr 1; exact (List.map_congr_left ih).trans (List.map_id' _)
  | hIfE ot e1 e2 e3 ih1 ih2 ih3 => simp only [subst_l, ih1, ih2, ih3]
  | hAlloc ly e ih => simp only [subst_l, ih]
  | hSkipE e ih => simp only [subst_l, ih]
  | hStuckE => simp only [subst_l]
  | hLogicalAnd ot1 ot2 rit e1 e2 ih1 ih2 => simp only [subst_l, ih1, ih2]
  | hLogicalOr ot1 ot2 rit e1 e2 ih1 ih2 => simp only [subst_l, ih1, ih2]
  | hUse o ot mc e ih => simp only [subst_l, ih]
  | hAddrOf e ih => simp only [subst_l, ih]
  | hLValue e ih => simp only [subst_l, ih]
  | hGetMember e s m ih => simp only [subst_l, ih]
  | hGetMemberUnion e ul m ih => simp only [subst_l, ih]
  | hOffsetOf s m => simp only [subst_l]
  | hOffsetOfUnion ul m => simp only [subst_l]
  | hAnnotExpr n A a e ih => simp only [subst_l, ih]
  | hLocInfoE a e ih => simp only [subst_l, ih]
  | hStructInit ly fs ih =>
    simp only [subst_l, subst_l_fields_eq_map]
    congr 1
    exact (List.map_congr_left (fun p hp => by rw [ih p.2 (List.mem_map_of_mem hp)])).trans (List.map_id' _)
  | hMacroE m es wf ih => simp only [subst_l, subst_l_list_eq_map]; congr 1; exact (List.map_congr_left ih).trans (List.map_id' _)
  | hExpr e => simp only [subst_l]; rfl

/-- Proof tooling (not an item): `subst_l` of a cons is the two substitutions in sequence (upstream's second inline
induction in `to_expr_subst_l`). -/
private theorem subst_l_cons (x : var_name) (v : val) (xs : List (var_name × val)) (e : W.expr) :
    subst_l ((x, v) :: xs) e = subst_l xs (subst_l [(x, v)] e) := by
  induction e using expr_ind with
  | hVar y =>
    by_cases h : x = y
    · subst h; simp only [subst_l, list_find_fast, ↓reduceIte]
    · simp only [subst_l, list_find_fast, h, ↓reduceIte]
  | hLoc l => simp only [subst_l]
  | hVal v => simp only [subst_l]
  | hUnOp op ot e ih => simp only [subst_l, ih]
  | hBinOp op ot1 ot2 e1 e2 ih1 ih2 => simp only [subst_l, ih1, ih2]
  | hCopyAllocId ot1 e1 e2 ih1 ih2 => simp only [subst_l, ih1, ih2]
  | hDeref o ot mc e ih => simp only [subst_l, ih]
  | hCAS ot e1 e2 e3 ih1 ih2 ih3 => simp only [subst_l, ih1, ih2, ih3]
  | hCall f args ihf ihargs =>
    simp only [subst_l, subst_l_list_eq_map, ihf, List.map_map, Function.comp_def]; congr 1; exact List.map_congr_left ihargs
  | hConcat es ih => simp only [subst_l, subst_l_list_eq_map, List.map_map, Function.comp_def]; congr 1; exact List.map_congr_left ih
  | hIfE ot e1 e2 e3 ih1 ih2 ih3 => simp only [subst_l, ih1, ih2, ih3]
  | hAlloc ly e ih => simp only [subst_l, ih]
  | hSkipE e ih => simp only [subst_l, ih]
  | hStuckE => simp only [subst_l]
  | hLogicalAnd ot1 ot2 rit e1 e2 ih1 ih2 => simp only [subst_l, ih1, ih2]
  | hLogicalOr ot1 ot2 rit e1 e2 ih1 ih2 => simp only [subst_l, ih1, ih2]
  | hUse o ot mc e ih => simp only [subst_l, ih]
  | hAddrOf e ih => simp only [subst_l, ih]
  | hLValue e ih => simp only [subst_l, ih]
  | hGetMember e s m ih => simp only [subst_l, ih]
  | hGetMemberUnion e ul m ih => simp only [subst_l, ih]
  | hOffsetOf s m => simp only [subst_l]
  | hOffsetOfUnion ul m => simp only [subst_l]
  | hAnnotExpr n A a e ih => simp only [subst_l, ih]
  | hLocInfoE a e ih => simp only [subst_l, ih]
  | hStructInit ly fs ih =>
    simp only [subst_l, subst_l_fields_eq_map, List.map_map, Function.comp_def]
    congr 1
    exact List.map_congr_left (fun p hp => by rw [ih p.2 (List.mem_map_of_mem hp)])
  | hMacroE m es wf ih => simp only [subst_l, subst_l_list_eq_map, List.map_map, Function.comp_def]; congr 1; exact List.map_congr_left ih
  | hExpr e => simp only [subst_l]; rfl

/-- tactics.v:636. -/
theorem to_expr_subst_l (xs : List (var_name × val)) (e : W.expr) :
    to_expr (subst_l xs e) = RefinedC.Caesium.subst_l xs (to_expr e) := by
  induction xs generalizing e with
  | nil => rw [subst_l_nil]; rfl
  | cons xv xs ih =>
    obtain ⟨x, v⟩ := xv
    rw [subst_l_cons, ih, to_expr_subst]
    rfl

mutual
/-- tactics.v:650 (structural through `subst_stmt_list`, as `to_stmt`). -/
def subst_stmt (xs : List (var_name × val)) (s : W.stmt) : W.stmt :=
  match s with
  | .Goto b => .Goto b
  | .Return e => .Return (subst_l xs e)
  | .IfS ot join e s1 s2 => .IfS ot join (subst_l xs e) (subst_stmt xs s1) (subst_stmt xs s2)
  | .Switch it e m' bs d => .Switch it (subst_l xs e) m' (subst_stmt_list xs bs) (subst_stmt xs d)
  | .Assign o ot e1 e2 s => .Assign o ot (subst_l xs e1) (subst_l xs e2) (subst_stmt xs s)
  | .Free ly e s => .Free ly (subst_l xs e) (subst_stmt xs s)
  | .SkipS s => .SkipS (subst_stmt xs s)
  | .StuckS => .StuckS
  | .ExprS e s => .ExprS (subst_l xs e) (subst_stmt xs s)
  | .Assert ot e s => .Assert ot (subst_l xs e) (subst_stmt xs s)
  | .AnnotStmt n a s => .AnnotStmt n a (subst_stmt xs s)
  | .LocInfoS a s => .LocInfoS a (subst_stmt xs s)
  | .Stmt s => .Stmt (RefinedC.Caesium.subst_stmt xs s)
termination_by structural s
def subst_stmt_list (xs : List (var_name × val)) (bs : List W.stmt) : List W.stmt :=
  match bs with
  | [] => []
  | s :: bs => subst_stmt xs s :: subst_stmt_list xs bs
termination_by structural bs
end

theorem subst_stmt_list_eq_map (xs : List (var_name × val)) :
    ∀ bs : List W.stmt, subst_stmt_list xs bs = bs.map (subst_stmt xs)
  | [] => rfl
  | s :: bs => by simp only [subst_stmt_list, List.map_cons, subst_stmt_list_eq_map xs bs]

/-- tactics.v:667. -/
theorem to_stmt_subst (xs : List (var_name × val)) (s : W.stmt) :
    to_stmt (subst_stmt xs s) = RefinedC.Caesium.subst_stmt xs (to_stmt s) := by
  induction s using stmt_ind with
  | hGoto b => simp only [subst_stmt, to_stmt, RefinedC.Caesium.subst_stmt]
  | hReturn e => simp only [subst_stmt, to_stmt, RefinedC.Caesium.subst_stmt, to_expr_subst_l]
  | hIfS ot join e s1 ih1 s2 ih2 => simp only [subst_stmt, to_stmt, RefinedC.Caesium.subst_stmt, to_expr_subst_l, ih1, ih2]
  | hSwitch it e m bs d ihd ihbs =>
    simp only [subst_stmt, subst_stmt_list_eq_map, to_stmt, to_stmt_list_eq_map, RefinedC.Caesium.subst_stmt, to_expr_subst_l, ihd, List.map_map, Function.comp_def]
    congr 1
    exact List.map_congr_left ihbs
  | hAssign o ot e1 e2 s ih => simp only [subst_stmt, to_stmt, RefinedC.Caesium.subst_stmt, to_expr_subst_l, ih]
  | hFree ly e s ih => simp only [subst_stmt, to_stmt, RefinedC.Caesium.subst_stmt, to_expr_subst_l, ih]
  | hSkipS s ih => simp only [subst_stmt, to_stmt, RefinedC.Caesium.subst_stmt, ih]
  | hStuckS => simp only [subst_stmt, to_stmt, RefinedC.Caesium.subst_stmt]
  | hExprS e s ih => simp only [subst_stmt, to_stmt, RefinedC.Caesium.subst_stmt, to_expr_subst_l, ih]
  | hAssert ot e s ih => simp only [subst_stmt, to_stmt, Assert, RefinedC.Caesium.subst_stmt, to_expr_subst_l, ih]
  | hAnnotStmt n A a s ih =>
    simp only [subst_stmt, to_stmt, AnnotStmt]
    induction n with
    | zero => exact ih
    | succ n ihn => simp only [Nat.repeat, RefinedC.Caesium.subst_stmt, ihn]
  | hLocInfoS a s ih => simp only [subst_stmt, to_stmt, LocInfo, ih]
  | hStmt s => simp only [subst_stmt, to_stmt]

end W
end RefinedC.Iris
