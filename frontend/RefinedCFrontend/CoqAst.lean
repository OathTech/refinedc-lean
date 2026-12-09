import RefinedCFrontend.Location
import RefinedCFrontend.RcAnnotAst
/-!
# RefinedCFrontend.CoqAst — `frontend/coq_ast.ml` (RefinedC 2e89846b), like for like

The Coq AST the translation builds and the printer prints: the same constructors in the same order. `'a located`
is `Location.Located`; the two pools `coq_locs`/`rc_locs` are globals in OCaml and live in the translation state here
(a location value is its key). `SMap` (OCaml `Map.Make(String)`) is an association list kept sorted by key
(`String.compare` is byte order; Lean's `String` order is code-point order, the same order on UTF-8).
-/

namespace RefinedCFrontend.CoqAst

open RefinedCFrontend.RcAnnot

/-- `int_type`. -/
inductive IntType where
  | itSize_t (signed : Bool)
  | itIntptr_t (signed : Bool)
  | itPtrdiff_t
  | itI8 (signed : Bool)
  | itI16 (signed : Bool)
  | itI32 (signed : Bool)
  | itI64 (signed : Bool)
  deriving BEq, Repr, Inhabited

/-- `Coq_pp.pp_int_type`'s text (also used by `integer_constant_to_string`). -/
def IntType.toStr : IntType → String
  | .itSize_t true => "ssize_t"
  | .itSize_t false => "size_t"
  | .itIntptr_t true => "intptr_t"
  | .itIntptr_t false => "uintptr_t"
  | .itPtrdiff_t => "ptrdiff_t"
  | .itI8 true => "i8"
  | .itI8 false => "u8"
  | .itI16 true => "i16"
  | .itI16 false => "u16"
  | .itI32 true => "i32"
  | .itI32 false => "u32"
  | .itI64 true => "i64"
  | .itI64 false => "u64"

/-- `layout`. -/
inductive Layout where
  | lVoid
  | lBool
  | lPtr
  | lStruct (id : String) (isUnion : Bool)
  | lInt (it : IntType)
  | lArray (l : Layout) (size : String)
  deriving BEq, Repr, Inhabited

/-- `op_type`. -/
inductive OpType where
  | opBool
  | opInt (it : IntType)
  | opPtr (l : Layout)
  | opStruct (id : String) (os : List OpType)
  | opUntyped (l : Layout)
  deriving Repr, Inhabited

/-- OCaml's structural `=` on `op_type`. -/
partial def OpType.beq : OpType → OpType → Bool
  | .opBool, .opBool => true
  | .opInt a, .opInt b => a == b
  | .opPtr a, .opPtr b => a == b
  | .opStruct a as_, .opStruct b bs =>
    a == b && as_.length == bs.length && (List.zip as_ bs).all (fun (x, y) => OpType.beq x y)
  | .opUntyped a, .opUntyped b => a == b
  | _, _ => false

instance : BEq OpType := ⟨OpType.beq⟩

/-- `un_op`. -/
inductive UnOp where
  | notBoolOp
  | notIntOp
  | negOp
  | castOp (ty : OpType)
  deriving BEq, Repr, Inhabited

/-- `bin_op`. -/
inductive BinOp where
  | addOp | subOp | mulOp | divOp | modOp | andOp | orOp | xorOp | shlOp
  | shrOp | eqOp | neOp | ltOp | gtOp | leOp | geOp | commaOp
  | lazyAndOp | lazyOrOp
  deriving BEq, Repr, Inhabited

/-- `value`. -/
inductive Value where
  | null
  | void
  | int (s : String) (it : IntType)
  | sizeOf (l : Layout)
  deriving BEq, Repr, Inhabited

mutual
/-- `expr_aux`. -/
inductive ExprAux where
  | var (x : Option String) (global : Bool)
  | val (v : Value)
  | unOp (op : UnOp) (ty : OpType) (e : Expr)
  | binOp (op : BinOp) (ty1 ty2 : OpType) (e1 e2 : Expr)
  | deref (atomic : Bool) (ty : OpType) (e : Expr)
  | cas (ty : OpType) (e1 e2 e3 : Expr)
  | call (e : Expr) (es : List Expr)
  | ifE (ty : OpType) (e1 e2 e3 : Expr)
  | skipE (e : Expr)
  | use (atomic : Bool) (ty : OpType) (e : Expr)
  | addrOf (e : Expr)
  | lValue (e : Expr)
  | getMember (e : Expr) (name : String) (fromUnion : Bool) (field : String)
  | offsetOf (name : String) (fromUnion : Bool) (field : String)
  | annotExpr (i : Nat) (ce : CoqExpr) (e : Expr)
  | struct (id : String) (fs : List (String × Expr))
  | macro (name : String) (args : List String) (es : List Expr) (e : Expr)
  | copyAID (ty : OpType) (e1 e2 : Expr)
/-- `expr = expr_aux Location.located`. -/
inductive Expr where
  | mk (elt : ExprAux) (loc : Location.T)
end

def Expr.elt : Expr → ExprAux | .mk e _ => e
def Expr.loc : Expr → Location.T | .mk _ l => l

instance : Inhabited Expr := ⟨.mk (.val .void) 0⟩

/-- `expr_annot`. -/
inductive ExprAnnot where
  | annot (s : String)
  | assert (id : Nat)
  deriving Repr, Inhabited

mutual
/-- `stmt_aux`. -/
inductive StmtAux where
  | goto (id : String)
  | «return» (e : Expr)
  | switch (it : IntType) (e : Expr) (map : List (String × Nat)) (bs : List Stmt) (def_ : Stmt)
  | assign (atomic : Bool) (ty : OpType) (e1 e2 : Expr) (s : Stmt)
  | skipS (s : Stmt)
  | «if» (ty : OpType) (join : Option String) (e : Expr) (s1 s2 : Stmt)
  | assert (ty : OpType) (e : Expr) (s : Stmt)
  | exprS (annot : Option ExprAnnot) (e : Expr) (s : Stmt)
/-- `stmt = stmt_aux Location.located`. -/
inductive Stmt where
  | mk (elt : StmtAux) (loc : Location.T)
end

def Stmt.elt : Stmt → StmtAux | .mk e _ => e
def Stmt.loc : Stmt → Location.T | .mk _ l => l

instance : Inhabited Stmt := ⟨.mk (.goto "") 0⟩

/-- `field_data = member_annot option * (int * int) * layout` (the alignment and the size). -/
abbrev FieldData := Option MemberAnnot × (Nat × Nat) × Layout

/-- Padding before a member or at the end of an aggregate, in bytes. Both
    printers and the translator's layout checks use this calculation. -/
def alignmentPadding (cursor alignment : Nat) : Nat :=
  let rem := cursor % alignment
  if rem == 0 then 0 else alignment - rem

def aggregateAlignment (members : List (String × FieldData)) : Nat :=
  members.foldl (fun acc (_, (_, (align, _), _)) => max acc align) 1

/-- `struct_decl`. -/
structure StructDecl where
  name : String
  annot : Option StructAnnot
  deps : List String
  isUnion : Bool
  members : List (String × FieldData)

/-- `block_annot`. -/
inductive BlockAnnot where
  | none
  | loop (sd : StateDescr)

/-- `hint_kind`. -/
inductive HintKind where
  | block (id : String)
  | assert (id : Nat)

/-- `hint`. -/
structure Hint where
  kind : HintKind
  annot : StateDescr

/-! ### `SMap` — OCaml's `Map.Make(String)`, as a key-sorted association list -/

/-- `'a SMap.t`: bindings sorted by key, ascending. -/
structure SMap (α : Type) where
  entries : List (String × α)

namespace SMap
variable {α β : Type}

def empty : SMap α := ⟨[]⟩

def mem (m : SMap α) (k : String) : Bool := m.entries.any (fun (k', _) => k' == k)

/-- `SMap.add`: insert in key order; an existing binding is replaced. -/
def add (m : SMap α) (k : String) (v : α) : SMap α :=
  let rec ins : List (String × α) → List (String × α)
    | [] => [(k, v)]
    | (k', v') :: rest =>
      if k == k' then (k, v) :: rest
      else if k < k' then (k, v) :: (k', v') :: rest
      else (k', v') :: ins rest
  ⟨ins m.entries⟩

/-- `SMap.iter` order: increasing keys. -/
def toList (m : SMap α) : List (String × α) := m.entries

/-- `SMap.fold f m init`: increasing keys, `f key data acc`. -/
def fold (m : SMap α) (f : String → α → β → β) (init : β) : β :=
  m.entries.foldl (fun acc (k, v) => f k v acc) init

end SMap

/-- `func_def`. -/
structure FuncDef where
  name : String
  annot : Option FunctionAnnot
  args : List (String × Layout)
  vars : List (String × Layout)
  init : String
  /-- global vars/functions used. -/
  deps : List String × List String
  blocks : SMap (BlockAnnot × Stmt)
  hints : List Hint

/-- `func_def_or_decl`. -/
inductive FuncDefOrDecl where
  | fdef (d : FuncDef)
  | fdec (a : Option FunctionAnnot)

/-- `Coq_ast.t`. -/
structure T where
  sourceFile : String
  entryPoint : Option String
  globalVars : List (String × Option GlobalAnnot)
  structs : List (String × StructDecl)
  functions : List (String × FuncDefOrDecl)
  /-- Functions defined in the unit whose bodies were not translated (`//@rc::skip_body`); each is an `fdec` above. -/
  skippedBodies : List String := []
  /-- Functions declared, and not defined, in the library's header `refinedc_builtins_specs.h` (the compiler builtins
  RefinedC gives a specification): each is an `fdec` above. The Lean printer prints no specification for one: it is
  the library's (`RefinedC/Typing/BuiltinsSpecs.lean`), declared once (frontend/LEAN-PRINTER.md, L-builtin-spec). -/
  libraryDecls : List String := []

/-- `proof_kind`. -/
def proofKind (d : FuncDef) : ProofKind :=
  match d.annot with
  | none => .normal
  | some a => a.proofKind

/-- `is_inlined`. -/
def isInlined (d : FuncDef) : Bool := (proofKind d).isInlined

/-- `get_context_items`. -/
def getContextItems : FuncDefOrDecl → List String
  | .fdef d => match d.annot with | none => [] | some a => a.context.map (·.1)
  | .fdec a => match a with | none => [] | some a => a.context.map (·.1)

end RefinedCFrontend.CoqAst
