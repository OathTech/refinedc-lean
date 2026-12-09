/-
frontend/CaesiumHarness/SyntaxMap.lean — THE MAP from the port's AST (`RefinedCFrontend.CoqAst`, `coq_ast.ml` transcribed) into the
Caesium's syntax type (`RefinedC.Caesium.expr`/`stmt`/`function`): for each construct `coq_pp.ml` prints, THE TERM THE PRINTED TEXT
DENOTES under `notation.v` (`RefinedC/Caesium/notation.lean`), with Caesium's names — the specification is
`frontend/SYNTAX-MAP.md`, followed table by table here (the comments name its rows). OURS:
no Coq counterpart; nothing of Caesium is edited. The map is TOTAL on what it accepts and FAILS CLOSED on everything
else: a construct it cannot carry (an unknown macro, a struct whose layout obligations do not hold, a malformed printed
number, an unbound global) is an `Except` error naming the construct — a finding, never a default.
-/
import RefinedC.Caesium
import RefinedC.Caesium.Exec
import RefinedCFrontend.CoqAst
set_option autoImplicit false

/-! Termination interface: FOLLOWED the structural-equation discipline of
cerberus-sl spike/T4-coverage@1855b82d,
CerberusIris/CerberusIris/Recon/Lower.lean, convert_lowerEx/convert_lowerSt.
Those theorems concern a different IR and are not imported. Here the existing
mapper is made total by exposing located constructors and list-membership
bounds; no mapping arm or refusal policy changes. -/
namespace CaesiumHarness
open RefinedC.Caesium
open RefinedCFrontend

/-- The map's failure: a finding naming the construct. -/
abbrev MapM := Except String

/-! ## Counterparts (SYNTAX-MAP.md "Counterparts") -/

/-- `int_type` ↦ `int_type.lean`'s names (`i8 … u64`, `size_t`/`ssize_t`, `intptr_t`/`uintptr_t`, `ptrdiff_t`). -/
def mapIntType : CoqAst.IntType → int_type
  | .itSize_t s => if s then ssize_t else size_t
  | .itIntptr_t s => if s then intptr_t else uintptr_t
  | .itPtrdiff_t => ptrdiff_t
  | .itI8 s => if s then i8 else u8
  | .itI16 s => if s then i16 else u16
  | .itI32 s => if s then i32 else u32
  | .itI64 s => if s then i64 else u64

/-- The struct and union layouts of a source: the `Program Definition struct_<s>`/`union_<s>` the generated file prints
from `struct_decl` (`pp_struct_def`), resolved by name. -/
structure StructTable where
  structs : List (String × struct_layout) := []
  unions : List (String × union_layout) := []

def StructTable.struct? (t : StructTable) (s : String) : MapM struct_layout :=
  match t.structs.lookup s with
  | some sl => pure sl
  | none => throw s!"struct_{s}: no struct of that name (an unresolved struct layout)"

def StructTable.union? (t : StructTable) (s : String) : MapM union_layout :=
  match t.unions.lookup s with
  | some ul => pure ul
  | none => throw s!"union_{s}: no union of that name (an unresolved union layout)"

/-- `layout` ↦ `void_layout` / `bool_layout` / `void*` / `it_layout it` / `layout_of struct_s` / `ul_layout union_s` /
`mk_array_layout ly n` (`n` the printed decimal). -/
def mapLayout (t : StructTable) : CoqAst.Layout → MapM layout
  | .lVoid => pure void_layout
  | .lBool => pure bool_layout
  | .lPtr => pure void*
  | .lInt it => pure (it_layout (mapIntType it))
  | .lStruct s false => do pure (layout_of (← t.struct? s))
  | .lStruct s true => do pure (ul_layout (← t.union? s))
  | .lArray l n => do
    match n.toNat? with
    | some n => pure (mk_array_layout (← mapLayout t l) n)
    | none => throw s!"mk_array_layout: the printed array size `{n}` is not a decimal"

/-- `op_type` ↦ `BoolOp` / `IntOp it` / `PtrOp` (the pointee layout dropped, as the printer drops it) /
`StructOp struct_s [ots]` / `UntypedOp ly`. -/
def mapOpType (t : StructTable) : CoqAst.OpType → MapM op_type
  | .opBool => pure RefinedC.Caesium.BoolOp
  | .opInt it => pure (RefinedC.Caesium.IntOp (mapIntType it))
  | .opPtr _ => pure RefinedC.Caesium.PtrOp
  | .opStruct s os => do pure (RefinedC.Caesium.StructOp (← t.struct? s) (← os.mapM (mapOpType t)))
  | .opUntyped ly => do pure (RefinedC.Caesium.UntypedOp (← mapLayout t ly))

def mapUnOp (t : StructTable) : CoqAst.UnOp → MapM un_op
  | .notBoolOp => pure RefinedC.Caesium.NotBoolOp
  | .notIntOp => pure RefinedC.Caesium.NotIntOp
  | .negOp => pure RefinedC.Caesium.NegOp
  | .castOp ot => do pure (RefinedC.Caesium.CastOp (← mapOpType t ot))

/-- The Coq names of the integer types the printer prints (`pp_int_type`). -/
def intTypeOfName : String → Option int_type
  | "i8" => some i8 | "u8" => some u8 | "i16" => some i16 | "u16" => some u16
  | "i32" => some i32 | "u32" => some u32 | "i64" => some i64 | "u64" => some u64
  | "size_t" => some size_t | "ssize_t" => some ssize_t
  | "intptr_t" => some intptr_t | "uintptr_t" => some uintptr_t | "ptrdiff_t" => some ptrdiff_t
  | _ => none

/-- The printed forms of `integer_constant_to_string`: a decimal, `(max_int it)`, `(min_int it)` (Caesium's `max_int`/
`min_int` of the named type). -/
def intConstOfString (s : String) : MapM Int :=
  match s.toInt? with
  | some n => pure n
  | none =>
    let inner := if s.startsWith "(" && s.endsWith ")" then String.ofList ((s.toList.drop 1).dropLast) else s
    match inner.splitOn " " with
    | ["max_int", it] => match intTypeOfName it with
      | some it => pure (max_int it)
      | none => throw s!"i2v: `{s}` names no int_type"
    | ["min_int", it] => match intTypeOfName it with
      | some it => pure (min_int it)
      | none => throw s!"i2v: `{s}` names no int_type"
    | _ => throw s!"i2v: the printed integer `{s}` is neither a decimal nor `(max_int it)`/`(min_int it)`"

/-- `value` ↦ `NULL`, `VOID`, `i2v s it` (`s` as printed: a decimal, `(max_int it)`, `(min_int it)`),
`i2v (ly).(ly_size) size_t`. -/
def mapValue (t : StructTable) : CoqAst.Value → MapM val
  | .null => pure NULL
  | .void => pure VOID
  | .int s it => do pure (i2v (← intConstOfString s) (mapIntType it))
  | .sizeOf ly => do pure (i2v ((← mapLayout t ly).ly_size : Int) size_t)

/-! ## Structs: `pp_struct_def` (`coq_pp.ml`; `CoqPp.ppMembers`) — the printed `sl_members`/`ul_members` with the
padding entries `(None, Layout pad 0)` the printer inserts from `field_data`'s `(align, size)`, then the
`Program Definition`'s obligations (`solve_struct_obligations`) decided here: a struct whose obligations fail is a
finding (Coq would fail to elaborate the generated file). -/

/-- The printed `sl_members` of a struct (the padding computation of `ppMembers` with `isStruct = true`). -/
def structMembers (t : StructTable) (members : List (String × CoqAst.FieldData)) : MapM field_list := do
  let mut nbBytes := 0
  let mut out : field_list := []
  for (id, (_, (align, size), ly)) in members do
    if align == 0 then throw s!"struct member {id}: alignment 0 (the printer's Division_by_zero)"
    if nbBytes % align != 0 then
      let pad := align - nbBytes % align
      out := out ++ [(none, Layout pad 0)]
      nbBytes := nbBytes + pad
    out := out ++ [(some id, ← mapLayout t ly)]
    nbBytes := nbBytes + size
  let maxAlign := members.foldl (fun acc (_, (_, (align, _), _)) => max acc align) 1
  let r := nbBytes % maxAlign
  if r != 0 then out := out ++ [(none, Layout (maxAlign - r) 0)]
  pure out

/-- `struct_layout`'s obligations, decided. -/
def mkStructLayout (name : String) (members : field_list) : MapM struct_layout :=
  if h1 : decide (NoDup (field_names members)) = true then
    if h2 : (sum_list (List.map ly_size members.*2) : Int) < max_int size_t + 1 then
      if h3 : check_fields_aligned members 0 = true then
        pure { sl_members := members, sl_nodup := h1, sl_size := h2, sl_fields_aligned := h3 }
      else throw s!"struct_{name}: the obligation sl_fields_aligned fails"
    else throw s!"struct_{name}: the obligation sl_size fails"
  else throw s!"struct_{name}: the obligation sl_nodup fails"

/-- `union_layout`'s obligations, decided. -/
def mkUnionLayout (name : String) (members : List (var_name × layout)) : MapM union_layout :=
  if h1 : decide (NoDup members.*1) = true then
    if h2 : (max_list (List.map ly_size members.*2) : Int) < max_int size_t + 1 then
      pure { ul_members := members, ul_nodup := h1, ul_size := h2 }
    else throw s!"union_{name}: the obligation ul_size fails"
  else throw s!"union_{name}: the obligation ul_nodup fails"

/-- The struct table of a source: every `struct_decl` resolved, in dependency order (a member's struct layout before the
struct's; `sort_structs` in the printer), by passes; a cycle or a missing dependency is a finding. -/
def buildStructTable (structs : List (String × CoqAst.StructDecl)) : MapM StructTable := do
  let mut t : StructTable := {}
  let mut pending := structs
  let mut progress := true
  while progress && !pending.isEmpty do
    progress := false
    let mut rest := []
    for (id, decl) in pending do
      let ready : Bool := decl.deps.all fun d => (t.structs.lookup d).isSome || (t.unions.lookup d).isSome
      if ready then
        if decl.isUnion then
          let members ← decl.members.mapM fun (fid, (_, _, ly)) => do pure (fid, ← mapLayout t ly)
          t := { t with unions := t.unions ++ [(id, ← mkUnionLayout id members)] }
        else
          t := { t with structs := t.structs ++ [(id, ← mkStructLayout id (← structMembers t decl.members))] }
        progress := true
      else rest := rest ++ [(id, decl)]
    pending := rest
  if !pending.isEmpty then
    throw s!"struct layouts unresolved (a cycle or a missing dependency): {pending.map (·.1)}"
  pure t

/-! ## Expressions (SYNTAX-MAP.md "Expressions"): `Location.located` wrappers print as `LocInfoE loc e`, which is `e`. -/

/-- The environment of a generated file's section variables: `global_x : loc` for every global the function's header
binds (a function's address, or a global variable's block). -/
abbrev Globals := String → Option loc

/-- The printed `coq_expr` of an `AnnotExpr` (typing-side data, erased by `AnnotExpr`'s definition; kept as a string). -/
def annotString : RefinedCFrontend.RcAnnot.CoqExpr → String
  | .ident x => x
  | .all _ => "{…}"

def mapExpr (t : StructTable) (g : Globals) (e : CoqAst.Expr) : MapM expr := do
  let ot := mapOpType t
  match e with
  | .mk (.var none _) _ => pure (Var "_")
  | .mk (.var (some x) false) _ => pure (Var x)
  | .mk (.var (some x) true) _ =>
    match g x with
    | some l => pure (Val (val_of_loc l))
    | none => throw s!"global_{x}: not bound by the harness (an unbound section variable)"
  | .mk (.val v) _ => do pure (Val (← mapValue t v))
  | .mk (.unOp op ty e1) _ => do pure (UnOp (← mapUnOp t op) (← ot ty) (← (mapExpr t g) e1))
  | .mk (.binOp op ty1 ty2 e1 e2) _ =>
    match ty1, ty2, op with
    | _, _, .commaOp => do pure (BinOp RefinedC.Caesium.Comma (← ot ty1) (← ot ty2) (← (mapExpr t g) e1) (← (mapExpr t g) e2))
    -- `(e1) at_offset{ly, RefinedC.Caesium.PtrOp, ot2} (e2)` = `BinOp (RefinedC.Caesium.PtrOffsetOp ly) ot2 RefinedC.Caesium.PtrOp e2 e1` (the notation swaps)
    | .opPtr l, .opInt _, .addOp => do
      pure (BinOp (RefinedC.Caesium.PtrOffsetOp (← mapLayout t l)) (← ot ty2) RefinedC.Caesium.PtrOp (← (mapExpr t g) e2) (← (mapExpr t g) e1))
    | .opPtr l, .opInt _, .subOp => do
      pure (BinOp (RefinedC.Caesium.PtrNegOffsetOp (← mapLayout t l)) (← ot ty2) RefinedC.Caesium.PtrOp (← (mapExpr t g) e2) (← (mapExpr t g) e1))
    -- `(e1) sub_ptr{l1, RefinedC.Caesium.PtrOp, RefinedC.Caesium.PtrOp} (e2)` = `BinOp (RefinedC.Caesium.PtrDiffOp l1) RefinedC.Caesium.PtrOp RefinedC.Caesium.PtrOp e1 e2`
    | .opPtr l1, .opPtr _, .subOp => do
      pure (BinOp (RefinedC.Caesium.PtrDiffOp (← mapLayout t l1)) RefinedC.Caesium.PtrOp RefinedC.Caesium.PtrOp (← (mapExpr t g) e1) (← (mapExpr t g) e2))
    -- the printer inserts the cast to `PtrOp` on the integer side and compares at `{PtrOp, PtrOp, i32}`
    | .opInt _, .opPtr _, .eqOp | .opInt _, .opPtr _, .neOp => do
      let c := UnOp (RefinedC.Caesium.CastOp RefinedC.Caesium.PtrOp) (← ot ty1) (← (mapExpr t g) e1)
      let rop := if op == .eqOp then RefinedC.Caesium.EqOp i32 else RefinedC.Caesium.NeOp i32
      pure (BinOp rop RefinedC.Caesium.PtrOp RefinedC.Caesium.PtrOp c (← (mapExpr t g) e2))
    | .opPtr _, .opInt _, .eqOp | .opPtr _, .opInt _, .neOp => do
      let c := UnOp (RefinedC.Caesium.CastOp RefinedC.Caesium.PtrOp) (← ot ty2) (← (mapExpr t g) e2)
      let rop := if op == .eqOp then RefinedC.Caesium.EqOp i32 else RefinedC.Caesium.NeOp i32
      pure (BinOp rop RefinedC.Caesium.PtrOp RefinedC.Caesium.PtrOp (← (mapExpr t g) e1) c)
    | .opPtr _, .opInt _, _ | .opInt _, .opPtr _, _ =>
      throw "Invalid use of binary operation (the printer panics on this operand-type pair; no term)"
    | _, _, _ => do
      let ot1 ← ot ty1; let ot2 ← ot ty2; let e1 ← (mapExpr t g) e1; let e2 ← (mapExpr t g) e2
      match op with
      | .eqOp => pure (BinOp (RefinedC.Caesium.EqOp i32) ot1 ot2 e1 e2)
      | .neOp => pure (BinOp (RefinedC.Caesium.NeOp i32) ot1 ot2 e1 e2)
      | .ltOp => pure (BinOp (RefinedC.Caesium.LtOp i32) ot1 ot2 e1 e2)
      | .gtOp => pure (BinOp (RefinedC.Caesium.GtOp i32) ot1 ot2 e1 e2)
      | .leOp => pure (BinOp (RefinedC.Caesium.LeOp i32) ot1 ot2 e1 e2)
      | .geOp => pure (BinOp (RefinedC.Caesium.GeOp i32) ot1 ot2 e1 e2)
      | .lazyAndOp => pure (LogicalAnd ot1 ot2 i32 e1 e2)
      | .lazyOrOp => pure (LogicalOr ot1 ot2 i32 e1 e2)
      | .addOp => pure (BinOp RefinedC.Caesium.AddOp ot1 ot2 e1 e2)
      | .subOp => pure (BinOp RefinedC.Caesium.SubOp ot1 ot2 e1 e2)
      | .mulOp => pure (BinOp RefinedC.Caesium.MulOp ot1 ot2 e1 e2)
      | .divOp => pure (BinOp RefinedC.Caesium.DivOp ot1 ot2 e1 e2)
      | .modOp => pure (BinOp RefinedC.Caesium.ModOp ot1 ot2 e1 e2)
      | .andOp => pure (BinOp RefinedC.Caesium.AndOp ot1 ot2 e1 e2)
      | .orOp => pure (BinOp RefinedC.Caesium.OrOp ot1 ot2 e1 e2)
      | .xorOp => pure (BinOp RefinedC.Caesium.XorOp ot1 ot2 e1 e2)
      | .shlOp => pure (BinOp RefinedC.Caesium.ShlOp ot1 ot2 e1 e2)
      | .shrOp => pure (BinOp RefinedC.Caesium.ShrOp ot1 ot2 e1 e2)
      | .commaOp => pure (BinOp RefinedC.Caesium.Comma ot1 ot2 e1 e2)
  -- `!{ot, RefinedC.Caesium.ScOrd} (e)` / `!{ot} (e)`: `Deref o ot true e` (generated_code.v is printed without `no_mem_cast`)
  | .mk (.deref atomic ty e1) _ => do pure (Deref (if atomic then RefinedC.Caesium.ScOrd else RefinedC.Caesium.Na1Ord) (← ot ty) true (← (mapExpr t g) e1))
  | .mk (.cas ty e1 e2 e3) _ => do pure (CAS (← ot ty) (← (mapExpr t g) e1) (← (mapExpr t g) e2) (← (mapExpr t g) e3))
  | .mk (.call f es) _ => do pure (Call (← (mapExpr t g) f) (← es.mapM (mapExpr t g)))
  | .mk (.ifE ty e1 e2 e3) _ => do pure (IfE (← ot ty) (← (mapExpr t g) e1) (← (mapExpr t g) e2) (← (mapExpr t g) e3))
  | .mk (.skipE e1) _ => do pure (SkipE (← (mapExpr t g) e1))
  | .mk (.use atomic ty e1) _ => do pure (Use (if atomic then RefinedC.Caesium.ScOrd else RefinedC.Caesium.Na1Ord) (← ot ty) true (← (mapExpr t g) e1))
  | .mk (.addrOf e1) _ => do pure (AddrOf (← (mapExpr t g) e1))
  | .mk (.lValue e1) _ => do pure (LValue (← (mapExpr t g) e1))
  | .mk (.getMember e1 s false m) _ => do pure (GetMember (← (mapExpr t g) e1) (← t.struct? s) m)
  | .mk (.getMember e1 s true m) _ => do pure (GetMemberUnion (← (mapExpr t g) e1) (← t.union? s) m)
  | .mk (.offsetOf s false m) _ => do pure (OffsetOf (← t.struct? s) m)
  | .mk (.offsetOf s true m) _ => do pure (OffsetOfUnion (← t.union? s) m)
  | .mk (.annotExpr n a e1) _ => do pure (AnnotExpr n (annotString a) (← (mapExpr t g) e1))
  | .mk (.struct s fs) _ => do
    let fs ← fs.mapM fun pair => do pure (pair.1, ← (mapExpr t g) pair.2)
    pure (StructInit (← t.struct? s) fs)
  | .mk (.macro name _ _ _) _ =>
    -- This mapper has no elaborated side module against which to check the C expansion.
    throw s!"CheckedMacroE {name}: the standalone syntax mapper cannot resolve provider-defined macros"
  | .mk (.copyAID ty e1 e2) _ => do pure (CopyAllocId (← ot ty) (← (mapExpr t g) e1) (← (mapExpr t g) e2))

termination_by sizeOf e
decreasing_by
  all_goals first
  | decreasing_tactic
  | (rename_i pair member
     have smaller := List.sizeOf_lt_of_mem member
     cases pair
     simp only [Prod.mk.sizeOf_spec] at smaller
     simp only [CoqAst.Expr.mk.sizeOf_spec, CoqAst.ExprAux.struct.sizeOf_spec]
     omega)

/-! ## Statements (SYNTAX-MAP.md "Statements"): `locinfo: loc ; s` is `s`; `SkipS` is erased by the printer. -/

def mapStmt (t : StructTable) (g : Globals) (s : CoqAst.Stmt) : MapM stmt := do
  let ot := mapOpType t
  match s with
  | .mk (.goto b) _ => pure (Goto b)
  | .mk (.return e) _ => do pure (Return (← (mapExpr t g) e))
  | .mk (.switch it e m bs d) _ => do
    let m ← m.mapM fun (k, i) =>
      match k.toInt? with
      | some k => pure (k, i)
      | none => throw s!"Switch: the printed case value `{k}` is not a decimal"
    pure (Switch (mapIntType it) (← (mapExpr t g) e) (list_to_map m) (← bs.mapM (mapStmt t g)) (← (mapStmt t g) d))
  | .mk (.assign atomic ty e1 e2 s1) _ => do
    pure (Assign (if atomic then RefinedC.Caesium.ScOrd else RefinedC.Caesium.Na1Ord) (← ot ty) (← (mapExpr t g) e1) (← (mapExpr t g) e2) (← (mapStmt t g) s1))
  | .mk (.skipS s1) _ => (mapStmt t g) s1
  | .mk (.if ty join e s1 s2) _ => do pure (IfS (← ot ty) join (← (mapExpr t g) e) (← (mapStmt t g) s1) (← (mapStmt t g) s2))
  | .mk (.assert ty e s1) _ => do pure (Assert (← ot ty) (← (mapExpr t g) e) (← (mapStmt t g) s1))
  | .mk (.exprS _ e s1) _ => do pure (ExprS (← (mapExpr t g) e) (← (mapStmt t g) s1))


/-! ## Functions (SYNTAX-MAP.md "Functions, blocks, globals") -/

def mapFunction (t : StructTable) (g : Globals) (d : CoqAst.FuncDef) : MapM function := do
  let args ← d.args.mapM fun (x, ly) => do pure (x, ← mapLayout t ly)
  let vars ← d.vars.mapM fun (x, ly) => do pure (x, ← mapLayout t ly)
  let blocks ← d.blocks.toList.mapM fun (lbl, (_, s)) => do pure (lbl, ← mapStmt t g s)
  -- the printer prints the literal `f_init := "#0"` (`CoqPp.ppFunctionDef`; `freshBlockId` starts at `#0` per function)
  pure { f_args := args, f_local_vars := vars, f_code := list_to_map blocks, f_init := "#0" }

end CaesiumHarness
