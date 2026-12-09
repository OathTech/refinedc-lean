import RefinedCFrontend.CoqAst
import RefinedCFrontend.CommentAnnot
import RefinedCFrontend.CoqPath
import RefinedCFrontend.OCaml.Format
import RefinedCFrontend.OCaml.Escape
import CerbLocation
/-!
# RefinedCFrontend.CoqPp — `frontend/coq_pp.ml` (RefinedC 2e89846b), like for like

The printer of `generated_code.v`, `generated_spec.v` and `generated_proof_*.v`, every `Format.fprintf` format string spelled out through
`OCaml.Format`: a literal piece between two directives is one `str` (a TEXT token of its byte length, `\n` included),
`@;` and `@ ` are `brk 1 0` (`sp`), `@,` `brk 0 0`, `@[<v n>` `openVbox n`, `@[<hov n>` `openHovbox n`, `@[` `openBox 0`,
`@]` `closeBox`, `@@` the literal `@`, `%%` the literal `%`, `%s` `str`, `%S` `camlString`, `%i` `int`; `%a` is the
nested printer. The file is `Format.fprintf (formatter_of_buffer b) "%a@." pp ast` (`write`): `Format.render`.
The CLI flags `print_expr_locs`/`print_stmt_locs`/`no_mem_cast` are `Flags` (the oracle was generated at the
defaults); `Panic.panic_no_pos`/`panic` and the uncaught exceptions are the monad's error (`PpError`).
-/

namespace RefinedCFrontend.CoqPp

open RefinedCFrontend.CoqAst RefinedCFrontend.RcAnnot RefinedCFrontend.CommentAnnot RefinedCFrontend.OCaml
open RefinedCFrontend.OCaml.Format (FormatM)

/-- `print_expr_locs`, `print_stmt_locs`, `no_mem_cast`. -/
structure Flags where
  printExprLocs : Bool := true
  printStmtLocs : Bool := true
  noMemCast : Bool := false

/-- The printing context: the flags, the coq location pool (`Location.get`), the `with_uid` counter is in the state. -/
structure Ctx where
  flags : Flags
  pool : Location.Pool
  /-- `--notice TEXT` (the Lean back-end only): one comment line each, printed after the module's "Generated from"
  line (`LeanPp.ppNotices`). The Coq printer, kept byte-identical to upstream's output, prints none. -/
  notices : List String := []
  /-- The Lean back-end only: the source line of a preprocessed line (`LineMap.lookup`). The Coq printer prints the
  preprocessed line, as upstream's does. -/
  sourceLine : Int → Int := id

structure PState where
  fmt : Format.State
  renderedTypedefBodies : Nat := 0
  inlineStructFields : List (String × String) := []
  /-- `reset_nroot_counter`/`with_uid`'s counter (never printed by the code paths of this port) -/
  nroot : Int := -1
  /-- `Panic.wrn`'s log: the warnings the printer writes (`Panic.wrn None …` prints to stderr as it goes; the port's
  executable prints the log to stderr after rendering) -/
  warnings : Array String := #[]

/-- The printer's exits: `Panic.panic`/`panic_no_pos` (`exit 1`, the message), an OCaml exception nothing catches
(`assert false` with its site, `Not_found`, `Division_by_zero`: Cmdliner's internal error, exit 125, the
`Printexc.to_string` text), or a Lean-only arm the OCaml's matches exclude (an internal error of the port). -/
inductive PpError where
  | panic (msg : String)
  | uncaught (exn : String)
  | unreachable (site : String)

def PpError.exitCode : PpError → UInt32
  | .panic _ => 1
  | .uncaught _ | .unreachable _ => 125

def PpError.render : PpError → String
  | .panic msg => msg
  | .uncaught exn => s!"refinedc-frontend: internal error, uncaught exception:\n          {exn}"
  | .unreachable site =>
    s!"refinedc-frontend: internal error: the arm {site} is unreachable by the OCaml's types or guards"

/-- The printing monad: the exception INSIDE the state, so that the state — the warnings `Panic.wrn` wrote before an
exit — survives a `panic` (upstream's `Panic.wrn` prints to stderr as it goes; the executable prints the log before the
error it then dies on). -/
abbrev PP := ReaderT Ctx (ExceptT PpError (StateM PState))

/-- Lift a `Format` action. -/
def lift {α : Type} (m : FormatM α) : PP α := fun _ st =>
  let (a, fmt) := m.run st.fmt
  (.ok a, { st with fmt })

def str (s : String) : PP Unit := lift (Format.str s)
def sp : PP Unit := lift Format.sp
def brk (w o : Int) : PP Unit := lift (Format.brk w o)
def openVbox (n : Int) : PP Unit := lift (Format.openVbox n)
def openHovbox (n : Int) : PP Unit := lift (Format.openHovbox n)
def openBox (n : Int) : PP Unit := lift (Format.openBox n)
def closeBox : PP Unit := lift Format.closeBox
def int (i : Int) : PP Unit := lift (Format.int i)
def camlS (s : String) : PP Unit := str (camlString s)
def panicNoPos {α : Type} (msg : String) : PP α := throw (.panic msg)
/-- An OCaml `assert false` of `coq_pp.ml` at `line:col`. -/
def assertFalse {α : Type} (line col : Nat) : PP α := throw (.uncaught (assertFailure "frontend/coq_pp.ml" line col))
def uncaught {α : Type} (exn : String) : PP α := throw (.uncaught exn)
def unreachable {α : Type} (site : String) : PP α := throw (.unreachable site)

def resetNrootCounter : PP Unit := modify fun st => { st with nroot := -1 }
/-- `Panic.wrn None msg`: no location prefix. -/
def wrn (msg : String) : PP Unit := modify fun st => { st with warnings := st.warnings.push msg }

/-- `List.remove_assoc`: the FIRST binding of the key removed. -/
def removeAssoc {α β : Type} [BEq α] (k : α) : List (α × β) → List (α × β)
  | [] => []
  | (k', v) :: rest => if k' == k then rest else (k', v) :: removeAssoc k rest

/-- `pp_as_tuple`. -/
def ppAsTuple {α : Type} (pp : α → PP Unit) : List α → PP Unit
  | [] => str "()"
  | [x] => pp x
  | x :: xs => do
    str "("; pp x
    for y in xs do str ", "; pp y
    str ")"

/-- `pp_encoded_patt_name`. -/
def ppEncodedPattName (used : Bool) : List String → PP Unit
  | [] => str (if used then "unit__" else "_")
  | [x] => str x
  | _ => str "patt__"

/-- `pp_as_binders`. -/
def ppAsBinders {α β : Type} (ppa : α → PP Unit) (ppb : β → PP Unit) : List (α × β) → PP Unit
  | [] => pure ()
  | (name, ty) :: xs => do
    str " ("; ppa name; str " : "; ppb ty; str ") "
    ppAsBinders ppa ppb xs

/-- `pp_projection n i`. -/
partial def ppProjection (n : Nat) (i : Nat) : PP Unit :=
  if n == 1 then pure ()
  else if i == n - 1 then str ".2"
  else do str ".1"; ppProjection (n - 1) i

/-- `pp_encoded_patt_bindings`. -/
def ppEncodedPattBindings (xs : List String) : PP Unit := do
  let nb := xs.length
  if nb ≤ 1 then pure ()
  else
    let mut i := 0
    for x in xs do
      str "let "; str x; str " := patt__"; ppProjection nb i; str " in"; sp
      i := i + 1

/-- `pp_sep`. -/
def ppSep {α : Type} (sep : String) (pp : α → PP Unit) : List α → PP Unit
  | [] => pure ()
  | x :: xs => do
    pp x
    for y in xs do str sep; pp y

/-- `pp_as_prod`. -/
def ppAsProd {α : Type} (pp : α → PP Unit) : List α → PP Unit
  | [] => str "()"
  | xs => ppSep " * " pp xs

/-- `pp_id_args`. -/
def ppIdArgs (needParen : Bool) (id : String) (xs : List String) : PP Unit := do
  if !xs.isEmpty && needParen then str "("
  str id
  for x in xs do str " "; str x
  if !xs.isEmpty && needParen then str ")"

/-- `pp_simple_coq_expr`. -/
def ppSimpleCoqExpr (wrap : Bool) : CoqExpr → PP Unit
  | .ident x => str x
  | .all [.plain s] => if wrap then do str "("; str s; str ")" else str s
  | _ => panicNoPos "Antiquotation forbidden here."

/-- `pp_int_type`. -/
def ppIntType (it : IntType) : PP Unit := str it.toStr

/-- `pp_layout`. -/
partial def ppLayout (wrap : Bool) : Layout → PP Unit
  | .lVoid => str "void_layout"
  | .lBool => str "bool_layout"
  | .lPtr => str "void*"
  | l => if wrap then do str "("; ppLayout false l; str ")" else
    match l with
    | .lStruct id false => do str "layout_of struct_"; str id
    | .lStruct id true => do str "ul_layout union_"; str id
    | .lInt i => do str "it_layout "; ppIntType i
    | .lArray l n => do str "mk_array_layout "; ppLayout true l; str " "; str n
    | _ => unreachable "pp_layout (a layout the arms above cover)"

/-- `pp_op_type`. -/
partial def ppOpType : OpType → PP Unit
  | .opBool => str "BoolOp"
  | .opInt i => do str "IntOp "; ppIntType i
  | .opPtr _ => str "PtrOp"
  | .opStruct id os => do str "StructOp struct_"; str id; str " ([ "; ppSep " ; " ppOpType os; str " ])"
  | .opUntyped ly => do str "UntypedOp ("; ppLayout false ly; str ")"

/-- `pp_un_op`. -/
def ppUnOp : UnOp → PP Unit
  | .notBoolOp => str "NotBoolOp"
  | .notIntOp => str "NotIntOp"
  | .negOp => str "NegOp"
  | .castOp ty => do str "(CastOp $ "; ppOpType ty; str ")"

/-- `pp_bin_op`'s table (the one place; it prints into the file and into the `Invalid use of binary operation`
message). -/
def binOpString : BinOp → String
  | .addOp => "+" | .subOp => "-" | .mulOp => "×" | .divOp => "/" | .modOp => "%"
  | .andOp => "&" | .orOp => "|" | .xorOp => "^" | .shlOp => "<<" | .shrOp => ">>"
  | .eqOp => "=" | .neOp => "!=" | .ltOp => "<" | .gtOp => ">" | .leOp => "≤" | .geOp => "≥"
  | .commaOp => "," | .lazyAndOp => "&&" | .lazyOrOp => "||"

/-- `pp_bin_op`. -/
def ppBinOp (op : BinOp) : PP Unit := str (binOpString op)

def isBoolResultOp : BinOp → Bool
  | .eqOp | .neOp | .ltOp | .gtOp | .leOp | .geOp => true
  | .lazyAndOp | .lazyOrOp => true
  | _ => false

/-- `Location.get` on the coq pool. -/
def locGet (l : Location.T) : PP (Option Location.LocData) := do pure ((← read).pool.get l)

/-- `pp_expr`. -/
partial def ppExpr (e : Expr) : PP Unit := do
  let flags := (← read).flags
  let ppExprBody (e : Expr) : PP Unit := do
    match e.elt with
    | .var none _ => str "\"_\""
    | .var (some x) g => if g then do str "global_"; str x else do str "\""; str x; str "\""
    | .val .null => str "NULL"
    | .val .void => str "VOID"
    | .val (.int s it) => do str "i2v "; str s; str " "; ppIntType it
    | .val (.sizeOf ly) => do str "i2v ("; ppLayout false ly; str ").(ly_size) "; ppIntType (.itSize_t false)
    | .unOp op ty e => do str "UnOp "; ppUnOp op; str " ("; ppOpType ty; str ") ("; ppExpr e; str ")"
    | .binOp op ty1 ty2 e1 e2 =>
      match ty1, ty2, op with
      | _, _, .commaOp => do
        str "("; ppExpr e1; str ") "; ppBinOp op; str "{"; ppOpType ty1; str ", "; ppOpType ty2; str "} ("; ppExpr e2; str ")"
      | .opPtr l, .opInt _, .addOp => do
        str "("; ppExpr e1; str ") at_offset{"; ppLayout false l; str ", PtrOp, "; ppOpType ty2; str "} ("; ppExpr e2; str ")"
      | .opPtr l, .opInt _, .subOp => do
        str "("; ppExpr e1; str ") at_neg_offset{"; ppLayout false l; str ", PtrOp, "; ppOpType ty2; str "} ("; ppExpr e2; str ")"
      | .opPtr l1, .opPtr _, .subOp => do
        str "("; ppExpr e1; str ") sub_ptr{"; ppLayout false l1; str ", PtrOp, PtrOp} ("; ppExpr e2; str ")"
      | .opInt _, .opPtr _, .eqOp | .opInt _, .opPtr _, .neOp => do
        let e1 : Expr := .mk (.unOp (.castOp ty2) ty1 e1) e1.loc
        str "("; ppExpr e1; str ") "; ppBinOp op; str "{PtrOp, PtrOp, i32} ("; ppExpr e2; str ")"
      | .opPtr _, .opInt _, .eqOp | .opPtr _, .opInt _, .neOp => do
        let e2 : Expr := .mk (.unOp (.castOp ty1) ty2 e2) e2.loc
        str "("; ppExpr e1; str ") "; ppBinOp op; str "{PtrOp, PtrOp, i32} ("; ppExpr e2; str ")"
      | .opPtr _, .opInt _, _ | .opInt _, .opPtr _, _ => do
        -- `panic (Location.to_cerb_loc e.loc) "…"`: `[location_to_string loc] ` of the region rebuilt from the data
        let locS := match ← locGet e.loc with
          | some d => CerbLocation.stringFromLocation
              (.region ⟨d.file, d.line1.toNat, (d.col1 + 1).toNat, d.file, d.line1.toNat⟩
                ⟨d.file, d.line2.toNat, (d.col2 + 1).toNat, d.file, d.line2.toNat⟩ .noCursor)
          | none => CerbLocation.stringFromLocation .unknown
        panicNoPos s!"[{locS}] Invalid use of binary operation [{binOpString op}]."
      | _, _, _ => do
        if isBoolResultOp op then
          str "("; ppExpr e1; str ") "; ppBinOp op; str "{"; ppOpType ty1; str ", "; ppOpType ty2; str ", i32} ("; ppExpr e2; str ")"
        else
          str "("; ppExpr e1; str ") "; ppBinOp op; str "{"; ppOpType ty1; str ", "; ppOpType ty2; str "} ("; ppExpr e2; str ")"
    | .deref atomic ty e => do
      if flags.noMemCast then
        if atomic then do str "!{"; ppOpType ty; str ", ScOrd, false} ("; ppExpr e; str ")"
        else do str "!{"; ppOpType ty; str ", Na1Ord, false} ("; ppExpr e; str ")"
      else
        if atomic then do str "!{"; ppOpType ty; str ", ScOrd} ("; ppExpr e; str ")"
        else do str "!{"; ppOpType ty; str "} ("; ppExpr e; str ")"
    | .cas ty e1 e2 e3 => do
      str "CAS"; sp; str "("; ppOpType ty; str ")"; sp; str "("; ppExpr e1; str ")"; sp; str "("; ppExpr e2; str ")"; sp
      str "("; ppExpr e3; str ")"
    | .call e es => do
      str "Call ("; ppExpr e; str ") [@{expr} "
      let n := es.length
      let mut i := 0
      for a in es do
        if i == n - 1 then ppExpr a
        else do ppExpr a; str " ;"; sp
        i := i + 1
      str " ]"
    | .ifE ty e1 e2 e3 => do
      str "IfE"; sp; str "("; ppOpType ty; str ")"; sp; str "("; ppExpr e1; str ")"; sp; str "("; ppExpr e2; str ")"; sp
      str "("; ppExpr e3; str ")"
    | .skipE e => do str "SkipE ("; ppExpr e; str ")"
    | .use atomic ty e => do
      if flags.noMemCast then
        if atomic then do str "use{"; ppOpType ty; str ", ScOrd, false} ("; ppExpr e; str ")"
        else do str "use{"; ppOpType ty; str ", Na1Ord, false} ("; ppExpr e; str ")"
      else
        if atomic then do str "use{"; ppOpType ty; str ", ScOrd} ("; ppExpr e; str ")"
        else do str "use{"; ppOpType ty; str "} ("; ppExpr e; str ")"
    | .addrOf e => do str "&("; ppExpr e; str ")"
    | .lValue e => do str "LValue ("; ppExpr e; str ")"
    | .getMember e name false field => do str "("; ppExpr e; str ") at{struct_"; str name; str "} "; camlS field
    | .getMember e name true field => do str "("; ppExpr e; str ") at_union{union_"; str name; str "} "; camlS field
    | .offsetOf name false field => do str "(OffsetOf (struct_"; str name; str ") ("; camlS field; str "))"
    | .offsetOf name true field => do str "(OffsetOfUnion (union_"; str name; str ") ("; camlS field; str "))"
    | .annotExpr i ce e => do
      str "AnnotExpr "; int i; str "%nat "; ppSimpleCoqExpr true ce; str " ("; ppExpr e; str ")"
    | .struct id fs => do
      openBox 0; openHovbox 2; str "StructInit struct_"; str id; str " ["
      let n := fs.length
      let mut i := 0
      for (fid, e) in fs do
        let s := if i == n - 1 then "" else " ;"
        sp; str "("; camlS fid; str ", "; ppExpr e; str " : expr)"; str s
        i := i + 1
      closeBox; sp; str "]"; closeBox
    | .macro name args es e => do
      openBox 0; openHovbox 2; str "CheckedMacroE ("; str name; str " "; str (" ".intercalate args); str ") ["
      let n := es.length
      let mut i := 0
      for a in es do
        let s := if i == n - 1 then "" else " ;"
        sp; str "("; ppExpr a; str " : expr)"; str s
        i := i + 1
      closeBox; sp; str "] ("; ppExpr e; str " : expr)"; closeBox
    | .copyAID ot2 e1 e2 => do
      str "CopyAllocId ("; ppOpType ot2; str ") ("; ppExpr e1; str ") ("; ppExpr e2; str ")"
  match ← locGet e.loc with
  | some d =>
    if flags.printExprLocs then do str "LocInfoE loc_"; int d.key; str " ("; ppExprBody e; str ")"
    else ppExprBody e
  | none => ppExprBody e

/-- `pp_if_join`. -/
def ppIfJoin : Option String → PP Unit
  | none => str "None"
  | some lb => do str "Some "; camlS lb

/-- `pp_stmt`. -/
partial def ppStmt (stmt : Stmt) : PP Unit := do
  let flags := (← read).flags
  if flags.printStmtLocs then
    match ← locGet stmt.loc with
    | none => pure ()
    | some d => do str "locinfo: loc_"; int d.key; str " ;"; sp
  match stmt.elt with
  | .goto id => do str "Goto "; camlS id
  | .return e => do str "Return "; openHovbox 0; str "("; ppExpr e; str ")"; closeBox
  | .switch it e map bs def_ => do
    openVbox 2; str "Switch "; ppIntType it; sp
    str "("; ppExpr e; str ")"; sp
    match map with
    | [] => do str "∅"; sp
    | (k, v) :: map => do
      openVbox 2; str "("; sp; str "<[ "; str k; str " := "; int v; str "%nat ]> "
      for (k, v) in map do
        str "$"; sp; str "<[ "; str k; str " := "; int v; str "%nat ]> "
      str "∅"; closeBox; sp; str ")"; sp
    match bs with
    | [] => do str "[]"; sp
    | b :: bs => do
      openVbox 2; str "("; sp; str "("; ppStmt b; str ")"
      for b in bs do
        str " ::"; sp; str "("; ppStmt b; str ")"
      str " :: []"; closeBox; sp; str ")"; sp
    str "("; ppStmt def_; str ")"; closeBox
  | .assign atomic ot e1 e2 s => do
    let order := if atomic then ", ScOrd" else ""
    openHovbox 2; ppExpr e1; str " <-{ "; ppOpType ot; str order; str " }"; sp; ppExpr e2; str " ;"; closeBox; sp
    ppStmt s
  | .skipS s => ppStmt s
  | .if ot lbOpt e s1 s2 => do
    str "if{"; ppOpType ot; str ", "; ppIfJoin lbOpt; str "}: "; openHovbox 0; ppExpr e; closeBox; sp
    str "then"; sp; openVbox 2; ppStmt s1; closeBox; sp
    str "else"; sp; openVbox 2; ppStmt s2; closeBox
  | .assert ot e s => do
    str "assert{"; ppOpType ot; str "}: ("; ppExpr e; str ") ;"; sp; ppStmt s
  | .exprS annot e s => do
    match annot with
    | some (.annot a) => do str "annot: ("; str a; str ") ;"; sp
    | some (.assert id) => do str "annot: (AssertAnnot \""; int id; str "\") ;"; sp
    | none => pure ()
    str "expr: ("; ppExpr e; str ") ;"; sp; ppStmt s

abbrev Import := String × String

/-- `pp_import`. -/
def ppImport (i : Import) : PP Unit := do
  str "From "; str i.1; str " Require Import "; str i.2; str "."; sp

/-- `sort_structs`. -/
partial def sortStructs (found : List String) : List (String × StructDecl) → List (String × StructDecl)
  | [] => []
  | (id, s) :: strs =>
    if s.deps.all (fun d => found.contains d) then (id, s) :: sortStructs (id :: found) strs
    else sortStructs found (strs ++ [(id, s)])

/-- `pp_code root_dir imports ast`: `relPath` is `Filename.relative_path root_dir` (a file that does not resolve
under the root is printed as is), computed by the caller. -/
def ppCode (relPath : String → String) (imports : List Import) (ast : T) : PP Unit := do
  openVbox 0; str "From caesium Require Export notation."; sp
  str "From caesium Require Import tactics."; sp
  str "From refinedc.typing Require Import annotations."; sp
  for i in imports do ppImport i
  str "Set Default Proof Using \"Type\"."; sp; sp
  str "(* Generated from ["; str ast.sourceFile; str "]. *)"; sp
  openVbox 2; str "Section code."
  let flags := (← read).flags
  if flags.printExprLocs || flags.printStmtLocs then
    -- `Location.Pool.iter`: the locations consed in iteration order, the files consed at first encounter
    let pool := (← read).pool
    let mut locs : List Location.LocData := []
    let mut files : List String := []
    for d in pool.iterOrder do
      locs := d :: locs
      if !files.contains d.file then files := d.file :: files
    let sortedLocs := locs.mergeSort (fun d1 d2 => d1.key ≤ d2.key)
    let fileKeys := (List.range files.length).zipWith (fun i s => (s, i)) files
    for (file, key) in fileKeys do
      let file := relPath file
      sp; str "Definition file_"; int key; str " : string := \""; str file; str "\"."
    for d in sortedLocs do
      let fkey ← match fileKeys.lookup d.file with
        | some k => pure k
        | none => uncaught "Not_found"
      sp; str "Definition loc_"; int d.key; str " : location_info := "
      str "LocationInfo file_"; int fkey; str " "; int d.line1; str " "; int d.col1; str " "; int d.line2; str " "; int d.col2; str "."
  -- struct/union members
  let ppMembers (members : List (String × FieldData)) (isStruct : Bool) : PP Unit := do
    let mut nbBytes := 0
    let n := members.length
    let mut i := 0
    for (id, (_, (align, size), layout)) in members do
      if isStruct && align == 0 then uncaught "Division_by_zero"
      let pad := if isStruct then alignmentPadding nbBytes align else 0
      if pad != 0 then
        sp; str "(None, Layout "; int pad; str "%nat 0%nat);"
        nbBytes := nbBytes + pad
      let sc := if i == n - 1 then "" else ";"
      let some_ := if isStruct then "Some " else ""
      sp; str "("; str some_; camlS id; str ", "; ppLayout false layout; str ")"; str sc
      nbBytes := nbBytes + size
      i := i + 1
    if isStruct then
      let maxAlign := aggregateAlignment members
      if maxAlign == 0 then uncaught "Division_by_zero"
      let pad := alignmentPadding nbBytes maxAlign
      if pad != 0 then do str ";"; sp; str "(None, Layout "; int pad; str "%nat 0%nat)"
  let ppStruct (id : String) (decl : StructDecl) : PP Unit := do
    str "\n"; sp; str "(* Definition of struct ["; str id; str "]. *)"; sp
    openVbox 2; str "Program Definition struct_"; str id; str " := {|"; sp
    openVbox 2; str "sl_members := ["
    ppMembers decl.members true
    closeBox; sp; str "];"; closeBox; sp; str "|}."; sp
    str "Solve Obligations with solve_struct_obligations."
  let ppUnion (id : String) (decl : StructDecl) : PP Unit := do
    str "\n"; sp; str "(* Definition of union ["; str id; str "]. *)"; sp
    openVbox 2; str "Program Definition union_"; str id; str " := {|"; sp
    openVbox 2; str "ul_members := ["
    ppMembers decl.members false
    closeBox; sp; str "];"; closeBox; sp; str "|}."; sp
    str "Solve Obligations with solve_struct_obligations."
  for (id, s) in sortStructs [] ast.structs do
    if s.isUnion then ppUnion id s else ppStruct id s
  -- functions
  let ppFunctionDef (id : String) (def_ : FuncDef) : PP Unit := do
    let deps := def_.deps.1 ++ def_.deps.2
    str "\n"; sp; str "(* Definition of function ["; str id; str "]. *)"; sp
    openVbox 2; str "Definition impl_"; str id; str " "
    if !deps.isEmpty then
      str "("
      for d in deps do str "global_"; str d; str " "
      str ": loc)"
    str ": function := {|"; sp
    openVbox 2; str "f_args := ["
    let n := def_.args.length
    let mut i := 0
    for (aid, layout) in def_.args do
      let sc := if i == n - 1 then "" else ";"
      sp; str "("; camlS aid; str ", "; ppLayout false layout; str ")"; str sc
      i := i + 1
    closeBox; sp; str "];"; sp
    openVbox 2; str "f_local_vars := ["
    let n := def_.vars.length
    i := 0
    for (vid, layout) in def_.vars do
      let sc := if i == n - 1 then "" else ";"
      sp; str "("; camlS vid; str ", "; ppLayout false layout; str ")"; str sc
      i := i + 1
    closeBox; sp; str "];"; sp
    str "f_init := \"#0\";"; sp
    openVbox 2; str "f_code := ("
    for (bid, (_, stmt)) in def_.blocks.toList do
      sp; openVbox 2; str "<[ \""; str bid; str "\" :="; sp
      ppStmt stmt
      closeBox; sp; str "]> $"
    str "∅"
    closeBox; sp; str ")%E"
    closeBox; sp; str "|}."
  for (id, d) in ast.functions do
    match d with
    | .fdef def_ => ppFunctionDef id def_
    | _ => pure ()
  closeBox; sp; str "End code."; closeBox

/-! ## Types (`pp_type_expr_rec` and friends) -/

inductive RecMode where
  | none
  | inDef (s : String)
  | inLem (s : String)

mutual
/-- `pp_quoted pp_ty l`. -/
partial def ppQuoted (ppTy : TypeExpr → PP Unit) : List (QuotElt TypeExpr) → PP Unit
  | [] => assertFalse 544 14
  | [e] => ppQuotedElt ppTy e
  | e :: l => do ppQuotedElt ppTy e; str " "; ppQuoted ppTy l

partial def ppQuotedElt (ppTy : TypeExpr → PP Unit) : QuotElt TypeExpr → PP Unit
  | .plain s => str s
  | .anti ty => do str "("; ppTy ty; str ")"

/-- `pp_coq_expr wrap pp_ty e`. -/
partial def ppCoqExpr (wrap : Bool) (ppTy : TypeExpr → PP Unit) : CoqExpr → PP Unit
  | .ident x => str x
  | .all l => if wrap then do str "("; ppQuoted ppTy l; str ")" else ppQuoted ppTy l

/-- `pp_type_annot pp_ty eo`. -/
partial def ppTypeAnnot (ppTy : TypeExpr → PP Unit) : Option CoqExpr → PP Unit
  | none => pure ()
  | some e => do str " : "; ppCoqExpr false ppTy e

/-- `pp_constr_rec pp_dots r wrap c`. -/
partial def ppConstrRec (ppDots : Option (PP Unit)) (r : RecMode) (wrap : Bool) (c : Constr) : PP Unit := do
  let ppTy := ppTypeExprRec ppDots r
  let ppKind : PtrKind → PP Unit
    | .own => str "◁ₗ"
    | .shr => str "◁ₗ{Shr}"
    | .frac e => do str "◁ₗ{"; ppCoqExpr false ppTy e; str "}"
  match c with
  | .coq e => do str "⌜"; ppCoqExpr false ppTy e; str "⌝"
  | c =>
    if wrap then do str "("; ppConstrRec ppDots r false c; str ")"
    else match c with
    | .iris l => ppQuoted ppTy l
    | .exist x a c => do str "∃ "; str x; ppTypeAnnot ppTy a; str ", "; ppConstrRec ppDots r false c
    | .own x k ty => do str x; str " "; ppKind k; str " "; ppTy ty
    | .val x ty => do str x; str " ◁ᵥ "; ppTy ty
    | .glob x ty => do str "global_with_type "; camlS x; str " Own "; ppTy ty
    | .coq _ => unreachable "pp_constr_rec (the `Constr_Coq` arm above)"

/-- `pp_type_expr_rec pp_dots r ty` (= `pp true false ty`). -/
partial def ppTypeExprRec (ppDots : Option (PP Unit)) (r : RecMode) (ty : TypeExpr) : PP Unit :=
  ppTE ppDots r true false ty

/-- The inner `pp wrap rfnd ty`. -/
partial def ppTE (ppDots : Option (PP Unit)) (r : RecMode) (wrap rfnd : Bool) (ty : TypeExpr) : PP Unit := do
  let ppConstr := ppConstrRec ppDots r
  let ppTyAnnot (a : Option CoqExpr) : PP Unit := ppTypeAnnot (ppTE ppDots r false false) a
  let ppCoqE (wrap : Bool) := ppCoqExpr wrap (ppTE ppDots r false rfnd)
  let ppArg := ppArgTE ppDots r
  match ty with
  | .list tys => do
    str "[@{type} "
    -- `pp_print_list ~pp_sep:"; "`
    match tys with
    | [] => pure ()
    | t :: ts => do
      ppTE ppDots r false rfnd t
      for t in ts do str "; "; ppTE ppDots r false rfnd t
    str " ]"
  | .coq e => ppCoqE wrap e
  | .dots =>
    match ppDots with
    | none => panicNoPos "Unexpected ellipsis."
    | some pp => if wrap then do str "("; sp; str "  "; pp; sp; str ")" else pp
  | ty =>
    if wrap then do str "("; ppTE ppDots r false rfnd ty; str ")"
    else match ty with
    | .refine e ty =>
      match r, ty with
      | .inDef s, .params c tys =>
        if c == s then do
          str "self ("; ppCoqE true e
          for t in tys do str ", "; ppArg true t
          str ")"
        else do ppCoqE true e; str " @ "; ppTE ppDots r true true ty
      | .inLem s, .params c tys =>
        if c == s then do
          ppCoqE true e; str " @ "
          if !tys.isEmpty then str "("
          str c
          for t in tys do str " "; ppArg true t
          if !tys.isEmpty then str ")"
        else do ppCoqE true e; str " @ "; ppTE ppDots r true true ty
      | _, _ => do ppCoqE true e; str " @ "; ppTE ppDots r true true ty
    | .exists xs a ty => do
      str "∃ₜ "; ppEncodedPattName false xs; ppTyAnnot a; str ", "; ppEncodedPattBindings xs; ppTE ppDots r false false ty
    | .constr ty c => do str "constrained "; ppTE ppDots r true false ty; str " "; ppConstr true c
    | .params id tyas =>
      let default_ : PP Unit := do
        str id
        for t in tyas do str " "; ppArg true t
      match r with
      | .inDef s =>
        if id == s then do
          str "tyexists (λ rfmt__, "; str "self (rfmt__"
          for t in tyas do str ", "; ppArg true t
          str "))"
        else ppParamsDefault ppDots r rfnd id tyas default_
      | .inLem s =>
        if id == s then do str "tyexists (λ rfmt__, "; str "rfmt__ @ "; default_; str ")"
        else ppParamsDefault ppDots r rfnd id tyas default_
      | .none => ppParamsDefault ppDots r rfnd id tyas default_
    | _ => unreachable "pp_type_expr_rec (the arms above)"

/-- The `match id with | "&frac" | "optional" | "struct" | _` of `Ty_params`. -/
partial def ppParamsDefault (ppDots : Option (PP Unit)) (r : RecMode) (rfnd : Bool) (id : String) (tyas : List TypeExprArg) (default_ : PP Unit) : PP Unit := do
  let ppArg := ppArgTE ppDots r
  match id with
  | "&frac" =>
    let (beta, ty) ← match tyas with
      | [t1, t2] => pure (t1, t2)
      | _ => panicNoPos s!"[{id}] expects two arguments."
    str "&frac{"; ppArg false beta; str "} "; ppArg true ty
  | "optional" =>
    if !rfnd then
      let (tya1, tya2) ← match tyas with
        | [tya] => pure (tya, TypeExprArg.expr (.coq (.ident "null")))
        | [t1, t2] => pure (t1, t2)
        | _ => panicNoPos s!"[{id}] expects one or two arguments."
      let tya1 := TypeExprArg.lambda [] (some (.ident "unit")) tya1
      str "optionalO "; ppArg true tya1; str " "; ppArg true tya2
    else ppOptional ppDots r id tyas
  | "optionalO" => ppOptional ppDots r id tyas
  | "struct" =>
    let (tya, tyas) ← match tyas with
      | t :: ts => pure (t, ts)
      | [] => panicNoPos s!"[{id}] expects at least one argument."
    str "struct "; ppArg true tya; str " [@{type} "; ppSep " ; " (ppArg false) tyas; str " ]"
  | _ => default_

partial def ppOptional (ppDots : Option (PP Unit)) (r : RecMode) (id : String) (tyas : List TypeExprArg) : PP Unit := do
  let ppArg := ppArgTE ppDots r
  match tyas with
  | [tya] => do str id; str " "; ppArg true tya; str " null"
  | [t1, t2] => do str id; str " "; ppArg true t1; str " "; ppArg true t2
  | _ => panicNoPos s!"[{id}] expects one or two arguments."

/-- The inner `pp_arg wrap tya`. -/
partial def ppArgTE (ppDots : Option (PP Unit)) (r : RecMode) (wrap : Bool) : TypeExprArg → PP Unit
  | .expr ty => ppTE ppDots r wrap false ty
  | .lambda xs a tya => do
    str "(λ "; ppEncodedPattName false xs; ppTypeAnnot (ppTE ppDots r false false) a; str ","; sp; str "  "
    openVbox 0; ppEncodedPattBindings xs; ppArgTE ppDots r false tya; closeBox; sp; str ")"
end

def ppTypeExpr : TypeExpr → PP Unit := ppTypeExprRec none .none
def ppConstr : Constr → PP Unit := ppConstrRec none .none true

/-- `pp_constrs`. -/
def ppConstrs : List Constr → PP Unit
  | [] => str "True"
  | c :: cs => do
    ppConstr c
    for c in cs do str " ∗ "; ppConstr c

/-- `gather_struct_fields`. -/
def gatherStructFields (id : String) (s : StructDecl) : PP (List (String × TypeExpr × Layout)) :=
  s.members.mapM fun (x, (tyOpt, _, layout)) =>
    match tyOpt with
    | some (.field ty) => pure (x, ty, layout)
    | some (.utag _) | some .none => panicNoPos s!"Bad annotation on field [{x}] of struct [{id}]."
    | none => panicNoPos s!"No annotation on field [{x}] of struct [{id}]."

/-- A struct typedef wraps the generated body at its ellipsis. Both printers
    run the callback only for a parsed type hole, including inside antiquotations. -/
def ppStructTypedef (name : String) (renderWrapper : PP Unit → PP Unit) (body : PP Unit) : PP Unit := do
  let before := (← get).renderedTypedefBodies
  renderWrapper do
    modify fun st => { st with renderedTypedefBodies := st.renderedTypedefBodies + 1 }
    body
  if (← get).renderedTypedefBodies == before then
    panicNoPos s!"Struct typedef annotation [{name}] requires a ... placeholder for its body."

/-- The tagged-union model consumes the payload fields, but cannot apply
    independent annotations on their enclosing struct. -/
def taggedPayloadFields (ast : T) (structId : String) : PP (List (String × TypeExpr × Layout)) := do
  let some s := ast.structs.lookup structId | panicNoPos s!"Unknown tagged-union payload struct [{structId}]."
  let some (.basic annot) := s.annot | panicNoPos s!"Invalid tagged-union payload struct [{structId}]."
  unless annot.isDefault do
    panicNoPos s!"Unsupported struct annotation on tagged-union payload [{structId}]."
  let fields ← gatherStructFields structId s
  for (field, _, layout) in fields do
    match layout with
    | .lStruct .. | .lArray .. =>
      panicNoPos s!"Unsupported aggregate field [{structId}.{field}] in tagged-union payload."
    | _ => pure ()
  return fields

/-- A basic struct without its own model can contribute its constraints to a
    field wrapper in another model. The exporter must actually emit that body. -/
def recordInlineStruct (owner field id : String) (annot : BasicStructAnnot) : PP Unit := do
  unless annot.parameters.isEmpty && !annot.immovable && annot.unfoldOrder == defaultUnfoldOrder do
    panicNoPos s!"Unsupported named-model annotation on inline struct [{id}]."
  modify fun st => { st with inlineStructFields := (owner, field) :: st.inlineStructFields }

def checkInlineStructs (ast : T) : PP Unit := do
  let emitted := (← get).inlineStructFields
  for (id, s) in ast.structs do
    if let some (.basic annot) := s.annot then
      if annot.isInlineOnly then
        let mut hasOwner := false
        for (owner, parent) in ast.structs do
          for (field, _, _, layout) in parent.members do
            if layout == .lStruct id false then
              unless emitted.contains (owner, field) do
                panicNoPos s!"Field [{owner}.{field}] has no generated wrapper for inline struct [{id}]."
              hasOwner := true
        unless hasOwner do
          panicNoPos s!"Struct annotation on [{id}] has no generated model or enclosing field wrapper."

/-- `pp_struct_def_np structs r annot fields id`. -/
partial def ppStructDefNp (structs : List (String × StructDecl)) (r : RecMode) (annot : BasicStructAnnot)
    (fields : List (String × TypeExpr × Layout)) (id : String) : PP Unit := do
  let ppDots : PP Unit := do
    openVbox 0
    if !annot.exists_.isEmpty then
      str "∃ₜ"
      for (x, e) in annot.exists_ do
        str " ("; str x; str " : "; ppSimpleCoqExpr false e; str ")"
      str ","; sp
    for (lid, ty, def_) in annot.lets do
      match ty with
      | none => do str "let "; str lid; str " := "; ppSimpleCoqExpr false def_; str " in"; sp
      | some ty => do str "let "; str lid; str " : "; ppSimpleCoqExpr false ty; str " := "; ppSimpleCoqExpr false def_; str " in"; sp
    openVbox 2
    if !annot.constrs.isEmpty then str "constrained ("
    if annot.size.isSome then str "padded ("
    str "struct struct_"; str id; str " [@{type}"
    let ppField (f : String × TypeExpr × Layout) : PP Unit := do
      let (field, ty, layout) := f
      match layout with
      | .lStruct sId false =>
        let s ← match structs.lookup sId with
          | some s => pure s
          | none => panicNoPos s!"Unknown struct [{sId}]."
        let structs' := removeAssoc sId structs
        let sannot ← match s.annot with
          | some a => pure a
          | none => panicNoPos s!"Annotations on struct [{sId}] are invalid."
        match sannot with
        | .union => panicNoPos s!"Annotations on struct [{sId}] are invalid since it is not a union."
        | .taggedU _ => panicNoPos s!"Annotations on struct [{sId}] are invalid since it is not a tagged union."
        | .basic bannot =>
          if !bannot.isInlineOnly then ppTypeExprRec none r ty
          else
            recordInlineStruct id field sId bannot
            let bannot ← match bannot.typedef with
              | none => pure { bannot with typedef := some (sId, ty) }
              | some _ => panicNoPos s!"[rc::typedef] in nested struct [{sId}]."
            let fields ← gatherStructFields sId s
            str "("; ppStructDefNp structs' .none bannot fields sId; str ")"
      | .lStruct _ true => assertFalse 792 32
      | _ => ppTypeExprRec none r ty
    match fields with
    | [] => pure ()
    | field :: fields => do
      resetNrootCounter
      sp; ppField field
      for f in fields do str " ;"; sp; ppField f
    closeBox; sp; str "]"
    match annot.size with
    | some sz => do str ") struct_"; str id; str " "; ppSimpleCoqExpr true sz
    | none => pure ()
    if !annot.constrs.isEmpty then
      str ") ("; sp; str "  "; openVbox 0
      match annot.constrs with
      | c :: cs => do
        ppConstr c
        for c in cs do str " ∗"; sp; ppConstr c
      | [] => pure ()
      closeBox; sp; str ")"
    closeBox
  resetNrootCounter
  match annot.typedef with
  | none => ppDots
  | some (name, ty) => ppStructTypedef name (fun body => ppTypeExprRec (some body) r ty) ppDots

/-- `collect_invs`: `SMap.fold` consing (the reverse of the key order). -/
def collectInvs (def_ : FuncDef) : List (String × StateDescr) :=
  def_.blocks.fold (fun id (annot, _) acc => match annot with | .none => acc | .loop sd => (id, sd) :: acc) []

/-- `pp_spec coq_path imports inlined typedefs ctxt ast`. -/
def ppSpec (coqPath : CoqPath.Path) (imports : List Import) (inlined : InlinedCode) (typedefs : List Typedef)
    (ctxt : List String) (ast : T) : PP Unit := do
  let ppInlined (extraLineAfter : Bool) (descr : Option String) (ls : List String) : PP Unit := do
    if !ls.isEmpty then str "\n"
    if !ls.isEmpty then
      match descr with
      | none => do sp; str "(* Inlined code. *)"; str "\n"
      | some d => do sp; str "(* Inlined code ("; str d; str "). *)"; str "\n"
    for s in ls do
      if s == "" then str "\n" else do sp; str s
    if extraLineAfter && !ls.isEmpty then str "\n"
  openVbox 0; str "From refinedc.typing Require Import typing."; sp
  str "From "; str (CoqPath.toString coqPath); str " Require Import generated_code."; sp
  for i in imports do ppImport i
  str "Set Default Proof Using \"Type\".\n"
  sp; str "(* Generated from ["; str ast.sourceFile; str "]. *)"
  ppInlined true (some "prelude") inlined.prelude
  sp; openVbox 2; str "Section spec."; sp
  str "Context `{!typeG Σ} `{!globalG Σ}."
  for s in ctxt do sp; str s; str "."
  ppInlined false none inlined.section_
  let mut sugar : List (String × List String) := []
  let mut opaqueL : List String := []
  -- `pp_type id refs params movable unfold_order pp_body`: returns the sugar/opaque additions
  let ppType (id : String) (refs : List (Ident × CoqExpr)) (params : List (Ident × CoqExpr)) (movable : Bool)
      (unfoldOrder : Nat) (ppBody : RecMode → PP Unit) : PP (Option (String × List String) × List String) := do
    let refs := if refs.isEmpty then [("x__", CoqExpr.ident "unit")] else refs
    let (refNames, refTypes) := refs.unzip
    let (parNames, parTypes) := params.unzip
    let rpNames := refNames ++ parNames
    let rpTypes := refTypes ++ parTypes
    let ppParams : PP Unit := do
      for (x, e) in params do str "("; str x; str " : "; ppSimpleCoqExpr false e; str ") "
    str "\n"; sp; str "(* Definition of type ["; str id; str "]. *)"; sp
    let ppProd := ppAsProd (ppSimpleCoqExpr true)
    openVbox 2; str "Definition "; str id; str "_rec : ("; ppProd rpTypes; str " → type) → ("; ppProd rpTypes; str " → type) := "
    str "(λ self "; ppEncodedPattName false rpNames; str ","; sp
    ppEncodedPattBindings rpNames
    ppBody (.inDef id)
    closeBox; sp; str ")%I."; sp; str "Global Typeclasses Opaque "; str id; str "_rec.\n"
    let sugarAdd := if !parNames.isEmpty then some (id, parNames) else none
    sp; str "Global Instance "; str id; str "_rec_le : TypeMono "; str id; str "_rec."
    sp; str "Proof. solve_type_proper. Qed.\n"; sp
    openVbox 2; str "Definition "; str id; str " "; ppParams; str ": rtype ("; ppProd refTypes; str ") := {|"; sp
    str "rty r__ := "; str id; str "_rec (type_fixpoint "; str (id ++ "_rec"); str ") "; ppAsTuple str ("r__" :: parNames)
    closeBox; sp; str "|}.\n"
    sp; openVbox 2; str "Lemma "; str id; str "_unfold "; ppParams; str "("; ppEncodedPattName true refNames; str " : "
    ppAsProd (ppSimpleCoqExpr true) refTypes; str "):"; sp
    openVbox 2; str "("; ppEncodedPattName true refNames; str " @ "; ppIdArgs false id parNames; str ")%I ≡@{type} ("; sp
    ppEncodedPattBindings refNames
    ppBody (.inLem id)
    closeBox; sp; str ")%I."; closeBox; sp
    str "Proof. apply: (type_fixpoint_unfold2 "; str id; str "_rec). Qed.\n"
    let ppInstance (instName : String) (_typeName : String) : PP Unit := do
      sp; str "Definition "; str id; str "_"; str instName; str "_inst_generated "; ppParams; str "patt__ :="; sp
      str "  [instance "; str instName; str "_eq _ _ ("; str id; str "_unfold "; ppParams; str "patt__) with "; int unfoldOrder; str "%N]."; sp
      str "Global Existing Instance "; str id; str "_"; str instName; str "_inst_generated."
    ppInstance "simplify_hyp_place" "SimplifyHyp"
    ppInstance "simplify_goal_place" "SimplifyGoal"
    if movable then
      str "\n"
      ppInstance "simplify_hyp_val" "SimplifyHyp"
      ppInstance "simplify_goal_val" "SimplifyGoal"
    pure (sugarAdd, [id ++ "_rec", id])
  -- structs / tagged unions
  for (id, s) in ast.structs do
    match s.annot with
    | some (.basic annot) =>
      if annot.definesType then
        let fields ← gatherStructFields id s
        let tid := match annot.typedef with
          | none => id
          | some (tid, _) => tid
        let (sg, op) ← ppType tid annot.refinedBy annot.parameters (!annot.immovable) annot.unfoldOrder
          (fun r => ppStructDefNp ast.structs r annot fields id)
        if let some sg := sg then sugar := sugar ++ [sg]
        opaqueL := opaqueL ++ op
    | some (.taggedU tagTypeE) =>
      ppTaggedUnion ast id tagTypeE s
    | some .union => pure ()
    | none => panicNoPos s!"Annotations on struct [{id}] are invalid."
  checkInlineStructs ast
  -- typedefs (from comments)
  for td in typedefs do
    let (sg, op) ← ppType td.id td.refinements td.parameters (!td.immovable) td.unfoldOrder
      (fun r => ppTypeExprRec none r td.body)
    if let some sg := sg then sugar := sugar ++ [sg]
    opaqueL := opaqueL ++ op
  -- function specs
  for (id, d) in ast.functions do
    let annot ← match d with
      | .fdef { annot := some a, .. } => pure a
      | .fdec (some a) => pure a
      | _ => panicNoPos s!"Annotations on function [{id}] are invalid."
    match annot.proofKind with
    | .inlined => pure ()
    | .skipped => do
      str "\n"; sp
      if ast.skippedBodies.contains id then
        str "(* Function ["; str id; str "]: no specification, and its body is not translated (rc::skip_body). *)"
      else do str "(* Function ["; str id; str "] has been skipped. *)"
    | _ =>
      if ast.skippedBodies.contains id then
        str "\n"; sp; str "(* The body of ["; str id
        str "] is not translated (rc::skip_body): the specification below is assumed, not proved. *)"
      str "\n"; sp; str "(* Specifications for function ["; str id; str "]. *)"
      let (paramNames, paramTypes) := annot.parameters.unzip
      let (existNames, existTypes) := annot.exists_.unzip
      let ppArgs (tys : List TypeExpr) : PP Unit := do
        match tys with
        | [] => pure ()
        | _ => do str "; "; ppSep ", " ppTypeExpr tys
      let ppContext := ppAsBinders str (ppSimpleCoqExpr true)
      sp; str "Definition type_of_"; str id; str " "; ppContext annot.context; str " :="; sp; str "  "; openHovbox 2
      let ppProd := ppAsProd (ppSimpleCoqExpr true)
      str "fn(∀ "; ppAsTuple str paramNames; str " : "; ppProd paramTypes; ppArgs annot.args; str "; "
      ppConstrs annot.requires; str ")"; sp; str "→ ∃ "; ppAsTuple str existNames; str " : "; ppProd existTypes
      str ", "; ppTypeExpr annot.returns; str "; "; ppConstrs annot.ensures; str "."; closeBox
  closeBox; sp; str "End spec."
  if !sugar.isEmpty then sp
  for (id, params) in sugar do
    sp; str "Notation \""; str id; str "< "; ppSep " , " str params; str " >\""
    str " := ("; str id; str " "; ppSep " " str params; str ")"; sp; str "  "
    str "(only printing, format \"'"; str id; str "<' "; ppSep " ,  " str params; str " '>'\") : printing_sugar."
  if !opaqueL.isEmpty then sp
  for o in opaqueL do sp; str "Global Typeclasses Opaque "; str o; str "."
  ppInlined false (some "final") inlined.final
  closeBox
where
  /-- `pp_tagged_union id tag_type_e s`. -/
  ppTaggedUnion (ast : T) (id : String) (tagTypeE : CoqExpr) (s : StructDecl) : PP Unit := do
    if s.isUnion then
      panicNoPos s!"Tagged union annotations used on [{id}] should rather be placed on a struct definition."
    let (tagField, unionField) ← match s.members with
      | [t, u] => pure (t, u)
      | _ => panicNoPos s!"Tagged union [{id}] is ill-formed: it should have exactly two fields (tag and union)."
    let tagField ← do
      let (tf, (annot, _, layout)) := tagField
      if !(match annot with | some .none => true | _ => false) then
        panicNoPos s!"Unsupported annotation on the tag field [{tf}] of the tagged union [{id}]."
      if !(layout == Layout.lInt (.itSize_t false)) then
        panicNoPos s!"The tag field [{tf}] of tagged union [{id}] does not have the expected [size_t] type."
      pure tf
    let (unionField, unionName) ← do
      let (uf, (annot, _, layout)) := unionField
      if !(match annot with | some .none => true | _ => false) then
        panicNoPos s!"Unsupported annotation on the union field [{uf}] of the tagged union [{id}]."
      match layout with
      | .lStruct un true => pure (uf, un)
      | _ => panicNoPos s!"The union field [{uf}] of tagged union [{id}] is expected to be a union."
    let unionCases ← do
      let union ← match ast.structs.lookup unionName with
        | some u => pure u
        | none => assertFalse 991 26
      if !union.isUnion then panicNoPos s!"[{unionName}] was expected to be a union."
      match union.annot with
      | some .union => pure ()
      | _ => assertFalse 996 6
      union.members.mapM fun (name, (annot, _, layout)) => do
        match annot with
        | some (.utag ts) =>
          let idStruct ← match layout with
            | .lStruct sid false => pure sid
            | _ => panicNoPos s!"Field [{name}] of union [{unionName}] is not a struct."
          pure (name, ts, idStruct)
        | some .none => panicNoPos s!"Union tag annotation expected on field [{name}] of union [{unionName}]."
        | some (.field _) => panicNoPos s!"Unexpected field annotation on [{name}] in the union [{unionName}]."
        | none => panicNoPos s!"Invalid annotation on field [{name}] in the union [{unionName}]."
    str "\n"; sp; str "(* Definition of type ["; str id; str "] (tagged union). *)"; sp
    openVbox 2; str "Definition "; str id; str "_tag (c : "; ppSimpleCoqExpr false tagTypeE; str ") : nat :="; sp
    str "match c with"; sp
    let mut i := 0
    for (_, (c, args), _) in unionCases do
      str "| "; str c
      for _ in args do str " _"
      str " => "; int i; str "%nat"; sp
      i := i + 1
    str "end."; closeBox; str "\n"; sp
    i := 0
    for (_, (c, args), _) in unionCases do
      str "Global Instance simpl_"; str id; str "_tag_"; str c; str " c :"; sp
      str "  SimplBoth ("; str id; str "_tag c = "; int i; str "%nat) ("
      if !args.isEmpty then str "∃"
      for (x, e) in args do str " ("; str x; str " : "; ppSimpleCoqExpr false e; str ")"
      if !args.isEmpty then str ", "
      str "c = "; str c
      for (x, _) in args do str " "; str x
      str ")."; sp
      str "Proof. split; destruct c; naive_solver. Qed.\n"; sp
      str "Global Instance simpl_"; str id; str "_tag_"; str c; str "_sym c :"; sp
      str "  SimplBoth ("; int i; str "%nat = "; str id; str "_tag c) ("
      if !args.isEmpty then str "∃"
      for (x, e) in args do str " ("; str x; str " : "; ppSimpleCoqExpr false e; str ")"
      if !args.isEmpty then str ", "
      str "c = "; str c
      for (x, _) in args do str " "; str x
      str ")."; sp
      str "Proof. split; destruct c; naive_solver. Qed.\n"; sp
      i := i + 1
    openVbox 2; str "Program Definition "; str id; str "_tunion_info : tunion_info "; ppSimpleCoqExpr true tagTypeE; str " := {|"; sp
    str "ti_base_layout := struct_"; str id; str ";"; sp
    str "ti_tag_field_name := \""; str tagField; str "\";"; sp
    str "ti_union_field_name := \""; str unionField; str "\";"; sp
    str "ti_union_layout := union_"; str unionName; str ";"; sp
    str "ti_tag := "; str id; str "_tag;"; sp
    str "ti_type c :="; sp
    str "  match c with"; sp
    for (_, (c, args), structId) in unionCases do
      str "  | "; str c
      for (x, _) in args do str " "; str x
      str " => struct struct_"; str structId; str " [@{type} "
      let fields ← taggedPayloadFields ast structId
      match fields with
      | [] => pure ()
      | (_, ty, _) :: fs => do
        ppTypeExpr ty
        for (_, ty, _) in fs do str "; "; ppTypeExpr ty
      str "]%I"; sp
    str "  end;"; closeBox; sp
    str "|}."; sp
    str "Next Obligation. done. Qed."; sp
    str "Next Obligation. by case; eauto. Qed.\n"; sp
    str "Program Definition "; str id; str " : rtype _ := tunion "; str id; str "_tunion_info."

/-- `List.dedup String.compare` (Extra): the first occurrences, in order. -/
def dedup (l : List String) : List String :=
  (l.foldl (fun (acc : List String) x => if acc.contains x then acc else x :: acc) []).reverse

/-- `pp_proof coq_path def imports ctxt proof_kind ast`. -/
def ppProof (coqPath : CoqPath.Path) (def_ : FuncDef) (imports : List Import) (ctxt : List String)
    (proofKind : ProofKind) (ast : T) : PP Unit := do
  match proofKind with
  | .trusted => str "(* Let's skip that, you seem to have some faith. *)"
  | .skipped => str "(* You were too lazy to even write a spec for this function. *)"
  | _ =>
  let imports := match proofKind with
    | .manual (from_, file, _) => imports ++ [(from_, file)]
    | _ => imports
  openVbox 0; str "From refinedc.typing Require Import typing."; sp
  str "From "; str (CoqPath.toString coqPath); str " Require Import generated_code."; sp
  str "From "; str (CoqPath.toString coqPath); str " Require Import generated_spec."; sp
  for i in imports do ppImport i
  str "Set Default Proof Using \"Type\"."; sp; sp
  str "(* Generated from ["; str ast.sourceFile; str "]. *)"; sp
  openVbox 2; str "Section proof_"; str def_.name; str "."; sp
  str "Context `{!typeG Σ} `{!globalG Σ}."
  for s in ctxt do sp; str s; str "."
  let funcAnnot ← match def_.annot with
    | some a => pure a
    | none => assertFalse 1211 21
  if def_.args.length != funcAnnot.args.length then
    panicNoPos "Argument number missmatch between code and spec."
  str "\n"; sp; str "(* Typing proof for ["; str def_.name; str "]. *)"; sp
  -- all globals, including those needed for inlined functions
  let (usedGlobals, usedFunctions) :=
    let merge (a b : List String × List String) : List String × List String :=
      (dedup (a.1 ++ b.1), dedup (a.2 ++ b.2))
    def_.deps.2.foldl (fun acc f =>
      match ast.functions.lookup f with
      | some (.fdef d) => if isInlined d then merge acc d.deps else acc
      | _ => acc) def_.deps
  let deps := usedGlobals ++ usedFunctions
  let ppArgs (xs : List String) : PP Unit := do
    let xs := xs.map (fun s => "global_" ++ s)
    match xs with
    | [] => pure ()
    | _ => do str " ("; ppSep " " str xs; str " : loc)"
  let ppContext := ppAsBinders str (ppSimpleCoqExpr true)
  openVbox 2; str "Lemma type_"; str def_.name; ppArgs deps; str " "; ppContext funcAnnot.context; str " :"; sp
  let pfx := if usedFunctions.isEmpty then "⊢ " else ""
  let ppImpl (d : FuncDef) : PP Unit := do
    let (ug, uf) := d.deps
    let wrap := !ug.isEmpty || !uf.isEmpty
    if wrap then str "("
    str "impl_"; str d.name
    for g in ug do str " global_"; str g
    for f in uf do str " global_"; str f
    if wrap then str ")"
  for g in usedGlobals do
    str "global_locs !! \""; str g; str "\" = Some global_"; str g; str " →"; sp
  let ppProd := ppAsProd (ppSimpleCoqExpr true)
  for g in usedGlobals do
    match ast.globalVars.lookup g with
    | some (some gt) =>
      let (pn, pt) := gt.parameters.unzip
      str "global_initialized_types !! \""; str g; str "\" = "
      str "Some (GT ("; ppProd pt; str ") (λ '"; ppAsTuple str pn; str ", "; ppTypeExprRec none .none gt.type; str " : type)%I) →"; sp
    | _ => pure ()
  for f in usedFunctions do
    let inlinedDef : Option FuncDef := match ast.functions.lookup f with
      | some (.fdef d) => if isInlined d then some d else none
      | _ => none
    let contextInstantiations : List CoqExpr ←
      if f == def_.name then pure (funcAnnot.context.map (fun (name, _) => CoqExpr.ident name))
      else match ast.functions.lookup f with
        | some d =>
          let items := getContextItems d
          let insts := items.map (fun name => funcAnnot.instantiations.lookup name)
          if insts.all Option.isSome then pure (insts.filterMap id)
          else panicNoPos s!"Context instantiation unsuccessful for function [{def_.name}]."
        | none => pure []
    str "global_"; str f; str " ◁ᵥ global_"; str f; str " @ "
    match inlinedDef with
    | some d => do str "inline_function_ptr "; ppImpl d
    | none =>
      if contextInstantiations.isEmpty then do str "function_ptr type_of_"; str f
      else do str "function_ptr (type_of_"; str f; str " "; ppSep " " (ppSimpleCoqExpr true) contextInstantiations; str ")"
    str " -∗"; sp
  let contextNames := funcAnnot.context.map (·.1)
  str pfx; str "typed_function "; ppImpl def_; str " (type_of_"; str def_.name; str " "; ppSep " " str contextNames; str ")."; closeBox; sp
  match proofKind with
  | .manual (_, _, thm) =>
    str "Proof. refine "; str thm; str ". Qed."
    closeBox; sp; str "End proof_"; str def_.name; str "."; closeBox
  | _ =>
  let ppIntros (xs : List (Ident × CoqExpr)) : PP Unit := do
    match xs with
    | [] => str "[]"
    | [x] => str x.1
    | x :: xs => do
      for _ in xs do str "["
      str x.1
      for y in xs do str " "; str y.1; str "]"
  openVbox 2; str "Proof."; sp
  str "Local Open Scope printing_sugar."; sp
  str "start_function \""; str def_.name; str "\" ("; ppIntros funcAnnot.parameters; str ")"
  if !def_.vars.isEmpty || !def_.args.isEmpty then
    str " =>"
    for (x, _) in def_.args do str " arg_"; str x
    for (x, _) in def_.vars do str " local_"; str x
  str "."; sp
  if !funcAnnot.parameters.isEmpty then
    str "prepare_parameters ("; ppSep " " (fun (x, _) => str x) funcAnnot.parameters; str ")."; sp
  -- `pp_state_descr print_unused print_exist sd`
  let ppStateDescr (printUnused printExist : Bool) (sd : StateDescr) : PP Unit := do
    if printExist then
      for (id, e) in sd.exists_ do
        sp; str "∃ "; str id; str " : "; ppSimpleCoqExpr false e; str ","
    let used ← sd.invVars.mapM fun (id, ty) => do
      match def_.args.lookup id with
      | some layout =>
        if (def_.vars.lookup id).isSome then
          panicNoPos s!"[{id}] denotes both an argument and a local variable of function [{def_.name}]."
        let toplevelTy ← match (def_.args.findIdx? (fun (s, _) => s == id)).bind (fun i => funcAnnot.args[i]?) with
          | some t => pure t
          | none => assertFalse 1364 43
        let _ := toplevelTy -- `if ty = toplevel_ty then Panic.wrn …`: a warning only
        pure ("arg_" ++ id, (layout, some ty))
      | none =>
        match def_.vars.lookup id with
        | some layout => pure ("local_" ++ id, (layout, some ty))
        | none => panicNoPos s!"[{id}] is neither a local variable nor an argument."
    let unused ← do
      let unusedArgs ← (def_.args.filter (fun (id, _) => used.all (fun (v, _) => v != "arg_" ++ id))).mapM fun (id, layout) => do
        let ty ← match (def_.args.findIdx? (fun (s, _) => s == id)).bind (fun i => funcAnnot.args[i]?) with
          | some t => pure t
          | none => assertFalse 1392 43
        pure ("arg_" ++ id, (layout, some ty))
      let unusedVars := (def_.vars.filter (fun (id, _) => used.all (fun (v, _) => v != "local_" ++ id))).map
        fun (id, layout) => ("local_" ++ id, (layout, (none : Option TypeExpr)))
      pure (unusedArgs ++ unusedVars)
    let allVars := if printUnused then unused ++ used else used
    let mut first := true
    let ppSepStar : PP Bool := pure true
    let _ := ppSepStar
    match allVars, sd.constrs with
    | [], [] => str "True"
    | vs, cs =>
      for (id, (layout, tyOpt)) in vs do
        if first then first := false else str " ∗"
        match tyOpt with
        | none => do sp; str id; str " ◁ₗ uninit "; ppLayout true layout
        | some ty => do sp; str id; str " ◁ₗ "; ppTypeExpr ty
      for c in cs do
        if first then first := false else str " ∗"
        sp; ppConstr c
  let invs := collectInvs def_
  str "split_blocks (("
  for (id, annot) in invs do
    sp; str "  "; openVbox 2; str "<[ \""; str id; str "\" :="
    ppStateDescr true true annot
    closeBox; sp; str "]> $"
  sp; str "  ∅"; sp; str ")%I : gmap label (iProp Σ)) ("
  for hint in def_.hints do
    sp; str "  "; openVbox 2; str "IPROP_HINT "
    match hint.kind with
    | .block bid =>
      str "(BLOCK_PRECOND \""; str bid; str "\") (λ _ : unit,"
      ppStateDescr false true hint.annot
    | .assert id =>
      let (ei, et) := hint.annot.exists_.unzip
      str "(ASSERT_COND \""; int id; str "\") (λ "; ppEncodedPattName false ei; str " : "; ppAsProd (ppSimpleCoqExpr true) et; str ","; sp
      ppEncodedPattBindings ei
      ppStateDescr false false hint.annot
    sp; str ")%I ::"; closeBox
  sp; str "  @nil Prop"; sp; str ")."
  for id in "#0" :: invs.map (·.1) do
    sp; str "- repeat liRStep; liShow."
    sp; str "  all: print_typesystem_goal \""; str def_.name; str "\" \""; str id; str "\"."
  sp; str "Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; "
  str "normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook."
  let isAll (t : String) : Bool :=
    let isSelector (s : String) : Bool :=
      s == "all" || s.toList.all (fun c => c.isDigit || c == ' ' || c == ',' || c == '-')
    match t.splitOn ":" with
    | [] => false
    | s :: _ => isSelector (CommentAnnot.camlTrim s)
  let rec ppTacticsAll : List String → PP (List String)
    | t :: ts => if isAll t then do sp; str t; ppTacticsAll ts else pure (t :: ts)
    | [] => pure []
  let tacticsItems ← ppTacticsAll funcAnnot.tactics
  for t in tacticsItems do sp; str "+ "; str t
  sp; str "all: print_sidecondition_goal \""; str def_.name; str "\"."
  sp; str "Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal \""; str def_.name; str "\"."
  closeBox; sp; str "Qed."
  closeBox; sp; str "End proof_"; str def_.name; str "."; closeBox

/-- `write` for the code and spec modes: `Format.fprintf (formatter_of_buffer b) "%a@." pp ast`; the text (or the
printer's exit) and the warnings `Panic.wrn` wrote while printing, up to the exit. -/
def renderWithWarnings (ctx : Ctx) (pp : PP Unit) : Except PpError String × Array String :=
  let run : StateM PState (Except PpError Unit) := (pp.run ctx).run
  let (r, st) := run.run { fmt := Format.initial }
  match r with
  | .ok _ =>
    let (_, fmt) := (Format.printNewline : FormatM Unit).run st.fmt
    (.ok fmt.out, st.warnings)
  | .error e => (.error e, st.warnings)

/-- `renderWithWarnings`'s text alone. -/
def render (ctx : Ctx) (pp : PP Unit) : Except PpError String := (renderWithWarnings ctx pp).1

end RefinedCFrontend.CoqPp
