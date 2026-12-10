import RefinedCFrontend.SourceLayout
import AilSyntax
import GenTypes
import GenTypesAux
import AilTypesAux
import Ctype
import IntegerType
import Symbol
import Annot
import Cabs_to_ail
import CerbLocation
import Builtins
import Cmm_csem
import ErrorMonad
import Implementation
import CerberusImpl
import RefinedCFrontend.CoqAst
import RefinedCFrontend.RcAnnot
import RefinedCFrontend.Location
import RefinedCFrontend.LineMap
import RefinedCFrontend.HafniumImpl
import RefinedCFrontend.ExtraAnalysis
import RefinedCFrontend.OCaml.Hashtbl
/-!
# RefinedCFrontend.AilToCoq — `frontend/ail_to_coq.ml` (RefinedC 2e89846b), like for like in the upstream-compatible mode

The translation of typed Ail to the Coq AST: the same functions and the same case analysis, and in the
upstream-compatible mode (`--compat`) the same rejection sites with the same messages, apart from the inputs that
`frontend/NORMALISATION.md` lists as refused. Two corrections apply in both modes (D1 and D2 of that file). The default
mode departs further from upstream where that file says (the promotion of unary operands, the `const` refusals, the
stricter analyses), and both modes reject cerberus-lean's `Byte` ctype (below). The OCaml's globals (`coq_locs`, `rc_locs`, `local_vars`, `used_globals`,
`used_functions`, `hints`, the block/assert counters, `global_fun_decls`, `global_tag_defs`) are the state of the
monad `M`; `panic`/`not_impl`/`forbidden` and `assert false` are its errors. Discarded RefinedC annotations are errors in both output modes.
THE EVALUATION ORDER IS TRANSCRIBED: every `register_loc`/`noloc` consumes the next `loc_N` key of the printed
file, so `let`-sequencing, `List.map`/`mapi`/`iter` (left to right), `List.fold_right` (right to left) and the
right-to-left evaluation of OCaml tuples are kept as written. The switch data `ref`s of `translate_block` are cells
in the state (`swDatas`, `caseRefs`), the `swstk` list holds their indices.

Findings against cerberus-lean's Ail (first met at its commit 854aaeb65; the pin is in `frontend/lakefile.lean`): `ctype` has a `Byte`
constructor (upstream 41430e298) that RefinedC's Cerberus f11e6b33 does not — rejected here at every site that
matches a `ctype`, with a message naming the finding; `AilEgeneric` carries the typing's selected index (upstream
881feaebe) — rejected as in the OCaml (`not_impl "expr generic"`).
-/

namespace RefinedCFrontend.AilToCoq

open RefinedCFrontend.CoqAst RefinedCFrontend.RcAnnot RefinedCFrontend.OCaml

abbrev TypedAil := ail_program genTypeCategory
abbrev AilExpr := expression genTypeCategory
abbrev AilStmt := statement genTypeCategory
abbrev CType := ctype
abbrev Loc := CerbLocation.Loc

/-! ## The monad -/

/-- The frontend's fatal exits: `Panic.panic loc` / `Panic.panic_no_pos` (`exit 1`), and the OCaml exceptions
nothing catches — `assert false` (`Assert_failure`, with the OCaml site's line and column), `failwith` (`Failure`),
`Not_found`, `Division_by_zero` — which `main.ml`'s Cmdliner reports as an internal error (exit 125): `uncaught`
carries `Printexc.to_string`'s text. `unreachable` is an arm the Lean match needs where the OCaml's types or guards
exclude the case (no OCaml site): an internal error of the port, never a verdict. -/
inductive TransError where
  | panic (loc : Loc) (msg : String)
  | panicNoPos (msg : String)
  | uncaught (exn : String)
  | unreachable (site : String)

/-- `Panic`'s `exit 1`; Cmdliner's `Cmd.Exit.internal_error` (125) for an uncaught exception. -/
def TransError.exitCode : TransError → UInt32
  | .panic _ _ | .panicNoPos _ => 1
  | .uncaught _ | .unreachable _ => 125

/-- The stderr text: `Panic.panic`'s `[loc] msg`; Cmdliner's internal-error report without its backtrace (the ANSI
colour codes of both are not emitted). -/
def TransError.render : TransError → String
  | .panic loc msg => s!"[{CerbLocation.stringFromLocation loc}] {msg}"
  | .panicNoPos msg => msg
  | .uncaught exn => s!"refinedc-frontend: internal error, uncaught exception:\n          {exn}"
  | .unreachable site =>
    s!"refinedc-frontend: internal error: the arm {site} is unreachable by the OCaml's types or guards"

/-- The switch data `ref` of `AilSswitch`: `(cases_map, cur_label, next_label, default)`; the `case_ref`s are
indices into `State.caseRefs`. -/
structure SwData where
  casesMap : List (String × Nat)
  curLabel : String
  nextLabel : String
  default : Option Nat
  deriving Inhabited

structure State where
  coqLocs : Location.Pool := Location.Pool.make
  rcLocs : Location.Pool := Location.Pool.make
  localVars : Hashtbl String (Bool × CType) := Hashtbl.create 17
  usedGlobals : Hashtbl String Unit := Hashtbl.create 5
  usedFunctions : Hashtbl String Unit := Hashtbl.create 5
  hints : List Hint := []
  blockCounter : Int := -1
  assertCounter : Int := -1
  globalFunDecls : List (String × (CType × List (qualifiers × CType × Bool) × attributes)) := []
  globalTagDefs : List sigma_tag_definition := []
  /-- The Cerberus symbols of the current function's parameters and locals (`localVars` is keyed by name only). -/
  localSyms : List sym := []
  /-- Source obligations from the pipeline, including ones AIL cannot retain. -/
  sourceLayout : SourceLayout
  inlineStructs : List String := []
  /-- the sigma's `enum_definitions`: the enum registry `HafniumImpl.typeof_enum` reads -/
  enumDefs : HafniumImpl.EnumDefs := fmapEmpty
  /-- the preprocessed-line inversion -/
  lineMap : LineMap.LineMap
  /-- `//@rc::skip_body` names: definitions to treat as prototypes. -/
  skipBodies : List String := []
  /-- line-map findings (a position with no or several preimages), reported by the caller -/
  findings : Array String := #[]
  /-- The upstream-compatible mode (`--compat`, and always with the Coq back-end): where RefinedC's frontend has a bug
  this port fixes, refuse instead of translating differently (except the corrections D1 and D2, which both modes
  translate), and run RefinedC's extra analyses as it has them (warnings). Otherwise the default mode: the fix is translated and the stricter analyses refuse. -/
  compat : Bool := false
  /-- `--no-extra-analysis` (the upstream-compatible mode only): RefinedC's two analyses do not run. -/
  noAnalysis : Bool := false
  /-- what each `while` and `do` statement's annotations are, for `ExtraAnalysis.reentered`: the statement's
  location, whether it is annotated `rc::block`, the variables its `rc::inv_vars` names -/
  loopAnnots : List (Loc × Bool × List String) := []
  /-- the warnings of the extra analyses, printed by the caller as `[loc] Warning: text` -/
  warnings : Array (Loc × String) := #[]
  swDatas : Array SwData := #[]
  caseRefs : Array (Option Stmt) := #[]
  /-- the coq-pool keys of the PARSED labeled statements (`case`, `case … ... …`, `default`, a user `label:`; not the
  desugarer's `__cerb_…` labels): the locations N2 of NORMALISATION.md applies to (upstream 853a61ab3) -/
  labeledLocs : Array Nat := #[]
  /-- the enclosing construct's resolved region (raw line, 0-based column), the tie-break of `LineMap.resolve` -/
  encl : Option ((Nat × Nat) × (Nat × Nat)) := none

/-- The translation monad: the OCaml's globals as the state, its exits as the error; `ExceptT` over the state so
that an exit keeps the state, including source-location findings. -/
abbrev M := ExceptT TransError (StateM State)

def panic {α : Type} (loc : Loc) (msg : String) : M α := throw (.panic loc msg)
def panicNoPos {α : Type} (msg : String) : M α := throw (.panicNoPos msg)
def notImpl {α : Type} (loc : Loc) (msg : String) : M α := panic loc ("Not implemented: " ++ msg)
def forbidden {α : Type} (loc : Loc) (msg : String) : M α := panic loc ("Forbidden: " ++ msg)
/-- An OCaml `assert false` at `file:line:col` (the `assert` keyword's 0-based column). -/
def assertFalse {α : Type} (file : String) (line col : Nat) : M α := throw (.uncaught (assertFailure file line col))
/-- An exception the OCaml lets escape, as `Printexc.to_string` prints it. -/
def uncaught {α : Type} (exn : String) : M α := throw (.uncaught exn)
/-- A Lean-only arm (the doc of `TransError`). -/
def unreachable {α : Type} (site : String) : M α := throw (.unreachable site)

/-- Refuse to generate a specification when an annotation would be discarded. -/
def discardedAnnotation {α : Type} (lopt : Option Loc) (msg : String) : M α := do
  let pfx := match lopt with | some l => s!"[{CerbLocation.stringFromLocation l}] " | none => ""
  panicNoPos (pfx ++ "Cannot translate annotation: " ++ msg)

def finding (msg : String) : M Unit := modify fun st => { st with findings := st.findings.push msg }
/-- A finding recorded once (the OCaml re-reads a declaration's annotations at every use: the same text repeats). -/
def findingOnce (msg : String) : M Unit :=
  modify fun st => if st.findings.contains msg then st else { st with findings := st.findings.push msg }

/-- RefinedC applies unary `+`, `-` and `~` at the operand's type and gives the result the expression's (promoted)
type, with no conversion between them: every proof about it is stuck. The upstream-compatible mode refuses it, named;
the default mode translates the promotion (`promotedOperand`; NORMALISATION.md). -/
def unpromotedUnary {α : Type} (loc : Loc) : M α :=
  notImpl loc "unary +, - or ~ on an operand narrower than int (upstream RefinedC omits the integer promotion of the operand, and the upstream-compatible mode does not translate it differently: cast the operand to int, or translate without --compat)"

/-- The type at which a unary `+`, `-` or `~` is applied, given the operand's operation type `ty` and the
expression's `resTy`, and whether the operand must first be converted to it. C17 6.5.3.3: the integer promotions are
performed on the operand and the result has the promoted type, which is the expression's type; 6.3.1.1¶2 converts a
`_Bool` or an integer narrower than `int` to `int`. The same type, nothing to convert. An integer or `_Bool` operand
of an integer expression: converted, as the operands of the binary operators are (the default mode). Anything else,
and every difference in the upstream-compatible mode, is refused. -/
def promotedOperand (loc : Loc) (ty : OpType) (resTy : Option OpType) : M (OpType × Bool) := do
  if resTy == some ty then return (ty, false)
  match ty, resTy with
  | .opInt _, some (.opInt rt) | .opBool, some (.opInt rt) =>
    if (← get).compat then unpromotedUnary loc else pure (.opInt rt, true)
  | _, _ => unpromotedUnary loc

/-- The `Byte` ctype of cerberus-lean (upstream 41430e298): absent from RefinedC's Cerberus, so no RefinedC
rejection site exists for it — rejected here, named. -/
def byteFinding {α : Type} (loc : Loc) (fn : String) : M α :=
  notImpl loc s!"{fn} (Byte) [finding: a ctype of cerberus-lean absent from RefinedC's Cerberus f11e6b33, upstream 41430e298]"

/-! ## Short names (`ail_to_coq.ml:14-69`) -/

def cTypeOfTypeCat : typeCategory → CType
  | .LValueType _ c _ => c
  | .RValueType c => c

/-- `to_type_cat`: `GenTypesAux.interpret_genTypeCategory loc hafniumIntImpl tc`; the reader arguments are the
sigma's enum map and the EMPTY tag map (`Tags` is unset when RefinedC's frontend runs). -/
def toTypeCat (tc : genTypeCategory) : M typeCategory := do
  let st ← get
  match (letI : CerberusImpl.ImplProfile := RefinedCFrontend.HafniumImpl.profile;
      runErrorMonad (interpret_genTypeCategory st.enumDefs fmapEmpty CerbLocation.unknown (HafniumImpl.intImpl st.enumDefs) tc)) with
  | .inr tc => pure tc
  | .inl _ => assertFalse "frontend/ail_to_coq.ml" 25 24

/-- `gen_type_to_c_type`. -/
def genTypeToCType (gt : genType) : M CType := do
  let st ← get
  match (letI : CerberusImpl.ImplProfile := RefinedCFrontend.HafniumImpl.profile;
      runErrorMonad (interpret_genType st.enumDefs fmapEmpty CerbLocation.unknown (HafniumImpl.intImpl st.enumDefs) gt)) with
  | .inr c => pure c
  | .inl _ => assertFalse "frontend/ail_to_coq.ml" 33 26

def tcOf (e : AilExpr) : M typeCategory :=
  match e with | .AnnotatedExpression ty _ _ _ => toTypeCat ty

def locOf (e : AilExpr) : Loc :=
  match e with | .AnnotatedExpression _ _ loc _ => loc

/-- `Pp_symbol.to_string_pretty` (debug level 0). -/
def symToStr : sym → String
  | .Symbol _ n sd =>
    match sd with
    | .SD_Id s | .SD_ObjectAddress s | .SD_FunArgValue s => s
    | .SD_unnamed_tag _ => "__cerbty_unnamed_tag_" ++ toString n
    | .SD_CN_Id s => s
    | _ => "a_" ++ toString n

def idToStr : identifier → String | .Identifier _ s => s
def locOfId : identifier → Loc | .Identifier l _ => l

/-- Find a tag used without its inline field wrapper before layout erases pointee types. -/
private partial def inlineTagIn (tags : List String) : CType → Option String
  | .Ctype _ (.Struct sym) =>
    let id := symToStr sym
    if tags.contains id then some id else none
  | .Ctype _ (.Pointer _ ty) | .Ctype _ (.Array0 ty _) | .Ctype _ (.Atomic ty)
  | .Ctype _ (.FunctionNoParams (_, ty)) => inlineTagIn tags ty
  | .Ctype _ (.Function (_, ret) args _) =>
    (inlineTagIn tags ret).orElse fun _ => args.findSome? fun (_, ty, _) => inlineTagIn tags ty
  | .Ctype _ (.Union0 _) | .Ctype _ (.Basic _) | .Ctype _ .Void0 | .Ctype _ .Byte => none

private def checkIndependentType (loc : Loc) (site : String) (cty : CType) : M Unit := do
  let tags := (← get).inlineStructs
  unless tags.isEmpty do
    if let some tag := inlineTagIn tags cty then
      discardedAnnotation (some loc) s!"Inline struct [{tag}] has no independent model for {site}."

/-! ## Locations (`register_loc`, `register_str_loc`, `noloc`) -/

/-- The preprocessed line of a position: the line map's preimages of `(file, source line)`, disambiguated by
`LineMap.resolve`; no preimage is a finding (the source line is used), a residual ambiguity a finding. -/
def rawLine (p : CerbLocation.Pos) (isEnd : Bool) (notBefore : Option (Nat × Nat) := none) : M Nat := do
  let st ← get
  let cands := LineMap.preimages st.lineMap p.file p.line
  match LineMap.resolve st.lineMap cands p.col isEnd notBefore st.encl with
  | (some k, false) => pure k
  | (some k, true) =>
    finding s!"line map: {cands.length} preprocessed lines for {p.file}:{p.line}:{p.col} ({k} used)"
    pure k
  | (none, _) =>
    finding s!"line map: no preprocessed line for {p.file}:{p.line} (source line used)"
    pure p.line

/-- `Cerb_location.to_cartesian_raw`: `(pos_lnum - 1, column - 1)` of the lexing positions. -/
def toCartesianRaw (loc : Loc) : M (Option ((Int × Int) × (Int × Int))) := do
  let point (p : CerbLocation.Pos) (isEnd : Bool) (notBefore : Option (Nat × Nat)) : M (Int × Int × Nat) := do
    let k ← rawLine p isEnd notBefore
    pure ((k : Int) - 1, (p.col : Int) - 1, k)
  match loc with
  | .point p => let (l, c, _) ← point p false none; pure (some ((l, c), (l, c)))
  | .region p1 p2 _ =>
    let (l1, c1, k1) ← point p1 false none
    let (l2, c2, _) ← point p2 true (some (k1, p1.col - 1))
    pure (some ((l1, c1), (l2, c2)))
  | _ => pure none

/-- Run `m` with the enclosing region set to `r` (restored after). -/
def withEncl {α : Type} (r : Option ((Nat × Nat) × (Nat × Nat))) (m : M α) : M α := do
  let saved := (← get).encl
  modify fun st => { st with encl := r }
  let a ← m
  modify fun st => { st with encl := saved }
  pure a

/-- The resolved region of a coq-pool key (`none` for a key without data). -/
def regionOf (l : Location.T) : M (Option ((Nat × Nat) × (Nat × Nat))) := do
  match Location.get (← get).coqLocs l with
  | some d => pure (some ((d.line1.toNat, d.col1.toNat), (d.line2.toNat, d.col2.toNat)))
  | none => pure none

/-- `Location.none coq_locs` (a key of the coq pool, no data). -/
def noneCoq : M Location.T := do
  let st ← get
  let (k, p) := Location.none st.coqLocs
  set { st with coqLocs := p }
  pure k

/-- `Location.make f l1 c1 l2 c2 pool`. -/
def makeLoc (useRc : Bool) (f : String) (l1 c1 l2 c2 : Int) : M Location.T := do
  let st ← get
  if useRc then
    let (k, p) := Location.make f l1 c1 l2 c2 st.rcLocs
    set { st with rcLocs := p }
    pure k
  else
    let (k, p) := Location.make f l1 c1 l2 c2 st.coqLocs
    set { st with coqLocs := p }
    pure k

/-- `register_loc p loc` (the no-position arm uses `coq_locs` whatever `p` is, as written). -/
def registerLoc (useRc : Bool) (loc : Loc) : M Location.T := do
  let fname := CerbLocation.getFilename loc
  let cart ← toCartesianRaw loc
  match fname, cart with
  | some f, some ((l1, c1), (0, 0)) => makeLoc useRc f l1 c1 l1 c1
  | some f, some ((l1, c1), (l2, c2)) => makeLoc useRc f l1 c1 l2 c2
  | _, _ => noneCoq

/-- `register_str_loc`. -/
def registerStrLoc (useRc : Bool) (loc : Loc) : M Location.T := do
  let fname := CerbLocation.getFilename loc
  let cart ← toCartesianRaw loc
  match fname, cart with
  | some f, some ((l1, c1), (l2, c2)) => makeLoc useRc f l1 (c1 + 1) l2 (c2 - 1)
  | _, _ => noneCoq

def mklocE (e : ExprAux) (l : Location.T) : Expr := .mk e l
def mklocS (s : StmtAux) (l : Location.T) : Stmt := .mk s l
def nolocE (e : ExprAux) : M Expr := do pure (.mk e (← noneCoq))
def nolocS (s : StmtAux) : M Stmt := do pure (.mk s (← noneCoq))

/-- `collect_rc_attrs`: `List.fold_left` consing (the result is in reverse attribute order). -/
def collectRcAttrs : attributes → M (List RcAttr)
  | .Attrs attrs => do
    let mut acc : List RcAttr := []
    for a in attrs do
      match a.attr_ns.map idToStr with
      | some "rc" =>
        let (loc, id) := match a.attr_id with | .Identifier l s => (l, s)
        let idLoc ← registerLoc true loc
        let rcAttrId : Location.Located String := ⟨id, idLoc⟩
        let mut args : List RcAttrArg := []
        for (aloc, s, pieces) in a.attr_args do
          -- Cerberus preserves a non-string argument clause as tokens with no literal pieces.
          if pieces.isEmpty then
            discardedAnnotation (some aloc) s!"Attribute [rc::{id}] expects plain string literal arguments."
          let vloc ← registerStrLoc true aloc
          let value : Location.Located String := ⟨s, vloc⟩
          let mut ps : List (Location.Located String) := []
          for (ploc, pstr) in pieces do
            let l ← registerStrLoc true ploc
            ps := ps ++ [⟨pstr, l⟩]
          args := args ++ [{ value, pieces := ps }]
        acc := { id := rcAttrId, args } :: acc
      | _ => pure ()
    return acc

/-- An AIL attribute slot for which the exporter has no RefinedC interpretation. -/
private def rejectUnsupportedRcAttrs (site : String) (attrs : attributes) : M Unit := do
  let .Attrs entries := attrs
  for attr in entries do
    if attr.attr_ns.map idToStr == some "rc" then
      discardedAnnotation (some (locOfId attr.attr_id))
        s!"Unsupported placement {site} for [rc::{idToStr attr.attr_id}]."

/-! ## Types and layouts (`translate_int_type`, `layout_of`, …) -/

/-- `DefaultImpl.typeof_enum` (`HafniumImpl.impl.typeof_enum`): an unregistered enum is its `failwith`, an
uncaught `Failure` (the symbol as `Symbol.show_symbol` prints it). -/
def hTypeofEnum (tag : sym) : M integerType := do
  match HafniumImpl.typeofEnum (← get).enumDefs tag with
  | some i => pure i
  | none => uncaught s!"Failure(\"Ocaml_implementation.typeof_enum: '{show_symbol tag}' was not registered\")"
/-- `HafniumImpl.impl.sizeof_ity` / `alignof_ity`: `DefaultImpl`'s `normalise_integerType_` resolves an enum
through `typeof_enum` first, whose `failwith` for an unregistered enum escapes (above). -/
def hSizeofIty (ity : integerType) : M (Option Nat) := do
  if let .Enum0 tag := ity then discard (hTypeofEnum tag)
  return HafniumImpl.sizeofIty (← get).enumDefs ity
def hAlignofIty (ity : integerType) : M (Option Nat) := do
  if let .Enum0 tag := ity then discard (hTypeofEnum tag)
  return HafniumImpl.alignofIty (← get).enumDefs ity

/-- `translate_int_type`. -/
partial def translateIntType (loc : Loc) (i : integerType) : M (Option IntType) := do
  let sizeOfBaseType (signed : Bool) (i : integerBaseType) : M IntType := do
    match i with
    | .IntN_t _ => notImpl loc "size_of_base_type (IntN_t)"
    | .Int_leastN_t _ => notImpl loc "size_of_base_type (Int_leastN_t)"
    | .Int_fastN_t _ => notImpl loc "size_of_base_type (Int_fastN_t)"
    | .Intmax_t => notImpl loc "size_of_base_type (Intmax_t)"
    | .Intptr_t => pure (.itIntptr_t signed)
    | .Ichar | .Short | .Int_ | .Long | .LongLong =>
      let ity := if signed then integerType.Signed i else integerType.Unsigned i
      match ← hSizeofIty ity with
      | some 1 => pure (.itI8 signed)
      | some 2 => pure (.itI16 signed)
      | some 4 => pure (.itI32 signed)
      | some 8 => pure (.itI64 signed)
      | some p => notImpl loc s!"unknown integer precision: {p}"
      | none => assertFalse "frontend/ail_to_coq.ml" 115 17
  match i with
  | .Char0 => some <$> sizeOfBaseType HafniumImpl.implSignedChar .Ichar
  | .Bool0 => pure none
  | .Signed i => some <$> sizeOfBaseType true i
  | .Unsigned i => some <$> sizeOfBaseType false i
  | .Enum0 s => translateIntType loc (← hTypeofEnum s)
  | .Wchar_t => notImpl loc "layout_of (Wchar_t)"
  | .Wint_t => notImpl loc "layout_of (Win_t)"
  | .Size_t => pure (some (.itSize_t false))
  | .Ptrdiff_t => pure (some .itPtrdiff_t)
  | .Ptraddr_t => notImpl loc "layout_of (Ptraddr_t)"

/-- `layout_of fa c_ty` (`fa` is captured by the inner recursion, as written). -/
partial def layoutOf (fa : Bool) (cty : CType) : M Layout := do
  let layoutOfIntType (loc : Loc) (i : integerType) : M Layout := do
    match ← translateIntType loc i with
    | some it => pure (.lInt it)
    | none => pure .lBool
  let rec go : CType → M Layout
    | .Ctype annots c => do
      let loc := get_loc_ annots
      match c with
      | .Void0 => pure .lVoid
      | .Basic (.Integer i) => layoutOfIntType loc i
      | .Basic (.Floating _) => notImpl loc "layout_of (Basic float)"
      | .Array0 _ _ =>
        if fa then pure .lPtr
        else match c with
          | .Array0 _ none => pure .lPtr
          | .Array0 c (some n) => do pure (.lArray (← go c) (toString n))
          | _ => unreachable "layout_of (an Array arm after the `when fa` guard)"
      | .FunctionNoParams _ | .Function _ _ _ => pure .lPtr
      | .Pointer _ _ => pure .lPtr
      | .Atomic (.Ctype _ (.Struct _)) | .Atomic (.Ctype _ (.Union0 _)) =>
        notImpl loc "layout of an atomic struct or union"
      | .Atomic c => go c
      | .Struct s => pure (.lStruct (symToStr s) false)
      | .Union0 s => pure (.lStruct (symToStr s) true)
      | .Byte => byteFinding loc "layout_of"
  go cty

/-! ## The hashtables and counters (`local_vars`, `used_globals`, `used_functions`, `hints`, the ids) -/

def freshBlockId : M String := do
  let st ← get
  let c := st.blockCounter + 1
  set { st with blockCounter := c }
  pure s!"#{c}"

def freshAssertId : M Nat := do
  let st ← get
  let c := st.assertCounter + 1
  set { st with assertCounter := c }
  pure c.toNat

def isAtomic (c : CType) : Bool := is_atomic c
def isAtomicTc (tc : typeCategory) : Bool := isAtomic (cTypeOfTypeCat tc)

/-- `is_const_0`. -/
def isConst0 (e : AilExpr) : Bool :=
  match e with
  | .AnnotatedExpression _ _ _ (.AilEconst (.ConstantInteger (.IConstant i _ _))) => i == 0
  | _ => false

inductive MacroAnnotArg where
  | str (s : String)
  | expr (e : AilExpr)

/-- `macro_annot_to_list`. -/
partial def macroAnnotToList (e : AilExpr) : List MacroAnnotArg :=
  let getExpr (e : AilExpr) : MacroAnnotArg :=
    match e with
    | .AnnotatedExpression _ _ _ (.AilEarray_decay (.AnnotatedExpression _ _ _ (.AilEstr (_, strs)))) =>
      .str (String.join (strs.map (·.2)).flatten)
    | _ => .expr e
  match e with
  | .AnnotatedExpression _ _ _ (.AilEbinary e1 .Comma e2) => macroAnnotToList e1 ++ [getExpr e2]
  | _ => [getExpr e]

def isMacroAnnot (e : AilExpr) : Bool :=
  match macroAnnotToList e with
  | .str "rc_macro" :: _ => true
  | _ => false

def isExprAnnot (e : AilExpr) : Bool :=
  match macroAnnotToList e with
  | .str "rc_annot" :: _ => true
  | _ => false

/-- `get_function_type`. -/
partial def getFunctionType (loc : Loc) : CType → M (CType × List CType)
  | .Ctype _ c =>
    match c with
    | .Pointer _ c => getFunctionType loc c
    | .Function _ _ true => notImpl loc "variadic function call"
    | .Function (_, ret) ctys false => pure (ret, ctys.map (fun (_, x, _) => x))
    | _ => panic loc "Not a function expression."

/-- Reject use of a variadic prototype even when the call supplies just its
    fixed arguments, or the function is only referenced as a pointer. -/
private def checkFunctionReference (e : AilExpr) : M Unit := do
  if let .Ctype _ (.Function _ _ true) := cTypeOfTypeCat (← tcOf e) then
    notImpl (locOf e) "variadic function reference"

/-- `struct_data`. -/
def structData (e : AilExpr) : M (String × Bool) :=
  match e with
  | .AnnotatedExpression gtc _ _ _ =>
    match gtc with
    | .GenRValueType (.GenPointer _ (.Ctype _ (.Struct s))) => pure (symToStr s, false)
    | .GenLValueType _ (.Ctype _ (.Struct s)) _ => pure (symToStr s, false)
    | .GenRValueType (.GenPointer _ (.Ctype _ (.Union0 s))) => pure (symToStr s, true)
    | .GenLValueType _ (.Ctype _ (.Union0 s)) _ => pure (symToStr s, true)
    | .GenRValueType _ => assertFalse "frontend/ail_to_coq.ml" 239 55
    | .GenLValueType _ _ _ => assertFalse "frontend/ail_to_coq.ml" 240 55

/-- `struct_data_of_type`. -/
def structDataOfType : CType → M (String × Bool)
  | .Ctype _ c =>
    match c with
    | .Struct s => pure (symToStr s, false)
    | .Union0 s => pure (symToStr s, true)
    | _ => assertFalse "frontend/ail_to_coq.ml" 246 17

def stripExpr (e : AilExpr) : expression_ genTypeCategory :=
  match e with | .AnnotatedExpression _ _ _ e => e

/-- The existing lowering duplicates the destination expression. Ordinary
    reads can be duplicated only across another expression with no writes,
    calls, volatile accesses or synchronization. Check before erasing qualifiers. -/
private partial def repeatableExpr (allowReads : Bool) (e : AilExpr) : Bool := Id.run do
  let .AnnotatedExpression tc _ _ node := e
  if let .GenLValueType q ty _ := tc then
    if q.volatile || isAtomic ty then return false
  let check := repeatableExpr allowReads
  return match node with
    | .AilEident _ | .AilEconst _ | .AilEoffsetof .. | .AilEsizeof .. | .AilEalignof .. => true
    | .AilErvalue a => allowReads && check a
    | .AilEunary .PostfixIncr _ | .AilEunary .PostfixDecr _ => false
    | .AilEunary _ a | .AilEmemberof a _ | .AilEmemberofptr a _ | .AilEarray_decay a
    | .AilEcast _ _ a | .AilEannot _ a => check a
    | .AilEbinary a _ b => check a && check b
    | _ => false

private def checkUpdateAddress (lhs : AilExpr) (rhs : Option AilExpr) : M Unit := do
  let loc := locOf lhs
  let tc ← tcOf lhs
  if isAtomicTc tc then notImpl loc "atomic read-modify-write update"
  if let .LValueType q _ _ := tc then
    if q.volatile then notImpl loc "volatile read-modify-write update"
  let allowReads := rhs.all (repeatableExpr true)
  unless repeatableExpr allowReads lhs do
    notImpl loc "update requires single evaluation of the destination address"

/-- `function_decls`. -/
def functionDecls (decls : List sigma_declaration) : List (String × (CType × List (qualifiers × CType × Bool) × attributes)) :=
  decls.filterMap fun (id, (_, attrs, decl)) =>
    match decl with
    | .Decl_function _ (_, ty) args _ _ _ => some (symToStr id, (ty, args, attrs))
    | .Decl_object _ _ _ _ => none

/-- The fields of the tag definition named `id` (`List.find` on `global_tag_defs`; `Not_found` when absent). -/
def tagFields (id : String) : M (List (identifier × (attributes × Option alignment × qualifiers × CType))) := do
  let st ← get
  match st.globalTagDefs.find? (fun (s, _) => symToStr s == id) with
  | some (_, (_, _, .StructDef fs _)) => pure fs
  | some (_, (_, _, .UnionDef fs)) => pure fs
  | none => uncaught "Not_found"

mutual
/-- `tag_def_data`. -/
partial def tagDefData (loc : Loc) (id : String) : M (List (String × OpType)) := do
  let fs ← tagFields id
  fs.mapM fun (s, (_, _, _, cty)) => do pure (idToStr s, ← opTypeOf loc cty)

/-- `op_type_of`. -/
partial def opTypeOf (loc : Loc) : CType → M OpType
  | .Ctype _ c => do
    let opTypeOfIntType (loc : Loc) (i : integerType) : M OpType := do
      match ← translateIntType loc i with
      | some it => pure (.opInt it)
      | none => pure .opBool
    match c with
    | .Void0 => notImpl loc "op_type_of (Void)"
    | .Basic (.Integer i) => opTypeOfIntType loc i
    | .Basic (.Floating _) => notImpl loc "op_type_of (Basic float)"
    | .Array0 _ _ => notImpl loc "op_type_of (Array)"
    | .FunctionNoParams _ | .Function _ _ _ => notImpl loc "op_type_of (Function)"
    | .Pointer _ c => do pure (.opPtr (← layoutOf false c))
    | .Atomic c => do
      match ← opTypeOf loc c with
      | .opInt it => pure (.opInt it)
      | .opBool => pure .opBool
      | _ => notImpl loc "op_type_of (Atomic not an int)"
    | .Struct s => do
      let d ← tagDefData loc (symToStr s)
      pure (.opStruct (symToStr s) (d.map (·.2)))
    | .Union0 _ => notImpl loc "op_type_of (Union)"
    | .Byte => byteFinding loc "op_type_of"
end

/-- `ptr_op_type_of`. -/
def ptrOpTypeOf (e : AilExpr) : M OpType := do
  match cTypeOfTypeCat (← tcOf e) with
  | .Ctype _ (.Pointer _ c) => opTypeOf (locOf e) c
  | _ => assertFalse "frontend/ail_to_coq.ml" 299 33

def opTypeOfTc (loc : Loc) (tc : typeCategory) : M OpType := opTypeOf loc (cTypeOfTypeCat tc)

/-- `op_type_opt`. -/
partial def opTypeOpt (loc : Loc) : CType → M (Option OpType)
  | .Ctype _ c => do
    let opTypeOfIntType (loc : Loc) (i : integerType) : M OpType := do
      match ← translateIntType loc i with
      | some it => pure (.opInt it)
      | none => pure .opBool
    match c with
    | .Void0 => pure none
    | .Basic (.Integer i) => some <$> opTypeOfIntType loc i
    | .Basic (.Floating _) => pure none
    | .Array0 _ _ => pure none
    | .FunctionNoParams _ | .Function _ _ _ => pure none
    | .Pointer _ c => do pure (some (.opPtr (← layoutOf false c)))
    | .Atomic c => do
      match ← opTypeOpt loc c with
      | some (.opInt it) => pure (some (.opInt it))
      | some .opBool => pure (some .opBool)
      | _ => pure none
    | .Struct _ => pure none
    | .Union0 _ => pure none
    | .Byte => byteFinding loc "op_type_opt"

def opTypeTcOpt (loc : Loc) (tc : typeCategory) : M (Option OpType) := opTypeOpt loc (cTypeOfTypeCat tc)

/-- NORMALISATION.md D2 (a ratified departure from RefinedC's frontend): the goal type for an expression
in a pointer slot — a return, an assignment's right operand, a call argument — where upstream supplies one only for
`OpInt`/`OpBool` (`ail_to_coq.ml:1088–1091`, `:1126–1131`, `:757–758`, `:881–882`). C requires the expression converted
as if by assignment to the slot's type (C11 6.8.6.4¶3, 6.5.16.1¶2, 6.5.2.2¶7); an integer-typed expression there is a
null pointer constant (6.3.2.3¶3), and the conversion upstream omits is the one the explicit `(T *)0` gets: the slot's
`OpPtr` goal makes `translateExpr`'s end conversion emit `UnOp (CastOp PtrOp) (IntOp it) e`, which Caesium's `CastOpIP`
evaluates to `NULL_loc` and `type_cast_zero_ptr` types as `null`. Restricted to an `OpInt _` expression: a pointer-typed
expression keeps upstream RefinedC's `none` (no pointer-to-pointer cast, the identity in Caesium), so no source of the 57 moves
(the comparison shows it). -/
def nullConstGoal (slot : OpType) (e : AilExpr) : M (Option OpType) := do
  match ← opTypeTcOpt (locOf e) (← tcOf e) with
  | some (.opInt _) => pure (some slot)
  | _ => pure none

mutual
/-- `align_of`. -/
partial def alignOf (ty : CType) (memberLoc : Option Loc := none) : M Nat :=
  match ty with
  | .Ctype annots c => do
    let unwrap (o : Option Nat) : M Nat :=
      match o with
      | some n => pure n
      | none => panic (get_loc_ annots) "Undefined alignment requirement."
    -- An explicit member requirement needs a layout the exporter can justify.
    -- In particular, the upstream floating table is a placeholder and stripping
    -- _Atomic is not an ABI alignment rule for an atomic aggregate.
    if let some loc := memberLoc then
      match c with
      | .Basic (.Integer i) => discard <| translateIntType loc i
      | .Pointer .. | .Array0 .. | .Struct _ | .Union0 _ => pure ()
      | _ => notImpl loc "member alignment involving a type without a supported alignment model"
    match c with
    | .Void0 => pure 1
    | .Basic (.Integer i) => do unwrap (← hAlignofIty i)
    | .Basic (.Floating f) => unwrap (HafniumImpl.alignofFty f)
    | .Array0 c _ => alignOf c memberLoc
    | .FunctionNoParams _ | .Function _ _ _ => unwrap HafniumImpl.alignofPointer
    | .Pointer _ _ => unwrap HafniumImpl.alignofPointer
    | .Atomic c => alignOf c
    | .Struct s => alignOfStruct false s memberLoc
    | .Union0 s => alignOfStruct true s memberLoc
    | .Byte => byteFinding (get_loc_ annots) "align_of"

/-- `align_of_struct`. -/
partial def alignOfStruct (_isUnion : Bool) (id : sym) (memberLoc : Option Loc := none) : M Nat := do
  let fs ← tagFields (symToStr id)
  fs.foldlM (fun acc (_, (_, _, _, cty)) => do pure (max acc (← alignOf cty memberLoc))) 1

/-- `size_of`. -/
partial def sizeOf : CType → M Nat
  | .Ctype annots c => do
    let unwrap (o : Option Nat) : M Nat :=
      match o with
      | some n => pure n
      | none => panic (get_loc_ annots) "Undefined size."
    match c with
    | .Void0 => pure 1
    | .Basic (.Integer i) => do unwrap (← hSizeofIty i)
    | .Basic (.Floating f) => unwrap (HafniumImpl.sizeofFty f)
    | .Array0 _ none => unwrap HafniumImpl.sizeofPointer
    | .Array0 c (some n) => do pure ((← sizeOf c) * n.toNat)
    | .Function _ _ _ | .FunctionNoParams _ => unwrap HafniumImpl.sizeofPointer
    | .Pointer _ _ => unwrap HafniumImpl.sizeofPointer
    | .Atomic c => sizeOf c
    | .Struct s => sizeOfStruct false s
    | .Union0 s => sizeOfStruct true s
    | .Byte => byteFinding (get_loc_ annots) "size_of"

/-- `size_of_struct` (the `(align_of c_ty, size_of c_ty)` tuple is evaluated right to left). -/
partial def sizeOfStruct (isUnion : Bool) (s : sym) : M Nat := do
  let fs ← tagFields (symToStr s)
  let data ← fs.mapM fun (_, (_, _, _, cty)) => do
    let sz ← sizeOf cty
    let al ← alignOf cty
    pure (al, sz)
  if isUnion then
    pure (data.foldl (fun acc (_, sz) => max acc sz) 0)
  else
    let size := data.foldl (fun acc (align, sz) => acc + alignmentPadding acc align + sz) 0
    return size + alignmentPadding size (← alignOfStruct isUnion s)
end

/-- Run a reader (`rc_annot.ml`'s `*_annot`): its result, its ambiguity findings into the translation's. -/
def runAnnot {α : Type} (r : AnnotM α) : M (Except AnnotError α) := do
  let (res, log) := r.run.run #[]
  for f in log do findingOnce f
  pure res

/-- The `with Invalid_annot(err_loc, msg)` of `handle_invalid_annot`; a `loc_of_pos` location (`AnnotLoc.inPiece`)
is minted here as `rc_annot.ml:426` does (`Location.make file (line - 1) (col + i) …` of the piece's data, or
`Location.none` when it has none), the pool being the translation's. -/
def handleInvalidAnnotE {α : Type} (loc : Option Loc) : AnnotError → M α
  | .invalid (aloc, msg) => do
    let errLoc ← match aloc with
      | .key k => pure k
      | .inPiece pk i =>
        let st ← get
        match Location.get st.rcLocs pk with
        | none =>
          let (k, p) := Location.none st.rcLocs
          set { st with rcLocs := p }
          pure k
        | some d => makeLoc true d.file (d.line1 - 1) (d.col1 + i) (d.line1 - 1) (d.col1 + i)
    let st ← get
    match Location.get st.rcLocs errLoc with
    | none => discardedAnnotation loc s!"Invalid annotation.\n  → {msg}"
    | some d =>
      -- Departure (NORMALISATION.md, "Messages"): the pool holds the preprocessed line, as RefinedC's does, and
      -- RefinedC prints that; a refusal is read beside the source, so the line map's source line is printed here.
      let src (k : Int) : Int := (LineMap.lookup st.lineMap k.toNat).2
      let d := { d with line1 := src d.line1, line2 := src d.line2 }
      discardedAnnotation none s!"[{Location.ppData d}] Invalid annotation.\n  → {msg}"
  | .fatal exn => uncaught exn

/-- Interpret annotation errors at their source locations. -/
def handleInvalidAnnot {α : Type} (loc : Option Loc) (r : AnnotM α) : M α := do
  match ← runAnnot r with
  | .ok v => pure v
  | .error e => handleInvalidAnnotE loc e

/-- `memory_order_of_expr`. -/
def memoryOrderOfExpr (e : AilExpr) : M memory_order := do
  let i ← match stripExpr e with
    | .AilEconst (.ConstantInteger (.IConstant i _ _)) => pure i
    | _ => panic (locOf e) "Memory order is not an integer constant."
  if i < 0 then panic (locOf e) "Memory order is invalid (bad constant)."
  match decode_memory_order i.toNat with
  | some mo => pure mo
  | none => panic (locOf e) "Memory order is invalid (bad constant)."

/-- `integer_constant_to_string` (the `(max_int %a)` strings through `str_formatter`: no break can occur). -/
def integerConstantToString (loc : Loc) : integerConstant → M (String × Option IntType)
  | .IConstant i _ _ => pure (toString i, none)
  | .IConstantMax it => do
    let it ← getIntType it
    pure (s!"(max_int {it.toStr})", some it)
  | .IConstantMin it => do
    let it ← getIntType it
    pure (s!"(min_int {it.toStr})", some it)
where
  getIntType (it : integerType) : M IntType := do
    match ← translateIntType loc it with
    | some it => pure it
    | none => assertFalse "frontend/ail_to_coq.ml" 437 18

/-! ## Expressions (`translate_expr`, `translate_call`) -/

inductive CallPlace where
  | inExpr
  | inStmt

inductive CallRes where
  | simple (e : Expr) (es : List Expr)
  | atomicExpr (e : ExprAux)
  | atomicStore (ty : OpType) (e1 e2 : Expr)

instance : Inhabited CallRes := ⟨.atomicExpr (.val .void)⟩

/-- `List.mapi f` in the monad, left to right. -/
def mapiM {α β : Type} (f : Nat → α → M β) (l : List α) : M (List β) := do
  let mut out : Array β := #[]
  let mut i := 0
  for a in l do
    out := out.push (← f i a)
    i := i + 1
  return out.toList

/-- `List.nth l i` (`Failure "nth"` / `Invalid_argument` out of range). -/
def nth {α : Type} (l : List α) (i : Nat) : M α :=
  match l[i]? with
  | some a => pure a
  | none => uncaught "Failure(\"nth\")"

mutual
/-- `translate_expr lval goal_ty e`. -/
partial def translateExpr (lval : Bool) (goalTy : Option OpType) (e : AilExpr)
    (discardedAddress : Bool := false) : M Expr := do
  let tc ← tcOf e
  -- A projection is checked against its actual enclosing field by the exporters.
  -- RefinedC location annotations also take its address as a discarded statement.
  match stripExpr e with
  | .AilEmemberof .. | .AilEmemberofptr .. => pure ()
  | .AilEunary .Address _ => unless discardedAddress do
      checkIndependentType (locOf e) "an address expression" (cTypeOfTypeCat tc)
  | _ => checkIndependentType (locOf e) "an expression" (cTypeOfTypeCat tc)
  let mut resTy ← opTypeTcOpt (locOf e) tc
  let .AnnotatedExpression _bty _annots loc e_ := e
  let coqLoc ← registerLoc false loc
  let locate (x : ExprAux) : Expr := .mk x coqLoc
  let translate : AilExpr → M Expr := translateExpr lval none
  let savedEncl := (← get).encl
  match ← regionOf coqLoc with
  | some reg => modify fun st => { st with encl := some reg }
  | none => pure ()
  let mut r : Expr := default
  match e_ with
  | .AilEunary .Address e1 =>
    let e1 ← translateExpr true none e1
    r := locate (.addrOf e1)
  | .AilEunary .Indirection e1 => r ← translate e1
  | .AilEunary .Plus e1 =>
    let (ty, convert) ← promotedOperand loc (← opTypeOfTc (locOf e1) (← tcOf e1)) resTy
    r ← if convert then translateExpr lval (some ty) e1 else translate e1
  | .AilEunary op e1 =>
    let (ty, convert) ← promotedOperand loc (← opTypeOfTc (locOf e1) (← tcOf e1)) resTy
    let e1 ← if convert then translateExpr lval (some ty) e1 else translate e1
    let op ← match op with
      -- handled above (`ail_to_coq.ml:480-482`)
      | .Address => assertFalse "frontend/ail_to_coq.ml" 480 27
      | .Indirection => assertFalse "frontend/ail_to_coq.ml" 481 27
      | .Plus => assertFalse "frontend/ail_to_coq.ml" 482 27
      | .Minus => pure UnOp.negOp
      | .Bnot => pure UnOp.notIntOp
      | .PostfixIncr => forbidden loc "nested postfix increment"
      | .PostfixDecr => forbidden loc "nested postfix decrement"
    r := locate (.unOp op ty e1)
  | .AilEbinary e1 op e2 =>
    let ty1 ← opTypeOfTc (locOf e1) (← tcOf e1)
    let ty2 ← opTypeOfTc (locOf e2) (← tcOf e2)
    let (op, arithOp) : BinOp × Bool := match op with
      | .Eq1 => (.eqOp, false)
      | .Ne0 => (.neOp, false)
      | .Lt => (.ltOp, false)
      | .Gt => (.gtOp, false)
      | .Le => (.leOp, false)
      | .Ge => (.geOp, false)
      | .And0 => (.lazyAndOp, false)
      | .Or0 => (.lazyOrOp, false)
      | .Comma => (.commaOp, false)
      | .Arithmetic a =>
        let o : BinOp := match a with
          | .Mul0 => .mulOp | .Div0 => .divOp | .Mod0 => .modOp | .Add0 => .addOp
          | .Sub0 => .subOp | .Shl => .shlOp | .Shr => .shrOp | .Band => .andOp
          | .Bxor => .xorOp | .Bor => .orOp
        (o, true)
    -- `let (goal_ty, ty1, ty2) = …`: the shadowing `goal_ty` is unused in the branch
    let intLike (t : OpType) : Bool := match t with | .opBool | .opInt _ => true | _ => false
    let (ty1, ty2) ← match resTy with
      | some (.opInt rt) =>
        if intLike ty1 && intLike ty2 then
          if arithOp then pure (OpType.opInt rt, OpType.opInt rt)
          else
            let cTy1 := cTypeOfTypeCat (← tcOf e1)
            let cTy2 := cTypeOfTypeCat (← tcOf e2)
            let gt := usual_arithmetic (inject_type cTy1) (inject_type cTy2)
            let cTy ← genTypeToCType gt
            let ty ← opTypeOf loc cTy
            pure (ty, ty)
        else pure (ty1, ty2)
      | _ => pure (ty1, ty2)
    let e1 ← translateExpr lval (some ty1) e1
    let e2 ← translateExpr false (some ty2) e2
    r := locate (.binOp op ty1 ty2 e1 e2)
  | .AilEassign _ _ => forbidden loc "nested assignment"
  | .AilEcompoundAssign _ _ _ => notImpl loc "expr compound assign"
  | .AilEcond e1 (some e2) e3 =>
    if isConst0 e1 && isMacroAnnot e2 then
      match macroAnnotToList e2 with
      | _ :: .str name :: rest =>
        let (args, es) ← processRest translate loc rest
        let e3 ← translate e3
        r := locate (.macro name args es e3)
      | _ => notImpl loc "wrong macro"
    else if isConst0 e1 && isExprAnnot e2 then
      match macroAnnotToList e2 with
      | _ :: .str name :: _ =>
        resTy ← opTypeTcOpt (locOf e3) (← tcOf e3)
        let e3 ← translate e3
        r := locate (.annotExpr 1 (.ident name) e3)
      | _ => notImpl loc "wrong annot expr"
    else
      let ty ← opTypeOfTc (locOf e1) (← tcOf e1)
      let e1 ← translateExpr lval none e1
      let e2 ← translateExpr lval resTy e2
      let e3 ← translateExpr lval resTy e3
      r := locate (.ifE ty e1 e2 e3)
  | .AilEcond _ none _ => notImpl loc "GNU :? operator not implemented"
  | .AilEcast _ cTy e1 =>
    let voidPtr := match cTy with
      | .Ctype _ (.Pointer _ (.Ctype _ .Void0)) => true
      | _ => false
    if voidPtr && isConst0 e1 then
      let .AnnotatedExpression _ _ loc1 _ := e1
      let l ← registerLoc false loc1
      r := .mk (.val .null) l
    else
      -- `const` is not modelled: a local defined `const` is an ordinary object, so a store through a pointer that
      -- lost the qualifier is typed like any other, where C leaves it undefined. RefinedC accepts the cast; the
      -- default mode refuses it.
      if let (.Ctype _ (.Pointer from_ _), .Ctype _ (.Pointer to _)) := (cTypeOfTypeCat (← tcOf e1), cTy) then
        if from_.const && !to.const then
          -- (the upstream-compatible mode translates the cast as RefinedC does; `warn.ml` has no analysis of it)
          unless (← get).compat do
            let msg := "Forbidden: this cast removes const from the pointed-to type. The translation does not model const, so a write through the result to an object defined const would be proved, although its behaviour is undefined in C. Keep the pointed-to type const."
            if ExtraAnalysis.defaultModeRefuses then panic loc msg
            else modify fun st => { st with warnings := st.warnings.push (loc, msg) }
      let ty ← opTypeOfTc (locOf e1) (← tcOf e1)
      let opTy ← opTypeOf loc cTy
      let newLval := match ty, opTy with
        | .opInt _, .opPtr _ => false
        | _, _ => lval
      let e1 ← translateExpr newLval none e1
      r := locate (.unOp (.castOp opTy) ty e1)
  | .AilEcall f es =>
    let call ← translateCall .inExpr loc lval f es
    match call with
    | .atomicExpr x => r := locate x
    | .simple f es =>
      let c := locate (.call f es)
      r := if lval then locate (.lValue c) else c
    | .atomicStore _ _ _ => unreachable "translate_expr: Call_atomic_store in expression (the GADT `call_place`)"
  | .AilEassert _ => notImpl loc "expr assert nested"
  | .AilEoffsetof cTy is =>
    let (sn, fu) ← structDataOfType cTy
    r := locate (.offsetOf sn fu (idToStr is))
  | .AilEgeneric _ _ _ => notImpl loc "expr generic"
  | .AilEarray _ _ _ => notImpl loc "expr array"
  | .AilEstruct sym fs =>
    if lval then notImpl loc "Struct initializer not supported in lvalue context"
    let stId := symToStr sym
    let map ← tryCatch (tagDefData loc stId) (fun err => match err with
      | .uncaught "Not_found" => assertFalse "frontend/ail_to_coq.ml" 617 63
      | e => throw e)
    let fs := fs.filterMap (fun (id, eo) => eo.map (fun e => (idToStr id, e)))
    let fs ← fs.mapM fun (id, e) => do
      let ty ← match map.lookup id with
        | some ty => pure ty
        | none => assertFalse "frontend/ail_to_coq.ml" 624 61
      let e ← translateExpr lval (some ty) e
      pure (id, e)
    r := locate (.struct stId fs)
  | .AilEunion _ _ _ => notImpl loc "expr union"
  | .AilEcompound _ _ e1 =>
    -- `AilEcompound(q,c_ty,e) -> translate e (* FIXME? *)` (ail_to_coq.ml:631): right for a struct value, whose
    -- initialiser is the value. A scalar compound literal is an object: `&(int){3}` came out as the address of the
    -- integer 3 and `(int){3}` as a load from it. Refused, named, in both modes (an array or a union is refused by
    -- its initialiser's arm).
    match stripExpr e1 with
    | .AilEstruct .. | .AilEarray .. | .AilEunion .. => r ← translate e1
    | _ => notImpl loc "a compound literal of scalar type (only a struct compound literal used as a value is translated: declare a variable instead)"
  | .AilEmemberof e1 id =>
    if !lval then assertFalse "frontend/ail_to_coq.ml" 633 25
    let (sn, fu) ← structData e1
    let e1 ← translate e1
    r := locate (.getMember e1 sn fu (idToStr id))
  | .AilEmemberofptr e1 id =>
    let (sn, fu) ← structData e1
    let e1 ← translate e1
    r := locate (.getMember e1 sn fu (idToStr id))
  | .AilEbuiltin _ => notImpl loc "expr builtin"
  | .AilEstr _ => notImpl loc "expr str"
  | .AilEconst c =>
    let c ← match c with
      | .ConstantIndeterminate _ => assertFalse "frontend/ail_to_coq.ml" 646 43
      | .ConstantNull => pure Value.null
      | .ConstantInteger i =>
        let (s, ito) ← integerConstantToString loc i
        let it ← match resTy, ito with
          | some (.opInt it), some itc =>
            if it == itc then pure it else assertFalse "frontend/ail_to_coq.ml" 653 53
          | some (.opInt it), none => pure it
          | _, _ => assertFalse "frontend/ail_to_coq.ml" 655 53
        pure (Value.int s it)
      | .ConstantFloating _ => notImpl loc "constant float"
      | .ConstantCharacter _ => notImpl loc "constant char"
      | .ConstantArray _ _ => notImpl loc "constant array"
      | .ConstantStruct _ _ => notImpl loc "constant struct"
      | .ConstantUnion _ _ _ => notImpl loc "constant union"
      | .ConstantPredefined _ => notImpl loc "constant predefined"
    r := locate (.val c)
  | .AilEident sym =>
    checkFunctionReference e
    let id := symToStr sym
    let global := !(← get).localVars.mem id
    -- `localVars` is one function-wide table keyed by name and filled a block at a time, and RefinedC decides "global"
    -- by absence from it. Cerberus has already resolved this identifier to a symbol: if that symbol is not one of the
    -- function's own while a local of the same name is in the table, C means the file-scope declaration here (the
    -- local's block has ended, or its declarator comes later) and the table would capture it. RefinedC's
    -- `ail_to_coq.ml` accepts such a program and translates the use as the local.
    if !global && !(← get).localSyms.contains sym then
      notImpl loc s!"[{id}] names a file-scope declaration here, but a local or parameter of this function has the same name."
    if global then modify fun st => { st with usedGlobals := st.usedGlobals.add id () }
    r := locate (.var (some id) global)
  | .AilEsizeof _ cTy =>
    let l ← layoutOf false cTy
    modify fun st => { st with sourceLayout.pendingSizeof := st.sourceLayout.pendingSizeof.erase loc }
    r := locate (.val (.sizeOf l))
  | .AilEsizeof_expr _ => notImpl loc "expr sizeof_expr"
  | .AilEalignof _ _ => notImpl loc "expr alignof"
  | .AilEannot _ _ => notImpl loc "expr annot"
  | .AilEva_start _ _ => notImpl loc "expr va_start"
  | .AilEva_arg _ _ => notImpl loc "expr va_arg"
  | .AilEva_copy _ _ => notImpl loc "expr va_copy"
  | .AilEva_end _ => notImpl loc "expr va_end"
  | .AilEprint_type _ => notImpl loc "expr print_type"
  | .AilEbmc_assume _ => notImpl loc "expr bmc_assume"
  | .AilEreg_load _ => notImpl loc "expr reg_load"
  | .AilErvalue e1 =>
    match e1 with
    | .AnnotatedExpression _ _ _ (.AilEcompound _ _ _) => r ← translate e1
    | _ =>
      let atomic := isAtomicTc (← tcOf e1)
      let ty ← opTypeOfTc (locOf e1) (← tcOf e1)
      let e1 ← translateExpr true none e1
      r := locate (if lval then .deref atomic ty e1 else .use atomic ty e1)
  | .AilEarray_decay e1 =>
    if lval then r ← translate e1
    else
      let e1 ← translateExpr true none e1
      r := locate (.addrOf e1)
  | .AilEfunction_decay e1 =>
    match e1 with
    | .AnnotatedExpression _ _ _ (.AilEident sym) =>
      checkFunctionReference e1
      let funId := symToStr sym
      modify fun st => { st with usedFunctions := st.usedFunctions.add funId () }
      r := locate (.var (some funId) true)
    | _ => notImpl loc "expr function_decay (not an ident)"
  | .AilEatomic e1 => r ← translate e1
  | .AilEgcc_statement _ _ => panic loc "Not implemented GCC statement expr."
  | .AilEinvalid _ _ => panic loc "Not implemented invalid expr."
  -- GNU labels as values (upstream Cerberus c8c085d47; first at cerberus-lean 03c8b4451, the pin is in `frontend/lakefile.lean`): a constructor RefinedC's
  -- Cerberus does not have, so `ail_to_coq.ml` has no arm; the port refuses it as it refuses the other unported nodes.
  | .AilElabel_addressGNU _ => notImpl loc "expr label_address (GNU labels as values)"
  modify fun st => { st with encl := savedEncl }
  match goalTy, resTy with
  | none, _ => pure r
  | _, none => pure r
  | some g, some rt => if g == rt then pure r else pure (.mk (.unOp (.castOp g) rt r) r.loc)

/-- The `process_rest` of the `rc_macro` case: the rest is processed BEFORE the current expression. -/
partial def processRest (translate : AilExpr → M Expr) (loc : Loc) : List MacroAnnotArg → M (List String × List Expr)
  | [_] => pure ([], [])
  | .str "ARG" :: .str s :: rest => do
    let (args, es) ← processRest translate loc rest
    pure (s :: args, es)
  | .str "EXPR" :: .expr e :: rest => do
    let (args, es) ← processRest translate loc rest
    let e ← translate e
    pure (args, e :: es)
  | _ => notImpl loc "wrong macro args"

/-- `translate_call place loc lval e es`. -/
partial def translateCall (place : CallPlace) (loc : Loc) (lval : Bool) (e : AilExpr) (es : List AilExpr) : M CallRes := do
  let locE ← registerLoc false (locOf e)
  match stripExpr e with
  | .AilEfunction_decay e => translateCall place loc lval e es
  | .AilEident sym =>
    checkFunctionReference e
    let funId := symToStr sym
    modify fun st => { st with usedFunctions := st.usedFunctions.add funId () }
    let fe : Expr := .mk (.var (some funId) true) locE
    let (_, args, attrs) ← match (← get).globalFunDecls.lookup funId with
      | some x => pure x
      | none => uncaught "Not_found"
    -- the callee's declaration attributes are at the declaration, not within the call's region
    let attrs ← withEncl none (collectRcAttrs attrs)
    let annotArgs ← handleInvalidAnnot (some loc) (functionAnnotArgs attrs)
    let nbArgs := es.length
    for (i, _, _) in annotArgs do
      if i ≥ nbArgs then discardedAnnotation (some loc) "Argument annotation not usable (not enough arguments)."
    let es ← mapiM (fun i e => do
      let (_, ty, _) ← nth args i
      match ← opTypeOpt CerbLocation.unknown ty with
      | some (.opInt it) => translateExpr false (some (.opInt it)) e
      | some .opBool => translateExpr false (some .opBool) e
      -- NORMALISATION.md D2: a null pointer constant spelled as an integer in a pointer slot (C11 6.5.2.2¶7) takes the
      -- parameter's `OpPtr` goal, so the end conversion emits the explicit cast's `UnOp (CastOp PtrOp) (IntOp it)`;
      -- the upstream (`:757–758`) supplies no goal here and lowers a four-byte integer into the pointer slot
      | some (.opPtr l) => translateExpr false (← nullConstGoal (.opPtr l) e) e
      | _ => translateExpr false none e) es
    -- Preserve every payload on this argument, in the order specified.
    let annotate (i : Nat) (e : Expr) : Expr :=
      let aa := annotArgs.filter (fun (n, _, _) => n == i)
      aa.foldr (fun (_, k, ce) inner => Expr.mk (.annotExpr k ce inner) e.loc) e
    let es := (List.range es.length).zipWith annotate es
    pure (.simple fe es)
  | .AilEbuiltin b =>
    match b with
    | .AilBatomic .AilBAthread_fence => notImpl loc "call to builtin atomic (thread_fence)"
    | .AilBatomic .AilBAstore =>
      let (e1, e2, e3) ← match es with
        | [e1, e2, e3] => pure (e1, e2, e3)
        | _ => assertFalse "frontend/ail_to_coq.ml" 778 32
      let opType ← ptrOpTypeOf e1
      let e1 ← translateExpr true none e1
      let e2 ← translateExpr false (some opType) e2
      let mo ← memoryOrderOfExpr e3
      if mo != .Seq_cst then panic loc "Only the Seq_cst memory order is supported."
      match place with
      | .inExpr => forbidden loc "nested (atomic) store"
      | .inStmt =>
        let e1 ← match e1.elt with
          | .addrOf e => pure e
          | _ => forbidden loc "atomic store whose LHS is not of the form [&e]"
        pure (.atomicStore opType e1 e2)
    | .AilBatomic .AilBAload =>
      let (e1, e2) ← match es with
        | [e1, e2] => pure (e1, e2)
        | _ => assertFalse "frontend/ail_to_coq.ml" 803 28
      let opType ← ptrOpTypeOf e1
      let e1 ← translateExpr true none e1
      let mo ← memoryOrderOfExpr e2
      if mo != .Seq_cst then panic loc "Only the Seq_cst memory order is supported."
      match place with
      | .inExpr =>
        let e1 ← match e1.elt with
          | .addrOf e => pure e
          | _ => forbidden loc "atomic load whose RHS is not of the form [&e]"
        pure (.atomicExpr (if lval then .deref true opType e1 else .use true opType e1))
      | .inStmt => notImpl loc "call to builtin atomic (load)"
    | .AilBatomic .AilBAexchange => notImpl loc "call to builtin atomic (exchange)"
    | .AilBatomic .AilBAcompare_exchange_strong =>
      let (e1, e2, e3, successOrder, failureOrder) ← match es with
        | [e1, e2, e3, e4, e5] => pure (e1, e2, e3, e4, e5)
        | _ => assertFalse "frontend/ail_to_coq.ml" 833 40
      let opType ← ptrOpTypeOf e1
      let e1 ← translateExpr lval none e1
      let e2 ← translateExpr lval none e2
      let e3 ← translateExpr lval (some opType) e3
      let success ← memoryOrderOfExpr successOrder
      let failure ← memoryOrderOfExpr failureOrder
      if success != .Seq_cst || failure != .Seq_cst then
        panic loc "Strong compare-exchange requires Seq_cst for both success and failure."
      pure (.atomicExpr (.cas opType e1 e2 e3))
    | .AilBatomic .AilBAcompare_exchange_weak => notImpl loc "call to builtin atomic (compare_exchange_weak)"
    | .AilBatomic .AilBAfetch_key => notImpl loc "call to builtin atomic (fetch_key)"
    | .AilBlinux .AilBLfence => notImpl loc "call to linux builtin (fence)"
    | .AilBlinux .AilBLread => notImpl loc "call to linux builtin (read)"
    | .AilBlinux .AilBLwrite => notImpl loc "call to linux builtin (write)"
    | .AilBlinux .AilBLrmw => notImpl loc "call to linux builtin (rmw)"
    | .AilBcopy_alloc_id =>
      let (e1, e2) ← match es with
        | [e1, e2] => pure (e1, e2)
        | _ => assertFalse "frontend/ail_to_coq.ml" 861 28
      let ot ← opTypeOfTc (locOf e1) (← tcOf e1)
      let e1 ← translateExpr false none e1
      let e2 ← translateExpr false none e2
      let x := ExprAux.copyAID ot e1 e2
      if lval then notImpl loc "copy_alloc_id as an lvalue"
      pure (.atomicExpr x)
    | .AilBCHERI _ => notImpl loc "call to CHERI builtin"
  | _ =>
    let (_, argTys) ← getFunctionType (locOf e) (cTypeOfTypeCat (← tcOf e))
    let fe ← translateExpr false none e
    let es ← mapiM (fun i e => do
      let ty ← nth argTys i
      match ← opTypeOpt CerbLocation.unknown ty with
      | some (.opInt it) => translateExpr false (some (.opInt it)) e
      | some .opBool => translateExpr false (some .opBool) e
      -- NORMALISATION.md D2 (upstream RefinedC's `:881–882`): as the direct call's arm above
      | some (.opPtr l) => translateExpr false (← nullConstGoal (.opPtr l) e) e
      | _ => translateExpr false none e) es
    pure (.simple fe es)
end

/-! ## Blocks and statements (`add_block`, `insert_bindings`, the `k_data` stack, `translate_block`) -/

abbrev Blocks := SMap (BlockAnnot × Stmt)

/-- `add_block ?annots id s blocks`. -/
def addBlock (annots : Option StateDescr) (id : String) (s : Stmt) (blocks : Blocks) : M Blocks := do
  if blocks.mem id then assertFalse "frontend/ail_to_coq.ml" 890 29
  let a : BlockAnnot := match annots with
    | none => .none
    | some sd => .loop sd
  pure (blocks.add id (a, s))

/-- `insert_bindings`. -/
def insertBindings (bindings : bindings) : M Unit := do
  for (id, ((loc, _, _), _, _, cty)) in bindings do
    modify fun st => { st with localSyms := id :: st.localSyms }
    let id := symToStr id
    checkIndependentType loc s!"local [{id}]" cty
    if (← get).localVars.mem id then notImpl loc s!"Variable name collision with [{id}]."
    modify fun st => { st with localVars := st.localVars.add id (true, cty) }

/-- `collect_bindings`: `Hashtbl.fold` consing, so the list is the reverse of the iteration order. -/
def collectBindings : M (List (String × Layout)) := do
  let mut acc : List (String × Layout) := []
  for (id, (isVar, cty)) in (← get).localVars.toListIterOrder do
    if isVar then acc := (id, ← layoutOf false cty) :: acc
  return acc

/-- `insert_hint`. -/
def insertHint (h : Hint) : M Unit := modify fun st => { st with hints := h :: st.hints }

/-- `warn_ignored_attrs so attrs`. -/
def rejectIgnoredAttrs (so : Option (statement_ genTypeCategory)) (attrs : List RcAttr) : M Unit := do
  let ppRc (a : RcAttr) : String :=
    let args := a.args.map (·.value.elt)
    s!"{a.id.elt}({", ".intercalate args})"
  let descS (s : statement_ genTypeCategory) : M String :=
    match s with
    | .AilSblock _ _ => pure "a block"
    | .AilSgoto _ => pure "a goto"
    | .AilSreturnVoid | .AilSreturn _ => pure "a return"
    | .AilSbreak => pure "a break"
    | .AilScontinue => pure "a continue"
    | .AilSskip => pure "a skip"
    | .AilSexpr _ => pure "an expression"
    | .AilSif _ _ _ => pure "an if statement"
    | .AilSwhile _ _ _ => pure "a while loop"
    | .AilSdo _ _ _ => pure "a do-while loop"
    | .AilSswitch _ _ => pure "a switch statement"
    | .AilScase _ _ | .AilScase_rangeGNU _ _ _ => pure "a case statement"
    | .AilSdefault _ => pure "a default statement"
    | .AilSlabel _ _ _ => pure "a label"
    | .AilSdeclaration _ => pure "a declaration"
    | .AilSpar _ => pure "a par statement"
    | .AilSreg_store _ _ => pure "a register store statement"
    | .AilSmarker _ _ => assertFalse "frontend/ail_to_coq.ml" 955 36
  for a in attrs do
    let desc ← match so with
      | some s => do pure s!" (on {← descS s})"
      | none => pure " (on an outer block)"
    discardedAnnotation none s!"Ignored attribute [{ppRc a}]{desc}."

/-- `k_data`. -/
structure KData where
  kBreak : Option Stmt
  kContinue : Option Stmt
  kFinal : Option Stmt
  kOnCase : Bool

def kPush (kBreak kContinue kFinal : Option Stmt) (kOnCase : Bool) (l : List KData) : List KData :=
  { kBreak, kContinue, kFinal, kOnCase } :: l

def kPushFinal (s : Stmt) (l : List KData) : List KData := kPush none none (some s) false l
def kPushFinalCase (s : Stmt) (l : List KData) : List KData := kPush none none (some s) true l

def kGen (f : KData → Option Stmt) : List KData → M Stmt
  | [] => assertFalse "frontend/ail_to_coq.ml" 986 14
  | k :: l => match f k with | none => kGen f l | some s => pure s

def kBreak := kGen (·.kBreak)
def kContinue := kGen (·.kContinue)
def kFinal := kGen (·.kFinal)

/-- `k_init ret_ty is_main`: two `noloc`s, the inner first. -/
def kInit (retTy : Option OpType) (isMain : Bool) : M (List KData) := do
  let retV : Value := match retTy with
    | some (.opInt (.itI32 true)) => if isMain then .int "0" (.itI32 true) else .void
    | _ => .void
  let inner ← nolocE (.val retV)
  let outer ← nolocS (.return inner)
  pure (kPushFinal outer [])

def kPopCases : List KData → List KData
  | [] => []
  | k :: l => if k.kOnCase then kPopCases l else k :: l

/-- A fresh `case_ref`/`default_ref` cell. -/
def newRef : M Nat := do
  let st ← get
  set { st with caseRefs := st.caseRefs.push none }
  pure (st.caseRefs.size)

def setRef (r : Nat) (s : Stmt) : M Unit :=
  modify fun st => { st with caseRefs := st.caseRefs.set! r (some s) }

def getRef (r : Nat) : M (Option Stmt) := do pure ((← get).caseRefs[r]!)

/-- `translate_block stmts blocks ret_ty is_main`. -/
partial def translateBlock (stmts : List AilStmt) (blocks : Blocks) (retTy : Option OpType) (isMain : Bool) : M (Stmt × Blocks) := do
  let translateBoolExpr (idCont : Option String) (thenGoto elseGoto : Stmt) (e : AilExpr) : M Stmt := do
    let ot ← opTypeOfTc (locOf e) (← tcOf e)
    let e ← translateExpr false none e
    pure (.mk (.if ot idCont e thenGoto elseGoto) e.loc)
  let rec trans (extraAttrs : List RcAttr) (swstk : List Nat) (ks : List KData) (stmts : List AilStmt) (blocks : Blocks) : M (Stmt × Blocks) := do
    match stmts with
    | [] =>
      rejectIgnoredAttrs none extraAttrs
      let ks := kPopCases ks
      pure (← kFinal ks, blocks)
    | s :: stmts =>
      let loc := s.loc
      let s_ := s.node
      let outerEncl := (← get).encl
      let coqLoc ← registerLoc false loc
      let sEncl := match ← regionOf coqLoc with
        | some reg => some reg
        | none => outerEncl
      let locate (x : StmtAux) : Stmt := .mk x coqLoc
      -- the attributes' (rc pool) positions lie within the statement's region
      let attrs := (← withEncl sEncl (collectRcAttrs s.attrs)).reverse
      let mut attrsUsed := false
      -- `add_loop_block loc id s attrs blocks` (sets `attrs_used` at its call sites)
      let addLoopBlock (loc : Loc) (id : String) (s : Stmt) (attrs : List RcAttr) (blocks : Blocks) : M Blocks := do
        let annots ← match ← runAnnot (loopAnnot attrs) with
          | .ok (full, sd) =>
            modify fun st => { st with loopAnnots := (loc, full == some false, sd.invVars.map (·.1)) :: st.loopAnnots }
            match full with
            | none | some true => pure (some sd)
            | some false =>
              insertHint { kind := .block id, annot := sd }
              pure none
          | .error err => handleInvalidAnnotE (some loc) err
        addBlock annots id s blocks
      let mut res : Stmt × Blocks := (default, blocks)
      match s_ with
      | .AilSblock bs ss =>
        -- An annotated C for-loop can lower to a block containing its initialiser and loop.
        -- Forwarding attributes from an ordinary compound statement could attach them to a sibling.
        if s.desug_info0.desug_case0 != some .Desug_forloop then
          rejectUnsupportedRcAttrs "on a compound statement" s.attrs
        insertBindings bs
        attrsUsed := true
        res ← withEncl outerEncl (trans (extraAttrs ++ attrs) swstk ks (ss ++ stmts) blocks)
      | .AilSgoto l =>
        let (_, blocks) ← withEncl outerEncl (trans extraAttrs swstk ks stmts blocks)
        res := (locate (.goto (symToStr l)), blocks)
      | .AilSreturnVoid =>
        let (_, blocks) ← withEncl outerEncl (trans extraAttrs swstk ks stmts blocks)
        let v ← nolocE (.val .void)
        res := (locate (.return v), blocks)
      | .AilSbreak =>
        let (_, blocks) ← withEncl outerEncl (trans extraAttrs swstk ks stmts blocks)
        res := (← kBreak ks, blocks)
      | .AilScontinue =>
        let (_, blocks) ← withEncl outerEncl (trans extraAttrs swstk ks stmts blocks)
        res := (← kContinue ks, blocks)
      | .AilSreturn e =>
        let (_, blocks) ← withEncl outerEncl (trans extraAttrs swstk ks stmts blocks)
        let goalTy ← match retTy with
          | some (.opInt it) => pure (some (OpType.opInt it))
          | some .opBool => pure (some OpType.opBool)
          -- NORMALISATION.md D2: `return 0;` at a pointer-returning function (C11 6.8.6.4¶3); the upstream (`:1086–1095`)
          -- supplies no goal for a pointer return and lowers the four-byte integer
          | some (.opPtr l) => nullConstGoal (.opPtr l) e
          | _ => pure none
        let e ← withEncl sEncl (translateExpr false goalTy e)
        res := (locate (.return e), blocks)
      | .AilSskip =>
        res ← withEncl outerEncl (trans extraAttrs swstk ks stmts blocks)
      | .AilSexpr e =>
        let (stmt, blocks) ← withEncl outerEncl (trans extraAttrs swstk ks stmts blocks)
        let incrOrDecr (op : unaryOperator) : Bool := op == .PostfixIncr || op == .PostfixDecr
        -- `use_annots ()` (sets `attrs_used` at its call sites)
        let useAnnots : M (Option ExprAnnot) := do
          let raw ← handleInvalidAnnot (some loc) (rawExprAnnot attrs)
          match raw with
          | none => pure none
          | some (.annot s) => pure (some (.annot s))
          | some (.assert la) =>
            let id ← freshAssertId
            insertHint { kind := .assert id, annot := la }
            pure (some (.assert id))
        let locFull := locOf e
        let mut stmt' : Stmt := stmt
        match stripExpr e with
        | .AilEassert e1 =>
          let ot ← opTypeOfTc (locOf e1) (← tcOf e1)
          let e1 ← withEncl sEncl (translateExpr false none e1)
          stmt' := locate (.assert ot e1 stmt)
        | .AilEassign e1 e2 =>
          let atomic := isAtomicTc (← tcOf e1)
          let e1 ← withEncl sEncl (translateExpr true none e1)
          let ot ← opTypeOfTc (locOf e) (← tcOf e)
          let goalTy ← do
            let tyOpt ← opTypeTcOpt (locOf e) (← tcOf e)
            match tyOpt with
              | some (.opInt it) => pure (some (OpType.opInt it))
              | some .opBool => pure (some OpType.opBool)
              -- NORMALISATION.md D2: `p = 0;` with `p` a pointer (C11 6.5.16.1¶2); the upstream (`:1126–1131`) supplies no
              -- goal for a pointer assignment and lowers the four-byte integer
              | some (.opPtr l) => nullConstGoal (.opPtr l) e2
              | _ => pure none
          let e2 ← withEncl sEncl (translateExpr false goalTy e2)
          stmt' := locate (.assign atomic ot e1 e2 stmt)
        | .AilEcompoundAssign e1 op e2 =>
          checkUpdateAddress e1 (some e2)
          let (gty1, gty2) ← match e1, e2 with
            | .AnnotatedExpression (.GenLValueType _ ty1 _) _ _ _, .AnnotatedExpression (.GenRValueType gty2) _ _ _ =>
              pure (inject_type ty1, gty2)
            | _, _ => assertFalse "frontend/ail_to_coq.ml" 1144 23
          let bty : genTypeCategory := .GenRValueType (match op with
            | .Mul0 | .Div0 | .Mod0 | .Band | .Bxor | .Bor => usual_arithmetic gty1 gty2
            | .Shl | .Shr => integer_promote gty1
            | .Add0 =>
              if is_pointer0 gty1 then gty1
              else if is_pointer0 gty2 then gty2
              else usual_arithmetic gty1 gty2
            | .Sub0 =>
              -- NORMALISATION.md D1 (ratified 2026-10-20): RefinedC's ail_to_coq.ml:1156-1161 tests the RIGHT operand
              -- here and calls usual_arithmetic on the pointer for `p -= n` (a crash); C17 6.5.16.2 gives the pointer
              -- type for pointer -= integer and ptrdiff_t for pointer - pointer, as the Add arm already does.
              if is_pointer0 gty1 then
                if is_pointer0 gty2 then .GenBasic (.GenInteger .PtrdiffT) else gty1
              else usual_arithmetic gty1 gty2)
          let eOp : AilExpr := .AnnotatedExpression bty [] loc
            (.AilEbinary (.AnnotatedExpression (.GenRValueType gty1) [] loc (.AilErvalue e1)) (.Arithmetic op) e2)
          let e1 ← withEncl sEncl (translateExpr true none e1)
          let ot ← opTypeOfTc (locOf e) (← tcOf e)
          let goalTy ← do
            let tyOpt ← opTypeTcOpt (locOf e) (← tcOf e)
            pure (match tyOpt with
              | some (.opInt it) => some (OpType.opInt it)
              | some .opBool => some OpType.opBool
              | _ => none)
          let e2 ← withEncl sEncl (translateExpr false goalTy eOp)
          stmt' := locate (.assign false ot e1 e2 stmt)
        | .AilEunary op e1 =>
          if incrOrDecr op then
            checkUpdateAddress e1 none
            let opType ← opTypeOfTc (locOf e1) (← tcOf e1)
            let (resTy, intTy) ← do
              let tyOpt ← opTypeTcOpt (locOf e1) (← tcOf e1)
              match tyOpt with
              | some .opBool | some (.opInt (.itI8 _)) | some (.opInt (.itI16 _)) =>
                notImpl loc "postfix update requiring integer promotion"
              | some (.opInt intTy) => pure (OpType.opInt intTy, intTy)
              | some (.opPtr l) => pure (OpType.opPtr l, IntType.itI32 true)
              | _ => assertFalse "frontend/ail_to_coq.ml" 1186 49
            let bop : BinOp := match op with | .PostfixIncr => .addOp | _ => .subOp
            let e1 ← withEncl sEncl (translateExpr true none e1)
            let e2 :=
              let one := locateE coqLoc (.val (.int "1" intTy))
              let use := locateE coqLoc (.use false opType e1)
              locateE coqLoc (.binOp bop resTy (.opInt intTy) use one)
            stmt' := locate (.assign false opType e1 e2 stmt)
          else
            attrsUsed := true
            let annots ← useAnnots
            let e ← withEncl sEncl (translateExpr false none e (discardedAddress := true))
            stmt' := locate (.exprS annots e stmt)
        | .AilEcall f es =>
          let call ← withEncl sEncl (translateCall .inStmt locFull false f es)
          match call with
          | .atomicExpr x =>
            attrsUsed := true
            let annots ← useAnnots
            stmt' := locate (.exprS annots (locateE coqLoc x) stmt)
          | .simple f es =>
            attrsUsed := true
            let annots ← useAnnots
            stmt' := locate (.exprS annots (locateE coqLoc (.call f es)) stmt)
          | .atomicStore layout e1 e2 =>
            stmt' := locate (.assign true layout e1 e2 stmt)
        | _ =>
          attrsUsed := true
          let annots ← useAnnots
          let e ← withEncl sEncl (translateExpr false none e)
          stmt' := locate (.exprS annots e stmt)
        res := (stmt', blocks)
      | .AilSif e s1 s2 =>
        rejectIgnoredAttrs none extraAttrs
        -- the continuation
        let (blocks, idCont, ks) ← do
          if stmts.isEmpty then pure (blocks, none, ks)
          else
            let idCont ← freshBlockId
            let (s, blocks) ← withEncl outerEncl (trans [] swstk ks stmts blocks)
            let blocks ← addBlock none idCont s blocks
            pure (blocks, some idCont, kPushFinal (.mk (.goto idCont) s.loc) ks)
        -- the two branches
        let (blocks, thenGoto) ← do
          let idThen ← freshBlockId
          let (s, blocks) ← withEncl sEncl (trans [] swstk ks [s1] blocks)
          let blocks ← addBlock none idThen s blocks
          pure (blocks, Stmt.mk (.goto idThen) s.loc)
        let (blocks, elseGoto) ← do
          let idElse ← freshBlockId
          let (s, blocks) ← withEncl sEncl (trans [] swstk ks [s2] blocks)
          let blocks ← addBlock none idElse s blocks
          pure (blocks, Stmt.mk (.goto idElse) s.loc)
        let c ← withEncl sEncl (translateBoolExpr idCont thenGoto elseGoto e)
        res := (c, blocks)
      | .AilSwhile e s _ =>
        let attrs := extraAttrs ++ attrs
        let idCond ← freshBlockId
        let idBody ← freshBlockId
        let (blocks, gotoCont) ← do
          let idCont ← freshBlockId
          let (s, blocks) ← withEncl outerEncl (trans [] swstk ks stmts blocks)
          let blocks ← addBlock none idCont s blocks
          pure (blocks, Stmt.mk (.goto idCont) s.loc)
        let (blocks, gotoBody) ← do
          let break_ := some gotoCont
          let continue_ := some (locate (.goto idCond))
          let ks := kPush break_ continue_ continue_ false ks
          let (s, blocks) ← withEncl sEncl (trans [] swstk ks [s] blocks)
          let blocks ← addBlock none idBody s blocks
          pure (blocks, Stmt.mk (.goto idBody) s.loc)
        let c ← withEncl sEncl (translateBoolExpr none gotoBody gotoCont e)
        attrsUsed := true
        let blocks ← addLoopBlock loc idCond c attrs blocks
        res := (locate (.goto idCond), blocks)
      | .AilSdo s e _ =>
        let attrs := extraAttrs ++ attrs
        let idCond ← freshBlockId
        let idBody ← freshBlockId
        let (blocks, gotoCont) ← do
          let idCont ← freshBlockId
          let (s, blocks) ← withEncl outerEncl (trans [] swstk ks stmts blocks)
          let blocks ← addBlock none idCont s blocks
          pure (blocks, Stmt.mk (.goto idCont) s.loc)
        let (blocks, gotoBody) ← do
          let break_ := some gotoCont
          let continue_ := some (← nolocS (.goto idCond))
          let ks := kPush break_ continue_ continue_ false ks
          let (s, blocks) ← withEncl sEncl (trans [] swstk ks [s] blocks)
          let blocks ← addBlock none idBody s blocks
          pure (blocks, locate (.goto idBody))
        let c ← withEncl sEncl (translateBoolExpr none gotoBody gotoCont e)
        attrsUsed := true
        let blocks ← addLoopBlock loc idCond c attrs blocks
        res := (locate (.goto idBody), blocks)
      | .AilSswitch e s =>
        rejectIgnoredAttrs none extraAttrs
        let (blocks, gotoCont) ← do
          let idCont ← freshBlockId
          let (s, blocks) ← withEncl outerEncl (trans [] swstk ks stmts blocks)
          let blocks ← addBlock none idCont s blocks
          pure (blocks, Stmt.mk (.goto idCont) s.loc)
        let it ← match ← opTypeOfTc (locOf e) (← tcOf e) with
          | .opInt it => pure it
          | _ => assertFalse "frontend/ail_to_coq.ml" 1307 27
        -- the body, under a fresh switch-data cell
        let (map, bs, def_, blocks) ← do
          let curLabel ← freshBlockId
          let nextLabel ← freshBlockId
          let st ← get
          let swIdx := st.swDatas.size
          set { st with swDatas := st.swDatas.push { casesMap := [], curLabel, nextLabel, default := none } }
          let (_, blocks) ← do
            let break_ := some gotoCont
            let ks := kPush break_ none break_ false ks
            withEncl sEncl (trans [] (swIdx :: swstk) ks [s] blocks)
          let sd := (← get).swDatas[swIdx]!
          let (map, bs) := (sd.casesMap.reverse).unzip
          let map := (List.range map.length).zipWith (fun i k => (k, i)) map
          let bs ← bs.mapM fun r => do
            match ← getRef r with
            | none => assertFalse "frontend/ail_to_coq.ml" 1331 47
            | some s => pure s
          let def_ ← match sd.default with
            | none => pure gotoCont
            | some r =>
              match ← getRef r with
              | some s => pure s
              | none => assertFalse "frontend/ail_to_coq.ml" 1337 64
          let blocks ← addBlock none sd.curLabel gotoCont blocks
          pure (map, bs, def_, blocks)
        let e ← withEncl sEncl (translateExpr false none e)
        res := (locate (.switch it e map bs def_), blocks)
      | .AilScase i s =>
        rejectIgnoredAttrs none extraAttrs
        modify fun st => { st with labeledLocs := st.labeledLocs.push coqLoc }
        let i := toString i
        let (caseRef, curLabel, nextLabel) ← do
          let r ← match swstk with
            | [] => assertFalse "frontend/ail_to_coq.ml" 1352 43
            | r :: _ => pure r
          let sd := (← get).swDatas[r]!
          -- `if default <> None then assert false` (ail_to_coq.ml:1354): valid C that RefinedC dies on; refused, named
          if sd.default.isSome then
            notImpl loc "a case label after the default label of its switch (the default label must be the last label)"
          let caseRef ← newRef
          let map := (i, caseRef) :: sd.casesMap
          let fresh ← freshBlockId
          modify fun st => { st with swDatas := st.swDatas.set! r { casesMap := map, curLabel := sd.nextLabel, nextLabel := fresh, default := none } }
          pure (caseRef, sd.curLabel, sd.nextLabel)
        let (caseS, blocks) ← do
          let g ← nolocS (.goto nextLabel)
          let ks := kPushFinalCase g ks
          withEncl outerEncl (trans [] swstk ks (s :: stmts) blocks)
        let blocks ← addBlock none curLabel caseS blocks
        let caseS := locate (.goto curLabel)
        setRef caseRef caseS
        res := (caseS, blocks)
      | .AilScase_rangeGNU _ _ _ => notImpl loc "GNU range expression"
      | .AilSdefault s =>
        rejectIgnoredAttrs none extraAttrs
        modify fun st => { st with labeledLocs := st.labeledLocs.push coqLoc }
        let (defaultRef, curLabel, nextLabel) ← do
          let r ← match swstk with
            | [] => assertFalse "frontend/ail_to_coq.ml" 1381 43
            | r :: _ => pure r
          let sd := (← get).swDatas[r]!
          if sd.default.isSome then assertFalse "frontend/ail_to_coq.ml" 1383 36
          let defaultRef ← newRef
          let fresh ← freshBlockId
          modify fun st => { st with swDatas := st.swDatas.set! r { casesMap := sd.casesMap, curLabel := sd.nextLabel, nextLabel := fresh, default := some defaultRef } }
          pure (defaultRef, sd.curLabel, sd.nextLabel)
        let (defaultS, blocks) ← do
          let g ← nolocS (.goto nextLabel)
          let ks := kPushFinalCase g ks
          withEncl outerEncl (trans [] swstk ks (s :: stmts) blocks)
        let blocks ← addBlock none curLabel defaultS blocks
        let defaultS := locate (.goto curLabel)
        setRef defaultRef defaultS
        res := (defaultS, blocks)
      | .AilSlabel l s _ =>
        unless (symToStr l).startsWith "__cerb_" do
          modify fun st => { st with labeledLocs := st.labeledLocs.push coqLoc }
        let (s, blocks) ← withEncl outerEncl (trans extraAttrs swstk ks (s :: stmts) blocks)
        let blocks ← addBlock none (symToStr l) s blocks
        res := (locate (.goto (symToStr l)), blocks)
      | .AilSdeclaration ls =>
        let (stmt, blocks) ← withEncl outerEncl (trans extraAttrs swstk ks stmts blocks)
        -- `List.fold_right add_decl ls stmt`: from the last declaration
        let mut stmt := stmt
        for (id, eOpt) in ls.reverse do
          match eOpt with
          | none => pure ()
          | some e =>
            let id := symToStr id
            let ty ← match (← get).localVars.findOpt id with
              | some (_, ty) => pure ty
              | none => assertFalse "frontend/ail_to_coq.ml" 1418 36
            let atomic := isAtomic ty
            -- upstream passes no location here and names its own function (`[unknown location] Not implemented:
            -- op_type_of (Array)`); the declaration's location is used, and the array case says what is unsupported
            if let .Ctype _ (.Array0 _ _) := ty then
              notImpl loc s!"a local array with an initialiser ([{id}])"
            let goalTy ← opTypeOf loc ty
            let e ← withEncl sEncl (translateExpr false (some goalTy) e)
            let var ← nolocE (.var (some id) false)
            stmt ← nolocS (.assign atomic goalTy var e stmt)
        res := (stmt, blocks)
      | .AilSpar _ => notImpl loc "statement par"
      | .AilSreg_store _ _ => notImpl loc "statement store"
      | .AilSmarker _ _ => assertFalse "frontend/ail_to_coq.ml" 1429 31
      if !attrsUsed then rejectIgnoredAttrs (some s_) attrs
      pure res
  trans [] [] (← kInit retTy isMain) stmts blocks
where
  locateE (l : Location.T) (x : ExprAux) : Expr := .mk x l

/-! ## The top level (`translate`) -/

/-- `List.sort String.compare`. -/
def sortStrings (l : List String) : List String := l.mergeSort (fun a b => a ≤ b)

/-- `List.sort_uniq String.compare`. -/
def sortUniq (l : List String) : List String :=
  (sortStrings l).foldr (fun x acc => match acc with | y :: _ => if x == y then acc else x :: acc | [] => [x]) []

/-- Compare the source requirement against the alignment of the layout that
    will be emitted. AIL normalizes a redundant type demand away on fixed
    members, but stores no alignment at all on flexible array members. -/
private def checkMemberAlignment (memberId : identifier) (ty : CType)
    (retained : Option alignment) (flexible : Bool) (tag : sym) (offset : Nat) : M Unit := do
  let loc := locOfId memberId
  let written := (← get).sourceLayout.memberAlignments.filterMap fun (pos, req) =>
    if pos == loc then some req else none
  if written.isEmpty && retained.isNone then return
  let natural ← alignOf ty (some loc)
  let requireFit (n : Nat) : M Unit := do
    if n > natural then
      let aggregate ← alignOfStruct false tag (some loc)
      unless aggregate % n == 0 && offset % n == 0 do
        notImpl loc s!"member alignment of [{idToStr memberId}] requires {n} bytes; emitted aggregate alignment is {aggregate}, member offset is {offset}"
  for req in written do
    match req with
    | .bytes n => requireFit n
    | .byType => if flexible then notImpl loc "type-valued alignment on a flexible array member is lost in AIL"
  match retained with
  | some (.AlignInteger (.ofNat n)) => requireFit n
  | some (.AlignInteger (.negSucc _)) => notImpl loc "negative member alignment"
  | some (.AlignType t) => requireFit (← alignOf t (some loc))
  | none => pure ()

/-- `translate fname ail`. -/
def translate (sourceFile : String) (ail : TypedAil) : M T := do
  let (entryPoint, sigma) := match ail with
    | (none, sigma) => (none, sigma)
    | (some id, sigma) => (some (symToStr id), sigma)
  let isPointer (st : State) (e : AilExpr) : Bool :=
    match ((tcOf e).run.run st).1 with
    | .ok tc => is_pointer (cTypeOfTypeCat tc)
    | .error _ => true
  -- The upstream-compatible mode: RefinedC's two extra analyses (`warn.ml`) as it has them, warnings, and before
  -- the translation as in `main.ml` (`Warn.warn_file ail_ast` then `Ail_to_coq.translate`), so that they are
  -- printed for a source the translation then refuses.
  let st ← get
  if st.compat && !st.noAnalysis then
    modify fun st' => { st' with warnings := st'.warnings ++ (ExtraAnalysis.upstreamWarnings (isPointer st) sigma).toArray }
  -- Cerberus retains attributes with no ordinary AIL slot together with their C placement.
  -- No RefinedC annotation is interpreted at these placements.
  for (placement, entity, attrs) in sigma.carried_attributes0 do
    let subject := entity.elim "" (fun id => s!" of [{idToStr id}]")
    rejectUnsupportedRcAttrs s!"[{show_attribute_placement placement}]{subject}" attrs
  for (sym, attrs) in fmapElements sigma.typedef_attributes do
    rejectUnsupportedRcAttrs s!"on typedef [{symToStr sym}]" attrs
  let decls := sigma.declarations
  let funDefs := sigma.function_definitions
  let tagDefs := sigma.tag_definitions
  let funDecls := functionDecls decls
  modify fun st => { st with globalFunDecls := funDecls, globalTagDefs := tagDefs }
  -- Generated code names every file-scope object and function by its C name. Cerberus hoists a block-scope `static`
  -- to file scope under its own symbol, so two distinct declarations can share a name: a static local and a global,
  -- or statics of two functions. Both would become the one `global_<name>`, and a use of either would read the other's
  -- contract. RefinedC's `ail_to_coq.ml` accepts such a unit.
  let mut seenNames : List String := []
  for (id, (loc, _, _)) in decls do
    let name := symToStr id
    if seenNames.contains name then
      notImpl loc s!"two declarations with static storage are named [{name}] (a block-scope static shares its name with another object or function)."
    seenNames := name :: seenNames
  -- the global variables: `List.fold_right`, from the last declaration
  let mut globalVars : List (String × Option GlobalAnnot) := []
  for (id, (loc, attrs, decl)) in decls.reverse do
    match decl with
    | .Decl_function _ _ _ true _ _ =>
      let .Attrs annots := attrs
      if funDefs.any (fun (sym, _) => sym == id) || annots.any (fun a => a.attr_ns.map idToStr == some "rc") then
        notImpl loc s!"variadic function [{symToStr id}]"
    | .Decl_object _ _ _ _ =>
      let annots ← collectRcAttrs attrs
      let ga ← handleInvalidAnnot none (globalAnnot annots)
      globalVars := (symToStr id, ga) :: globalVars
    | _ => pure ()
  -- the structs/unions
  let mut structs : List (String × StructDecl) := []
  let mut unmatched := (← get).sourceLayout.memberAlignments.map Prod.fst
  for (tag, (loc, attrs, def_)) in tagDefs do
    let (fields, isUnion, flex) := match def_ with
      | .StructDef fields flex => (fields, false, flex)
      | .UnionDef fields => (fields, true, none)
    let id := symToStr tag
    -- Both exporters use the printed tag as the layout and field-model key.
    if structs.any (fun entry => entry.1 == id) then
      notImpl loc s!"distinct struct or union tags with the same generated name [{id}]"
    let structAnnot ← do
      let attrs := (← collectRcAttrs attrs).reverse
      if isUnion && !attrs.isEmpty then discardedAnnotation none s!"Attributes on unions like [{id}] are ignored."
      if isUnion then pure (some StructAnnot.union)
      else handleInvalidAnnot none ((structAnnot attrs).map some)
    let mut members : List (String × FieldData) := []
    let mut cursor := 0
    for (fid, (fattrs, requested, _, cty)) in fields do
      let annot ← do
        let loc := locOfId fid
        let annots ← collectRcAttrs fattrs
        handleInvalidAnnot (some loc) ((memberAnnot annots).map some)
      let align ← alignOf cty
      let size ← sizeOf cty
      let offset := if isUnion then 0 else cursor + alignmentPadding cursor align
      checkMemberAlignment fid cty requested false tag offset
      unmatched := unmatched.filter (· != locOfId fid)
      cursor := if isUnion then max cursor size else offset + size
      let layout ← layoutOf false cty
      members := members ++ [(idToStr fid, (annot, (align, size), layout))]
    let aggregate := aggregateAlignment members
    -- Caesium's union layout uses the largest member size, with no tail padding.
    if isUnion && cursor % aggregate != 0 then
      notImpl loc s!"union [{id}] requires tail padding beyond its largest member"
    if let some (.FlexibleArrayMember attrs fid _ elem) := flex then
      let loc := locOfId fid
      -- Both exporters omit the flexible tail from the fixed layout.
      let natural ← alignOf elem (some loc)
      if natural > aggregate then
        notImpl loc s!"flexible array member [{idToStr fid}] raises the aggregate alignment"
      checkMemberAlignment fid elem none true tag (cursor + alignmentPadding cursor natural)
      unmatched := unmatched.filter (· != loc)
      rejectUnsupportedRcAttrs s!"on flexible array member [{idToStr fid}]" attrs
    let deps :=
      let rec extend (acc : List String) : Layout → List String
        | .lVoid | .lBool | .lPtr | .lInt _ => acc
        | .lStruct id _ => id :: acc
        | .lArray l _ => extend acc l
      let deps := (members.foldl (fun acc (_, (_, _, layout)) => extend acc layout) []).reverse
      (sortUniq deps).filter (fun s => s != id)
    structs := structs ++ [(id, { name := id, annot := structAnnot, deps, isUnion, members })]
  if let loc :: _ := unmatched then
    notImpl loc "member alignment without a matching AIL field"
  let inlineStructs := structs.filterMap fun (id, s) => do
    let .basic annot ← s.annot | none
    guard annot.isInlineOnly
    return id
  modify fun st => { st with inlineStructs }
  unless inlineStructs.isEmpty do
    for (parent, (_, _, def_)) in tagDefs do
      let fields := match def_ with | .StructDef fs _ | .UnionDef fs => fs
      for (field, (_, _, _, ty)) in fields do
        -- Only a direct by-value field can render the inline model.
        if let .Ctype _ (.Struct _) := ty then continue
        checkIndependentType (locOfId field) s!"field [{symToStr parent}.{idToStr field}]" ty
    for (id, (loc, _, decl)) in decls do
      match decl with
      | .Decl_object _ _ _ ty => checkIndependentType loc s!"global [{symToStr id}]" ty
      | .Decl_function _ (_, ret) args _ _ _ =>
        checkIndependentType loc s!"return type of [{symToStr id}]" ret
        for (_, ty, _) in args do checkIndependentType loc s!"parameter of [{symToStr id}]" ty
  -- the functions
  let mut functions : List (String × FuncDefOrDecl) := []
  let mut skippedBodies : List String := []
  for (funcName, (retTy, argsDecl, attrs)) in funDecls do
    -- initialise all state
    modify fun st => { st with localVars := st.localVars.reset, localSyms := [], blockCounter := -1,
                               usedGlobals := st.usedGlobals.reset, usedFunctions := st.usedFunctions.reset,
                               hints := [], assertCounter := -1 }
    let funcAnnot ← do
      let attrs ← collectRcAttrs attrs
      handleInvalidAnnot none ((functionAnnot attrs).map some)
    let definition := funDefs.find? (fun (id, _) => symToStr id == funcName)
    -- `//@rc::skip_body` (a refinedc-lean extension, `SkipBody.lean`; RefinedC translates every body): a named
    -- definition is treated as its prototype. Its statements are not translated, so no `impl_` definition is printed
    -- and no theorem about it can be stated; a contract on it is assumed by its callers. What is still checked for
    -- it: its signature and attributes, the unit-level refusals (variadic definitions, static-storage names) and the
    -- layouts of struct types its body declares, which Cerberus hoists into the unit's tag definitions.
    if (← get).skipBodies.contains funcName then
      let some (_, (_, _, sAttrs, _, _)) := definition
        | panicNoPos s!"[rc::skip_body] names [{funcName}], which is declared but has no definition in this translation unit."
      if (funcAnnot.map (·.proofKind.isInlined)).getD false then
        panicNoPos s!"[rc::skip_body] names [{funcName}], which is rc::inlined: an inlined function has no contract to assume."
      -- as for a translated definition: an `rc::` attribute on the definition alone must not be dropped silently
      let .Attrs decl := attrs
      let .Attrs defn := sAttrs
      rejectIgnoredAttrs none (← collectRcAttrs (.Attrs (defn.filter (!decl.contains ·)))).reverse
      skippedBodies := skippedBodies ++ [funcName]
      functions := functions ++ [(funcName, .fdec funcAnnot)]
      continue
    match definition with
    | none => functions := functions ++ [(funcName, .fdec funcAnnot)]
    | some (_, (_loc, _, sAttrs, args, body)) =>
      -- Cerberus also registers the definition's attributes on the (possibly
      -- composite) declaration. functionAnnot already consumed those occurrences.
      let .Attrs decl := attrs
      let .Attrs defn := sAttrs
      let defOnly := defn.filter (!decl.contains ·)
      rejectIgnoredAttrs none (← collectRcAttrs (.Attrs defOnly)).reverse
      let funcArgs ← mapiM (fun i (_, cty, _) => do
        let argSym ← nth args i
        let id := symToStr argSym
        modify fun st => { st with localVars := st.localVars.add id (false, cty), localSyms := argSym :: st.localSyms }
        pure (id, ← layoutOf true cty)) argsDecl
      let (bindings, stmts) ← match body.node with
        | .AilSblock bindings stmts => pure (bindings, stmts)
        | _ => notImpl body.loc "Body not a block."
      insertBindings bindings
      let funcInit ← freshBlockId
      let funcBlocks ← do
        let retTy ← opTypeOpt CerbLocation.unknown retTy
        let isMain := funcName == "main"
        let (stmt, blocks) ← translateBlock stmts SMap.empty retTy isMain
        addBlock none funcInit stmt blocks
      let funcHints := (← get).hints
      let funcVars ← collectBindings
      let funcDeps ← do
        let st ← get
        let globalsUsed := (globalVars.map (·.1)).filter st.usedGlobals.mem
        let funcUsed := (decls.map (fun (id, _) => symToStr id)).filter st.usedFunctions.mem
        pure (sortStrings globalsUsed, sortStrings funcUsed)
      let func : FuncDef := { name := funcName, annot := funcAnnot, args := funcArgs, vars := funcVars,
                              init := funcInit, deps := funcDeps, blocks := funcBlocks, hints := funcHints }
      functions := functions ++ [(funcName, .fdef func)]
  -- a stale list must not pass: every `rc::skip_body` name is a function of this unit
  for name in (← get).skipBodies do
    if !skippedBodies.contains name then
      panicNoPos s!"[rc::skip_body] names [{name}], which is not a function of this translation unit."
  if let some loc := (← get).sourceLayout.pendingSizeof.min? then
    notImpl loc "source sizeof without a translated layout (folded or discarded by the frontend)"
  -- `_Noreturn` (the keyword; `noreturn` of <stdnoreturn.h>). Caesium has no such function: one that returns is
  -- undefined in C and returns in the model. The default mode refuses a `_Noreturn` function whose body it
  -- translates [USER 2026-12-01, relayed]; a declaration (a header's `abort`) is passed over, and so is a
  -- definition named by `rc::skip_body`. The upstream-compatible mode is RefinedC's: unchanged.
  unless (← get).compat do
    for (id, (loc, _, decl)) in decls do
      if let .Decl_function _ _ _ _ _ true := decl then
        if functions.any (fun (n, d) => n == symToStr id && d matches .fdef _) then
          notImpl loc s!"`_Noreturn` function [{symToStr id}] is defined in this unit. Returning from it is undefined in C and a return in the model, which has no `_Noreturn`."
  -- The default mode: the stricter analyses; the first finding refuses the source (`defaultModeRefuses`). They run
  -- last, so that a construct the translation itself refuses keeps its own message.
  let st ← get
  unless st.compat do
    let findings := ExtraAnalysis.unsequenced symToStr sigma st.skipBodies
      ++ ExtraAnalysis.escapes symToStr (isPointer st) sigma st.skipBodies
      ++ ExtraAnalysis.reentered symToStr sigma st.skipBodies st.loopAnnots
    if ExtraAnalysis.defaultModeRefuses then
      if let (loc, msg) :: _ := findings then panic loc msg
    else modify fun st => { st with warnings := st.warnings ++ findings.toArray }
  -- the declarations of the library's builtins header (`T.libraryDecls`): by the file of the declaration, never by a name
  let libraryDecls := decls.filterMap fun (id, (loc, _, decl)) =>
    match decl with
    | .Decl_function .. =>
      let name := symToStr id
      let inHeader := match CerbLocation.getFilename loc with
        | some f => (f.splitOn "/").getLast? == some "refinedc_builtins_specs.h"
        | none => false
      if inHeader && functions.any (fun (n, d) => n == name && d matches .fdec _) then some name else none
    | .Decl_object .. => none
  pure { sourceFile, entryPoint, globalVars, structs, functions, skippedBodies, libraryDecls }

end RefinedCFrontend.AilToCoq
