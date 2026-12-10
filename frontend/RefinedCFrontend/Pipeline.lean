import RefinedCFrontend.SourceLayout
import RefinedCFrontend.HafniumImpl
import CabsImport
import CerberusFresh
import CoreParser
import CerbGlobal
import Cabs_to_ail
import GenTyping
import Core
import AilSyntax
import GenTypes
import Cn_desugaring
import Implementation
import ErrorMonad
import Errors
import CerbLocation
/-!
# RefinedCFrontend.Pipeline — Cabs JSON → typed Ail, the mirror of the semantics' `Main.lean` `frontendTU`

cerberus-lean has no C parser in Lean: the Cabs JSON comes from the OCaml `main.exe --cabs-json` (under RefinedC's
cpp recipe). This module runs the pinned semantics' `desugar` and `annotate_program` on it
exactly as `Main.lean`'s `frontendTU` does (`[LemFuel] ⟨100000000⟩`, `[CerbGlobal.Switches] ⟨defaultSwitches⟩`, the
TU digest set from the JSON, the Core stdlib and the `gcc_4.9.0_x86_64-apple-darwin10.8.0` implementation file of
the runtime for the desugarer's constant-expression mini-runs, the supply from 0, the empty tag reader) and stops
after typing. `loadCoreStdlib`/`loadCoreImpl` are copies of `Main.lean`'s (the exe root is not importable).
-/

namespace RefinedCFrontend.Pipeline

/-- `Main.lean` `filenameConcat` (`Cerb_runtime`'s path building). -/
def filenameConcat (dir file : String) : String :=
  if dir.isEmpty || dir.endsWith "/" then dir ++ file else dir ++ "/" ++ file

/-- `Main.lean` `loadCoreStdlib`. -/
def loadCoreStdlib (stdFile : CoreParser.CoreFile) : Fmap String sym × fun_map Unit :=
  let allDecls := stdFile.funs ++ stdFile.procs ++ stdFile.builtins
  let ailnames : Fmap String sym := Lem_Map.fromList stdFile.ailnames
  let funMap : fun_map Unit := Lem_Map.fromList allDecls
  (ailnames, funMap)

/-- `Main.lean` `loadCoreImpl`. -/
def loadCoreImpl (implFile : CoreParser.CoreFile) : impl :=
  implFile.impls.foldl
    (fun acc (name, d) =>
      let ic := match CoreParser.pImplConstant name with
        | .ok ic => ic
        | .error e => failwithI s!"Pipeline.loadCoreImpl: {e}"
      fmapAddBy implementation_constant_compare ic d acc)
    fmapEmpty

/-- `Main.lean` `defaultFuel` / `defaultAddressSpaceTop`. -/
def defaultFuel : Nat := 100000000
def defaultAddressSpaceTop : Int := 0xFFFFFFFFFFFF

/-- `Pp_errors.string_of_misc_violation`. -/
def stringOfMiscViolation : misc_violation → String
  | .MultipleEnumDeclaration (.Identifier _ x) => s!"redefinition of '{x}'"
  | .EnumSimpleDeclarationConstruction => "such construction is not allowed for enumerators"
  | .UndeclaredIdentifier str => s!"use of undeclared identifier '{str}'"
  | .ArrayDeclarationStarIllegalScope => "star modifier used outside of function prototype"
  | .ArrayCharStringLiteral => "string literals must be of type array of characters"
  | .UniqueVoidParameterInFunctionDeclaration => "'void' must be the first and only parameter if specified"
  | .TypedefInitializer => "illegal initializer in type definition"

/-- `string_of_constraint_violation` is a 270-line table of Cerberus's own messages over ~100 constructors; the port
carries the entry of a failed static assertion and otherwise names the clauses of the C standard the violation is
of (`Constraint.std_of_violation`), not Cerberus's wording (a deviation from the OCaml). -/
def stringOfConstraintViolation : violation → String
  | .StaticAssertFailed msg => s!"constraint violation: static assert expression failed: {msg}"
  | v => s!"constraint violation: the C standard's {", ".intercalate (std_of_violation v)} (ISO C11; Cerberus's wording for it is not carried by the port)"

/-- `Pp_errors.string_of_desugar_cause` (without its ANSI bold). -/
def stringOfDesugarCause : desugar_cause → String
  | .Desugar_ConstraintViolation e => stringOfConstraintViolation e
  | .Desugar_MiscViolation e => stringOfMiscViolation e
  | .Desugar_UndefinedBehaviour ub => s!"undefined behaviour: {ub_short_string ub}"
  | .Desugar_NeverSupported str => s!"feature that will never supported: {str}"
  | .Desugar_NotYetSupported str => s!"feature not yet supported: {str}"
  | .Desugar_agnosticFailure str => s!"agnostic mode could not carry on: `{str}' (consider removing --agnotic)"
  | .Desugar_illtypedIntegerConstant => "failed to typecheck an integer constant expression"
  | .Desugar_CN _ => "(a CN error: Cn_ocaml.string_of_error is not carried by the port)"
  | .Desugar_TODO msg => s!"TODO: {msg}"

/-- `Pp_errors.string_of_ail_typing_misc_error`. -/
def stringOfAilTypingMiscError : typing_misc_error → String
  | .UntypableIntegerConstant _ => "integer constant cannot be represented by any type"
  | .UnableToTypeIntegerConstant =>
    "the implementation setting is not complete enough to type the integer constant. Try using another implementation of the --agnostic flag"
  | .ParameterTypeNotAdjusted => "internal: the parameter type was not adjusted"
  | .VaStartArgumentType => "the first argument of 'va_start' must be of type 'va_list'"
  | .VaArgArgumentType => "the first argument of 'va_arg' must be of type 'va_list'"
  | .GenericFunctionMustBeDirectlyCalled => "builtin generic functions must be directly called"

/-- `Pp_errors.string_of_ail_typing_error`. -/
def stringOfAilTypingError : typing_error → String
  | .TError_ConstraintViolation tcv => stringOfConstraintViolation tcv
  | .TError_UndefinedBehaviour ub => s!"undefined behaviour: {ub_short_string ub}"
  | .TError_MiscError tme => stringOfAilTypingMiscError tme
  | .TError_NotYetSupported str => s!"feature not yet supported: {str}"
  | .TError_AgnosticFailure str =>
    s!"agnostic failure: {str} [finding: a typing_error constructor of cerberus-lean absent from RefinedC's Cerberus f11e6b33]"
  | .TError_CN _ => "CN typing error"

/-- `Pp_errors.short_message` for the causes the frontend meets (`CPP` is `cerb_wrapper.ml`'s own panic). -/
def shortMessage : cause → String
  | .DESUGAR d => stringOfDesugarCause d
  | .AIL_TYPING e => stringOfAilTypingError e
  | .CPP e => e
  | _ => "(a cause outside the C frontend's desugaring and typing)"

/-- `Cerb_location.string_of_pos` of the location's head position (`head_pos_of_location`'s first component):
`file:line:col`; its second component — the source line with a caret, read from the file — is not printed
(a deviation from the OCaml). -/
def headPos : CerbLocation.Loc → String
  | .point p | .region p _ _ => s!"{p.file}:{p.line}:{p.col}"
  | .regions ((p, _) :: _) _ => s!"{p.file}:{p.line}:{p.col}"
  | .unknown | .regions [] _ => "unknown location "
  | .other str => s!"other location ({str}) "

/-- The typed Ail of one translation unit: `(digest, (main, sigma), the files its locations name)`. -/
structure Result where
  digest : String
  typed : Option sym × sigma genTypeCategory
  files : Array String
  sourceLayout : SourceLayout
  /-- warnings of the source check (an attribute in a namespace nothing reads), printed by the caller -/
  warnings : Array (CerbLocation.Loc × String) := #[]

/-- The pipeline's failures: a failure of the inputs (`Panic.panic_no_pos`'s message, no location), or
`c_file_to_ail`'s `Panic.panic loc` for a Cerberus frontend error (the location and the message). -/
abbrev Failure := Option CerbLocation.Loc × String

/-- GCC also accepts identifiers with a double underscore on each side. -/
private def gnuSpelling (spelling name : String) : Bool :=
  spelling == name || spelling == s!"__{name}__"

/-- The `gnu::` and `clang::` attributes that leave unchanged the meaning the model gives a program: diagnostics,
optimisation hints and symbol visibility. Every other attribute of those namespaces is refused in the default mode
(frontend/NORMALISATION.md, "GNU attributes"): an allowlist, so that an attribute nobody classified is not passed
over. `nonnull`, `pure` and `const` are not on it (a program that breaks one is undefined in GNU C and defined in
the model), nor is `section` (a `.noinit` object is not zero-initialised) [USER 2026-12-01, relayed]. -/
private def harmlessGnuAttributes : List String :=
  ["unused", "used", "always_inline", "noinline", "cold", "hot", "format", "format_arg",
   "warn_unused_result", "deprecated", "fallthrough", "visibility"]

/-- What the source check gathers. -/
private structure SourceCheck where
  layout : SourceLayout := {}
  warnings : Array (CerbLocation.Loc × String) := #[]

/-- Inspect the validated Cabs tree before desugaring can erase a source
    requirement or fold a layout-dependent constant. Record member alignment
    by declarator location, which AIL carries on ordinary and flexible fields. -/
private partial def checkSourceConstructs (compat : Bool) (skipBodies : List String) (json : Lean.Json) :
    StateT SourceCheck (Except Failure) Unit := do
  match json with
  | .arr xs => xs.forM (checkSourceConstructs compat skipBodies)
  | .obj fields =>
    -- `//@rc::skip_body`: the body of a named definition is not translated, so it is not inspected either. Its
    -- attributes, specifiers and declarator still are.
    if fields.get? "tag" == some (.str "FunDef") then
      let name := (json.getObjVal? "declarator" >>= (·.getObjVal? "direct") >>= (·.getObjVal? "direct")
        >>= (·.getObjVal? "id") >>= (·.getObjVal? "name") >>= (·.getStr?)).toOption
      if let some name := name then
        if skipBodies.contains name then
          for (key, child) in fields.toList do
            if key != "body" then checkSourceConstructs compat skipBodies child
          return
        -- The standard attribute `[[noreturn]]` on a definition, as the keyword `_Noreturn` on one (which the
        -- translation refuses: Ail carries the keyword, not the attribute). Default mode only.
        unless compat do
          if let .ok (.arr attrs) := json.getObjVal? "attrs" >>= (·.getObjVal? "attrs") then
            for a in attrs do
              if let .ok attr := CabsImport.jsonToAttribute a then
                let .Identifier loc spelt := attr.attr_id
                if attr.attr_ns.isNone && ["noreturn", "__noreturn__", "_Noreturn"].contains spelt then
                  throw (some loc, s!"Not implemented: `_Noreturn` function [{name}] is defined in this unit. Returning from it is undefined in C and a return in the model, which has no `_Noreturn`.")
    -- An AIL literal carries no evidence of the type whose layout was folded.
    -- _Alignof is unsupported. Each sizeof must reach the typed layout check.
    if fields.get? "tag" == some (.str "CabsExpression") then
      let tag := (json.getObjVal? "expr" >>= CabsImport.getTag).toOption
      if tag == some "CabsEalignof" || tag == some "CabsEsizeof_type" || tag == some "CabsEsizeof_expr" then
        let loc ← ofExcept <| (json.getObjVal? "loc" >>= CabsImport.jsonToLoc).mapError
          (fun msg => (none, s!"cabs-json parse error: {msg}"))
        if tag == some "CabsEalignof" then throw (some loc, "Not implemented: expr alignof.")
        match loc with
        | .unknown | .other _ | .regions [] _ =>
          throw (some loc, "Not implemented: sizeof without a source position.")
        | _ => pure ()
        if (← get).layout.pendingSizeof.contains loc then
          throw (some loc, "Not implemented: distinct sizeof occurrences at one source position.")
        modify fun s => { s with layout.pendingSizeof := s.layout.pendingSizeof.insert loc }
    if fields.get? "tag" == some (.str "Attribute") then
      let attr ← ofExcept <| (CabsImport.jsonToAttribute json).mapError
        (fun msg => (none, s!"cabs-json parse error: {msg}"))
      if let some (.Identifier _ ns) := attr.attr_ns then
        let .Identifier loc name := attr.attr_id
        if gnuSpelling ns "gnu" && (gnuSpelling name "packed" || gnuSpelling name "aligned") then
          throw (some loc, s!"Not implemented: GNU layout attribute [{ns}::{name}].")
        -- Any other `gnu::` or `clang::` attribute outside the allowlist can change what the program means (`weak`,
        -- `alias`, `constructor`, `noreturn`, …) and nothing here models it. The default mode refuses it; RefinedC
        -- ignores it without a word, so the upstream-compatible mode ignores it too and says so.
        if (gnuSpelling ns "gnu" || ns == "clang") && !harmlessGnuAttributes.any (gnuSpelling name) then
          if compat then
            modify fun s => { s with warnings := s.warnings.push (loc, s!"attribute [{ns}::{name}] is ignored, as RefinedC ignores it, and it can change what the program means; the default mode refuses it") }
          else
            throw (some loc, s!"Not implemented: attribute [{ns}::{name}]. It is not among the attributes known to leave the program's meaning unchanged ({", ".intercalate harmlessGnuAttributes}), and the translation models no other.")
        -- An attribute in a namespace nothing here reads is ignored, as standard C and RefinedC's frontend do. A
        -- misspelt `rc::` (`[[rd::ensures("{False}")]]`) is such an attribute and leaves the function proved against
        -- a weaker contract: RefinedC drops it silently, here a warning names it (both modes).
        unless ns == "rc" || gnuSpelling ns "gnu" || ns == "clang" do
          modify fun s => { s with warnings := s.warnings.push (loc, s!"attribute [{ns}::{name}] is in a namespace this tool does not read and is ignored; if it is a RefinedC annotation, spell it [rc::{name}]") }
      return
    if fields.get? "tag" == some (.str "Struct_declaration") &&
        fields.get? "alignment_specifiers" != some (.arr #[]) then
      let decoded ← ofExcept <| (CabsImport.jsonToStructDecl json).mapError
        (fun msg => (none, s!"cabs-json parse error: {msg}"))
      let .Struct_declaration _ _ _ _ specs decls := decoded
        | throw (none, "cabs-json parse error: expected a member declaration")
      if decls.isEmpty then throw (none, "Not implemented: alignment on an unnamed member.")
      for decl in decls do
        let .SDecl_simple d := decl
          | throw (none, "Not implemented: alignment on a bit-field.")
        let loc := Located.locOf d
        match memberAlignmentDemand specs with
        | .error msg => throw (some loc, "Not implemented: " ++ msg ++ ".")
        | .ok (.bytes 0) => pure ()
        | .ok demand => modify fun s => { s with layout.memberAlignments := (loc, demand) :: s.layout.memberAlignments }
    -- desugar_declaration_base can replace an initialized qualifier-form
    -- atomic object's type with its initializer's non-atomic type.
    if fields.get? "tag" == some (.str "Declaration_base") then
      if let .ok (.arr qs) := (json.getObjVal? "specifiers").bind (·.getObjVal? "type_qualifiers") then
        if qs.any (fun q => (CabsImport.getTag q).toOption == some "Q_Atomic") then
          if let .ok (.Declaration_base _ _ decls) := CabsImport.jsonToDeclaration json then
            for decl in decls do
              if let .InitDecl loc _ (some _) := decl then
                throw (some loc, "Unsupported _Atomic qualifier on an initialized declaration: the pinned C frontend can discard it; use _Atomic(type).")
    for (_, child) in fields.toList do checkSourceConstructs compat skipBodies child
  | _ => pure ()

/-- Run the frontend to typed Ail; `runtime` is the directory holding `libcore/`. -/
def frontend (runtime : String) (jsonContent : String) (skipBodies : List String := []) (compat : Bool := false) :
    IO (Except Failure Result) := do
  let (digest, tunit, files) ← match CabsImport.parseJsonWithFiles jsonContent with
    | .ok x => pure x
    | .error e => return .error (none, s!"cabs-json parse error: {e}")
  let sourceCheck ← match Lean.Json.parse jsonContent with
    | .error msg => return .error (none, s!"cabs-json parse error: {msg}")
    | .ok json => match (checkSourceConstructs compat skipBodies json).run {} with
      | .error failure => return .error failure
      | .ok (_, gathered) => pure gathered
  let sourceLayout := sourceCheck.layout
  let _ ← (CerberusFresh.setDigestIO digest : BaseIO Unit)
  let stdCorePath := filenameConcat (filenameConcat runtime "libcore") "std.core"
  unless ← System.FilePath.pathExists stdCorePath do
    return .error (none, s!"couldn't find the Core standard library file (looked at: `{stdCorePath}')")
  let stdContent ← IO.FS.readFile stdCorePath
  let stdFile ← match CoreParser.parseLibraryFile stdCorePath stdContent with
    | .ok f => pure f
    | .error e => return .error (none, s!"failed to parse std.core: {e}")
  let (ailnames, stdFunMap) := loadCoreStdlib stdFile
  let implPath := filenameConcat (filenameConcat runtime "libcore") "impls/gcc_4.9.0_x86_64-apple-darwin10.8.0.impl"
  unless ← System.FilePath.pathExists implPath do
    return .error (none, s!"couldn't find the implementation file (looked at: `{implPath}')")
  let implContent ← IO.FS.readFile implPath
  let implFile ← match CoreParser.parseLibraryFile implPath implContent with
    | .ok f => pure f
    | .error e => return .error (none, s!"failed to parse impl file: {e}")
  let coreImpl := loadCoreImpl implFile
  let coreEvalStuff : Fmap String sym × fun_map Unit × impl := (ailnames, stdFunMap, coreImpl)
  let supply : Nat := 0
  -- The desugarer's configuration (first at cerberus-lean 03c8b4451; the pin is in `frontend/lakefile.lean`; the merge-base bump onto upstream 334a1563b:
  -- `Cabs_to_ail.desugar` takes a `desug_config`): the defaults the pipeline RefinedC's `cerb_wrapper` runs through
  -- computes with no switch set (`mk_elab_config`: Normal_callconv, the PNVI/CHERI/CN/strict-arithmetic readers off,
  -- branching on an unspecified value elaborated as UB) — the port's frontend run is upstream RefinedC's, plumbing only.
  -- The implementation profile (Cerberus contract D20) is HafniumImpl, the one RefinedC's `cerb_wrapper.ml:44` sets
  -- before its frontend runs: plain `char` is unsigned in constant evaluation and typing, as in the layouts of
  -- `RefinedCFrontend.HafniumImpl`. Desugaring and typing below must use the same profile.
  let desugRes ← (letI : LemFuel := ⟨defaultFuel⟩; letI : CerberusImpl.ImplProfile := RefinedCFrontend.HafniumImpl.profile;
    letI : CerbGlobal.Switches := ⟨CerbGlobal.defaultSwitches⟩;
    let elabConf : elab_config :=
      { calling_convention1 := Normal_callconv
        is_PNVI := CerbGlobal.is_PNVI ()
        is_CHERI := CerbGlobal.is_CHERI ()
        is_CN := CerbGlobal.backend_name () == "Cn"
        strict_pointer_arith := CerbGlobal.has_strict_pointer_arith ()
        branching_on_unspec := .Elab_UB }
    let desugConf : desug_config := { elab_conf := elabConf }
    (CerberusFresh.forceIO
      (fun () => desugar fmapEmpty fmapEmpty supply defaultAddressSpaceTop desugConf coreEvalStuff empty_init "main" tunit) : BaseIO _))
  match desugRes with
  | .Exception (loc, cause) =>
    -- `cerb_wrapper.c_file_to_ail`: `Panic.panic loc "Frontend error.\n%s\n%s" (short_message err) pos`
    return .error (some loc, s!"Frontend error.\n{shortMessage cause}\n{headPos loc}")
  | .Result (_, (mainSym, ailProg), _) =>
    let enumDefs : Fmap sym integerType := Lem_Map.fromList ailProg.enum_definitions
    let tyRes ← (letI : CerberusImpl.ImplProfile := RefinedCFrontend.HafniumImpl.profile; CerberusFresh.forceIO (fun () =>
      runErrorMonad (annotate_program enumDefs fmapEmpty (mainSym, ailProg))) : BaseIO _)
    match tyRes with
    | .inl (loc, err) =>
      return .error (some loc, s!"Frontend error.\n{stringOfAilTypingError err}\n{headPos loc}")
    | .inr typed => return .ok { digest, typed, files, sourceLayout, warnings := sourceCheck.warnings }

end RefinedCFrontend.Pipeline
