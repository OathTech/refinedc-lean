/-
frontend/CaesiumHarness/Load.lean — ONE TRANSLATION UNIT through the pipeline and the port, as `refinedc-frontend` runs them: the
differential's inputs (the Cabs JSON and the preprocessed text of one of the 57 sources) to the port's AST with the
typed Ail beside it (`TU`), shared by the harness (`caesium-harness`, `Main.lean`) and the map check's printer
(`caesium-map-sexp`, `MapSexp.lean`). The check
loads a source exactly as the harness does.
-/
import RefinedCFrontend
import CaesiumHarness.Harness
import CaesiumHarness.Frontend
set_option autoImplicit false

namespace CaesiumHarness
open RefinedCFrontend

/-- A failure of the inputs or of the port: the message on stderr, exit 2 (the executables' contract: nothing ran). -/
def fatal {α : Type} (msg : String) : IO α := do
  IO.eprintln msg
  IO.Process.exit 2

/-- The names of the file-scope objects the C source INITIALISES (`T x = …;` at top level, from the Cabs translation unit
the pipeline read): the desugarer gives every file-scope object a constant, so the source's own initialisers are told
apart here (zero exactly where no initialiser exists). -/
def initialisedNames (tu : translation_unit) : List String :=
  match tu with
  | .TUnit decls => decls.foldl (fun acc d =>
    match d with
    | .EDecl_decl (.Declaration_base _ _ inits) =>
      acc ++ inits.filterMap fun
        | .InitDecl _ (.Declarator _ dd) (some _) => nameOf dd
        | _ => none
    | _ => acc) []
where
  nameOf : direct_declarator → Option String
    | .DDecl_identifier _ (.Identifier _ s) => some s
    | .DDecl_declarator (.Declarator _ dd) => nameOf dd
    | .DDecl_array dd _ => nameOf dd
    | .DDecl_function dd _ => nameOf dd

/-- One translation unit through the pipeline and the port, as `refinedc-frontend` runs them. `compat` is that
executable's `--compat`: the upstream-compatible mode, in which the default mode's stricter analyses do not refuse. -/
def loadTU (runtime source cpp json : String) (selection : Option String := none)
    (translationOnly : Bool := false) (compat : Bool := false) : IO TU := do
  let frontend ← match ← Frontend.resolve selection with
    | .ok frontend => pure frontend
    | .error refusal => fatal refusal
  let cppText ← IO.FS.readFile ⟨cpp⟩
  let lines := LineMap.cppLines cppText
  let ca ← match CommentAnnot.parseAnnots lines with
    | .ok ca => pure ca
    | .error (.panic msg) => fatal s!"caesium-harness: {source}: the port rejects the source: {msg}"
    | .error (.uncaught exn) => fatal s!"caesium-harness: {source}: the port's internal error: {exn}"
  -- The harness executes and compares translated bodies; a body excluded by `rc::skip_body` has nothing to run.
  if !ca.skipBodies.isEmpty then
    fatal s!"caesium-harness: {source}: the source uses //@rc::skip_body ({", ".intercalate ca.skipBodies}); the execution harness does not support units with untranslated bodies"
  let jsonContent ← IO.FS.readFile ⟨json⟩
  let initialised ← match CabsImport.parseJsonWithFiles jsonContent with
    | .ok (_, tu, _) => pure (initialisedNames tu)
    | .error e => fatal s!"caesium-harness: {source}: cabs-json parse error: {e}"
  let res ← Pipeline.frontend runtime jsonContent (compat := compat)
  let res ← match res with
    | .ok r => pure r
    | .error (some loc, msg) =>
      if translationOnly then fatal s!"Frontend error.\n[{CerbLocation.stringFromLocation loc}] {msg}"
      else fatal s!"caesium-harness: {source}: frontend error [{CerbLocation.stringFromLocation loc}] {msg}"
    | .error (none, msg) =>
      if translationOnly then fatal s!"Frontend error.\n{msg}"
      else fatal s!"caesium-harness: {source}: {msg}"
  let (_, sigma) := res.typed
  let enumDefs : Fmap sym integerType := Lem_Map.fromList sigma.enum_definitions
  let lineMap := LineMap.build lines source
  let st0 : AilToCoq.State := { enumDefs, lineMap, sourceLayout := res.sourceLayout, compat }
  let (tres, st) := (frontend.translate source res.typed).run.run st0
  let ast ← match tres with
    | .ok ast => pure ast
    | .error e =>
      if translationOnly then fatal e.render
      else fatal s!"caesium-harness: {source}: the port rejects the source: {e.render}"
  let findings := ca.findings.toArray ++ st.findings
  for f in findings do IO.eprintln s!"finding: {f}"
  if !findings.isEmpty then fatal s!"caesium-harness: {source}: {findings.size} finding(s) of the port above; nothing run"
  -- the port's `layout_of` in its final state, for the globals' and the parameters' C types
  let layoutOfC (cty : ctype) : MapM CoqAst.Layout :=
    match (AilToCoq.layoutOf false cty).run.run st with
    | (.ok ly, _) => .ok ly
    | (.error e, _) => .error e.render
  pure { source, ast, sigma, typedefs := ca.typedefs, layoutOfC, initialised }

end CaesiumHarness
