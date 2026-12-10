import RefinedCFrontend
import RefinedCFrontend.Driver
/-!
# refinedc-frontend — the executable

    lake exe refinedc-frontend [OPTIONS] FILE.c...

is the translator a user runs: `Driver.run` preprocesses each C file, runs Cerberus's parser, and calls the
translation below on the result, writing the modules into the user's package (`Driver.lean`).

The translation itself is `main.ml`'s `run` ("refinedc check") over a Cabs JSON and the preprocessed text, selected
by `--cpp`. The driver calls it, and so do the comparisons with upstream (`scripts/upstream`):

    refinedc-frontend --runtime DIR --root ROOT --source REL.c --cpp FILE.i --coq-root refinedc --out OUTDIR [--side-root ROOT] [--labeled-locs FILE] [--lenient-locs] [--lean] [--compat [--no-extra-analysis]] [--budget-origin TEXT] [--heartbeats "f N reason"]… [--recdepth "f N reason"]… [--notice TEXT]… [--rc-include DIR] [--label-root DIR=LABEL]… [--side-dir DIR] [--coverage FILE] FILE.json

`--compat` selects the upstream-compatible translation: it translates what it accepts as upstream does (evaluation
order, block-scoped locals, a cast that removes `const`), except two corrections that apply in both modes (D1 and D2
of NORMALISATION.md: `p -= n` on a pointer, and an integer null pointer constant in a pointer slot); where upstream's
frontend has another bug this port fixes, it refuses instead of translating differently (unary `+`, `-`, `~` on an
operand narrower than `int`); and it runs upstream's two extra analyses as `warn.ml` has them, as warnings;
`--no-extra-analysis` turns those two off, as upstream's option does.
Without `--compat` the default mode translates the fix and refuses what its stricter analyses find
(`ExtraAnalysis`); `--no-extra-analysis` is then a usage error. The Coq back-end (no `--lean`) exists for comparison
with upstream's output and is always in the upstream-compatible mode. The library root a project's modules import
(`RefinedC`, or `RefinedC.Compat` for a compat project) is the driver's (`RefinedCFrontend/Driver.lean`) choice, made from the same
project setting (NORMALISATION.md, "Two modes").
A warning is one line on stderr, `[location] Warning: text`; it does not stop the translation or change the exit.

`--lean` selects the Lean back-end (`LeanPp`): `generated_code.lean`,
`generated_spec.lean` and the `generated_proof_*.lean` are written in place of the Coq files, the Coq printer's output
untouched. `--root` is RefinedC's project root (`Sys.chdir c_file.root_dir`; `Filename.relative_path` for the `file_N`
definitions and the Coq path), `--source` the C file relative to it (`c_file_rel`), `--cpp` the `cc -E -C` output
under the recipe (`Cerb_wrapper.cpp_lines`: the comment annotations and the line map), `--runtime` the cerberus
runtime directory (`libcore/`) the desugarer's mini-runs read, `--coq-root` the project's `coq_root`
(`rc-project.toml`), `--out` where `generated_code.v`, `generated_spec.v` and the `generated_proof_*.v` are written.
`--side-root` keeps side-file class discovery at the original project root when
the output module root is changed; it does not rewrite explicit imports.
Warnings and findings go to stderr. The exits are the OCaml's: a frontend rejection (`Panic.panic`: `not_impl`,
`forbidden`, a Cerberus frontend error, an invalid function/struct annotation) prints `[loc] message` and exits 1;
an exception the OCaml lets escape (`assert false`, `Failure`, `Not_found`, `Division_by_zero`) prints Cmdliner's
internal-error report and exits 125. The process fails closed on a Lean `panic!` (the semantics' `failwithI` seams
inside `desugar`/`annotate_program`, the port's bounds-checked accesses) on its own: `main` re-runs itself with
`LEAN_ABORT_ON_PANIC=1` when the variable is not set, so no caller's environment is relied on.

`--rc-include DIR` (N3 of `NORMALISATION.md`): a location's file under RefinedC's
include directory DIR prints relative to DIR's parent (`include/refinedc.h`, the form upstream's own repository prints
for that file) instead of the absolute path `relativePath` falls back to for a file outside `--root` — upstream's
`Filename.relative_path` falls back the same way, and RefinedC's own `refinedc_include` lies in the opam switch, so a
user project's generated code carries a machine path in upstream; here the driver (`RefinedCFrontend/Driver.lean`) passes the directory
and a committed generated module carries none. A location label only (the `file_N` string); nothing else changes.
`--label-root DIR=LABEL` does the same for any other directory outside `--root` (an external source tree): a file
under DIR prints as `LABEL/<path below DIR>`.

`--notice TEXT` (the Lean back-end only; repeatable): a one-line comment `/- TEXT -/` after each generated module's
"Generated from" line (`LeanPp.ppNotices`, LEAN-PRINTER.md L-notice). The text is the caller's: the driver (`RefinedCFrontend/Driver.lean`)
passes the project file's `notice` lines whose path prefix holds the source, e.g. the licence of a source that is under
other terms than the project. Comment lines only: no declaration changes.

`--heartbeats "<f> <N> <reason>"` (the Lean back-end only; repeatable): the source's recipe names a heartbeat figure for
the function `f` — its `recipe.env` line `heartbeats=<source>.c:<f> <N> <reason>`, read by
`scripts/reports/corpus-drift.sh` — and the printer emits `set_option maxHeartbeats <N> in` immediately before
`theorem type_<f>` with the reason as a one-line comment (`LeanPp.ppProof`, LEAN-PRINTER.md L-heartbeats). The one
budget mechanism (a declaration-scoped raise with its reason where a
legitimate proof needs it, no other budget machinery); the global default is never raised.
`--recdepth "<f> <N> <reason>"` uses the same declaration-scoped recipe for `maxRecDepth`
(LEAN-PRINTER.md L-recdepth); it does not change the global recursion bound.
`--budget-origin TEXT` names where the figures after it are recorded (the driver (`RefinedCFrontend/Driver.lean`) passes `rc-project.toml`
and `the command line`); the comment beside each figure prints it. Without it the text is the corpus's, `the source's
recipe.env`.
-/

open RefinedCFrontend

structure Args where
  runtime : String := ""
  root : String := ""
  source : String := ""
  cpp : String := ""
  coqRoot : String := "refinedc"
  /-- The original project's side-import root when output modules are renamed. -/
  sideRoot : Option String := none
  out : String := ""
  labeledLocs : String := ""
  lenientLocs : Bool := false
  lean : Bool := false
  /-- `--compat`: the upstream-compatible translation (always on with the Coq back-end). -/
  compat : Bool := false
  /-- `--no-extra-analysis`: upstream's option; the upstream-compatible mode's two analyses do not run. -/
  noAnalysis : Bool := false
  /-- `--heartbeats "f N reason"`: the per-function figures of the source's recipe (the Lean back-end). -/
  heartbeats : List (String × Nat × String × String) := []
  /-- Declaration-scoped maxRecDepth, with a reason, as for heartbeats. Both budget flags emit declaration-local
  options; neither changes C or Coq output. -/
  recdepth : List (String × Nat × String × String) := []
  /-- `--budget-origin TEXT`: where the figures that follow on the command line are recorded; printed in the comment
  beside each (`rc-project.toml`, `the command line`). The default is the corpus's. -/
  budgetOrigin : String := "the source's recipe.env"
  /-- `--rc-include DIR`: RefinedC's include directory; a file under it prints relative to its parent (N3). -/
  rcInclude : String := ""
  /-- `--label-root DIR=LABEL` (repeatable): a file under DIR, a directory outside `--root`, prints as `LABEL/<its path
  below DIR>`, so that generated code names no path of the machine it was generated on. -/
  labelRoots : List (String × String) := []
  /-- `--notice TEXT` (repeatable; the Lean back-end): a one-line notice printed as a comment after each generated
  module's "Generated from" line. -/
  notices : List String := []
  /-- `--side-dir DIR`: the directory of the library the generated modules belong to. A side file `X` of the module
  `<root>.a.b` is `DIR/a/b/X.lean`, beside that module's generated files. -/
  sideDir : String := ""
  json : String := ""
  /-- `--coverage FILE`: write one row per function of the unit saying whether its body was translated and what
  stands for its contract (the coverage statement of `//@rc::skip_body`). -/
  coverage : String := ""

partial def parseArgs : List String → Args → Except String Args
  | [], a => pure a
  | "--runtime" :: v :: rest, a => parseArgs rest { a with runtime := v }
  | "--root" :: v :: rest, a => parseArgs rest { a with root := v }
  | "--source" :: v :: rest, a => parseArgs rest { a with source := v }
  | "--cpp" :: v :: rest, a => parseArgs rest { a with cpp := v }
  | "--coq-root" :: v :: rest, a => parseArgs rest { a with coqRoot := v }
  | "--side-root" :: v :: rest, a => parseArgs rest { a with sideRoot := some v }
  | "--out" :: v :: rest, a => parseArgs rest { a with out := v }
  | "--labeled-locs" :: v :: rest, a => parseArgs rest { a with labeledLocs := v }
  | "--lenient-locs" :: rest, a => parseArgs rest { a with lenientLocs := true }
  | "--lean" :: rest, a => parseArgs rest { a with lean := true }
  | "--compat" :: rest, a => parseArgs rest { a with compat := true }
  | "--no-extra-analysis" :: rest, a => parseArgs rest { a with noAnalysis := true }
  | "--rc-include" :: v :: rest, a => parseArgs rest { a with rcInclude := v }
  | "--side-dir" :: v :: rest, a => parseArgs rest { a with sideDir := v }
  | "--label-root" :: v :: rest, a =>
    match v.splitOn "=" with
    | [dir, label] =>
      if dir == "" || label == "" then .error s!"--label-root: expected DIR=LABEL, got: {v}"
      else parseArgs rest { a with labelRoots := a.labelRoots ++ [(dir, label)] }
    | _ => .error s!"--label-root: expected DIR=LABEL, got: {v}"
  | "--notice" :: v :: rest, a =>
    -- one comment line: no line break, and nothing that would close or nest the comment
    if v.trimAscii.isEmpty || v.any (fun c => c == '\n' || c == '\r') || (v.splitOn "-/").length > 1 || (v.splitOn "/-").length > 1 then
      .error s!"--notice: expected one non-empty line without a comment delimiter, got: {v}"
    else parseArgs rest { a with notices := a.notices ++ [v] }
  | "--heartbeats" :: v :: rest, a =>
    match v.splitOn " " |>.filter (· ≠ "") with
    | f :: n :: reason =>
      match n.toNat? with
      | some k => if k == 0 || reason.isEmpty then .error s!"--heartbeats: a positive figure and a reason are required: {v}"
                  else parseArgs rest { a with heartbeats := a.heartbeats ++ [(f, k, " ".intercalate reason, a.budgetOrigin)] }
      | none => .error s!"--heartbeats: not a figure: {n} (in {v})"
    | _ => .error s!"--heartbeats: expected \"<function> <N> <reason>\", got: {v}"
  | "--budget-origin" :: v :: rest, a =>
    if v.trimAscii.isEmpty || v.any (fun c => c == '\n' || c == '\r') || (v.splitOn "-/").length > 1 then
      .error s!"--budget-origin: expected one non-empty line, got: {v}"
    else parseArgs rest { a with budgetOrigin := v }
  | "--recdepth" :: v :: rest, a =>
    match v.splitOn " " |>.filter (· ≠ "") with
    | f :: n :: reason =>
      match n.toNat? with
      | some k => if k == 0 || reason.isEmpty then .error s!"--recdepth: a positive figure and a reason are required: {v}"
                  else parseArgs rest { a with recdepth := a.recdepth ++ [(f, k, " ".intercalate reason, a.budgetOrigin)] }
      | none => .error s!"--recdepth: not a figure: {n} (in {v})"
    | _ => .error s!"--recdepth: expected \"<function> <N> <reason>\", got: {v}"
  | "--coverage" :: v :: rest, a => parseArgs rest { a with coverage := v }
  | [j], a => pure { a with json := j }
  | x :: _, _ => .error s!"unexpected argument: {x}"

/-- The usage line of the translation alone (`translateMain`). -/
def usage : String :=
  "usage: refinedc-frontend --runtime DIR --root ROOT --source REL.c --cpp FILE.i [--coq-root refinedc] [--side-root original] --out OUTDIR [--labeled-locs FILE] [--lenient-locs] [--lean] [--compat [--no-extra-analysis]] [--budget-origin TEXT] [--heartbeats \"f N reason\"]... [--recdepth \"f N reason\"]... [--notice TEXT]... [--rc-include DIR] [--label-root DIR=LABEL]... [--side-dir DIR] [--coverage FILE] FILE.json"

/-- Print `msg` to stderr and exit: 1 for `Panic.panic`/`panic_no_pos`, 125 for an uncaught OCaml exception
(Cmdliner's `Cmd.Exit.internal_error`). -/
def die {α : Type} (msg : String) (code : UInt8 := 1) : IO α := do
  IO.eprintln msg
  IO.Process.exit code

/-- The exe fails closed on a `panic!` without the caller setting anything: when `LEAN_ABORT_ON_PANIC` is not `1`,
run this executable again with it set (the Lean runtime reads it at start-up) and exit with the child's status (a
status that is zero in its low byte but not zero as a whole is reported as 1). -/
def ensureAbortOnPanic (argv : List String) : IO Unit := do
  match ← IO.getEnv "LEAN_ABORT_ON_PANIC" with
  | some "1" => pure ()
  | _ =>
    let exe ← IO.appPath
    let child ← IO.Process.spawn { cmd := exe.toString, args := argv.toArray, env := #[("LEAN_ABORT_ON_PANIC", some "1")] }
    let code ← child.wait
    IO.Process.exit (if code == 0 then 0 else if code.toUInt8 == 0 then 1 else code.toUInt8)

/-- `pp_file_def`'s `try Filename.relative_path root_dir file with Invalid_argument(_) -> file`
(`extra.ml:103-114`: both paths through `realpath`, the root a prefix of the file's path). Any failure — a path that
does not resolve, the root not a prefix — prints the file as it is. Departure (NORMALISATION.md N3): upstream
requires no separator after the root, so with the root `…/Walk` the file `…/WalkExt/inc/ext.h` prints as
`xt/inc/ext.h`; here the root must be followed by a separator, and a file outside it keeps its path. -/
def relativePath (root : String) (file : String) : IO String := do
  try
    let rootReal ← IO.FS.realPath ⟨root⟩
    let root := rootReal.toString
    let candidate : System.FilePath := if file.startsWith "/" then ⟨file⟩ else ⟨root⟩ / file
    let f := (← IO.FS.realPath candidate).toString
    if root == f then pure "."
    else if root.length > f.length then pure file
    else
      let fl := f.toList
      if String.ofList (fl.take (root.length + 1)) == root ++ "/" then
        pure (String.ofList (fl.drop (root.length + 1)))
      else pure file
  catch _ => pure file

/-- `Filename.dirname`/`basename`/`remove_extension` of the relative source: the Coq path members. -/
def sourceMembers (source : String) : List String :=
  let parts := (source.splitOn "/").filter (· != "")
  let base := match parts.getLast? with
    | some b => b
    | none => source
  let base := match base.splitOn "." with
    | [b] => b
    | bs => ".".intercalate bs.dropLast
  parts.dropLast ++ [base]

/-- The translation of one source from its preprocessed text and Cabs JSON: the form the driver and the comparisons
with upstream call. -/
def translateMain (argv : List String) : IO UInt32 := do
  ensureAbortOnPanic argv
  let args ← match parseArgs argv {} with
    | .ok a => pure a
    | .error e => die s!"{e}\n{usage}"
  if args.runtime == "" || args.root == "" || args.source == "" || args.cpp == "" || args.out == "" || args.json == "" then
    die usage
  -- the Coq back-end is compared with upstream's output: always the upstream-compatible mode
  let compat := args.compat || !args.lean
  if args.noAnalysis && !compat then
    die s!"--no-extra-analysis turns off the two analyses of the upstream-compatible mode (--compat); the default mode's analyses refuse and are not optional\n{usage}"
  -- the comment annotations (`Cerb_wrapper.cpp_lines` + `Comment_annot.parse_annots`)
  let cppText ← IO.FS.readFile ⟨args.cpp⟩
  let lines := LineMap.cppLines cppText
  let ca ← match CommentAnnot.parseAnnots lines with
    | .ok ca => pure ca
    | .error (.panic msg) => die msg
    | .error (.uncaught exn) => die s!"refinedc-frontend: internal error, uncaught exception:\n          {exn}" 125
  -- `rc::skip_body` is a refinedc-lean extension: the Coq back-end exists for comparison with RefinedC's output,
  -- and RefinedC rejects the line as an unknown annotation
  if !args.lean && !ca.skipBodies.isEmpty then
    die "Comment annotation error: [rc::skip_body] is a refinedc-lean extension and is not available with the Coq back-end."
  let ctxt := ca.context.map (fun s => "Context " ++ s)
  -- the Coq logical path (`Coq_path.append project_coq_root (rel_path @ [base_name])`)
  let path ← do
    let suffix := sourceMembers args.source
    let members ← match suffix.mapM CoqPath.memberOfString with
      | .ok ms => pure ms
      | .error msg =>
        die s!"File \"{args.source}\" does not correspond to a valid Coq module path.\nThe obtained module path segment is \"{".".intercalate suffix}\".\n{msg}"
    let rootPath ← match CoqPath.pathOfString args.coqRoot with
      | .ok p => pure p
      | .error e => die e
    pure (CoqPath.append rootPath members)
  -- typed Ail (`Cerb_wrapper.c_file_to_ail`: a frontend error is `Panic.panic loc`)
  let jsonContent ← IO.FS.readFile ⟨args.json⟩
  let res ← Pipeline.frontend args.runtime jsonContent ca.skipBodies compat
  let res ← match res with
    | .ok r => pure r
    | .error (some loc, msg) => die s!"[{CerbLocation.stringFromLocation loc}] {msg}"
    | .error (none, msg) => die msg
  let warn (ws : Array (CerbLocation.Loc × String)) : IO Unit :=
    for (loc, msg) in ws do IO.eprintln s!"[{CerbLocation.stringFromLocation loc}] Warning: {msg}"
  warn res.warnings
  -- the translation (`Ail_to_coq.translate c_file_rel ail_ast`)
  let (_, sigma) := res.typed
  let enumDefs : Fmap sym integerType := Lem_Map.fromList sigma.enum_definitions
  let lineMap := LineMap.build lines args.source
  let st0 : AilToCoq.State :=
    { enumDefs, lineMap, sourceLayout := res.sourceLayout, skipBodies := ca.skipBodies, compat,
      noAnalysis := args.noAnalysis }
  let (res, st) := (AilToCoq.translate args.source res.typed).run.run st0
  warn st.warnings
  let ast ← match res with
    | .ok ast => pure ast
    | .error e => die e.render e.exitCode.toUInt8
  let findings := ca.findings.toArray ++ st.findings
  for f in findings do IO.eprintln s!"finding: {f}"
  -- a finding (a position without a determined preprocessed line, an ambiguous annotation) is a failure unless
  -- --lenient-locs: the output would be a guess
  if !findings.isEmpty && !args.lenientLocs then
    die s!"refinedc-frontend: {findings.size} finding(s) above; the output is not written (pass --lenient-locs to write it anyway)"
  -- the coverage statement (`SkipBody.coverageRows`): every function definition, and every prototype with a contract
  if args.coverage != "" then
    IO.FS.writeFile ⟨args.coverage⟩ ("".intercalate ((SkipBody.coverageRows ast).map (· ++ "\n")))
  if args.labeledLocs != "" then
    IO.FS.writeFile ⟨args.labeledLocs⟩ ("\n".intercalate (st.labeledLocs.toList.map toString) ++ (if st.labeledLocs.isEmpty then "" else "\n"))
  -- `Filename.relative_path root_dir` for every file of the pool; N3: a file under RefinedC's include directory
  -- (`--rc-include`) relative to that directory's parent instead
  let rcInclude ← if args.rcInclude == "" then pure none else
    try pure (some (← IO.FS.realPath ⟨args.rcInclude⟩).toString) catch _ => pure none
  -- `--label-root`: the directories resolved once; the longest one that holds a file names it
  let mut labelRoots : List (String × String) := []
  for (dir, label) in args.labelRoots do
    let real ← try pure (← IO.FS.realPath ⟨dir⟩).toString catch _ =>
      die s!"refinedc-frontend: --label-root {dir}={label}: the directory does not resolve"
    labelRoots := labelRoots ++ [(real, label)]
  let labelled (real : String) : Option String :=
    let holding := labelRoots.filter fun (dir, _) => real.startsWith (dir ++ "/")
    match holding.foldl (fun best c => match best with
        | none => some c
        | some b => if c.1.length > b.1.length then some c else some b) none with
    | some (dir, label) => some (label ++ "/" ++ String.ofList (real.toList.drop (dir.length + 1)))
    | none => none
  let mut rel : List (String × String) := []
  for d in st.coqLocs.iterOrder do
    if rel.lookup d.file |>.isNone then
      let real ← try pure (← IO.FS.realPath ⟨d.file⟩).toString catch _ => pure d.file
      let r ← if let some l := labelled real then pure l else match rcInclude with
        | some inc =>
          if real.startsWith (inc ++ "/") then
            match (System.FilePath.mk inc).parent with
            | some parent => relativePath parent.toString real
            | none => relativePath args.root d.file
          else relativePath args.root d.file
        | none => relativePath args.root d.file
      rel := rel ++ [(d.file, r)]
  let relPath (f : String) : String := match rel.lookup f with | some r => r | none => f
  if !args.lean && !args.notices.isEmpty then
    die "--notice is printed by the Lean back-end only (--lean)"
  let ctx : CoqPp.Ctx := { flags := {}, pool := st.coqLocs, notices := args.notices }
  -- the Lean back-end prints a location's lines as lines of the source file (the pool holds preprocessed lines)
  let ctxLean := { ctx with sourceLine := fun l => (LineMap.lookup lineMap l.toNat).2 }
  IO.FS.createDirAll ⟨args.out⟩
  -- the printers' warnings (`Panic.wrn` while printing) go to stderr before the file is
  -- written or the exit the printer then dies on (upstream prints each as it goes)
  let write (file : String) (r : Except CoqPp.PpError String × Array String) : IO Unit := do
    let (r, ws) := r
    for w in ws do IO.eprintln w
    match r with
    | .ok text => IO.FS.writeFile (⟨args.out⟩ / file) text
    | .error e => die e.render e.exitCode.toUInt8
  -- the Lean back-end (`--lean`): the same files printed as Lean modules by `LeanPp`, in the same order; the
  -- `rc::context` lines are `variable …` (Coq's `Context …`)
  if args.lean then
    let ctxtLean := ca.context.map (fun s => "variable " ++ s)
    -- Read proof-context hints from side files that are also available as source.
    -- Lean checks dependencies introduced by imports on the generated signature.
    let mut sideClasses : List (String × List String) := []
    for (from_, mod) in ca.imports ++ ca.proofImports ++ ca.codeImports do
      let rootDot := args.sideRoot.getD args.coqRoot ++ "."
      if from_.startsWith rootDot then
        let comps := (String.ofList (from_.toList.drop rootDot.length)).splitOn "."
        -- the side file is in the generated directory of its source (`--side-dir`); printing detached from a
        -- library (`--out` alone) it may still be beside the source
        let inPlace : System.FilePath := ⟨args.sideDir⟩ / "/".intercalate comps / (mod ++ ".lean")
        let beside : System.FilePath := ⟨args.root⟩ / "/".intercalate comps.dropLast / (mod ++ ".lean")
        if args.sideDir != "" && (← inPlace.pathExists) then
          sideClasses := sideClasses ++ LeanPp.sideFileClassNames (← IO.FS.readFile inPlace)
        else if ← beside.pathExists then
          sideClasses := sideClasses ++ LeanPp.sideFileClassNames (← IO.FS.readFile beside)
    write "generated_code.lean" (CoqPp.renderWithWarnings ctxLean (LeanPp.ppCode path relPath ca.codeImports ast))
    write "generated_spec.lean" (CoqPp.renderWithWarnings ctx (LeanPp.ppSpec path ca.imports ca.inlined ca.typedefs ctxtLean sideClasses ast))
    let proofImports := ca.imports ++ ca.proofImports
    for (id, d) in ast.functions do
      match d with
      | .fdec _ => pure ()
      | .fdef def_ =>
        if CoqAst.isInlined def_ then pure ()
        else
          let hb := (args.heartbeats.find? (·.1 == id)).map fun (_, n, reason, origin) => (n, reason, origin)
          let rd := (args.recdepth.find? (·.1 == id)).map fun (_, n, reason, origin) => (n, reason, origin)
          write s!"generated_proof_{id}.lean" (CoqPp.renderWithWarnings ctx (LeanPp.ppProof path def_ proofImports ctxtLean (CoqAst.proofKind def_) ast ca.typedefs ca.inlined sideClasses hb rd))
    -- a `--heartbeats` figure naming no defined, non-inlined function of the source is a recipe error, never silent
    for (f, _, _, _) in args.heartbeats do
      match ast.functions.lookup f with
      | some (.fdef d) => if CoqAst.isInlined d then die s!"--heartbeats: {f} is inlined (no proof module)" else pure ()
      | _ => die s!"--heartbeats: no defined function {f} in the source"
    for (f, _, _, _) in args.recdepth do
      match ast.functions.lookup f with
      | some (.fdef d) => if CoqAst.isInlined d then die s!"--recdepth: {f} is inlined (no proof module)" else pure ()
      | _ => die s!"--recdepth: no defined function {f} in the source"
    return 0
  -- the code file, the spec file, then the proof files (`write_proof`: every defined, non-inlined function;
  -- `proof_imports = imports @ proof_imports`), in `main.ml`'s order: a file written before a later exit stays
  write "generated_code.v" (CoqPp.renderWithWarnings ctx (CoqPp.ppCode relPath ca.codeImports ast))
  write "generated_spec.v" (CoqPp.renderWithWarnings ctx (CoqPp.ppSpec path ca.imports ca.inlined ca.typedefs ctxt ast))
  let proofImports := ca.imports ++ ca.proofImports
  for (id, d) in ast.functions do
    match d with
    | .fdec _ => pure ()
    | .fdef def_ =>
      if CoqAst.isInlined def_ then pure ()
      else write s!"generated_proof_{id}.v" (CoqPp.renderWithWarnings ctx (CoqPp.ppProof path def_ proofImports ctxt (CoqAst.proofKind def_) ast))
  return 0

/-- `refinedc-frontend FILE.c…` is the driver (`Driver.run`): preprocessor, parser, translation, the modules written
into the package. With `--cpp FILE.i` and a Cabs JSON it is the translation alone (`translateMain`). -/
def main (argv : List String) : IO UInt32 :=
  if argv.contains "--cpp" then translateMain argv else RefinedCFrontend.Driver.run argv
