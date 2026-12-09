import RefinedCFrontend
import CaesiumHarness
/-!
# Shared command-line entry point for upstream and extension executables

    caesium-harness --runtime DIR --source REL.c --cpp FILE.i [--link REL.c,FILE.i,FILE.json]… [--fuel N] [--globals]
                    [--main-only] [--compat] [--trace] [--frontend NAME] FILE.json

The same inputs as `refinedc-frontend` (the differential's Cabs JSON and preprocessed text of one of the 57 sources): the
pinned semantics' `desugar` + `annotate_program` (`Pipeline.frontend`), the port's `AilToCoq.translate` to its AST,
the map into Caesium's syntax type, the harness over the stepper. `--link` names a sibling source (with its own
inputs) whose definitions resolve the main unit's declared-only functions (the `talloc`, `sl_` and
`latch_` families). Prints one tab-separated line per function of the main source (`source  function  mode  args
outcome  steps  hooks`) on stdout, the findings the rulings produced on stderr as `finding: …` lines; `--globals` also
prints the globals' records (`global: …`) and the externals' resolutions (`external: …`). Exits 0 when every function
has an outcome, 1 when a function is NOT-RUN or a construct is unmapped (the table is still printed), 2 on a failure of
the inputs or of the port (a frontend rejection, a finding of the translation, which the port never writes past).
`--main-only` (the differential's mode): only the source's entry point is run, under `initial_prog main` as
before; the other functions get no row (no argument synthesis), the unmapped ones keep their `NOT-RUN unmapped` rows
(a call from `main` into one of them is reported by the differential); a source without an entry point gets the one
row `NOT-RUN no entry point`. The default mode (every function) is unchanged: the 57 sources' results do not move.
`--compat` is `refinedc-frontend`'s: the upstream-compatible translation. The driver differential passes it, since
its port step is the Coq back-end, which is always in that mode; a program whose result depends on the evaluation
order is then run and compared, not refused.
-/

namespace CaesiumHarness.Cli

open RefinedCFrontend
open CaesiumHarness

structure Args where
  runtime : String := ""
  source : String := ""
  cpp : String := ""
  links : List (String × String × String) := []
  fuel : Nat := 1000000
  printGlobals : Bool := false
  mainOnly : Bool := false
  /-- `--compat`: the upstream-compatible translation, as `refinedc-frontend --compat` -/
  compat : Bool := false
  trace : Bool := false
  json : String := ""
  frontend : Option String := none
  translateOnly : Bool := false
  /-- translation and the map into Caesium's syntax, no execution: the stage at which the port's printers refuse
  (the map mirrors their refusals); the extension runner's acceptance stage -/
  mapOnly : Bool := false

partial def parseArgs : List String → Args → Except String Args
  | [], a => pure a
  | "--frontend" :: v :: rest, a =>
    if a.frontend.isSome then .error "--frontend: select exactly one translator"
    else parseArgs rest { a with frontend := some v }
  | ["--frontend"], _ => .error "--frontend: expected an extension name"
  | "--translate-only" :: rest, a => parseArgs rest { a with translateOnly := true }
  | "--map-only" :: rest, a => parseArgs rest { a with mapOnly := true }
  | "--runtime" :: v :: rest, a => parseArgs rest { a with runtime := v }
  | "--source" :: v :: rest, a => parseArgs rest { a with source := v }
  | "--cpp" :: v :: rest, a => parseArgs rest { a with cpp := v }
  | "--link" :: v :: rest, a =>
    match v.splitOn "," with
    | [src, cpp, json] => parseArgs rest { a with links := a.links ++ [(src, cpp, json)] }
    | _ => .error s!"--link: expected REL.c,FILE.i,FILE.json: {v}"
  | "--fuel" :: v :: rest, a =>
    match v.toNat? with
    | some n => parseArgs rest { a with fuel := n }
    | none => .error s!"--fuel: not a number: {v}"
  | "--globals" :: rest, a => parseArgs rest { a with printGlobals := true }
  | "--main-only" :: rest, a => parseArgs rest { a with mainOnly := true }
  | "--compat" :: rest, a => parseArgs rest { a with compat := true }
  | "--trace" :: rest, a => parseArgs rest { a with trace := true }
  | [j], a => pure { a with json := j }
  | x :: _, _ => .error s!"unexpected argument: {x}"

def usage (programName : String) : String :=
  s!"usage: {programName} --runtime DIR --source REL.c --cpp FILE.i [--link REL.c,FILE.i,FILE.json]... [--fuel N] [--globals] [--main-only] [--compat] [--trace] [--frontend NAME] [--translate-only | --map-only] FILE.json"

def die {α : Type} (msg : String) (code : UInt8 := 2) : IO α := do
  IO.eprintln msg
  IO.Process.exit code

def main (argv : List String) (programName : String := "caesium-harness") : IO UInt32 := do
  let usage := usage programName
  let args ← match parseArgs argv {} with
    | .ok a => pure a
    | .error e => die s!"{e}\n{usage}"
  if args.runtime == "" || args.source == "" || args.cpp == "" || args.json == "" then die usage
  if args.translateOnly && args.mapOnly then die s!"--translate-only and --map-only: choose one stage\n{usage}"
  let stageOnly := args.translateOnly || args.mapOnly
  if args.frontend.isSome || stageOnly then
    match ← Frontend.resolve args.frontend with
    | .ok route =>
      let stage := if args.translateOnly then "translation" else if args.mapOnly then "translation and map" else "execution"
      IO.eprintln s!"evidence: {stage}; translator {route.name}; policy {route.policy}; no verification status"
    | .error refusal =>
      IO.eprintln refusal
      die "evidence: selection refusal; translator unregistered; policy none; no verification status"
  let mainTU ← loadTU args.runtime args.source args.cpp args.json args.frontend stageOnly args.compat
  let mut links : List TU := []
  for (src, cpp, json) in args.links do
    links := links ++ [← loadTU args.runtime src cpp json args.frontend stageOnly args.compat]
  if args.translateOnly then
    IO.println s!"translation: accept ({1 + links.length} unit(s)); assembly and execution not attempted"
    return 0
  if args.mapOnly then
    -- the map's verdict per defined function of the main unit, the globals' findings reported, nothing run; exit 2
    -- (fail closed) when a function has no Caesium term
    let p ← match assemble mainTU links with
      | .ok p => pure p
      | .error msg => die s!"{programName}: the program of {args.source} cannot be assembled: {msg}"
    for (src, gv) in p.globals do
      if let some f := gv.finding then IO.eprintln s!"finding: {src}: {f}"
    if p.unmapped.isEmpty then
      IO.println s!"mapping: accept ({1 + links.length} unit(s); {p.functions.length} function(s) mapped); execution not attempted"
      return 0
    IO.println s!"mapping: unmapped ({p.unmapped.length} of {p.functions.length + p.unmapped.length} function(s)); execution not attempted"
    for (f, msg) in p.unmapped do IO.println s!"unmapped:\t{f}\t{msg}"
    return 2
  -- the program and the runs
  let p ← match assemble mainTU links with
    | .ok p => pure p
    | .error msg => die s!"{programName}: the program of {args.source} cannot be assembled: {msg}"
  for (src, gv) in p.globals do
    if args.printGlobals then IO.println s!"global:\t{src}\t{gv.name}\t{gv.layout.ly_size}B\t{gv.record}"
    if let some f := gv.finding then IO.eprintln s!"finding: {src}: {f}"
  if args.printGlobals then
    for (f, _, how) in p.externals do IO.println s!"external:\t{args.source}\t{f}\t{how}"
  let short ← IO.mkRef false
  let emit (r : Row) : IO Unit := do
    IO.println r.line
    (← IO.getStdout).flush
    for f in r.findings do IO.eprintln s!"finding: {args.source}: {f}"
    if r.outcome.startsWith "NOT-RUN" then short.set true
  let trace (msg : String) : IO Unit := if args.trace then IO.eprintln s!"trace: {msg}" else pure ()
  runProgram p mainTU args.fuel emit trace args.mainOnly
  return if (← short.get) then 1 else 0

end CaesiumHarness.Cli
