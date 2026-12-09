import RefinedCFrontend
import CaesiumHarness
/-!
# caesium-map-sexp — the Lean side of the mechanical map check (`scripts/upstream/check-caesium-map.sh`)

    caesium-map-sexp --runtime DIR --source REL.c --cpp FILE.i [--link REL.c,FILE.i,FILE.json]… FILE.json

The same inputs and the same assembly as `caesium-harness` (the differential's Cabs JSON and preprocessed text of one
of the 57 sources, the linked siblings), nothing run: prints the program's environment (`env name loc`) and every
function of the main unit as the map produced it (`fn name term`) in the S-expression grammar of
`frontend/CaesiumHarness/SExp.lean`, for the comparator to set against Coq's normal form of the oracle's `impl_<name>`. Exits 0
when every function was printed, 1 when the map could not carry one (`unmapped:` on stderr; the comparator then
reports it missing), 2 on a failure of the inputs, of the port, of the assembly or of the printer.
-/

open CaesiumHarness

structure Args where
  runtime : String := ""
  source : String := ""
  cpp : String := ""
  links : List (String × String × String) := []
  json : String := ""

def parseArgs : List String → Args → Except String Args
  | [], a => pure a
  | "--runtime" :: v :: rest, a => parseArgs rest { a with runtime := v }
  | "--source" :: v :: rest, a => parseArgs rest { a with source := v }
  | "--cpp" :: v :: rest, a => parseArgs rest { a with cpp := v }
  | "--link" :: v :: rest, a =>
    match v.splitOn "," with
    | [src, cpp, json] => parseArgs rest { a with links := a.links ++ [(src, cpp, json)] }
    | _ => .error s!"--link: expected REL.c,FILE.i,FILE.json: {v}"
  | [j], a => pure { a with json := j }
  | x :: _, _ => .error s!"unexpected argument: {x}"

def usage : String :=
  "usage: caesium-map-sexp --runtime DIR --source REL.c --cpp FILE.i [--link REL.c,FILE.i,FILE.json]... FILE.json"

def main (argv : List String) : IO UInt32 := do
  let args ← match parseArgs argv {} with
    | .ok a => pure a
    | .error e => fatal s!"{e}\n{usage}"
  if args.runtime == "" || args.source == "" || args.cpp == "" || args.json == "" then fatal usage
  let mainTU ← loadTU args.runtime args.source args.cpp args.json
  let mut links : List TU := []
  for (src, cpp, json) in args.links do
    links := links ++ [← loadTU args.runtime src cpp json]
  let p ← match assemble mainTU links with
    | .ok p => pure p
    | .error msg => fatal s!"caesium-map-sexp: the program of {args.source} cannot be assembled: {msg}"
  for (f, msg) in p.unmapped do IO.eprintln s!"unmapped: {f}: {msg}"
  match SExp.program p with
  | .ok s =>
    IO.print s
    return if p.unmapped.isEmpty then 0 else 1
  | .error msg => fatal s!"caesium-map-sexp: {args.source}: {msg}"
