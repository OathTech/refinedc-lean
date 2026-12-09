import RefinedCFrontend
import CaesiumHarness
import CaesiumHarness.LeanQuote
/-!
# caesium-map-lean — the map's side of the Lean printer's speedbump (`scripts/upstream/check-frontend-lean.sh`)

    caesium-map-lean --runtime DIR --source REL.c --cpp FILE.i [--link REL.c,FILE.i,FILE.json]… --module M --out FILE.lean FILE.json

The same inputs and the same assembly as `caesium-harness` and `caesium-map-sexp` (the differential's Cabs JSON and
preprocessed text of one of the 57 sources, the linked siblings), nothing run: writes the check module of the source
(`frontend/CaesiumHarness/LeanQuote.lean`'s `checkModule`): one `map_check` per function of the main unit, the generated
module `M`'s `impl_<f>` at the environment's locations against the map's term as Lean source. Exits 0 when every
function was carried by the map, 1 when the map refused one (`unmapped:` on stderr; the check module records the
refusal, so the verdict is red), 2 on a failure of the inputs, of the port, of the assembly or of the printer.
-/

open CaesiumHarness

structure Args where
  runtime : String := ""
  source : String := ""
  cpp : String := ""
  links : List (String × String × String) := []
  module : String := ""
  out : String := ""
  json : String := ""

def parseArgs : List String → Args → Except String Args
  | [], a => pure a
  | "--runtime" :: v :: rest, a => parseArgs rest { a with runtime := v }
  | "--source" :: v :: rest, a => parseArgs rest { a with source := v }
  | "--cpp" :: v :: rest, a => parseArgs rest { a with cpp := v }
  | "--module" :: v :: rest, a => parseArgs rest { a with module := v }
  | "--out" :: v :: rest, a => parseArgs rest { a with out := v }
  | "--link" :: v :: rest, a =>
    match v.splitOn "," with
    | [src, cpp, json] => parseArgs rest { a with links := a.links ++ [(src, cpp, json)] }
    | _ => .error s!"--link: expected REL.c,FILE.i,FILE.json: {v}"
  | [j], a => pure { a with json := j }
  | x :: _, _ => .error s!"unexpected argument: {x}"

def usage : String :=
  "usage: caesium-map-lean --runtime DIR --source REL.c --cpp FILE.i [--link REL.c,FILE.i,FILE.json]... --module M --out FILE.lean FILE.json"

def main (argv : List String) : IO UInt32 := do
  let args ← match parseArgs argv {} with
    | .ok a => pure a
    | .error e => fatal s!"{e}\n{usage}"
  if args.runtime == "" || args.source == "" || args.cpp == "" || args.json == "" || args.module == "" || args.out == "" then
    fatal usage
  let mainTU ← loadTU args.runtime args.source args.cpp args.json
  let mut links : List TU := []
  for (src, cpp, json) in args.links do
    links := links ++ [← loadTU args.runtime src cpp json]
  let p ← match assemble mainTU links with
    | .ok p => pure p
    | .error msg => fatal s!"caesium-map-lean: the program of {args.source} cannot be assembled: {msg}"
  for (f, msg) in p.unmapped do IO.eprintln s!"unmapped: {f}: {msg}"
  match LeanQuote.checkModule p args.module with
  | .ok s =>
    IO.FS.writeFile ⟨args.out⟩ s
    IO.println s!"caesium-map-lean: {args.source}: {p.functions.length} function(s) quoted, {p.unmapped.length} unmapped, into {args.out}"
    return if p.unmapped.isEmpty then 0 else 1
  | .error msg => fatal s!"caesium-map-lean: {args.source}: {msg}"
