import Lake
open Lake DSL System

/-!
The C frontend of RefinedC for Lean: a tool, not a theorem. It reads C through a pinned fork of Cerberus (cerberus-lean) and
prints the Lean modules that the RefinedC library checks. Nothing here is in the trust chain of a proof: what is
trusted about it is stated in ../README.md.

cerberus-lean is an ordinary requirement. Its Lean model is generated from Lem sources and its C parser is an OCaml
program, so the target `cerberus` below runs Cerberus's own Makefile rules in the fetched package before any module
is built. That needs OCaml and Lem, installed as docs/SETUP.md says; the target says so when they are missing.
-/

package RefinedCFrontend where
  description := "The C frontend of an independent Lean 4 port of RefinedC (pre-alpha). Not written, reviewed or \
    endorsed by the RefinedC authors."
  -- No `license` field, as in the library's lakefile: the files are under BSD-3-Clause except two under LGPL-2.1 with
  -- the OCaml linking exception (RefinedCFrontend/OCaml/LICENSE.md); ../NOTICE.md is the statement.
  licenseFiles := #["../LICENSE", "../NOTICE.md"]
  -- Built in this repository, the library and this tool share one dependency directory. (The setting applies only
  -- when this package is the workspace root: a project that requires it has its own.)
  packagesDir := "../.lake/packages"
  leanOptions := #[⟨`autoImplicit, false⟩]
  extraDepTargets := #[`cerberus]

/-- cerberus-lean, a pinned fork of Cerberus: the C parser (OCaml) and the Lean model of its elaboration. -/
require CerberusLean from git
  "https://github.com/OathTech/cerberus-lean" @ "3d07098b8215197835a750141d293b603e98b13d" / "lean_frontend"

/-- The library: the execution harness maps the translated program into its Caesium syntax and runs its stepper. -/
require RefinedC from ".."

/-- The checkout of Cerberus that Lake fetched (the package is its `lean_frontend` directory). -/
def cerberusRoot : FetchM FilePath := do
  let some cerberus ← findPackageByName? `CerberusLean
    | error "the package CerberusLean is not in the workspace"
  let some root := cerberus.dir.parent
    | error s!"the package CerberusLean has no parent directory: {cerberus.dir}"
  return root

/-- The programs Cerberus's build rules call, each with what provides it. -/
def cerberusTools : Array (String × String) := #[
  ("make", "make"), ("cc", "a C compiler"), ("ocamlfind", "OCaml (the opam switch)"),
  ("dune", "dune (the opam switch)"), ("menhir", "menhir (the opam switch)"), ("lem", "Lem (the opam switch)")]

/--
What the frontend needs from Cerberus beyond its checked-in sources: the Lean model that Lem generates
(`lean_frontend/generated`) and the OCaml program that parses C (`_build/default/backend/driver/main.exe`, with the
runtime headers it installs). Built by Cerberus's own rules, once for a revision of Cerberus.
-/
target cerberus pkg : Unit := Job.async do
  let root ← cerberusRoot
  let rev := (← captureProc { cmd := "git", args := #["-C", root.toString, "rev-parse", "HEAD"] }).trimAscii.toString
  let stamp := pkg.buildDir / "cerberus.rev"
  -- where the translator finds Cerberus's parser and headers and the library's own headers: it reads this file
  -- from beside its `bin` directory (RefinedCFrontend/Driver.lean)
  let some library ← findPackageByName? `RefinedC
    | error "the package RefinedC is not in the workspace"
  let paths := s!"{root}\n{library.dir}\n"
  let record := pkg.buildDir / "refinedc-frontend.paths"
  let recorded ← if ← record.pathExists then IO.FS.readFile record else pure ""
  unless recorded == paths do
    IO.FS.createDirAll pkg.buildDir
    IO.FS.writeFile record paths
  let built := root / "_build" / "default" / "backend" / "driver" / "main.exe"
  let generated := root / "lean_frontend" / "generated" / "Core.lean"
  if (← stamp.pathExists) && (← built.pathExists) && (← generated.pathExists) then
    if (← IO.FS.readFile stamp).trimAscii.toString == rev then return ()
  let mut missing := #[]
  for (tool, what) in cerberusTools do
    let found ← try (·.exitCode == 0) <$> IO.Process.output { cmd := "which", args := #[tool] } catch _ => pure false
    unless found do missing := missing.push s!"`{tool}` ({what})"
  -- Cerberus's driver, which its own build runs, reads the switch's location from the environment `opam env` sets
  if (← IO.getEnv "OPAM_SWITCH_PREFIX").isNone then missing := missing.push "an active opam switch (`OPAM_SWITCH_PREFIX` is not set)"
  unless missing.isEmpty do
    error s!"the C frontend is built from Cerberus's sources, which needs OCaml and Lem, and these were \
      not found: {", ".intercalate missing.toList}. Install them as the section \
      \"Requirements\" of refinedc-lean's docs/SETUP.md says (an opam switch with Lem and Cerberus's dependencies), \
      make the switch current in this shell (`eval $(opam env --switch=cerberus)`) and run the command again."
  logInfo s!"building Cerberus at {rev} in {root} (the Lean model from Lem, the C parser with dune); this runs once"
  let run (cmd : String) (args : Array String) : JobM Unit :=
    proc { cmd, args, cwd := root } (quiet := true)
  run "make" #["prelude-src"]
  run "make" #["lean-prelude-src"]
  run "dune" #["build", "--root", ".", "backend/driver/main.exe", "cerberus-lib.install"]
  run "dune" #["install", "--root", ".", "--prefix", (root / "_build" / "local-install").toString, "cerberus-lib"]
  run "dune" #["build", "--root", ".", "cerberus.install"]
  IO.FS.createDirAll pkg.buildDir
  IO.FS.writeFile stamp (rev ++ "\n")

/-- Cerberus calls into `native/md5.c`; its object file is built here and linked into each executable. -/
target md5 pkg : FilePath := do
  let source ← inputTextFile ((← cerberusRoot) / "lean_frontend" / "native" / "md5.c")
  buildO (pkg.buildDir / "native" / "md5.o") source #[] #["-O2"] (← getLeanc)

/-- The translation from Cerberus typed Ail and the printer of the generated modules. It imports only Cerberus and Lean. -/
@[default_target] lean_lib RefinedCFrontend

/-- The execution harness: translated programs run by the Caesium stepper, for comparison with the Cerberus driver. -/
@[default_target] lean_lib CaesiumHarness

/-- The translator: `lake exe refinedc-frontend FILE.c` writes the Lean modules of a C file into the package the
file is in (RefinedCFrontend/Driver.lean). -/
@[default_target] lean_exe «refinedc-frontend» where
  root := `RefinedCFrontend.Main
  supportInterpreter := true
  moreLinkObjs := #[md5]

@[default_target] lean_exe «caesium-harness» where
  root := `CaesiumHarness.Main
  supportInterpreter := true
  moreLinkObjs := #[md5]

@[default_target] lean_exe «caesium-map-sexp» where
  root := `CaesiumHarness.MapSexp
  supportInterpreter := true
  moreLinkObjs := #[md5]

@[default_target] lean_exe «caesium-map-lean» where
  root := `CaesiumHarness.MapLean
  supportInterpreter := true
  moreLinkObjs := #[md5]
