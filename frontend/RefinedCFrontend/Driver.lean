import Lake.Toml
/-!
# RefinedCFrontend.Driver — `lake exe refinedc-frontend FILE.c`: from a C file to Lean modules in the user's package

For each C file: run the C preprocessor (`cc -E`, RefinedC's recipe), run the Cerberus parser, translate, and write
`generated_code.lean`, `generated_spec.lean` and one `generated_proof_<f>.lean` per function into the package the
file is in. Then print one row per function. Nothing is built here: `lake build` builds the modules, and a proof the
automation cannot finish is the Lean error of its proof module.

Where things are. The package is the nearest directory at or above the C file with a lakefile, and the module root is
its first library (`lakefile.toml`), or `--module-root`. A C file `<dir>/<base>.c` of the package has its modules in
`<root>/<dir>/<base>/`, as `<root>.<dir>.<base>.generated_*`; a C file already inside `<root>/` has them beside it,
in `<base>/`. The preprocessed text and the parser's output are kept under the package's `.lake/refinedc-frontend/`.

The tool's own inputs are found from the executable: Lake's build of this package records, beside the executable's
directory, where the Cerberus package was fetched and where the `RefinedC` package is (`lakefile.lean`, target
`cerberus`). No environment variable is read.

`rc-project.toml`, optional, at or below the package root and at or above the C file: the same settings as the flags,
for a project that would otherwise repeat them on every command line. Relative paths in it are relative to its
directory; relative paths on the command line are relative to the current directory.
-/

namespace RefinedCFrontend.Driver
open System (FilePath)

def usage : String := "\
usage: lake exe refinedc-frontend [OPTIONS] FILE.c...

The C frontend of an independent Lean 4 port of RefinedC; not written, reviewed or endorsed by the RefinedC authors.
Translates each annotated C file into Lean modules of the package it is in: generated_code, generated_spec and one
generated_proof_<f> per function. Then run `lake build`.

  -I DIR, -D MACRO[=VALUE]   preprocessor options
  --compat                   the upstream-compatible translation; the modules import RefinedC.Compat
  --no-extra-analysis        with --compat: do not run upstream RefinedC's two extra analyses
  --heartbeats \"f N reason\"  a declaration-scoped heartbeat budget for the theorem of function f, with its reason
  --recdepth \"f N reason\"    the same for the recursion depth
  --module-root R            the module root (default: the first library of the package's lakefile.toml)
  --notice TEXT              a one-line comment printed in each generated module (a source under other terms)
  --external DIR=LABEL       files under DIR, a source tree outside the package, are named LABEL/<path> in the output
  --no-rc-include            do not put RefinedC's own headers (refinedc.h) on the include path
  --out DIR                  write the modules of one FILE.c into DIR instead
  --budget-origin TEXT       where the command line's budget figures are recorded, for the comment beside each

rc-project.toml (optional; the same settings, for every source at or below its directory):
  module_root = \"R\"   compat = true   notice = [\"<path prefix> <text>\"]
  [cpp]   include = [\"DIR\"]   define = [\"MACRO=VALUE\"]   use_rc_include = false
  [lean]  heartbeats = [\"<file>.c:<f> <N> <reason>\"]   recdepth = [...]

Exit: 0 when every file is translated, 1 when one is refused, 2 for wrong arguments or a missing input."

/-- Print `msg` to stderr and exit (2: wrong arguments or a missing input). -/
def die {α : Type} (msg : String) (code : UInt8 := 2) : IO α := do
  IO.eprintln s!"refinedc-frontend: {msg}"
  IO.Process.exit code

/-- A budget figure: the flag (`--heartbeats` or `--recdepth`), the source it is for (a file name or a path from the
project file's directory; `none` on the command line), the text `f N reason`, and where it is recorded. -/
structure Budget where
  flag : String
  source : Option String
  text : String
  origin : String

structure Settings where
  moduleRoot : Option String := none
  compat : Bool := false
  noAnalysis : Bool := false
  rcInclude : Bool := true
  /-- the command line's `-I` directories, then the project file's; absolute -/
  includes : Array FilePath := #[]
  /-- the project file's macros, then the command line's -/
  defines : Array String := #[]
  budgets : Array Budget := #[]
  /-- a notice with the path prefix it is for (`none`: every source of this run) -/
  notices : Array (Option String × String) := #[]
  externals : Array (FilePath × String) := #[]
  out : Option FilePath := none
  budgetOrigin : String := "the command line"
  files : Array String := #[]

def isIdent (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => (c.isAlpha || c == '_') && cs.all fun c => c.isAlphanum || c == '_'

def isModulePath (s : String) : Bool := (s.splitOn ".").all isIdent

def dropChars (s : String) (n : Nat) : String := String.ofList (s.toList.drop n)

def absolute (base : FilePath) (p : String) : FilePath := if p.startsWith "/" then ⟨p⟩ else base / p

/-- A budget's text is `f N reason`: a function, a positive figure and a reason. Anything else is a wrong argument. -/
def checkBudget (context text : String) : IO Unit := do
  let wellFormed := match (text.splitOn " ").filter (· != "") with
    | _ :: n :: _ :: _ => n.toNat?.any (· > 0)
    | _ => false
  unless wellFormed do
    die s!"{context}: expected \"<function> <N> <reason>\" with a positive figure N and a reason, got: {text}"

partial def parseArgs (cwd : FilePath) : List String → Settings → IO Settings
  | [], s => pure s
  | "-I" :: d :: rest, s => parseArgs cwd rest { s with includes := s.includes.push (absolute cwd d) }
  | "-D" :: d :: rest, s => parseArgs cwd rest { s with defines := s.defines.push d }
  | "--compat" :: rest, s => parseArgs cwd rest { s with compat := true }
  | "--no-extra-analysis" :: rest, s => parseArgs cwd rest { s with noAnalysis := true }
  | "--no-rc-include" :: rest, s => parseArgs cwd rest { s with rcInclude := false }
  | "--heartbeats" :: v :: rest, s => do
    checkBudget "--heartbeats" v
    parseArgs cwd rest { s with budgets := s.budgets.push ⟨"--heartbeats", none, v, s.budgetOrigin⟩ }
  | "--recdepth" :: v :: rest, s => do
    checkBudget "--recdepth" v
    parseArgs cwd rest { s with budgets := s.budgets.push ⟨"--recdepth", none, v, s.budgetOrigin⟩ }
  | "--budget-origin" :: v :: rest, s => parseArgs cwd rest { s with budgetOrigin := v }
  | "--module-root" :: v :: rest, s =>
    if isModulePath v then parseArgs cwd rest { s with moduleRoot := some v }
    else die s!"--module-root takes a dot-separated module root, got: {v}"
  | "--notice" :: v :: rest, s => parseArgs cwd rest { s with notices := s.notices.push (none, v) }
  | "--external" :: v :: rest, s =>
    match v.splitOn "=" with
    | [dir, label] =>
      if dir == "" || label == "" then die s!"--external needs DIR=LABEL, got: {v}"
      else parseArgs cwd rest { s with externals := s.externals.push (absolute cwd dir, label) }
    | _ => die s!"--external needs DIR=LABEL, got: {v}"
  | "--out" :: v :: rest, s => parseArgs cwd rest { s with out := some (absolute cwd v) }
  | x :: rest, s =>
    if x.startsWith "-I" && x.length > 2 then parseArgs cwd rest { s with includes := s.includes.push (absolute cwd (dropChars x 2)) }
    else if x.startsWith "-D" && x.length > 2 then parseArgs cwd rest { s with defines := s.defines.push (dropChars x 2) }
    else if x.startsWith "-" then die s!"unknown option {x}, or its value is missing\n{usage}"
    else parseArgs cwd rest { s with files := s.files.push x }

/-! ## TOML: the project file and the package's lakefile -/

def loadToml (path : FilePath) : IO Lake.Toml.Table := do
  let text ← IO.FS.readFile path
  match ← (Lake.Toml.loadToml (Lean.Parser.mkInputContext text path.toString)).toBaseIO with
  | .ok table => pure table
  | .error log =>
    for m in log.toList do IO.eprint (← m.toString)
    die s!"{path} is not valid TOML (above)"

def tomlStrings (path : FilePath) (key : String) : Lake.Toml.Value → IO (Array String)
  | .array _ xs => xs.mapM fun
    | .string _ s => pure s
    | _ => die s!"{path}: [{key}] must be a list of strings"
  | _ => die s!"{path}: [{key}] must be a list of strings"

def tomlBool (path : FilePath) (key : String) : Lake.Toml.Value → IO Bool
  | .boolean _ b => pure b
  | _ => die s!"{path}: [{key}] must be true or false"

/-- The settings of `rc-project.toml` in `dir`, added to the command line's. An unknown key is an error. -/
def readProject (dir : FilePath) (s : Settings) : IO Settings := do
  let path := dir / "rc-project.toml"
  let mut s := s
  let mut fileIncludes := #[]
  let mut fileDefines := #[]
  for (key, value) in (← loadToml path).items do
    match key.toString, value with
    | "module_root", .string _ r =>
      unless isModulePath r do die s!"{path}: [module_root] must be a dot-separated list of identifiers"
      if s.moduleRoot.isNone then s := { s with moduleRoot := some r }
    | "compat", v => if ← tomlBool path "compat" v then s := { s with compat := true }
    | "notice", v =>
      for n in ← tomlStrings path "notice" v do
        match n.splitOn " " with
        | pre :: text@(_ :: _) => s := { s with notices := s.notices.push (some pre, " ".intercalate text) }
        | _ => die s!"{path}: notice entry \"{n}\": expected \"<path prefix> <text>\""
    | "cpp", .table' _ cpp =>
      for (key, value) in cpp.items do
        match key.toString with
        | "include" => fileIncludes := (← tomlStrings path "include" value).map (absolute dir)
        | "define" => fileDefines ← tomlStrings path "define" value
        | "use_rc_include" => unless ← tomlBool path "use_rc_include" value do s := { s with rcInclude := false }
        | k => die s!"{path}: unknown key [{k}] in section [cpp]"
    | "lean", .table' _ lean =>
      for (key, value) in lean.items do
        let flag ← match key.toString with
          | "heartbeats" => pure "--heartbeats"
          | "recdepth" => pure "--recdepth"
          | k => die s!"{path}: unknown key [{k}] in section [lean]"
        let mut fromFile := #[]
        for line in ← tomlStrings path key.toString value do
          match line.splitOn ":" with
          | source :: rest@(_ :: _) =>
            checkBudget s!"{path}: [lean] {key} entry for {source}" (":".intercalate rest)
            fromFile := fromFile.push ⟨flag, some source, ":".intercalate rest, "rc-project.toml"⟩
          | _ => die s!"{path}: [lean] {key} entry \"{line}\": expected \"<source>.c:<function> <N> <reason>\""
        -- the project file's figures come before the command line's
        s := { s with budgets := fromFile ++ s.budgets }
    | k, _ => die s!"{path}: unknown key [{k}]"
  pure { s with includes := s.includes ++ fileIncludes, defines := fileDefines ++ s.defines }

/-- The first library of `lakefile.toml`: the module root when none is given. -/
def firstLibrary (pkg : FilePath) : IO String := do
  let lakefile := pkg / "lakefile.toml"
  unless ← lakefile.pathExists do
    die s!"{pkg} has no lakefile.toml to read the library's name from: pass --module-root NAME (the library that holds the generated modules)"
  match (← loadToml lakefile).find? `lean_lib with
  | some (.array _ libs) =>
    match (libs[0]? : Option Lake.Toml.Value) with
    | some (.table' _ lib) =>
      match lib.find? `name with
      | some (.string _ name) => if isModulePath name then return name
      | _ => pure ()
    | _ => pure ()
  | _ => pure ()
  die s!"{lakefile} declares no library ([[lean_lib]] with a name): pass --module-root NAME"

/-! ## Paths -/

/-- The nearest directory at or above `dir` for which `found` holds. -/
partial def upward (dir : FilePath) (found : FilePath → IO Bool) : IO (Option FilePath) := do
  if ← found dir then return some dir
  match dir.parent with
  | some parent => if parent == dir then pure none else upward parent found
  | none => pure none

/-- `path` relative to the directory `dir` that holds it, or `none`. -/
def below (dir path : FilePath) : Option String :=
  if path.toString.startsWith (dir.toString ++ "/") then some (dropChars path.toString (dir.toString.length + 1)) else none

/-- A path from the directory `dir` to `path`, both below `common`. -/
def relativeTo (common dir path : FilePath) : String :=
  let up := match below common dir with
    | some rel => (rel.splitOn "/").map fun _ => ".."
    | none => []
  "/".intercalate (up ++ [(below common path).getD path.toString])

/-- What Lake's build of the frontend recorded beside the executable's directory: the fetched Cerberus package and the
`RefinedC` package. -/
structure Tool where
  exe : FilePath
  /-- Cerberus's C parser: Cabs JSON from a preprocessed source -/
  producer : FilePath
  producerPrefix : FilePath
  /-- the C standard headers of Cerberus's runtime -/
  libcInclude : FilePath
  /-- the runtime the desugarer reads (`libcore/`) -/
  leanRuntime : FilePath
  /-- RefinedC's own headers (`refinedc.h`) -/
  rcInclude : FilePath

def locateTool : IO Tool := do
  let exe ← IO.appPath
  let some build := exe.parent.bind (·.parent) | die s!"cannot locate the build directory of {exe}"
  let record := build / "refinedc-frontend.paths"
  let lines ← try pure ((← IO.FS.readFile record).splitOn "\n") catch _ =>
    die s!"{record} is missing: the frontend package was not built by Lake (`lake build refinedc-frontend`)"
  let (cerberus, library) ← match lines with
    | c :: l :: _ => pure ((⟨c⟩ : FilePath), (⟨l⟩ : FilePath))
    | _ => die s!"{record} is not the two lines Lake's build writes"
  let tool : Tool := {
    exe
    producer := cerberus / "_build" / "default" / "backend" / "driver" / "main.exe"
    producerPrefix := cerberus / "_build" / "install" / "default"
    libcInclude := cerberus / "_build" / "install" / "default" / "lib" / "cerberus-lib" / "runtime" / "libc" / "include"
    leanRuntime := cerberus / "runtime"
    rcInclude := library / "RefinedC" / "include" }
  for needed in [tool.producer, tool.libcInclude, tool.leanRuntime / "libcore" / "std.core", tool.rcInclude / "refinedc.h"] do
    unless ← needed.pathExists do die s!"{needed} is missing: build the frontend again (`lake build refinedc-frontend`)"
  pure tool

/-! ## The preprocessor -/

/-- Macros by which a compiler describes its target. The translation fixes the target (LP64, little-endian, unsigned
eight-bit plain char) and the preprocessor defines none of these, so a source that tests one is refused. Macros that
name the processor or the operating system are not listed: undefined, they say "none of those". -/
def targetMacros : String := "__LP64__ _LP64 __ILP32__ _ILP32 __CHAR_UNSIGNED__ __CHAR_BIT__ __WCHAR_UNSIGNED__ __BYTE_ORDER__ \
__ORDER_LITTLE_ENDIAN__ __ORDER_BIG_ENDIAN__ __ORDER_PDP_ENDIAN__ __FLOAT_WORD_ORDER__ __LITTLE_ENDIAN__ \
__BIG_ENDIAN__ __BYTE_ORDER __LITTLE_ENDIAN __BIG_ENDIAN __SIZEOF_INT__ __SIZEOF_LONG__ __SIZEOF_LONG_LONG__ \
__SIZEOF_SHORT__ __SIZEOF_POINTER__ __SIZEOF_SIZE_T__ __SIZEOF_PTRDIFF_T__ __SIZEOF_WCHAR_T__ __SIZEOF_WINT_T__ \
__SIZEOF_INT128__ __SIZEOF_FLOAT__ __SIZEOF_DOUBLE__ __SIZEOF_LONG_DOUBLE__ __SCHAR_MAX__ __SHRT_MAX__ \
__INT_MAX__ __LONG_MAX__ __LONG_LONG_MAX__ __WCHAR_MAX__ __WCHAR_MIN__ __WINT_MAX__ __WINT_MIN__ __PTRDIFF_MAX__ \
__SIZE_MAX__ __INTMAX_MAX__ __UINTMAX_MAX__ __INTPTR_MAX__ __UINTPTR_MAX__ __INT8_MAX__ __INT16_MAX__ \
__INT32_MAX__ __INT64_MAX__ __UINT8_MAX__ __UINT16_MAX__ __UINT32_MAX__ __UINT64_MAX__ __SCHAR_WIDTH__ \
__SHRT_WIDTH__ __INT_WIDTH__ __LONG_WIDTH__ __LONG_LONG_WIDTH__ __PTRDIFF_WIDTH__ __SIZE_WIDTH__ __WCHAR_WIDTH__ \
__INTPTR_WIDTH__ __INTMAX_WIDTH__"

/-- Macros by which a compiler names itself. One of these may read as 0 in `#if`: the program verified is the one a
conforming compiler that is none of those would compile. -/
def compilerIdentity : List String := [
  "__GNUC__", "__GNUC_MINOR__", "__GNUC_PATCHLEVEL__", "__GNUG__", "__clang__", "__clang_major__", "__clang_minor__",
  "__clang_patchlevel__", "__INTEL_COMPILER", "__ICC", "_MSC_VER", "_MSC_FULL_VER", "__MINGW32__", "__MINGW64__",
  "__TINYC__", "__cplusplus", "__OBJC__"]

/-- A line of the second pass's diagnostics that is not a finding: a compiler-identity macro reading as 0 (GCC quotes
the 0, clang does not), or the note that follows a poisoned macro's use. -/
def ignoredDiagnostic (line : String) : Bool :=
  line.endsWith "note: poisoned here" ||
  compilerIdentity.any fun m => ["0", "'0'"].any fun zero =>
    line.endsWith s!"warning: '{m}' is not defined, evaluates to {zero} [-Wundef]"

def cc (cwd : FilePath) (args : Array String) : IO IO.Process.Output :=
  try IO.Process.output { cmd := "cc", args, cwd, env := #[("LC_ALL", some "C")] }
  catch _ => die "no C compiler `cc` on PATH (it runs the C preprocessor)"

/--
The preprocessed text of `source` (relative to `cwd`), or `none` after printing why it is refused. RefinedC's recipe
(`Cerb_wrapper.cpp_cmd`), with two changes (frontend/NORMALISATION.md).

`-funsigned-char`: plain char is unsigned in the translation, so the preprocessor evaluates character constants in
`#if` the same way.

A second pass, whose output is discarded, refuses a condition that would select the branch for a target other than
the translation's. `-Wundef`: an identifier that is not a macro reads as 0 in `#if`; the runtime's headers define the
limits (`INT_MAX` …) as placeholders, not numbers, and `-undef` removes the compiler's own macros, so
`#if INT_MAX >= 2147483647` would take the branch no compiler takes. The runtime's headers are system headers in this
pass, so their own conditions of this kind are not reported. `-imacros` of a file that poisons `targetMacros`: any use
of one is an error, because `-Wundef` cannot see `#ifdef __LP64__`. Diagnostics are asked for as one line each, with
GCC's options or, when `cc` does not take those, clang's.
-/
def preprocess (tool : Tool) (s : Settings) (cwd scratch : FilePath) (source : String) : IO (Option String) := do
  let includes := (if s.rcInclude then #[s!"-I{tool.rcInclude}"] else #[]) ++ s.includes.map (s!"-I{·}")
  let defines := #["-D__refinedc__", "-D__cerb__"] ++ s.defines.map (s!"-D{·}")
  let recipe := #["-E", "-C", "-Werror", "-nostdinc", "-undef", "-funsigned-char"]
  let first ← cc cwd (recipe ++ #[s!"-I{tool.libcInclude}"] ++ includes ++ defines ++ #[source])
  if first.exitCode != 0 then
    IO.eprint first.stderr
    return none
  let gcc := #["-ftrack-macro-expansion=0", "-fno-diagnostics-show-caret"]
  let plain := if (← cc cwd (#["-E"] ++ gcc ++ #["-x", "c", "/dev/null"])).exitCode == 0 then gcc else #["-fno-caret-diagnostics"]
  let poison := scratch / "poison.h"
  IO.FS.writeFile poison s!"#pragma GCC poison {targetMacros}\n"
  let second ← cc cwd (recipe ++ #["-Wundef", "-Wno-error=undef"] ++ plain ++ #["-imacros", poison.toString,
    "-isystem", tool.libcInclude.toString] ++ includes ++ defines ++ #[source])
  let lines := (second.stderr.splitOn "\n").filter (· != "")
  -- GCC's note on a poisoned macro is two lines; the first, the include line of the poison file, goes with the second
  let noteHead := fun (line, next) => line.startsWith "In file included from " && next.endsWith "note: poisoned here"
  let findings := ((lines.zip (lines.drop 1 ++ [""])).filter fun p => !noteHead p && !ignoredDiagnostic p.1).map (·.1)
  let undef := findings.any fun line => (line.splitOn "[-Wundef]").length > 1
  if second.exitCode == 0 && !undef then return some first.stdout
  for line in findings do IO.eprintln line
  if undef then
    IO.eprintln "refinedc-frontend: a preprocessor condition evaluates an identifier that is not a macro here (above), \
      which reads as 0. The tool's headers define limits such as INT_MAX as placeholders, not numbers, and its \
      preprocessor defines no target macros, so the condition would select a branch no compiler selects. Decide the \
      condition without the identifier, or define it: -D NAME=VALUE."
  else if findings.any fun line => (line.splitOn "poison").length > 1 then
    IO.eprintln "refinedc-frontend: the source tests a macro by which a compiler describes its target (above). The \
      tool's preprocessor defines none of them, so the test would select the branch for a target that is not the \
      translation's (LP64, little-endian, unsigned eight-bit char). Remove the test, or select the branch with a \
      macro of your own (-D NAME=VALUE)."
  return none

/-! ## One source -/

/-- The side files a source imports from its own module path: `//@rc::import X from <module>` lines of the
preprocessed text (so a header's line counts) whose module is `module`. -/
def ownSideFiles (cpp : String) (root module : String) : List String := Id.run do
  let mut found : List String := []
  for line in cpp.splitOn "\n" do
    if line.startsWith "//@rc::import " then
      match (line.splitOn " ").filter (· != "") with
      | _ :: name :: "from" :: target :: _ =>
        let target := String.ofList (target.toList.takeWhile fun c => c.isAlphanum || c == '_' || c == '.')
        if target.startsWith (root ++ ".") && target == module && !found.contains name then found := found ++ [name]
      | _ => pure ()
  found

/-- The row of a function in the listing: its status and what it means. -/
def coverageRow (module fn body contract : String) : String × String :=
  match body, contract with
  | "translated", "theorem-stated" => ("theorem", s!"{module}.generated_proof_{fn}.type_{fn}")
  | "translated", "manual-proof" => ("theorem", s!"{module}.generated_proof_{fn}.type_{fn} (a hand-written proof)")
  | "translated", "trusted" => ("ASSUMED", "contract used by callers, not proved: rc::trust_me")
  | "translated", "none" => ("no contract", "no specification: no theorem")
  | "translated", "inlined" => ("inlined", "no theorem of its own: the body is checked where it is called (rc::inlined)")
  | "not-translated", "assumed" => ("ASSUMED", "contract used by callers, not proved: body not translated (rc::skip_body)")
  | "not-translated", _ => ("not translated", "no contract and no theorem: body not translated (rc::skip_body)")
  | "declared", _ => ("ASSUMED", "contract used by callers, not proved: declared here, defined elsewhere")
  | _, _ => (body, contract)

def pad (s : String) (n : Nat) : String := s ++ String.ofList (List.replicate (n - s.length) ' ')

/-- The outcome of one source: `none` when it is refused (said on stderr), else the theorems stated, the contracts
assumed and the frontend's warnings. -/
def translate (tool : Tool) (cwd : FilePath) (settings : Settings) (file : String) : IO (Option (Nat × Nat × Nat)) := do
  unless file.endsWith ".c" do die s!"File \"{file}\" does not have the [.c] extension."
  let given := absolute cwd file
  unless ← given.pathExists do die s!"File \"{file}\" does not exist."
  let some parent := given.parent | die s!"File \"{file}\" has no directory."
  let some name := given.fileName | die s!"File \"{file}\" has no name."
  let source := (← IO.FS.realPath parent) / name
  let base := String.ofList (name.toList.take (name.length - 2))
  let dir := (← IO.FS.realPath parent)
  -- the package, the project file (optional) and the module root
  let some pkg ← upward dir fun d => return (← (d / "lakefile.toml").pathExists) || (← (d / "lakefile.lean").pathExists)
    | die s!"File \"{file}\" is in no Lake package (no lakefile in a parent directory): make one with `lake new`."
  let project ← upward dir fun d => return d == pkg || (← (d / "rc-project.toml").pathExists)
  let root := project.getD pkg
  let s ← if ← (root / "rc-project.toml").pathExists then readProject root settings else pure settings
  if s.noAnalysis && !s.compat then die "--no-extra-analysis turns off the two analyses of the upstream-compatible mode: it needs --compat"
  let moduleRoot ← match s.moduleRoot with
    | some r => pure r
    | none => firstLibrary pkg
  let libDir := pkg / "/".intercalate (moduleRoot.splitOn ".")
  -- a source inside the library's directory has its modules beside it; any other, under the library by its path
  let inLibrary := (below libDir source).isSome
  let srcRoot := if inLibrary then libDir else root
  let some rel := below srcRoot source | die s!"File \"{file}\" is not below {srcRoot}."
  let some projectRel := below root source | die s!"File \"{file}\" is not below {root}."
  let members := (rel.splitOn "/").dropLast ++ [base]
  for m in members do
    unless isIdent m do
      die s!"File \"{file}\" does not correspond to a valid module path: the segment \"{m}\" is not an identifier (letters, digits and _, not starting with a digit)."
  let module := ".".intercalate (moduleRoot :: members)
  let gen := if inLibrary then dir / base else libDir / "/".intercalate members
  let out := s.out.getD gen
  let scratch := pkg / ".lake" / "refinedc-frontend" / "/".intercalate (module.splitOn ".")
  IO.FS.createDirAll scratch
  -- the modules printed from this source before: a function that is gone must not leave its proof module behind,
  -- and a source that is refused must leave no theorem about what it used to say
  let removeGenerated : IO Unit := do
    if ← out.isDir then
      for entry in ← out.readDir do
        if entry.fileName.startsWith "generated_" && entry.fileName.endsWith ".lean" then IO.FS.removeFile entry.path
  removeGenerated
  let refuse (stage why : String) : IO (Option (Nat × Nat × Nat)) := do
    removeGenerated
    if ← out.isDir then
      if (← out.readDir).isEmpty then IO.FS.removeDir out
    IO.eprintln s!"refinedc-frontend: \"{projectRel}\" is refused by {stage}{why}; no module is written for it."
    pure none
  -- 1. the preprocessor (-Werror: a warning is a refusal, as upstream's)
  let some cpp ← preprocess tool s srcRoot scratch rel | refuse "the C preprocessor" " (above)"
  let cppFile := scratch / s!"{base}.i"
  IO.FS.writeFile cppFile cpp
  -- 2. Cerberus's parser. It runs a preprocessor command itself and splits that command on whitespace, so it is
  -- given a two-line script that prints the text made above, named relative to the directory it runs in.
  let wrapper := scratch / "cpp.sh"
  IO.FS.writeFile wrapper s!"#!/bin/sh\nexec cat '{cppFile}'\n"
  IO.setAccessRights wrapper ⟨⟨true, true, true⟩, ⟨true, false, true⟩, ⟨true, false, true⟩⟩
  let parsed ← IO.Process.output { cwd := srcRoot, cmd := tool.producer.toString, args := #[
    s!"--runtime={tool.producerPrefix}", "--nostdinc", "--nolibc", "--cabs-json", s!"--cpp={relativeTo pkg srcRoot wrapper}", rel] }
  if parsed.exitCode != 0 then
    IO.eprint parsed.stderr
    return ← refuse "the C parser (Cerberus)" " (above)"
  let cabs := scratch / s!"{base}.json"
  IO.FS.writeFile cabs parsed.stdout
  -- 3. the translation and the printer: this executable again, on the preprocessed text and the parser's output,
  -- so that a `panic!` in it aborts that process (`LEAN_ABORT_ON_PANIC`) and its refusal is its exit
  IO.FS.createDirAll out
  let coverage := scratch / "coverage.tsv"
  let mut args := #["--lean", "--runtime", tool.leanRuntime.toString, "--root", srcRoot.toString, "--source", rel,
    "--cpp", cppFile.toString, "--coq-root", moduleRoot, "--out", out.toString, "--coverage", coverage.toString]
  if s.compat then args := args.push "--compat"
  if s.noAnalysis then args := args.push "--no-extra-analysis"
  let mut origin := ""
  for b in s.budgets do
    if b.source.all fun src => src == name || src == projectRel then
      if b.origin != origin then args := args ++ #["--budget-origin", b.origin]
      origin := b.origin
      args := args ++ #[b.flag, b.text]
  for (pre, text) in s.notices do
    if pre.all fun p => projectRel == p || (p.endsWith "/" && projectRel.startsWith p) then args := args ++ #["--notice", text]
  args := args ++ #["--side-dir", libDir.toString]
  if s.rcInclude then args := args ++ #["--rc-include", tool.rcInclude.toString]
  for (extDir, label) in s.externals do args := args ++ #["--label-root", s!"{extDir}={label}"]
  let printed ← IO.Process.output {
    cmd := tool.exe.toString, env := #[("LEAN_ABORT_ON_PANIC", some "1")], args := args.push cabs.toString }
  IO.eprint printed.stderr
  if printed.exitCode != 0 then return ← refuse "the translation" " (above)"
  let warnings := (printed.stderr.splitOn "] Warning: ").length - 1
  -- 4. the import of the verifier's library at the head of the spec module: RefinedC, or the port alone under --compat
  let spec := out / "generated_spec.lean"
  let library := if s.compat then "RefinedC.Compat" else "RefinedC"
  IO.FS.writeFile spec s!"import {library}  -- the verifier's library: registers the proof search and the tactics\n{← IO.FS.readFile spec}"
  -- 5. the side files the source imports from its own module path: hand-written modules in the generated directory.
  -- Printing elsewhere (--out) takes them from there, or from beside the source, and copies them.
  let side := ownSideFiles cpp moduleRoot module
  for sf in side do
    if sf.startsWith "generated_" then
      return ← refuse "its side-file import" s!": it imports {sf} from its own module path, and generated_* names are the printer's"
    let inPlace := gen / s!"{sf}.lean"
    let beside := dir / s!"{sf}.lean"
    if s.out.isNone then
      unless ← inPlace.pathExists do
        return ← refuse "its side-file import" s!": it imports {sf} from its own module path {module}; write it as {(below pkg inPlace).getD inPlace.toString}, beside the generated modules"
    else if ← inPlace.pathExists then IO.FS.writeFile (out / s!"{sf}.lean") (← IO.FS.readFile inPlace)
    else if ← beside.pathExists then IO.FS.writeFile (out / s!"{sf}.lean") (← IO.FS.readFile beside)
    else return ← refuse "its side-file import" s!": it imports {sf} from its own module path {module}, and there is no {sf}.lean in {gen} or beside the source"
  -- the listing: one row per function, from the printer's coverage table
  let rows := ((← IO.FS.readFile coverage).splitOn "\n").filterMap fun line =>
    match line.splitOn "\t" with
    | [fn, body, contract] => some (fn, coverageRow module fn body contract)
    | _ => none
  let theorems := (rows.filter (·.2.1 == "theorem")).length
  let assumed := (rows.filter (·.2.1 == "ASSUMED")).length
  let sideNote := if side.isEmpty then "" else s!", side file(s): {" ".intercalate side}"
  IO.println s!"{projectRel} -> {(below pkg out).getD out.toString}/ (module {module}){sideNote}"
  for (fn, status, detail) in rows do IO.println s!"  {pad fn 28} {pad status 14} {detail}"
  pure (some (theorems, assumed, warnings))

def run (argv : List String) : IO UInt32 := do
  if argv.isEmpty || argv.contains "--help" || argv.contains "-h" then
    IO.println usage
    return if argv.isEmpty then 2 else 0
  let cwd ← IO.currentDir
  let settings ← parseArgs cwd argv {}
  if settings.files.isEmpty then die s!"a C file is required\n{usage}"
  if settings.out.isSome && settings.files.size != 1 then die "--out takes one C file"
  if settings.budgets.size != 0 && settings.files.size != 1 then
    die "--heartbeats and --recdepth name a function of one C file; record the figures of several in rc-project.toml ([lean])"
  let tool ← locateTool
  let mut refused := 0
  let mut theorems := 0
  let mut assumed := 0
  let mut warnings := 0
  for file in settings.files do
    match ← translate tool cwd settings file with
    | some (t, a, w) => theorems := theorems + t; assumed := assumed + a; warnings := warnings + w
    | none => refused := refused + 1
  let translated := settings.files.size - refused
  let refusedNote := if refused == 0 then "" else s!", {refused} refused"
  let assumedNote := if assumed == 0 then "" else s!", {assumed} contract(s) ASSUMED (not proved)"
  let warningNote := if warnings == 0 then "" else s!", {warnings} warning(s) from the translation"
  IO.println (s!"refinedc-frontend: {translated} source(s) translated{refusedNote}: {theorems} theorem(s) stated{assumedNote}{warningNote}. "
    ++ "`lake build` checks the theorems; nothing is proved until it succeeds.")
  return if refused == 0 then 0 else 1

end RefinedCFrontend.Driver
