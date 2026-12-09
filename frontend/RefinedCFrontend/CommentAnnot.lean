import RefinedCFrontend.RcAnnot
import RefinedCFrontend.SkipBody
/-!
# RefinedCFrontend.CommentAnnot — `frontend/comment_annot.ml` (RefinedC 2e89846b), like for like

The `//@rc::…` comment annotations read from the PREPROCESSED source (`Cerb_wrapper.cpp_lines`: the `cc -E -C`
output split on `\n`). `read_line` is `Scanf.sscanf s "//@rc::%s%n"` then `"//@%n"`: the literal prefix must start
the line (Scanf matches plain characters exactly, `@r` is the literal `@r`), `%s` reads the longest run without
whitespace (` \t\n\r`), possibly empty, `%n` the position after it; the payload is `String.trim` of the rest.
`read_import` is `"%s from %s (for proofs only) %!"`, then `"%s from %s (for code only) %!"`, then `"%s from %s %!"`:
the formats are matched with Scanf's own rules by `scanf` below — a plain character matches itself, a format space
matches any amount of whitespace INCLUDING NONE, `%s` the longest run without whitespace (possibly empty), `%!` the
end of input. Errors are `Panic.panic_no_pos "Comment annotation error: …"`: here `Failure.panic`.
-/

namespace RefinedCFrontend.CommentAnnot

open RefinedCFrontend.RcAnnot

/-- `inlined_code`. -/
structure InlinedCode where
  prelude : List String
  section_ : List String
  final : List String

/-- `comment_annots`. -/
structure CommentAnnots where
  inlined : InlinedCode
  requires : List String
  imports : List (String × String)
  proofImports : List (String × String)
  codeImports : List (String × String)
  context : List String
  typedefs : List Typedef
  /-- the port's ambiguity findings on the typedefs' parses (the OCaml merges derivations silently) -/
  findings : List String
  /-- `//@rc::skip_body f g …`: function definitions whose bodies are not to be translated (a port extension). -/
  skipBodies : List String := []

/-- How `parse_annots` fails: `Panic.panic_no_pos` (exit 1), or an exception out of the typedef grammar the OCaml
lets escape (an uncaught exception, `Printexc.to_string`'s text). -/
inductive Failure where
  | panic (msg : String)
  | uncaught (exn : String)

/-- `annot_line`. -/
inductive AnnotLine where
  | annot (name : String) (payload : Option String)
  | comm (s : String)
  | none

/-- Scanf's whitespace (` \t\n\r`); also `String.trim`'s (which adds `\012`). -/
def isScanfSpace (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r'
def isTrimSpace (c : Char) : Bool := isScanfSpace c || c == '\x0c'

/-- OCaml `String.trim`. -/
def camlTrim (s : String) : String :=
  let l := s.toList
  let l := l.dropWhile isTrimSpace
  let l := (l.reverse.dropWhile isTrimSpace).reverse
  String.ofList l

/-- `read_line`. -/
def readLine (s : String) : AnnotLine :=
  if s.startsWith "//@rc::" then
    let rest : List Char := s.toList.drop 7
    let name := String.ofList (rest.takeWhile (fun c => !isScanfSpace c))
    let after := String.ofList (rest.dropWhile (fun c => !isScanfSpace c))
    let payload := camlTrim after
    let payload := if payload == "" then Option.none else some payload
    .annot name payload
  else if s.startsWith "//@" then
    .comm (String.ofList (s.toList.drop 3))
  else
    .none

/-- `where`. -/
inductive Where where
  | default | codeOnly | proofsOnly
  deriving BEq

/-- A `Scanf` format element: a plain character, a space (any whitespace, including none), `%s`, `%!`. -/
inductive FmtElem where
  | lit (c : Char)
  | space
  | str_
  | eof

/-- The format string's elements (`%s`, `%!`, ` `, plain characters). -/
def compileFmt (fmt : String) : List FmtElem :=
  let rec go : List Char → List FmtElem
    | '%' :: 's' :: rest => .str_ :: go rest
    | '%' :: '!' :: rest => .eof :: go rest
    | ' ' :: rest => .space :: go rest
    | c :: rest => .lit c :: go rest
    | [] => []
  go fmt.toList

/-- `Scanf.sscanf s fmt`: the `%s` captures, or `none` on `Scan_failure`/`End_of_file`. -/
def scanf (fmt : String) (s : String) : Option (List String) :=
  let rec go : List FmtElem → List Char → List String → Option (List String)
    | [], _, acc => some acc.reverse
    | .lit c :: fs, d :: cs, acc => if c == d then go fs cs acc else Option.none
    | .lit _ :: _, [], _ => Option.none
    | .space :: fs, cs, acc => go fs (cs.dropWhile isScanfSpace) acc
    | .str_ :: fs, cs, acc =>
      let tok := cs.takeWhile (fun c => !isScanfSpace c)
      go fs (cs.dropWhile (fun c => !isScanfSpace c)) (String.ofList tok :: acc)
    | .eof :: fs, [], acc => go fs [] acc
    | .eof :: _, _ :: _, _ => Option.none
  go (compileFmt fmt) s.toList []

/-- `read_import`. -/
def readImport (s : String) : Option (String × String × Where) :=
  match scanf "%s from %s (for proofs only) %!" s with
  | some [m, f] => some (f, m, .proofsOnly)
  | _ =>
  match scanf "%s from %s (for code only) %!" s with
  | some [m, f] => some (f, m, .codeOnly)
  | _ =>
  match scanf "%s from %s %!" s with
  | some [m, f] => some (f, m, .default)
  | _ => Option.none

/-- `read_typedef`: `Parse_error` is `None`; an abort of the grammar escapes (the OCaml dies: the exception's text,
rendered by the caller as an uncaught exception). With the typedef, the ambiguity findings of its parse (more than
one complete parse; an antiquotation with more than one), which the port reports. -/
def readTypedef (s : String) : Except String (Option (Typedef × List String)) :=
  match runGrammar typedef s with
  | .ok ([], _) => .ok Option.none
  | .ok (t :: rest, r) =>
    let fs := (if rest.isEmpty then [] else
      [s!"rc typedef annotation has {rest.length + 1} complete parses (the first in rule order is used): {s}"])
      ++ r.ambiguous.map (fun (body, n) =>
        s!"rc typedef annotation antiquotation has {n} complete parses (the first in rule order is used): {body}")
    .ok (some (t, fs))
  | .error m => .error m

/-- `parse_annots`. -/
def parseAnnots (ls : List String) : Except Failure CommentAnnots := do
  let error {α : Type} (msg : String) : Except Failure α := .error (.panic s!"Comment annotation error: {msg}.")
  let mut imports : List (String × String × Where) := []
  let mut requires : List String := []
  let mut inlined : List String := []
  let mut inlinedTop : List String := []
  let mut inlinedEnd : List String := []
  let mut typedefs : List Typedef := []
  let mut context : List String := []
  let mut findings : List String := []
  let mut skipBodies : List String := []
  -- `read_block start_tag ls`: the comment lines up to `//@rc::end`, accumulated by consing (reversed)
  let readBlock (startTag : String) (ls : List AnnotLine) : Except Failure (List String × List AnnotLine) := do
    let mut acc : List String := []
    let mut ls := ls
    repeat
      match ls with
      | .comm s :: rest => acc := s :: acc; ls := rest
      | .annot "end" Option.none :: rest => return (acc, rest)
      | .annot "end" _ :: _ => return ← error "[rc::end] does not expect a payload"
      | .annot _ _ :: _ => return ← error s!"unclosed [rc::{startTag}] annotation"
      | .none :: _ => return ← error "interrupted block"
      | [] => return ← error s!"unclosed [rc::{startTag}] annotation"
    error "unreachable"
  let mut ls := ls.map readLine
  repeat
    match ls with
    | [] => break
    | .none :: rest => ls := rest
    | .comm _ :: _ => return ← error "no block has been started"
    | .annot n p :: rest =>
      let getPayload : Except Failure String :=
        match p with
        | some s => pure s
        | Option.none => error s!"annotation [rc::{n}] expects a payload"
      -- `add_inlined r p ls`: `r := lines @ !r`
      let addInlined (r : List String) : Except Failure (List String × List AnnotLine) := do
        let (lines, rest') ← match p with
          | some s => pure ([s], rest)
          | Option.none => readBlock n rest
        pure (lines ++ r, rest')
      match n with
      | "inlined" => let (r, rest') ← addInlined inlined; inlined := r; ls := rest'
      | "inlined_prelude" => let (r, rest') ← addInlined inlinedTop; inlinedTop := r; ls := rest'
      | "inlined_final" => let (r, rest') ← addInlined inlinedEnd; inlinedEnd := r; ls := rest'
      | "end" => return ← error "no block has been started"
      | "import" =>
        match readImport (← getPayload) with
        | some i => imports := i :: imports; ls := rest
        | Option.none => return ← error s!"invalid [rc::{n}] annotation"
      | "require" =>
        let s := camlTrim (← getPayload)
        requires := s :: requires; ls := rest
      | "typedef" =>
        let r ← match readTypedef (← getPayload) with
          | .ok r => pure r
          | .error exn => Except.error (Failure.uncaught exn)
        match r with
        | some (t, fs) => typedefs := t :: typedefs; findings := findings ++ fs; ls := rest
        | Option.none => return ← error "invalid [rc::typedef] annotation"
      | "context" =>
        context := (← getPayload) :: context; ls := rest
      | "skip_body" =>
        -- A refinedc-lean extension (`SkipBody.lean`); `comment_annot.ml` has no such annotation.
        match SkipBody.addNames skipBodies (← getPayload) with
        | .ok names => skipBodies := names; ls := rest
        | .error msg => return ← error msg
      | _ => return ← error s!"unknown annotation [rc::{n}]"
  let allImports := imports.reverse
  let proofImports := allImports.filter (fun (_, _, w) => w == .proofsOnly)
  let codeImports := allImports.filter (fun (_, _, w) => w == .codeOnly)
  let defImports := allImports.filter (fun (_, _, w) => w == .default)
  pure { inlined := { prelude := inlinedTop.reverse, section_ := inlined.reverse, final := inlinedEnd.reverse }
         proofImports := proofImports.map (fun (f, m, _) => (f, m))
         codeImports := codeImports.map (fun (f, m, _) => (f, m))
         imports := defImports.map (fun (f, m, _) => (f, m))
         requires := requires.reverse
         context := context.reverse
         typedefs := typedefs.reverse
         findings
         skipBodies }

end RefinedCFrontend.CommentAnnot
