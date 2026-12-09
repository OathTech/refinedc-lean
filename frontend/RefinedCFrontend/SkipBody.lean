import RefinedCFrontend.CoqAst
/-!
# RefinedCFrontend.SkipBody — the `//@rc::skip_body` extension

A refinedc-lean extension with no counterpart in RefinedC, whose frontend translates every function body of a unit and
fails the unit on the first construct it does not support. The comment annotation `//@rc::skip_body f g h` names
function definitions that are instead treated as their prototypes: the body is neither inspected by the source
pre-check (`Pipeline.checkSourceConstructs`) nor translated (`AilToCoq.translate`), no `impl_` definition and no proof
module is printed, and a contract on the function is an assumption of its callers. It lets a real source file be the
translation input unmodified.

The selector is the annotation itself: a unit without it is translated exactly as before, and the Coq back-end, kept
for byte comparison with RefinedC, refuses a unit that carries it (`Main.lean`). Nothing is skipped implicitly. This
module holds what is specific to the extension: the reading of the annotation's payload and the coverage statement.
The two hooks that act on the list are marked `rc::skip_body` at their sites.
-/

namespace RefinedCFrontend.SkipBody

/-- The names of one `//@rc::skip_body` payload, appended to those already read. A payload with no name, a word that
is not a C identifier, and a name given twice (on one line or across lines) are errors. -/
def addNames (already : List String) (payload : String) : Except String (List String) := do
  let names := (payload.splitOn " ").flatMap (·.splitOn "\t") |>.filter (· != "")
  if names.isEmpty then throw "annotation [rc::skip_body] expects at least one function name"
  let mut all := already
  for name in names do
    let isIdent := match name.toList with
      | [] => false
      | c :: cs => (c.isAlpha || c == '_') && cs.all (fun d => d.isAlphanum || d == '_')
    if !isIdent then throw s!"[rc::skip_body] expects C function names, got [{name}]"
    if all.contains name then throw s!"[rc::skip_body] names [{name}] more than once"
    all := all ++ [name]
  pure all

/-- Whether an annotation gives the function a contract a caller can use (an `rc::inlined` or unannotated function
has none). -/
def hasContract : Option RcAnnot.FunctionAnnot → Bool
  | some a => !a.proofKind.isSkipped && !a.proofKind.isInlined
  | none => false

/-- The coverage statement of a translated unit: one row `<function> TAB <body> TAB <contract>` for every function
definition and for every prototype that carries a contract and that a translated function of the unit refers to.

`<body>` is `translated`, `not-translated` (named by `rc::skip_body`) or `declared` (a prototype; defined elsewhere).
`<contract>` says what stands for the function's contract, and is a statement about what was PRINTED, not about what
was proved: `theorem-stated` (a proof module states `type_<f>`; whether it checks is the build's report),
`manual-proof` (the same, with a hand-written proof), `trusted` (`rc::trust_me`: no theorem), `inlined`, `none`
(no contract, no theorem) and `assumed` (a contract with no translated body: used by callers, proved by nothing). -/
def coverageRows (ast : CoqAst.T) : List String := Id.run do
  let mut rows : List String := []
  let called : List String := ast.functions.flatMap fun
    | (_, .fdef def_) => def_.deps.2
    | _ => []
  for (id, d) in ast.functions do
    match d with
    | .fdef def_ =>
      let contract := match CoqAst.proofKind def_ with
        | .normal => "theorem-stated"
        | .manual _ => "manual-proof"
        | .trusted => "trusted"
        | .skipped => "none"
        | .inlined => "inlined"
      rows := rows ++ [s!"{id}\ttranslated\t{contract}"]
    | .fdec a =>
      if ast.skippedBodies.contains id then
        rows := rows ++ [s!"{id}\tnot-translated\t{if hasContract a then "assumed" else "none"}"]
      -- a contract no translated function of the unit refers to is an assumption of no theorem (the tool's own
      -- headers declare several: `copy_alloc_id`, `__builtin_ffsll`); `deps` is what a proof takes as hypotheses
      else if hasContract a && called.contains id then rows := rows ++ [s!"{id}\tdeclared\tassumed"]
  pure rows

end RefinedCFrontend.SkipBody
