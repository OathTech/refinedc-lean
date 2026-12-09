/-
frontend/CaesiumHarness/Requires.lean — the `rc::requires` clauses of a specification, against the synthesised arguments (the
harness exercises what the spec admits, and `requires` is part of it). The clauses
are Coq terms the harness cannot evaluate in general; what it can read it checks — a comparison `a OP b` (`<`, `≤`, `<=`,
`>`, `≥`, `>=`, `=`, `≠`, `<>`) between integer literals and the function's INTEGER arguments by name, `%nat`/`%Z`
suffixes and parentheses stripped — and reports per function: each clause `holds`, `VIOLATED`, or `not checked`. A
violated clause means the run was outside the specification: the row's finding says so.
-/
import CaesiumHarness.Synth
set_option autoImplicit false

namespace CaesiumHarness
open RefinedCFrontend.RcAnnot (Constr CoqExpr QuotElt TypeExpr)

/-- The text of a constraint, for the record. -/
def renderConstr : Constr → String
  | .iris elts => "[" ++ String.join (elts.map fun e => match e with | .plain s => s | .anti _ => "{…}") ++ "]"
  | .exist x _ c => s!"∃ {x}. {renderConstr c}"
  | .own x _ ty => s!"own {x} : {renderSpec ty}"
  | .val x ty => s!"{x} : {renderSpec ty}"
  | .coq e => coqExprText e
  | .glob x ty => s!"global {x} : {renderSpec ty}"

/-- A term of a comparison: an integer literal or an integer argument's synthesised value. -/
def termValue (args : List (String × Int)) (s : String) : Option Int :=
  let s := unparen s
  let s := if s.endsWith "%nat" || s.endsWith "%Z" then String.ofList (s.toList.take (s.length - (if s.endsWith "%nat" then 4 else 2))) else s
  let s := unparen s
  match s.toInt? with
  | some n => some n
  | none => args.lookup s

/-- The verdict on one clause. -/
def checkConstr (args : List (String × Int)) (c : Constr) : String :=
  match c with
  | .coq e =>
    let text := unparen (coqExprText e)
    let ops : List (String × (Int → Int → Bool)) :=
      [("<=", fun a b => decide (a ≤ b)), ("≤", fun a b => decide (a ≤ b)), (">=", fun a b => decide (a ≥ b)),
       ("≥", fun a b => decide (a ≥ b)), ("<>", fun a b => decide (a ≠ b)), ("≠", fun a b => decide (a ≠ b)),
       ("<", fun a b => decide (a < b)), (">", fun a b => decide (a > b)), ("=", fun a b => decide (a = b))]
    let tried := ops.findSome? fun (op, f) =>
      match text.splitOn (" " ++ op ++ " ") with
      | [l, r] =>
        match termValue args l, termValue args r with
        | some a, some b => some (if f a b then "holds" else "VIOLATED")
        | _, _ => none
      | _ => none
    tried.getD "not checked"
  | _ => "not checked"

/-- The findings for a function's `requires`: one line per clause with its verdict. -/
def requiresFindings (f : String) (args : List (String × Int)) (reqs : List Constr) : List String :=
  reqs.map fun c => s!"{f}: requires `{renderConstr c}`: {checkConstr args c}"

def requiresViolated (args : List (String × Int)) (reqs : List Constr) : Bool :=
  reqs.any fun c => checkConstr args c == "VIOLATED"

end CaesiumHarness
