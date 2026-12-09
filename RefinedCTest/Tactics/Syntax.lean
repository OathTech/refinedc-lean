import RefinedC.Tactics
import RefinedC.Typing

/-!
# The two `liFromSyntax` evaluators agree

The port's definition-time evaluator `liFromSyntaxEval` (`RefinedC/Lithium/syntax.lean`: the `[instance …]` statements,
`[type_from_syntax]`, the proofs' `liFromSyntaxProof` — the port's own evaluator, forced there by the
zone rule) and the counterpart `cbvTactic` (the run-time `liFromSyntax` through `li_cbv_ref`) give the same term on
every constant of the environment whose type mentions a `liFromSyntax_eval` constant — the lemmas stated in the `li`
syntax, the `[instance …]` definitions' sources, of the port and of the typing package (imported whole here: the
package's own modules import `RefinedC.Typing.TypeRelations` alone). Exceptions: none (the former
one, `type_subsume_lock_token` — the sigma pattern's `match` turned into projections by `whnfCore`'s structure η where
Coq's `cbv` keeps `λ '(existT A (l2, β, ty)), …` —, closed by `etaStruct := .none` in the evaluator). Tests, never proofs.
-/

namespace RefinedC.Tactics.Tests
open Lean Elab Meta Tactic RefinedC.Lithium

/-- The constants whose type mentions a `liFromSyntax_eval` constant, in name order. -/
def liSyntaxStatements (env : Environment) : Array (Name × Expr) :=
  let mentions (e : Expr) : Bool := (e.find? fun s => s.constName?.any liFromSyntax_eval.contains).isSome
  let cs := env.constants.fold (init := #[]) fun acc n ci =>
    if n.isInternal || !mentions ci.type then acc else acc.push (n, ci.type)
  cs.qsort fun a b => Name.quickLt a.1 b.1

example : True := by
  run_tac do
    let stmts := liSyntaxStatements (← getEnv)
    -- the census is not vacuous: the port's and the typing's `li`-stated lemmas
    unless stmts.size ≥ 40 do throwError "the `li`-stated constants: {stmts.size} found, at least 40 expected"
    let mut differing : Array Name := #[]
    for (n, ty) in stmts do
      let a ← liFromSyntaxEval ty
      let b ← cbvTactic liFromSyntax_eval.contains ty
      unless a == b do differing := differing.push n
    unless differing.isEmpty do
      throwError "the definition-time evaluator and the `cbv` counterpart differ on {differing.size} of {stmts.size} statements: {differing}"
    -- the instance that once differed: the sigma pattern's `match` kept (no projection of the pattern variable), as Coq's `cbv`
    let some (_, ty) := stmts.find? (·.1 == ``RefinedC.Typing.type_subsume_lock_token)
      | throwError "`type_subsume_lock_token` not among the `li`-stated constants"
    let a ← liFromSyntaxEval ty
    unless (a.find? fun s => s.isAppOf ``Sigma.snd || s.isAppOf ``Sigma.fst).isNone do
      throwError "`type_subsume_lock_token`'s statement should keep the pattern's `match`, not project the sigma: {a}"
    unless (a.find? fun s => s.getAppFn.constName?.any (·.toString.endsWith "match_1")).isSome do
      throwError "`type_subsume_lock_token`'s statement should keep a `match` on the sigma pattern: {a}"
  trivial

end RefinedC.Tactics.Tests
