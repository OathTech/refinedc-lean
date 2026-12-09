import RefinedCExamples.libxml2.surface.buffer_core.buffer_ops_model
import RefinedCExamples.libxml2.surface.buffer_core.buffer_ops_rules

/- The pure tail of the shrink proof, `bc_shrink_tail`, c6abac5d; project application code, BSD-3-Clause.
The primitive steps use the port's failure-aware fronts. -/
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing Iris
open RefinedCExamples.libxml2.surface.buffer_core.buffer_storage
open RefinedCExamples.libxml2.surface.buffer_core.buffer_model
open RefinedCExamples.libxml2.surface.buffer_core.buffer_ops_model
namespace RefinedCExamples.libxml2.surface.buffer_core.buffer_ops_tactics
open Lean Meta Elab Tactic

private def change_everywhere (pair : TermElabM (Expr × Expr)) : TacticM Unit := withMainContext do
  let mut g ← getMainGoal
  let names ← g.withContext do
    return (← getLCtx).decls.toArray.filterMap id |>.filter (!·.isImplementationDetail) |>.map (·.userName)
  for name in names do
    let found ← g.withContext do
      return (← getLCtx).findFromUserName? name
    let some d := found | liImplError m!"buffer pure tail: hypothesis {name} disappeared during change in *"
    let ty ← g.withContext do liChangePatternTerm (← instantiateMVars d.type) pair
    g ← liChangeLocalDecl g d.fvarId ty
  let ty ← g.withContext do liChangePatternTerm (← g.getType) pair
  replaceMainGoal [← liChangeTarget g ty]

private def split_conjunctions : TacticM Unit := liRepeat <| withMainContext do
  let mut arms := #[]
  for d in (← liHypDecls).reverse do
    if (← instantiateMVars d.type).consumeMData.isAppOfArity ``And 2 then
      arms := arms.push (discard <| liDestruct d.fvarId .pair)
  liMatch arms "buffer pure tail: conjunction"

-- Upstream's match-goal rewrite loops, in newest-hypothesis-first order.
-- Rewrite only the upstream-selected goal or hypothesis through the port front.
private def rewrite_field (field : Name) (nilOnly : Bool := false) : TacticM Unit :=
  liRepeat <| withMainContext do
    let mut arms := #[]
    for d in (← liHypDecls).reverse do
      if let some (_, lhs, rhs) := (← instantiateMVars d.type).consumeMData.eq? then
        if lhs.isAppOf field && (!nilOnly || rhs.isAppOf ``List.nil) then
          arms := arms.push (liRewrite (.setoidGoal (mkFVar d.fvarId) false))
    liMatch arms "buffer pure tail: field equality"

private def rewrite_empty_lengths (field : Name) (onlyLhs : Option Expr := none) : TacticM Unit :=
  liRepeat <| withMainContext do
    let ds := (← liHypDecls).reverse
    let mut arms := #[]
    for d in ds do
      if let some (_, lhs, rhs) := (← instantiateMVars d.type).consumeMData.eq? then
        if lhs.isAppOf field && rhs.isAppOf ``List.nil && onlyLhs.all (· == lhs) then
          for hd in ds do
            let ty ← instantiateMVars hd.type
            if (ty.find? fun t => t.isAppOfArity ``List.length 2 && t.getArg! 1 == lhs).isSome then
              arms := arms.push (liRewrite (.setoidInHyp (mkFVar d.fvarId) hd.fvarId false))
    liMatch arms "buffer pure tail: empty length"

private def min_to_zero (it : Name) : TacticM Unit := change_everywhere do
  return (← mkAppM ``min_int #[← mkConstWithFreshMVarLevels it], mkIntLit 0)

private def bc_pure_impl : TacticM Unit := do
  liUnfoldInAll #[``bcInvariant, ``bcUseResult, ``bcAvailResult, ``bcEmptyResult,
    ``bcContentResult, ``bcEndResult, ``bc_failed, ``bcUsed]
  min_to_zero ``size_t
  split_conjunctions
  liAllGoals do
    change_everywhere do
      return (← Term.elabTerm (← `(term| Z.lor ((1 : Int) ≪ 0) ((1 : Int) ≪ 1))) none, mkIntLit 3)
    rewrite_field ``bc_error
    rewrite_field ``bc_address
    rewrite_field ``bc_bytes
    rewrite_empty_lengths ``bc_bytes
    liRepeat case_bool_decide
    liAllGoals do liSimplAll; liTry (naive_solver liLia)

-- Upstream's [first | second] dispatch after an application with two premises.
private def two_goals (first second : TacticM Unit) : TacticM Unit := do
  let [a, b] ← getUnsolvedGoals | liNoMatch m!"buffer tail: expected two premise goals"
  setGoals [a]
  first
  let rest ← getUnsolvedGoals
  setGoals [b]
  second
  setGoals (rest ++ (← getUnsolvedGoals))

private def pose_lemma (lemma : Name) (args : Array Expr) : TacticM FVarId := withMainContext do
  let proof := mkAppN (← mkConstWithFreshMVarLevels lemma) args
  let g ← getMainGoal
  let (h, g') ← (← g.assert ((← getLCtx).getUnusedName `H) (← inferType proof) proof).intro1P
  replaceMainGoal [g']
  return h

private def with_invariant (head : Name) (arity : Nat)
    (body : FVarId → Array Expr → TacticM Unit) : TacticM Unit := withMainContext do
  let mut arms := #[]
  for d in (← liHypDecls).reverse do
    let ty := (← instantiateMVars d.type).consumeMData
    if ty.isAppOfArity head arity then
      arms := arms.push (body d.fvarId ty.getAppArgs)
  liMatch arms "buffer tail: invariant"

private def rewrite_maybe (lemma : Name) : TacticM Unit :=
  liTry do liRewrite (.setoidGoal (← mkConstWithFreshMVarLevels lemma) true)

-- Coq's rewrite lemma; last lia. The counterpart leaves rewriting premises after
-- the rewritten main goal; the final premise is focused as upstream does.
private def rewrite_last_lia (lemma : Name) : TacticM Unit := do
  liRewrite (.setoidGoal (← mkConstWithFreshMVarLevels lemma) false)
  let goals ← getUnsolvedGoals
  let some last := goals.getLast? | liNoMatch m!"buffer tail: no final rewrite premise"
  setGoals [last]
  liLia
  setGoals (goals.dropLast ++ (← getUnsolvedGoals))

private def bc_shrink_pure_impl : TacticM Unit := do
  with_invariant ``bcInvariant 5 fun h args => do
    discard <| pose_lemma ``bcInvariant_bounds (args.push (mkFVar h))
    let hf ← pose_lemma ``bcInvariant_failed (args.push (mkFVar h))
    liUnfoldInAll #[``bcShrinkView, ``bcShrinkCount] false
    liTry <| liRewrite (.setoidGoal (mkFVar hf) true)
  liRepeat case_bool_decide
  liAllGoals do
    rewrite_maybe ``bcShift_zero
    liFirst #[
      do
        evalTactic (← `(tactic| liApply bcShift_invariant))
        two_goals liEassumption liLia,
      do
        liTry (rewrite_last_lia ``bcShift_used)
        liUnfoldInAll #[``bcShift] false
        liSimplTac
        bc_pure_impl]

private def bc_shrink_empty : TacticM Unit := withMainContext do
  let mut arms := #[]
  for d in (← liHypDecls).reverse do
    if let some (_, lhs, rhs) := (← instantiateMVars d.type).consumeMData.eq? then
      if lhs.isAppOf ``bc_bytes && rhs.isAppOf ``List.nil then
        arms := arms.push do
          liUnfoldInAll #[``bcUsed]
          liTry <| liRewrite (.setoidGoal (mkFVar d.fvarId) false)
          rewrite_empty_lengths ``bc_bytes (some lhs)
          liSimplAll
          min_to_zero ``size_t
          liLia
  liMatch arms "bc shrink tail: empty bytes"

private def bc_shrink_tail_impl : TacticM Unit := do
  liAllGoals <| liTry <| liSolve bc_shrink_empty
  liAllGoals <| liTry <| liSolve bc_shrink_pure_impl
  liAllGoals <| liTry <| liSolve bc_pure_impl

elab "bc_shrink_tail" : tactic => withoutRecover bc_shrink_tail_impl

end RefinedCExamples.libxml2.surface.buffer_core.buffer_ops_tactics
