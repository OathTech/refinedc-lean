import RefinedC.Tactics.Reduction
import RefinedC.Tactics.Solvers

/-!
# Extension: ground integer bounds as numerals before `lia`

An addition with no upstream counterpart. `import RefinedC` brings it in, so it is on in the default mode;
`import RefinedC.Compat` does not. A C source of a compat project asks for it with

    //@rc::import GroundBounds from RefinedC.LeanSupport (for proofs only)

and its generated proof modules then import this module. A proof elaborated with it loaded is proved with Lean
support, not as upstream proves it.

What it does: importing this module registers `prepareGroundBounds` at the head of the `lia` counterpart
(`RefinedC.Tactics.lia_prepare_ref`). Closed integer powers and representable bounds (`Z.pow` with closed operands,
`min_int it`, `max_int it`) in the goal and the hypotheses become numerals before Lean's arithmetic tactics see them.
Upstream's `reduce_closed_Z` selector is unchanged. The existing kernel reducer and checked conversions supply the
proof discipline.
-/

namespace RefinedC.LeanSupport.GroundBounds
open Lean Meta Elab Tactic RefinedC.Lithium RefinedC.Tactics

private def normalizeGroundBounds (e : Expr) : MetaM Expr := do
  Meta.transform (← instantiateMVars e) (post := fun t => do
    let selected := t.isAppOfArity ``RefinedC.Caesium.Z.pow 2 ||
      t.isAppOfArity ``RefinedC.Caesium.min_int 1 || t.isAppOfArity ``RefinedC.Caesium.max_int 1
    if selected && !(t.hasFVar || t.hasMVar || t.hasLooseBVars) then
      return .done (← reduceClosedTactic t)
    return .continue)

/-- Normalize closed powers/bounds in the target and hypotheses. Powers with
open operands remain unevaluated; closed subterms inside them may normalize.
Normal Lean unfolding is local to preparation and its conversion checks, so an
enclosing upstream matching predicate cannot silently turn reduction into a no-op. -/
def prepareGroundBounds : TacticM Unit :=
  withConfig (fun cfg => { cfg with
      transparency := .default, canUnfoldPredicateConfig := .default }) <|
    mapMetaM (fun action => withReader (fun ctx => { ctx with customCanUnfoldPredicate? := none }) action) <|
      withMainContext do
        let g ← getMainGoal
        let g ← liChangeTarget g (← normalizeGroundBounds (← g.getType))
        let g ← liChangeHypsWhere g fun _ ty => some <$> normalizeGroundBounds ty
        replaceMainGoal [g]

/-- The registration: in force in every module that imports this one. -/
initialize RefinedC.Tactics.lia_prepare_ref.set prepareGroundBounds

end RefinedC.LeanSupport.GroundBounds
