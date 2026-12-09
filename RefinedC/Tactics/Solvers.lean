import RefinedC.Lithium
import RefinedC.Tactics.HostPrims

/-!
# The solver counterparts: Coq's `lia` (`micromega/Lia.v:32`) as a fixed order — core's `lia`
(`grind only [lia]`) then `omega` under `first` — with the counterpart's preprocessing for the fragment upstream's `lia`
reads (the `¬ P` fold-back, Lithium's `Z.to_euclidean_division_equations` post hook as `liZEuclid`), registered into
`li_lia_ref`, which the port's `liLia` reads under the `lia` record. The euclidean facts `liZEuclid` poses are the
port's statements of Coq's (`solvers.lean`'s `Z.quot_rem'`, `Z.div_mod'`, …).

The counterpart begins by running `lia_prepare_ref`, an extension point with no upstream counterpart whose default
does nothing. The extension module `RefinedC.LeanSupport.GroundBounds` registers its preparation there (closed
integer-exponent powers and integer-type bounds become numerals before the native solvers). Nothing under
`RefinedC.Compat` imports that module, so there `lia` runs without it unless a proof asks for it; the root module
`RefinedC` imports it, so there the preparation runs at every call.
-/

namespace RefinedC.Tactics
open Lean Elab Meta Tactic RefinedC.Lithium

/-- lithium `base.v:48`: `Ltac Zify.zify_post_hook ::= Z.to_euclidean_division_equations` — upstream's `lia` poses the
euclidean-division equations of every `quot`/`rem`/`div`/`mod` occurrence before solving; here the pass before the
solver: for each occurrence in the goal or a hypothesis (none under a binder), the facts above as hypotheses
(`learn_hyp`: not twice). -/
def liZEuclid : TacticM Unit := withMainContext do
  let goal ← instantiateMVars (← getMainTarget)
  let hyps ← (← liHypDecls).mapM fun d => instantiateMVars d.type
  let occs := (#[goal] ++ hyps).flatMap fun t => liSubterms t fun e =>
    (e.isAppOfArity ``RefinedC.Caesium.Z.quot 2 || e.isAppOfArity ``RefinedC.Caesium.Z.rem 2 || e.isAppOfArity ``RefinedC.Caesium.Z.div 2
      || e.isAppOfArity ``RefinedC.Caesium.Z.modulo 2) && !e.hasLooseBVars
  let mut seen : Array (Bool × Expr × Expr) := #[]
  for o in occs do
    let a := o.getArg! 0
    let b := o.getArg! 1
    let trunc := o.isAppOf ``RefinedC.Caesium.Z.quot || o.isAppOf ``RefinedC.Caesium.Z.rem
    if seen.contains (trunc, a, b) then continue
    seen := seen.push (trunc, a, b)
    let facts : List Name := if trunc
      then [``Z.quot_rem', ``Z.rem_bound_pos_pos, ``Z.rem_bound_pos_neg, ``Z.rem_bound_neg_pos, ``Z.rem_bound_neg_neg,
        ``Z.quot_0_r_ext, ``Z.rem_0_r_ext]
      else [``Z.div_mod', ``Z.mod_pos_bound, ``Z.mod_neg_bound, ``Z.div_0_r_ext, ``Z.mod_0_r_ext]
    for c in facts do
      liTry (learn_hyp (mkApp2 (← mkConstWithFreshMVarLevels c) a b))

/-- A step run at the head of every `lia` counterpart call; by default nothing. No upstream counterpart: it is where
an extension prepares the goal for the host's solvers. The one registration in the library is
`RefinedC.LeanSupport.GroundBounds`'s, in force only for modules that import it, as every module over the root
`RefinedC` does (the hooks' caveat: an `initialize` runs in every importer, and a registration holds for the
process). -/
initialize lia_prepare_ref : IO.Ref (TacticM Unit) ← IO.mkRef (pure ())

/-- The `lia` counterpart (the port's `liLia` body but for the record's wrapper, which the
front keeps): core's `lia` — `grind only [lia]`, a thin wrapper around `grind`
(`Init/Grind/Tactics.lean`) — then `omega`; the counterpart's preprocessing for the
fragment upstream's `lia` reads: a hypothesis `P → False` (the unfolded `¬ P` that `refined_solver`'s `unfold not in
*` leaves, which Coq's `lia` reads as a negation and `omega` does not) folded back to `¬ P`, a conversion
(`min`'s `b = min a b` under `H : ¬ a < b` left by the tail needs it), and upstream's
euclidean-division equations posed (`liZEuclid`). The step registered in `lia_prepare_ref` (by default none)
precedes those steps. The fragment, both ways (the `lia` row): what Coq's `lia` proves
and this does not, and the converse. -/
def liaTactic : TacticM Unit := do
  (← lia_prepare_ref.get)
  withMainContext do
    let g ← liChangeHypsWhere (← getMainGoal) fun _ ty => do
      if ty.isArrow && ty.bindingBody!.consumeMData.isConstOf ``False then return some (mkNot ty.bindingDomain!)
      return none
    replaceMainGoal [g]
  liZEuclid
  -- `first [lia | omega]`; the third alternative only marks that both failed, so that the failure raised is
  -- `liFirst`'s own (`No applicable tactic.`, the same class, on the same restored state) with the ground-bounds
  -- sentence where that applies (`liGroundBoundsHint`: text only)
  let closed ← liFirst #[do liHost .lia (evalTactic (← `(tactic| lia))); pure true,
    do liHost .omega (evalTactic (← `(tactic| omega))); pure true, pure false]
  unless closed do liNoMatch m!"No applicable tactic.{← liGroundBoundsHint}"

end RefinedC.Tactics
