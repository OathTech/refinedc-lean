import RefinedC.Search.Hint

/-!
# Applying a candidate

Explicit Lithium rules use the database's opacity (`liWithHintDb`); ordinary
Lean globals use native instance transparency, including during type preparation.
Both use the goal's synthetic-opaque metavariable
assignable and at the current metavariable depth (the goal's own evars assignable). `exact`: the hint's type unified
with the goal. `apply`/`eapply`: the hint's syntactic binders as metavariables (a product goal takes a hint with at
least as many products, its leading binders as holes), the conclusion unified with the goal, the goal assigned the
application; then the dynamic rule: a hole unification passed into an evar it can assign —
the goal's, a hypothesis hint's, their types' — is posed, with the holes of a posed hole's type, shelved whatever the
kind; of the rest, a hole left unassigned is dependent iff it occurs in
the instantiated conclusion or in the instantiated type of another unassigned, unposed hole — dependent holes fail an
`apply` candidate and are shelved by an `eapply` one, every other unassigned hole is a subgoal in binder order. The
holes are `.syntheticOpaque` — Coq's evars, assigned by unification alone, never by the host's own instance synthesis
— so a hole the host abstracts while assigning such an evar (the goal under the variables an
intro alternative introduced, the evar applied to them — `?P x` — and the hole created in that context) is
delayed-assigned by `MetavarContext.elimMVar` (`?new xs := ?h`) and stays the hole in its own context, Coq's evar in
the introduced context, seen through the delayed head wherever the evars' values mention it.
-/

namespace RefinedC.Search
open Lean Meta RefinedC.Lithium

structure Applied where
  subgoals : List MVarId
  shelf : List MVarId

/-- Restore Lean's instance transparency for ordinary globals, even under a
upstream unification scope. Explicit Lithium rules retain the database policy. -/
def withHintMatching {α : Type} (db : Name) (h : Hint) (action : MetaM α) : MetaM α :=
  if h.leanInstance then
    withLeanInstanceTransparency action
  else liWithHintDb db action

/-- The metavariables of `es` with those of their types, transitively: the evars a unification of terms over `es` can
assign (through the terms and, when an assignment is type-checked, their types); a delayed-assigned one — `?new xs :=
?h`, the host's abstraction of a hole over introduced variables — with its pending metavariable, which `getMVars`
collects (`CollectMVars.lean`) and which is what a later unification assigns through the delayed head,
pushed explicitly so that no reading of the collection decides it. -/
def mvarsWithTypes (es : Array Expr) : MetaM (Array MVarId) := do
  let mut out : Array MVarId := #[]
  let mut work : Array MVarId := #[]
  let push (out work : Array MVarId) (m : MVarId) : MetaM (Array MVarId × Array MVarId) := do
    let mut out := out; let mut work := work
    unless out.contains m do out := out.push m; work := work.push m
    if let some d ← getDelayedMVarAssignment? m then
      unless out.contains d.mvarIdPending do out := out.push d.mvarIdPending; work := work.push d.mvarIdPending
    return (out, work)
  for e in es do for m in ← getMVars e do (out, work) ← push out work m
  let mut i := 0
  while i < work.size do
    for m in ← getMVars (← instantiateMVars (← work[i]!.getType)) do (out, work) ← push out work m
    i := i + 1
  return out

/-- Apply the (non-extern) candidate `h` to `g`; `none` is the candidate's failure, the caller restoring. Run under
`g`'s context. -/
def applyHint (ctx : Ctx) (g : MVarId) (h : Hint) : MetaM (Option Applied) := do
  let db := ctx.dbs.headD `typeclass_instances
  let goalTy ← instantiateMVars (← g.getType)
  let src ← match h.src with
    | .const e => pure e
    | .fvar id => pure (mkFVar id)
    | .extern _ => return none
  -- Preserve upstream preparation before installing database opacity. Ordinary
  -- instances also prepare under a restored native scope when called from one.
  let prepare : MetaM Expr := do hintTypeR (← instantiateMVars (← inferType src))
  let hintTy ← if h.leanInstance then withLeanInstanceTransparency prepare else prepare
  withHintMatching db h <| withAssignableSyntheticOpaque do
    match h.kind with
    | .extern => return none
    | .exact =>
      unless ← isDefEq hintTy goalTy do return none
      g.assign src
      return some ⟨[], []⟩
    | .apply eapply =>
      let nprods := countForalls goalTy
      let nb := countForalls hintTy
      let (ms, _, concl) ← if nprods == 0 then forallMetaTelescope hintTy
        else if nb < nprods then return none
        else forallMetaBoundedTelescope hintTy (nb - nprods)
      -- the holes are Coq's evars, assigned by unification alone: `.syntheticOpaque` — assignable
      -- under the `withAssignableSyntheticOpaque` this application runs under, and the one kind Lean's `synthPending`
      -- leaves alone (`SynthInstance.lean`'s `synthPendingImp`), where the telescope's natural and synthetic holes
      -- were filled by the host's own instance synthesis when a unification got stuck on them (`unstuckMVar`):
      -- `ci [h : Inh Nat] : C h.x` on `C 0` was applied with `?h` synthesized by the host, by the host's instance
      -- order, where upstream's `w_unify` leaves `Inh.x ?h =?= 0` stuck and reports `no match`. A hole the
      -- unification abstracts over the variables an intro alternative introduced (`?P2 x =?= … ?h …`, the pattern
      -- unification) is then delayed-assigned by `MetavarContext.elimMVar` — `?new xs := ?h`, `?new` fresh in the
      -- outer context — and the hole stays the hole, unassigned, in its own context: Coq's evar in the introduced
      -- context, the abstraction its instance (the by-hand re-introduction of a directly assigned
      -- `?h := ?new xs`, the natural hole's shape, is not reached); `getMVars` sees the hole through the delayed
      -- head (`CollectMVars.lean`: the pending metavariable of a delayed assignment is collected), so the posed and
      -- dependent tests below read occurrences through `getMVars` and never syntactically.
      for m in ms do m.mvarId!.setKind .syntheticOpaque
      -- the evars this unification can assign: the goal's and the hint's (a hypothesis hint's type may carry one),
      -- with those of their types, transitively — every evar `isDefEq concl goalTy` reaches (Coq
      -- poses into whatever evar the unification assigns; the telescope's holes, created above, are not among
      -- them); a delayed-assigned one with its pending metavariable
      let pre ← mvarsWithTypes #[goalTy, hintTy]
      unless ← isDefEq concl goalTy do return none
      g.assign (mkAppN src ms)
      let holes ← ms.filterMapM fun m => do if ← m.mvarId!.isAssigned then pure none else pure (some m.mvarId!)
      let mentions (e : Expr) (h : MVarId) : MetaM Bool := return (← getMVars e).contains h
      -- a hole unification passed into one of those evars is posed — Coq's `w_merge` turns the metas of
      -- an evar's instance into evars (`unification.ml:1845, 1852`, or mimicks the head, `:1841`), the metas of a
      -- posed meta's type first (`pose_all_metas_as_evars`, `:486`, recursively), so `clenv_dependent_gen`
      -- (`clenv.ml:391`) no longer sees them undefined — never dependent, never a subgoal, shelved whatever the kind
      -- (`class_tactics.ml:218`, "shelving dependent subgoals"), in binder order
      let mut posedSet : Array MVarId := #[]
      for e in pre do
        if ← e.isAssigned then
          let v ← instantiateMVars (mkMVar e)
          for h in holes do unless posedSet.contains h do if ← mentions v h then posedSet := posedSet.push h
      let mut i := 0
      while i < posedSet.size do
        let ty ← instantiateMVars (← posedSet[i]!.getType)
        for h in holes do unless posedSet.contains h do if ← mentions ty h then posedSet := posedSet.push h
        i := i + 1
      let unassigned := holes.filter fun h => !posedSet.contains h
      let concl ← instantiateMVars concl
      let tys ← unassigned.mapM fun h => do instantiateMVars (← h.getType)
      let mut subgoals : Array MVarId := #[]
      let mut shelf : Array MVarId := holes.filter posedSet.contains
      for idx in [0:unassigned.size] do
        let h := unassigned[idx]!
        let inConcl ← mentions concl h
        let mut inOther := false
        for j in [0:unassigned.size] do
          if j != idx && !inOther then if ← mentions tys[j]! h then inOther := true
        if inConcl || inOther then
          if eapply then shelf := shelf.push h else return none
        else
          subgoals := subgoals.push h
      return some ⟨subgoals.toList, shelf.toList⟩

end RefinedC.Search
