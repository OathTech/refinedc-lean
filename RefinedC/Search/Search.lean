import RefinedC.Search.Extern

/-!
# The search loop

Depth-first over the candidates in order, the subgoals left to right at the next depth, continuation passing over
saved states — shim S2, the `Proofview` monad's `tclOR`/`tclORELSE`/`tclONCE` for Lithium's two consumers. A
backtracking goal streams its solutions to the continuation; a non-backtracking goal's subtree is sealed at its first
full success, the continuation called once, its refusal restoring without re-entry; a stuck goal skips the candidates;
the intro alternative follows the candidates in every case. The shelf of an application is examined once after its
subgoals: under `only_classes` its class-typed holes re-enter the search with the re-entry trace line. The surfaces
the engine does not model refuse: a flag it does not realise, an extern's further success.
-/

/-- Coq's `Typeclasses Unique Instances`, a flag the engine does not realise: set, every search refuses
rather than approximating it. -/
register_option RefinedC.Search.uniqueInstances : Bool := {
  defValue := false
  descr := "Coq's `Typeclasses Unique Instances`: not realised by the engine, a search under it refuses" }

namespace RefinedC.Search
open Lean Meta Elab Tactic RefinedC.Lithium

/-- The flags the engine refuses to run under. -/
def checkFlags : TacticM Unit := do
  if uniqueInstances.get (← getOptions) then
    engineRefuse m!"`Typeclasses Unique Instances` is set (`set_option RefinedC.Search.uniqueInstances true`): not realised by the engine"

/-- Whether a goal backtracks, with `dep = true`: a `Type`-sorted class goal always backtracks, a `Prop`-sorted one iff it has a
metavariable. -/
def backtracks (goalTy : Expr) : MetaM Bool := do
  return !(← isProp goalTy) || (← instantiateMVars goalTy).hasExprMVar

/-- Whether the candidate `h` applies to `g`: an extern by its pattern (`matchExtern`), an instance or
resolve hint by its conclusion's unification with the goal at the database's transparency (`applyHint`, the state
restored). This is the unifiable sublist of Coq's net-kept list, not that list: the net (`btermdn.ml:101–150`) reads a
constant transparent in the database's state as a wildcard on either side and keeps candidates that then fail
unification (a non-linear pattern, a deeper mismatch); such a candidate leaves no applied line and no result, and
`idx` advances on success only (`class_tactics.ml:830`), so the two lists are equal for every observable at `Set
Typeclasses Debug`'s level 1 — the "failed with" lines are `ppdebug 1` (`:716–735`, printed at verbosity 2 only). -/
def canApply (ctx : Ctx) (g : MVarId) (h : Hint) : TacticM Bool := do
  let s ← saveState
  try
    match h.src with
    | .extern e => g.withContext do matchExtern e (← instantiateMVars (← g.getType))
    | _ => return (← g.withContext (applyHint ctx g h)).isSome
  finally s.restore

/-- An actual equal-cost tie on this goal's candidate list between a
positioned hint and an unpositioned hint of the port — a module of `portPrefixes` or one holding positioned
registrations — refuses (class 2) in any module: upstream's registration sequence has no event for the second, so
nothing decides the pair. Actual as Coq's list has it: both candidates kept by the net for this goal (`canApply`); a
dependency's hint (region 0) and a consumer's (region 2) are ordered by the load order's regions and are not refused.
The runs of equal cost are contiguous (`orderCandidates`), the locals first within a run and not in question. -/
def checkMixedTie (ctx : Ctx) (g : MVarId) (hs : Array Hint) : TacticM Unit := do
  let env ← getEnv
  let reg := ctx.regOrder
  let modName (i : Nat) : Name := if h : i < env.header.moduleNames.size then env.header.moduleNames[i] else env.header.mainModule
  let modOf (h : Hint) : Nat := (reg.seq[h.name]?.map (·.1)).getD h.declPos.1
  let portSide (h : Hint) : Bool :=
    portPrefixes.any (·.isPrefixOf (modName (modOf h))) || reg.positionedModules.contains (modOf h)
  let mut lo := 0
  while lo < hs.size do
    let mut hi := lo + 1
    while hi < hs.size && hs[hi]!.cost == hs[lo]!.cost do hi := hi + 1
    let run := (hs.extract lo hi).filter fun h => !h.isLocal && !h.leanInstance
    let mut anyPos := false
    let mut anyUnpos := false
    for h in run do
      if (← upstreamKey? h.name).isSome then anyPos := true
      else if portSide h then anyUnpos := true
    if anyPos && anyUnpos then
      let mut positioned : Option Hint := none
      let mut unpositioned : Option Hint := none
      for h in run do
        if positioned.isSome && unpositioned.isSome then break
        let isPos := (← upstreamKey? h.name).isSome
        if isPos && positioned.isNone then
          if ← canApply ctx g h then positioned := some h
        else if !isPos && portSide h && unpositioned.isNone then
          if ← canApply ctx g h then unpositioned := some h
      if let (some p, some u) := (positioned, unpositioned) then
        engineRefuse m!"the equal-cost candidates {p.name} (at its upstream position) and {u.name} (a registration of {modName (modOf u)} without one) tie on {← g.withContext do renderGoal (← instantiateMVars (← g.getType))}: upstream's registration sequence has no event for the second, so their order is not recorded: an unsupported registration shape — refused rather than decided by a position upstream does not use"
    lo := hi

mutual

/-- Solve `g` at `depth` with path `path`, calling `k` on each solution. -/
partial def solve (ctx : Ctx) (g : MVarId) (depth : Nat) (path : Path) (k : TacticM Bool) : TacticM Bool := do
  if let some l := ctx.limit then
    if depth > l then return false
  let goalTy ← g.withContext do instantiateMVars (← g.getType)
  let bt ← g.withContext (backtracks goalTy)
  traceEventM do return .lookingFor (Path.render path) (← g.withContext (renderGoal goalTy)) bt
  let s0 ← saveState
  -- the candidates from the sources the modes admit; `none` is stuck: nothing tried, the `looking for` line alone
  let hs?' ← withFrame .cand do match goalHead? goalTy with
    | some kk => g.withContext (candidatesOf ctx kk goalTy)
    | none => pure (some (#[], 0))
  let hs? := hs?'.map (·.1)
  if let some hs := hs? then
    checkTieKeys ctx.regOrder hs
    checkMixedTie ctx g hs
  -- the profile: the outermost search's root — the net's survivors against the entry sets under the head
  -- and against what the instance index returns for the goal itself (an upper bound, measured and not used)
  if depth == 1 then if ← profiling then
    let perClass := (hs?.map (·.size)).getD 0
    let dt ← g.withContext do return (← (← getGlobalInstancesIndex).getUnify goalTy).size
    profileRoot.set (perClass, dt, (hs?'.map (·.2)).getD 0)
  let ok ← match hs? with
    | none => pure false
    | some hs => candidates ctx g depth path hs (if bt then k else pure true)
  if ok && bt then return true
  if ok then
    -- the sealed subtree: its first full success stands, the continuation once, no re-entry on its refusal
    if ← k then return true
    s0.restore
  -- the intro alternative, after the candidates whatever the flag
  if goalTy.isForall then
    let (_, g') ← g.intro1P
    return ← solve ctx g' (depth + 1) (1 :: 1 :: path) k
  return false

/-- The candidates `hs` of `g` in order, each applied and its subtree resolved under `k`. -/
partial def candidates (ctx : Ctx) (g : MVarId) (depth : Nat) (path : Path) (hs : Array Hint) (k : TacticM Bool) :
    TacticM Bool := do
  let goalTy ← g.withContext do instantiateMVars (← g.getType)
  -- the goal's text rendered once per candidates pass, and only when the trace records
  let gtxt ← if ← traceEnabled then g.withContext (renderGoal goalTy) else pure ""
  let mut i := 0
  for h in hs do
    let s ← saveState
    if ← profiling then profileCount 0
    let r ← match h.src with
      | .extern e => applyExtern g e
      | _ => withFrame .apply do
        if ← profiling then profileCount 1
        g.withContext (applyHint ctx g h)
    match r with
    | none => s.restore
    | some ⟨subgoals, shelf⟩ =>
      i := i + 1
      traceEventM (pure (.applied (Path.render (i :: path)) h.text gtxt subgoals.length))
      let ok ← solveAll ctx subgoals depth (i :: path) 1
        (finish ctx h gtxt shelf depth (i :: path) subgoals.length k)
      if ok then return true
      -- D8: Coq would now ask the extern for a further success; refused unless it is established single-success
      if let .extern e := h.src then
        unless ← g.withContext (externSingleSuccess e) do
          engineRefuse m!"the extern {e.decl} succeeded on {← g.withContext (renderGoal goalTy)} and what followed failed: Coq would ask the extern for a further success, which the engine does not model, and the extern is not established single-success (`Extern.singleSuccessExterns`)"
      s.restore
  if i == 0 then traceEventM (pure (.noMatch (Path.render path) gtxt hs.size))
  return false

/-- The subgoals left to right, each at the next depth, under the continuation. -/
partial def solveAll (ctx : Ctx) (gs : List MVarId) (depth : Nat) (p : Path) (ordinal : Nat) (k : TacticM Bool) :
    TacticM Bool := do
  match gs with
  | [] => k
  | g :: rest =>
    traceEventM do return .subgoal (Path.render (ordinal :: p)) (← g.withContext do renderGoal (← g.getType))
    solve ctx g (depth + 1) (ordinal :: p) (solveAll ctx rest depth p (ordinal + 1) k)

/-- This application's shelf examined once: under `only_classes` the unassigned class-typed holes re-enter as
further subgoals, their ordinals continuing from `first`, with the re-entry line. -/
partial def finish (ctx : Ctx) (h : Hint) (gtxt : String) (shelf : List MVarId) (depth : Nat) (p : Path)
    (first : Nat) (k : TacticM Bool) : TacticM Bool := do
  unless ctx.onlyClasses do return ← k
  let gs ← shelf.filterM fun m => do
    if ← m.isAssigned then return false
    m.withContext do return (← isClass? (← instantiateMVars (← m.getType))).isSome
  if gs.isEmpty then return ← k
  for m in gs do m.setKind .syntheticOpaque
  traceEventM (pure (.reentered (Path.render p) h.text gtxt gs.length first))
  solveAll ctx gs depth p (first + 1) k

end

/-- The entry from the database name: `typeclass_instances` is entry (a), any other entry (b); the
registration sequence of the environment taken once per call (S1). -/
def mkCtx (db : Name) : CoreM Ctx := do
  return { dbs := [db], onlyClasses := db == `typeclass_instances, regOrder := ← registrationOrder }

/-! The contract of the hooks: the port scopes the goal expression to the main goal's local context, and the
engine elaborates, creates its metavariables and runs externs under that context — entered here (`withMainContext`),
never assumed of the ambient one. -/

/-- `li_search_first`: the first solution of the class goal, `none` when the search is exhausted. -/
def searchFirst (db : Name) (goal : Expr) : TacticM (Option Expr) := withMainContext do
  profileOutermost ((goalHead? goal).getD .anonymous) <| withFrame .loop do
  if ← profiling then profileCount 4
  discard <| getLiHintDb (m := TacticM) db
  checkFlags
  let s ← saveState
  let g ← mkFreshExprMVar goal (kind := .syntheticOpaque)
  if ← solve (← mkCtx db) g.mvarId! 1 [1] (pure true) then
    traceEventM do return .result "1" (some (← renderGoal goal))   -- the goal with its holes assigned
    return some (← instantiateMVars g)
  s.restore
  traceEventM (pure (.result "1" none))
  return none

/-- `li_search_enum`: the solutions in the search's order, each tried with `k'` until one succeeds — the first full
success kept; the port's uncatchable exceptions re-thrown, any other failure of `k'` a refusal; exhausted, the
port's ordinary no-match (`liNoMatch`, class 1: Coq's `NoApplicableHint` is "Proof search failed" at level 0, which
`first` passes over) on the restored state — a bare `throwError` here would be class 3 and
`liFirst`'s fallback would never run (the hook contract's tests `RefinedCTest/Search/Probes.lean`
`F2Hook`). -/
def searchEnum (db : Name) (goal : Expr) (k'' : Expr → TacticM Unit) : TacticM Unit := withMainContext do
  let k' := fun e => withFrame .cont (k'' e)   -- the continuation's time the port's, not the engine's (the profile)
  profileOutermost ((goalHead? goal).getD .anonymous) <| withFrame .loop do
  if ← profiling then profileCount 4
  discard <| getLiHintDb (m := TacticM) db
  checkFlags
  let s ← saveState
  let g ← mkFreshExprMVar goal (kind := .syntheticOpaque)
  let ok ← solve (← mkCtx db) g.mvarId! 1 [1] do
    try
      k' (← instantiateMVars g)
      pure true
    catch e => if liUncatchable e then throw e else pure false
  unless ok do
    s.restore
    traceEventM (pure (.result "1" none))
    liNoMatch m!"typeclasses eauto: no solution for{indentExpr goal}"
  traceEventM do return .result "1" (some (← renderGoal goal))   -- the accepted solution's assignments

end RefinedC.Search
