import RefinedCTest.Search.Probes

/-! # The upstream positions: the contract test on mixed kinds and late registration

A registration carrying an upstream position (`RefinedC/Lithium/base.lean`'s `upstream_registration`: the upstream file's load
index, the upstream line, the module standing for the file) is keyed by it — so two positioned hints order by their upstream
file and line whatever their declarations' places, modules and kinds, as Rocq's registration counter orders them. Here
the module stands for an upstream file of index 1000: an instance `older` declared and registered first, an extern
`external` declared after it, both at cost 0 — the host's declaration order and the module's event order say
`external` is the more recent; the upstream positions say the opposite (`older` at line 20, `external` at line 10), and the
engine takes `older`. Then the mixed case: a candidate without a position in a module holding positioned
registrations is a port-side counterpart upstream's sequence has no event for, and its equal-cost tie with a positioned
candidate refuses (class 2) rather than being decided either way. -/

namespace RefinedC.Search.Tests.UpstreamOrder
open Lean Meta Elab Tactic RefinedC.Lithium RefinedC.Search RefinedC.Search.Tests

li_engine_registrations_at_declaration

class Pick where
  value : Nat
@[reducible] def older : Pick := ⟨1⟩
attribute [instance 1001, li_instance] older
@[li_hint_extern 0 (Pick) : typeclass_instances, li_extern_single_success] def external : TacticM Unit := do
  evalTactic (← `(tactic| exact (⟨2⟩ : Pick)))
upstream_registration 1000 20 RefinedC.Search.Tests.UpstreamOrder RefinedC.Search.Tests.UpstreamOrder.older
upstream_registration 1000 10 RefinedC.Search.Tests.UpstreamOrder RefinedC.Search.Tests.UpstreamOrder.external

/-- Upstream's later registration first: `older` (upstream line 20) before `external` (upstream line 10), against the
declaration order. -/
example : True := by
  run_tac do
    resetTrace
    let some e ← searchFirst `typeclass_instances (mkConst ``Pick) | throwError "the search must succeed"
    let e ← instantiateMVars e
    unless e.isConstOf ``older do throwError "upstream's most recent registration, `older` (line 20), must be taken; got {e}"
  trivial

class Pick2 where
  value : Nat
@[reducible] def positioned : Pick2 := ⟨1⟩
attribute [instance 1001, li_instance] positioned
@[reducible] def unpositioned : Pick2 := ⟨2⟩
attribute [instance 1001, li_instance] unpositioned
upstream_registration 1000 30 RefinedC.Search.Tests.UpstreamOrder RefinedC.Search.Tests.UpstreamOrder.positioned

/-- A positioned and an unpositioned candidate of one module at one cost: the tie refuses, naming both;
neither is taken. -/
example : True := by
  run_tac do
    resetTrace
    match ← tryCatch (do discard <| searchFirst `typeclass_instances (mkConst ``Pick2); pure (none : Option Exception))
        (fun e => pure (some e)) with
    | none => throwError "the tie between a positioned and an unpositioned candidate must refuse, not choose"
    | some e =>
      let msg ← e.toMessageData.toString
      unless (msg.splitOn "unsupported registration shape").length > 1 do
        throwError "the refusal must name the unsupported registration shape; got: {msg}"
      unless (msg.splitOn "positioned").length > 1 && (msg.splitOn "unpositioned").length > 1 do
        throwError "the refusal must name both candidates; got: {msg}"
  trivial

/-- `upstream_registration` on a name that is no registered hint is refused. -/
def notAHint : Nat := 3
/-- The command's refusal, observed through the elaborator: the message names the declaration. -/
example : True := by
  run_tac do
    let stx ← `(command| upstream_registration 1000 1 RefinedC.Search.Tests.UpstreamOrder RefinedC.Search.Tests.UpstreamOrder.notAHint)
    match ← tryCatch (do liftCommandElabM (Command.elabCommand stx); pure (none : Option Exception)) (fun e => pure (some e)) with
    | none =>
      -- the command logs its error rather than throwing (a command elaborator's error is a message)
      let msgs := (← getThe Core.State).messages
      unless msgs.hasErrors do throwError "a non-hint must be refused"
      modifyThe Core.State fun s => { s with messages := {} }
    | some e =>
      unless ((← e.toMessageData.toString).splitOn "neither a registered instance nor a hint extern").length > 1 do
        throwError "the refusal must say why; got {e.toMessageData}"
  trivial

/-! ## The key's regions: every module of the environment classified by
`moduleRegion?` — a dependency's (Lean core, Batteries, Qq, iris-lean: a module of no project package importing none)
region 0, the project's region 2, a consumer's (a module of another package whose imports reach the project: a user
project built on the assembly) region 2, the module under elaboration region 2 — and a module with no region entry
refuses at keying (class 2), never a silent region. The whitelist before (`Init`, `Std`, `Lean`, `Iris`) keyed
Batteries' and Qq's registrations as consumers. -/
#guard moduleRegion? `Batteries.Util.LibraryNote false == some 0
#guard moduleRegion? `Qq.Macro false == some 0
#guard moduleRegion? `Iris.BI.Classes false == some 0
#guard moduleRegion? `Init.Prelude false == some 0
#guard moduleRegion? `LemLib false == some 0
#guard moduleRegion? `RefinedC.Caesium.base false == some 2
#guard moduleRegion? `RefinedCFrontend.Translate false == some 2
#guard moduleRegion? `RefinedCTest.Regressions.AutomationTests true == some 2
#guard moduleRegion? `RefinedCExamples.tutorial.t01_basic.generated_spec true == some 2
#guard moduleRegion? `RefinedCExamples.extra.t01_stop.generated_code true == some 2
#guard moduleRegion? `AnotherPackage.Consumer true == some 2
#guard moduleRegion? `AnotherPackage.Lib false == some 0

/-- The environment's modules all placed; the dependencies' in region 0 and a dependency's hint keyed there; the
project's in region 2; the current module region 2; a module without a region refusing at keying. -/
example : True := by
  run_tac do
    let env ← getEnv
    let reg ← registrationOrder
    let n := env.header.moduleNames.size
    unless reg.regions.size == n + 1 do throwError "one region per module and the current one: {reg.regions.size} for {n} modules"
    let deps : List Name := [`Init, `Std, `Lean, `Batteries, `Qq, `Iris]
    let mut seen : Array Name := #[]
    for i in [0:n] do
      let m := env.header.moduleNames[i]!
      let some r := reg.regions[i]! | throwError "the module {m} is unclassified in the engine's own environment"
      if deps.any (·.isPrefixOf m) then
        unless r == 0 do throwError "the dependency module {m} must be region 0; got {r}"
        if seen.size < 6 && !seen.any (fun s => (s.getRoot == m.getRoot)) then seen := seen.push m
      if isProjectModule m then
        unless r == 2 do throwError "the project module {m} must be region 2; got {r}"
    for d in [`Batteries, `Qq, `Iris] do
      unless seen.any (fun s => d.isPrefixOf s) do throwError "the environment must hold a {d} module for this test to mean anything"
    unless reg.regions[n]! == some 2 do throwError "the module under elaboration must be region 2; got {reg.regions[n]!}"
    let sq ← recencyOf reg ``instInhabitedNat
    unless sq.1 == 0 do throwError "Lean core's `instInhabitedNat` must be keyed in region 0; got {sq.1}"
    match ← tryCatch (do discard <| recencyOf ({} : RegOrder) ``instInhabitedNat; pure (none : Option Exception))
        (fun e => pure (some e)) with
    | none => throwError "a hint of a module without a region must refuse at keying, not be placed"
    | some e =>
      unless liIsUnsupported e do throwError "the refusal must be class 2 (unsupported capability); got: {e.toMessageData}"
      let msg := liMessageText e.toMessageData
      unless (msg.splitOn "unclassified for the key's regions").length > 1 do
        throwError "the refusal must say the module is unclassified; got: {msg}"
  trivial

end RefinedC.Search.Tests.UpstreamOrder
