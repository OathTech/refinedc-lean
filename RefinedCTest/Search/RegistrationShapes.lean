import RefinedCTest.Search.Probes

set_option RefinedC.Search.trace true   -- the trace recorded for the tests (off by default, as Coq's debug is)

/-! # The registration shapes

A paired counterexample, in a module that does not declare its registrations at their declarations: a
class instance value `older` declared, a cost-0 extern registered, then `older` registered at cost 0 — Rocq takes
`older`, the most recently registered hint; the host records no order across the two kinds, and the engine must not
decide by the declarations' positions. The contract: such a tie refuses
explicitly as an unsupported registration shape. The same shape under the declaration
(`li_engine_registrations_at_declaration`) is not tested here: the declaration asserts what the audit script checks
for the port, and this module's shape would fail that audit. -/

namespace RefinedC.Search.Tests.RegistrationShapes
open Lean Meta Elab Tactic RefinedC.Lithium RefinedC.Search RefinedC.Search.Tests

class Pick where
  value : Nat
@[reducible] def older : Pick := ⟨1⟩
@[li_hint_extern 0 (Pick) : typeclass_instances, li_extern_single_success] def external : TacticM Unit := do
  evalTactic (← `(tactic| exact (⟨2⟩ : Pick)))
attribute [instance 1001, li_instance] older

/-- The search on `Pick` refuses: the tie between `older` (an instance) and `external` (an extern) of this module. -/
example : True := by
  run_tac do
    resetTrace
    match ← tryCatch (do discard <| searchFirst `typeclass_instances (mkConst ``Pick); pure (none : Option Exception))
        (fun e => pure (some e)) with
    | none => throwError "the mixed-kind tie in an undeclared module must refuse, not choose"
    | some e =>
      let msg ← e.toMessageData.toString
      unless (msg.splitOn "unsupported registration shape").length > 1 do
        throwError "the refusal must name the unsupported registration shape; got: {msg}"
      unless (msg.splitOn "older").length > 1 && (msg.splitOn "external").length > 1 do
        throwError "the refusal must name both candidates; got: {msg}"
  trivial

/-! The same-kind shape the host does record (kept in this module: its reversed registration marks
this module's instances as out of declaration order, which only the cross-kind ties consult; the same-kind ties
follow the entries as before). -/
/-! ## Equal-cost ties by registration order, not declaration — `old` declared
before `newer`, `newer` registered before `old`: Rocq takes `old`, the most recent registration (observed under
`coqc`: `1.1: exact old on Pick`); the engine's key is the instance extension's
entry order -/
namespace R20
class Pick : Type where value : Nat
@[reducible] def old : Pick := ⟨1⟩
@[reducible] def newer : Pick := ⟨2⟩
attribute [instance 1001, li_instance] newer
attribute [instance 1001, li_instance] old
example : True := by
  run_tac do
    checkSearch "RefinedC.Search.Tests.RegistrationShapes.R20." (mkConst ``Pick)
      #["1: looking for Pick with backtracking", "1.1: exact old on Pick, 0 subgoal(s)"]
  trivial
end R20

/-! ## A term hint to a served database is refused: a term hint (`li_hint_resolve`) to a database the search hook
serves is refused at registration as unsupported capability (class 2) — never accepted and then dispatched as a tactic
(the engine's `externEntries` reads no kind) — until the term-hint application path exists. The
fixture: `Resolved` with its term registered to `typeclass_instances`. `core`'s term hints (the `trivial` counterpart
dispatches by kind) stay accepted; the engine's search on `Resolved` is then exhausted, not an internal exception. -/
namespace F3Resolve
class Resolved : Prop where triv : True

/-- error: unsupported capability: `li_hint_resolve` to the database `typeclass_instances` — a term hint is applied by kind only in `core` (the `trivial` counterpart); a database the search hook serves takes tactic hints (`li_hint_extern`) until the term-hint application path exists -/
#guard_msgs in
@[li_hint_resolve 0 (Resolved) : typeclass_instances] theorem resolved : Resolved := ⟨True.intro⟩

/-- The positive control: the same term to `core` is accepted. -/
@[li_hint_resolve 0 (Resolved) : core] theorem resolved_core : Resolved := ⟨True.intro⟩

example : True := by
  run_tac do
    checkSearch "RefinedC.Search.Tests.RegistrationShapes.F3Resolve." (mkConst ``Resolved)
      #["1: looking for Resolved without backtracking", "1: no match for Resolved, 0 possibilities"] (solved := false)
  trivial

/-! The consumer's own refusal: the same term added to the registry for `typeclass_instances`
past the attribute — the entry injected directly — is refused by `externEntries` on its kind as class 2 at the
search, naming the entry, never dispatched as a tactic. -/
run_cmd Lean.Elab.Command.liftTermElabM do
  let pattern ← abstractMVars (mkConst ``Resolved)
  modifyEnv (liHintExternExt.addEntry · { decl := ``resolved_core, cost := 0, db := `typeclass_instances, pattern, kind := .resolve })
example : True := by
  run_tac do
    match ← tryCatch (do discard <| searchFirst `typeclass_instances (mkConst ``Resolved); pure (none : Option Exception))
        (fun e => pure (some e)) with
    | none => throwError "the injected term hint must be refused, not dispatched"
    | some e =>
      unless liIsUnsupported e do throwError "the refusal must be class 2 (unsupported capability); got: {e.toMessageData}"
      let msg ← e.toMessageData.toString
      unless (msg.splitOn "resolved_core").length > 1 && (msg.splitOn "li_hint_resolve").length > 1 do
        throwError "the refusal must name the entry and its kind; got: {msg}"
  trivial
end F3Resolve

end RefinedC.Search.Tests.RegistrationShapes
