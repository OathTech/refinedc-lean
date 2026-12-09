import RefinedC.Search.Register

/-! Library composition, explicit upstream matching, and scoped registration. -/

namespace RefinedC.Search.Tests.InstanceBoundary
open Lean Meta Elab Tactic RefinedC.Lithium

def Wrapped (α : Type) : Type := α
instance wrappedInhabited {α : Type} [Inhabited α] : Inhabited (Wrapped α) :=
  ⟨(default : α)⟩

-- An ordinary library wrapper must neither loop on Unit nor lose its own use.
set_option maxHeartbeats 5000 in
example : Inhabited Unit := by run_tac liTypeclassesEauto

set_option maxHeartbeats 5000 in
example : Inhabited (Wrapped (Wrapped Unit)) := by run_tac liTypeclassesEauto

-- Ordinary lookup recognizes class aliases, including dependency premises.
abbrev InhabitedAlias (α : Type) := Inhabited α

set_option maxHeartbeats 5000 in
example : InhabitedAlias Unit := by run_tac liTypeclassesEauto

set_option maxHeartbeats 5000 in
example : Std.LawfulEqOrd Int := by run_tac liTypeclassesEauto

class Pick (n : Nat) : Type where
  value : Nat

@[li_instance] instance upstreamPick : Pick 0 := ⟨10⟩
instance nativeSpecific : Pick 0 := ⟨20⟩
instance nativeGeneric (n : Nat) : Pick n := ⟨30⟩

-- Equal-cost rules keep upstream precedence, native specificity, and continuation
-- backtracking across the boundary. Declaring the generic rule last must not
-- move it ahead of Lean's specific entry.
example : True := by
  run_tac
    let seen ← IO.mkRef (#[] : Array Name)
    searchEnum `typeclass_instances (mkApp (mkConst ``Pick) (mkNatLit 0)) fun inst => do
      let name := (← instantiateMVars inst).getAppFn.constName!
      seen.modify (·.push name)
      unless name == ``nativeGeneric do liNoMatch "try the next witness"
    unless (← seen.get) == #[``upstreamPick, ``nativeSpecific, ``nativeGeneric] do
      throwError "unexpected mixed candidate order: {← seen.get}"
  trivial

-- The caller's upstream predicate must not leak into native selection or matching.
set_option maxHeartbeats 5000 in
example : Inhabited Unit := by
  run_tac
    let db ← getLiHintDb (m := TacticM) `typeclass_instances
    withCanUnfoldPred (fun _ ci => db.canUnfold ci) liTypeclassesEauto

class Rule (n : Nat) : Type where
  witness : Unit

def zero : Nat := 0
def one : Nat := 1

-- The explicit stdpp/Iris dependency adapter retains upstream definitional equality.
example : Iris.Std.TCEq zero 0 := by run_tac liTypeclassesEauto

instance zeroRule : Rule zero := ⟨()⟩
instance oneRule : Rule one := ⟨()⟩

private def expectRule (n : Nat) (found : Bool) : TacticM Unit := do
  let state ← saveState
  let result ← searchFirst `typeclass_instances (mkApp (mkConst ``Rule) (mkNatLit n))
  state.restore
  unless result.isSome == found do
    throwError "Rule {n}: found {result.isSome}, expected {found}"

-- Warm the empty upstream cache while both ordinary instances are active.
example : True := by
  run_tac expectRule 0 false
  trivial

section
attribute [local li_instance] zeroRule

-- A global rule needing upstream unfolding, with no local hypothesis to solve it.
example : Rule 0 := by run_tac liTypeclassesEauto

attribute [-li_instance] zeroRule
attribute [local li_instance] oneRule

-- Same marker count, different rules: the warmed net must change membership.
example : True := by
  run_tac expectRule 0 false
  trivial

example : Rule 1 := by run_tac liTypeclassesEauto
end

example : True := by
  run_tac
    expectRule 0 false
    expectRule 1 false
  trivial

class At (n : Nat) : Type where
  witness : Unit
instance atZero : At 0 := ⟨()⟩
abbrev aliasZero : Nat := 0
hint_opaque aliasZero : typeclass_instances

-- Ordinary selection bypasses the upstream net and obeys native reducibility.
example : At aliasZero := by run_tac liTypeclassesEauto

example : At aliasZero := by
  run_tac
    let db ← getLiHintDb (m := TacticM) `typeclass_instances
    withCanUnfoldPred (fun _ ci => db.canUnfold ci) liTypeclassesEauto

section
attribute [local li_instance] atZero
example : True := by
  run_tac
    let result ← searchFirst `typeclass_instances (mkApp (mkConst ``At) (mkConst ``aliasZero))
    unless result.isNone do throwError "marked rule escaped upstream opacity via native fallback"
  trivial
end

class ScopedRule : Type where
  witness : Unit

namespace Scoped
@[scoped li_instance] scoped instance scopedRule : ScopedRule := ⟨()⟩
end Scoped

private def expectScoped (found : Bool) : TacticM Unit := do
  let result ← searchFirst `typeclass_instances (mkConst ``ScopedRule)
  unless result.isSome == found do
    throwError "scoped rule: found {result.isSome}, expected {found}"

example : True := by
  run_tac expectScoped false
  trivial

section
open scoped Scoped
example : ScopedRule := by run_tac liTypeclassesEauto
attribute [-instance] Scoped.scopedRule
example : True := by
  run_tac expectScoped false
  trivial
end

example : True := by
  run_tac expectScoped false
  trivial

-- An ordinary late registration cannot change the explicit database's order
-- or make its instance/extern tie fail an upstream provenance check.
namespace NativeRegistration
open RefinedC.Search
li_engine_registrations_at_declaration

class Unrelated where
  value : Nat
@[instance_reducible] def delayed : Unrelated := ⟨0⟩

class Mixed where
  value : Nat
@[li_instance] instance (priority := 1001) upstream : Mixed := ⟨1⟩
@[li_hint_extern 0 (Mixed) : typeclass_instances, li_extern_single_success]
def external : TacticM Unit := do
  evalTactic (← `(tactic| exact (⟨2⟩ : Mixed)))

example : Mixed := by run_tac liTypeclassesEauto

attribute [instance] delayed

example : Mixed := by run_tac liTypeclassesEauto
end NativeRegistration

end RefinedC.Search.Tests.InstanceBoundary
