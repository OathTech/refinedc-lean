import Lean.Meta.Instances

/-!
Lean-specific registration for instances intended as Lithium rules.

`@[li_instance] instance ...` retains the ordinary Lean instance and opts its
Lithium application into the hint database's matching rules. Unmarked instances
use Lean's instance index and transparency, within Lithium's existing search.
This common dependency of RefinedC.Iris and RefinedC.Lithium imports neither logic
nor a search engine. The marker supports local/scoped attributes and erasure.
-/

namespace RefinedC.Lithium
open Lean

initialize liInstanceExt : SimpleScopedEnvExtension Name NameSet ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun s n => s.insert n
    exportEntry? := fun _ n =>
      if isPrivateName n then ⟨none, none, some n⟩ else .uniform (some n)
  }

/-- Opt-in to Lithium's database matching; never activates a disabled Lean instance. -/
def isLiInstance (env : Environment) (n : Name) : Bool :=
  (liInstanceExt.getState env).contains n

initialize
  registerBuiltinAttribute {
    name := `li_instance
    descr := "use Lithium's hint-database matching for this Lean instance"
    applicationTime := .afterCompilation
    add := fun n stx kind => do
      Attribute.Builtin.ensureNoArgs stx
      unless ← Meta.isInstance n do
        throwError "[li_instance] requires an active [instance] registration for `{n}`"
      liInstanceExt.add n kind
    erase := fun n => do
      unless isLiInstance (← getEnv) n do
        throwError "`{n}` does not have [li_instance]"
      modifyEnv fun env => liInstanceExt.modifyState env (·.erase n)
  }

end RefinedC.Lithium
