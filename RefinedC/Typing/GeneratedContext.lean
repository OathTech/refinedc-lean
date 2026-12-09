import Lean.Elab.BuiltinCommand

/-! Context selection for generated RefinedC theorems. -/

namespace RefinedC.Typing.GeneratedContext

open Lean Meta Elab Command

/-- Apply the generator's proposed omissions only to instances absent from the
    elaborated theorem statement. The proof itself is elaborated once by Lean. -/
syntax "rc_omit_unused " (Parser.Term.instBinder)+ " in " ppLine
  "theorem " declId bracketedBinder* " : " term declVal : command

elab_rules : command
  | `(rc_omit_unused $insts* in theorem $id:declId $binders* : $ty $val:declVal) => do
    let required ← withoutModifyingEnv <| runTermElabM fun _ => Term.withoutErrToSorry do
      Term.elabBinders binders fun xs => do
        let type ← Term.elabType ty
        Term.synthesizeSyntheticMVarsNoPostponing
        let header ← instantiateMVars (← mkForallFVars xs type)
        let (_, vars) ← header.collectFVars.run {}
        let used ← vars.addDependencies
        return (← read).sectionFVars.toList.filterMap fun (uid, var) =>
          if used.fvarSet.contains var.fvarId! then some uid else none
    let outerOmits := (← getScope).omittedVars
    withScope (fun scope => scope) do
      elabCommand (← `(omit $insts*))
      let omitVar (uid : Name) := outerOmits.contains uid || !required.contains uid
      modifyScope fun sc => { sc with omittedVars := sc.omittedVars.filter omitVar }
      elabCommand (← `(theorem $id:declId $binders* : $ty $val:declVal))

end RefinedC.Typing.GeneratedContext
