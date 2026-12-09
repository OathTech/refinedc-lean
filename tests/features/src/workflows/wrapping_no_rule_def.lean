import RefinedC.Caesium.notation
import RefinedC.Caesium.LeanSupport.LithiumInstances
/- Adapted from the existing Lean port of RefinedC examples/wrapping_add (BSD).
   Only module paths change for this isolated consumer. -/
open RefinedC.Caesium
-- L-namespace: a side file declares in the namespace of its module path, as the printed modules do
namespace feature_suite.src.workflows.wrapping_no_rule.wrapping_no_rule_def

def WrappingAdd (it1 it2 : int_type) (es : List expr) : expr :=
  match es with
  | [e1, e2] => e1 +{IntOp it1, IntOp it2} e2
  | _ => Val VOID

@[li_instance] instance (priority := 1001 - 0) WrappingAdd_wf (it1 it2 : int_type) : MacroWfSubst (WrappingAdd it1 it2) where
  macro_wf_subst x v es := by
    match es with
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ => simp [WrappingAdd, subst]
end feature_suite.src.workflows.wrapping_no_rule.wrapping_no_rule_def
