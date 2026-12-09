import RefinedC
namespace feature_suite.src.workflows.witness_rule.witness_rule_support
open RefinedC.Lithium
@[li_instance] instance simplify_multiple (n : Int) : SimplBoth (20 = n * 5) (n = 4) :=
  fun _ => ⟨by change (20 = n * 5 ↔ n = 4); omega⟩
end feature_suite.src.workflows.witness_rule.witness_rule_support
