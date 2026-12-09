import RefinedC
namespace feature_suite.src.extensions.missing_second_rule.missing_second_rule_support
open RefinedC.Lithium
def marked (n : Int) : Prop := n + 0 = n
@[li_instance] instance simplify_marked (n : Int) : SimplBoth (marked n) True :=
  fun _ => ⟨⟨fun _ => True.intro, fun _ => by simp [marked]⟩⟩
end feature_suite.src.extensions.missing_second_rule.missing_second_rule_support
