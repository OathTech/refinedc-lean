import RefinedC
namespace feature_suite.src.extensions.composed_rules.composed_rules_second
open RefinedC.Lithium
def other (n : Int) : Prop := n - n = 0
@[li_instance] instance simplify_other (n : Int) : SimplBoth (other n) True :=
  fun _ => ⟨⟨fun _ => True.intro, fun _ => by simp [other]⟩⟩
end feature_suite.src.extensions.composed_rules.composed_rules_second
