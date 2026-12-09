import RefinedC
namespace feature_suite.src.extensions.renamed_support.renamed_support_support
def marked (n : Int) : Prop := n + 0 = n
theorem mark_any (n : Int) : marked n := by simp [marked]
end feature_suite.src.extensions.renamed_support.renamed_support_support
