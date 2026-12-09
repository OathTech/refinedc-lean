import RefinedC
import feature_suite.src.extensions.manual.generated_code
import feature_suite.src.extensions.manual.generated_spec
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing Iris Iris.BI
open feature_suite.src.extensions.manual.generated_code feature_suite.src.extensions.manual.generated_spec
-- The manual-proof annotation names this module and the theorem; the theorem is declared in the module's namespace.
namespace feature_suite.src.extensions.manual.manual_body

theorem feature_manual_body {GF : BundledGFunctors} [TypeG GF] :
    ⊢ typed_function (GF := GF) impl_manual type_of_manual := by
  start_function "manual" ([])
  split_blocks (∅ : gmap label (IProp GF)) ([] : List Prop)
  repeat liRStep

end feature_suite.src.extensions.manual.manual_body
