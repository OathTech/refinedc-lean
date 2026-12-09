import RefinedC
import feature_suite.src.extensions.manual_namespaced.generated_code
import feature_suite.src.extensions.manual_namespaced.generated_spec
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing Iris Iris.BI
open feature_suite.src.extensions.manual_namespaced.generated_code
open feature_suite.src.extensions.manual_namespaced.generated_spec

namespace feature_suite.src.extensions.manual_namespaced.manual_namespaced_body

-- The same short theorem name as manual_body, scoped to this module.
theorem feature_manual_body {GF : BundledGFunctors} [TypeG GF] :
    ⊢ typed_function (GF := GF) impl_manual_namespaced type_of_manual_namespaced := by
  start_function "manual_namespaced" ([])
  split_blocks (∅ : gmap label (IProp GF)) ([] : List Prop)
  repeat liRStep

end feature_suite.src.extensions.manual_namespaced.manual_namespaced_body
