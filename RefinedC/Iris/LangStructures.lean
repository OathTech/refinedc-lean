import RefinedC.Iris.Language
import Iris.Algebra.OFE

/-!
FOLLOWED: RefinedC 2e89846b, caesium/lang.v:714–742 (BSD).
The candidate uses classes instead of canonical language structures, and
DiscreteO supplies the source Leibniz OFEs. The underlying relations and
counterparts remain the port's; no additional language is defined here.
-/

namespace RefinedC.Iris
open RefinedC.Caesium _root_.Iris Iris.ProgramLogic

abbrev c_lang_mixin := instLanguage
abbrev c_ectxi_lang : EctxItemLanguage runtime_expr lang_ectx state Empty val := instLanguage
abbrev c_ectx_lang : EctxLanguage runtime_expr (List lang_ectx) state Empty val := inferInstance
abbrev c_lang : Language runtime_expr state Empty val := inferInstance

abbrev mbyteO := DiscreteO mbyte
abbrev functionO := DiscreteO function
abbrev locO := DiscreteO loc
abbrev alloc_idO := DiscreteO alloc_id
abbrev layoutO := DiscreteO layout
abbrev valO := DiscreteO val
abbrev exprO := DiscreteO expr
abbrev allocationO := DiscreteO allocation

end RefinedC.Iris
