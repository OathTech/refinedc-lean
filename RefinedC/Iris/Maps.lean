import RefinedC.Caesium.lang
import Iris.Std.HeapInstances

/-! FOLLOWED: RefinedC 2e89846b, theories/caesium/ghost_state.v:19–29.
The port's finite-map counterparts are retained. Iris's existing ExtTreeMap
instances supply their laws; the lookup equation checks the notation boundary. -/

namespace RefinedC.Iris
open RefinedC.Caesium

example : Iris.Std.LawfulFiniteMap (gmap addr) addr := inferInstance
example : Iris.Std.LawfulFiniteMap (gmap alloc_id) alloc_id := inferInstance
example : Iris.Std.LawfulFiniteMap (gmap label) label := inferInstance

theorem map_lookup_agrees {V : Type} (m : gmap addr V) (a : addr) :
    Iris.Std.PartialMap.get? m a = RefinedC.Caesium.Lookup.lookup a m := rfl

end RefinedC.Iris
