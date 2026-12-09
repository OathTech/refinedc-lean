import RefinedC.Search.Search

/-!
# The registration: the engine registers itself into the port's two extension points.

Importing this module registers the realisation for the process (the hooks' caveat: an `initialize` is inert in the
module that declares it and runs in every importer). The port never imports it.
-/

namespace RefinedC.Search

initialize RefinedC.Lithium.li_search_first_ref.set searchFirst
initialize RefinedC.Lithium.li_search_enum_ref.set searchEnum

end RefinedC.Search
