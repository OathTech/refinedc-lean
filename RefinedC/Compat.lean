import RefinedC.Typing
import RefinedC.Search
import RefinedC.Tactics

/-!
# RefinedC for Lean: the port without its extensions

This is an independent Lean port of RefinedC (https://gitlab.mpi-sws.org/iris/refinedc); the RefinedC authors did not
write it and have not reviewed or endorsed it. `import RefinedC.Compat` is the port without its extensions. The Caesium
machine differs from upstream's in two rules in both roots (A1: signed `%` needs a representable quotient; B1: `>>` of
a negative operand is an arithmetic shift; `RefinedC/Caesium/CORRESPONDENCE.md`), and the search and the tactics are
Lean reimplementations of what upstream takes from Coq and std++. A project with `compat = true` imports
this at the head of every generated specification module. It brings in the type system (`RefinedC.Typing`, and with
it Lithium and the Iris program logic), the proof search (`RefinedC.Search`) and the Lean counterparts of the Coq
tactics that upstream's proof scripts call (`RefinedC.Tactics`). The search and the tactics register themselves into
Lithium's extension points when they are imported (`RefinedC/Search/Register.lean`,
`RefinedC/Tactics/Register.lean`). A project can supply further hints and side lemmas through `rc::import`.

The extensions, which have no upstream counterpart, are not imported here: the root module `RefinedC` adds them. A
source of a compat project can still ask for one by name
(`//@rc::import GroundBounds from RefinedC.LeanSupport (for proofs only)`, likewise `List`, `PointerComparison`,
`BytewiseAlive`, `BoolArith` and `ArithShift`; `RefinedC.Lithium.Multiset` for the multiset library). `docs/SETUP.md` lists them.
Such a module takes effect in every module that imports it, directly or through another import: its registrations
are made when it is loaded. A proof elaborated with one loaded is proved with Lean support, not as upstream proves
it.

Importing the library changes no syntax. Its notations (`!!`, `@@`, `&own`, …) and tactic words (`done`, `liRStep`, …)
are `scoped` in the namespace of their layer, and each layer's declarations are in that namespace:
`open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing` brings them in, as the generated modules do
(`open scoped` for the syntax alone). The commands and attributes that carry the library's own names (`li_*`,
`rc_*`, `hint_*`, `simpl_never`, `upstream_registration`, …) are global.

A single layer can be imported on its own, for instance `RefinedC.Caesium` for the language and its semantics.
The adequacy theorem (`RefinedC.Adequacy`) is not imported here: proofs do not need it.
-/
