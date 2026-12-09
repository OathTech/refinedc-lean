import RefinedC.Typing
import RefinedC.Caesium.builtins_specs

/-!
# The specifications of the compiler builtins

RefinedC's header `refinedc_builtins_specs.h` (`RefinedC/include`) declares the builtins it supports with their
annotations, and every C source includes it, so upstream's `refinedc` prints `type_of___builtin_ffsll` into every
`generated_spec.v`. Here the specification is declared once: the Lean printer prints none for a declaration of that
header (`frontend/LEAN-PRINTER.md`, L-builtin-spec), and the header's `//@rc::import BuiltinsSpecs from
refinedc.typing` brings this module to every spec and proof module. The definition below is what the printer printed
for the header's annotations.

The definition is in a namespace of its own. A spec module names it in full, in the check that the source's
annotations for the builtin denote it; a proof module opens that one name (`open RefinedC.Typing.BuiltinsSpecs
(type_of_…)`) when the check was printed. So a source that includes the library's header gets this specification
only through that checked equality. A source that deliberately imports this module under another root
(`//@rc::import BuiltinsSpecs from RefinedC.Typing` opens the namespace), or supplies a `type_of_…` in a side file,
uses a contract its C annotations do not state, and the checker's report does not list it as assumed.
-/

namespace RefinedC.Typing.BuiltinsSpecs
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI

variable {GF : BundledGFunctors} [TypeG GF]

-- the name is upstream's (`type_of_` and the C identifier `__builtin_ffsll`), which the generated proofs use; it
-- carries `__`, so iris-lean's style name check is off for this declaration only
set_option linter.iris.style.nameCheck false in
/-- `refinedc_builtins_specs.h`: `__builtin_ffsll` returns one plus the index of the least significant 1-bit of `x`
(`rc::parameters("x : Int")`, `rc::args("x @ int<u64>")`, `rc::returns("{Z_least_significant_one x + 1} @ int<i32>")`). -/
def type_of___builtin_ffsll : Int → FnParams GF :=
  fn(∀ x : Int; (x @@ (int (u64))); True)
    → ∃ () : Unit, ((Z_least_significant_one x + 1) @@ (int (i32))); True

end RefinedC.Typing.BuiltinsSpecs
