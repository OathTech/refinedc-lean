import RefinedC.Iris
import RefinedC.Lithium
import RefinedC.Typing.Base
import RefinedC.Typing.Axioms
import RefinedC.Typing.Annotations
import RefinedC.Typing.typing.programs
import RefinedC.Typing.typing.type
import RefinedC.Typing.typing.boolean
import RefinedC.Typing.typing.int
import RefinedC.Typing.IntPtr
import RefinedC.Typing.typing.function
import RefinedC.Typing.typing.bytes
import RefinedC.Typing.typing.own
import RefinedC.Typing.typing.struct
import RefinedC.Typing.typing.optional
import RefinedC.Typing.Singleton
import RefinedC.Typing.Fixpoint
import RefinedC.Typing.typing.automation
import RefinedC.Typing.Padded
import RefinedC.Typing.Exist
import RefinedC.Typing.Immovable
import RefinedC.Typing.Constrained
import RefinedC.Typing.Union
import RefinedC.Typing.typing.array
import RefinedC.Typing.Wand
import RefinedC.Typing.Globals
import RefinedC.Typing.Tyfold
import RefinedC.Typing.AtomicBool
import RefinedC.Typing.Locked
import RefinedC.Typing.TaggedPtr
import RefinedC.Typing.Bitfield
import RefinedC.Typing.typing.adequacy
import RefinedC.Typing.Malloc
import RefinedC.Typing.NaiveSimpl
import RefinedC.Typing.Opacity
import RefinedC.Typing.UpstreamOrder

/-!
# RefinedC.Typing: the type system and its rules

The port of upstream RefinedC's `theories/typing`: the types (Booleans, pointers and ownership, structs, arrays,
optionals, function pointers, unions, locks, …), the typing judgements for operations, places and calls, the typing
rules with their proofs, and the tactics that generated proof scripts call (`start_function`, `split_blocks`,
`liRStep`, the `print_*_goal` family; `Automation.lean` and the modules beside it).

The core types and judgements are not declared in this namespace but in `RefinedC.Iris`: `RefinedType`, `RType`,
`with_refinement`, `TypeG`, `int`, `uninit`, `typed_value`, `typed_val_expr`, `typed_stmt`, and the notations `@@`,
`◁ᵥ` and `◁ₗ`. This layer adds the rest: `ty_of_rty`, `boolean`, `&own`, `struct`, `optional`, `constrained`,
`tyexists`, `function_ptr`, `FnParams`, `typed_function`, `typed_bin_op`, `GlobalG` and the rules. A specification or
a proof therefore needs `RefinedC.Caesium`, `RefinedC.Iris` and `RefinedC.Typing` open together, as generated
modules have them. Opening this namespace brings in the declarations above and the scoped tactic words and notations
of the typing layer.

The order of the imports above is upstream's. First what upstream's `typing/base.v` stands for (the Iris instance and
Lithium, then this layer's own base, axioms and annotation payloads); then the modules that upstream's `typing.v`
exports, in its order (`programs type boolean int intptr function bytes own struct optional singleton fixpoint
automation padded exist immovable constrained union array wand globals tyfold atomic_bool locked tagged_ptr
bitfield`); then `adequacy.v`, `malloc.v` and `naive_simpl.v`, which `typing.v` does not export; then two generated
modules, the opacity table and the registration order. An upstream file that is one module here is listed as that
module, and one that is split over several modules is listed through `RefinedC.Typing.typing.<file>`, which forwards
to its parts. The order matters: Lean processes imports depth first in the listed order, and the search breaks ties
between rules of equal cost by the order in which their modules are reached, which this list makes the order of
upstream's files. `scripts/reports/opaque-set.py` reads the list of imports of this file, so a change to it is a
change to that script's input.

Start reading at `README.md`; `FunctionTyping.lean` (`typed_function`) and `ProgramJudgements.lean` (the judgements)
are short. `CORRESPONDENCE.md` classifies every item of upstream's typing modules.
-/
