import RefinedC.Caesium.config.selected_config
import RefinedC.Caesium.config.default_config
import RefinedC.Caesium.config.no_align_config
import RefinedC.Caesium.config.config
import RefinedC.Caesium.base
import RefinedC.Caesium.byte
import RefinedC.Caesium.layout
import RefinedC.Caesium.int_type
import RefinedC.Caesium.loc
import RefinedC.Caesium.struct
import RefinedC.Caesium.val
import RefinedC.Caesium.heap
import RefinedC.Caesium.lang
import RefinedC.Caesium.notation
import RefinedC.Caesium.builtins_specs
import RefinedC.Caesium.bitfield
-- Not from upstream (the module documentation below): the context closure, the stepper and its soundness.
import RefinedC.Caesium.Context
import RefinedC.Caesium.Exec
import RefinedC.Caesium.ExecSound

/-!
# RefinedC.Caesium: the C semantics

The port of upstream RefinedC's Caesium (`theories/caesium`, at the upstream revision 2e89846b; BSD), the model of C
that the type system is proved sound for: integer types and layouts (`int_type.lean`, `layout.lean`), locations and
values (`loc.lean`, `val.lean`), the heap (`heap.lean`), the language and its step relations (`lang.lean`), and the
notation that generated code is written in (`notation.lean`). One upstream file is one module of the same name, and
this module imports them in the order of upstream's dependencies. `base.lean` holds the Lean counterparts of the Coq
library definitions that the files use (Coq's `Z` operations on `Int`, finite maps), `COUNTERPART-DICTIONARY.md`
lists them, and `CORRESPONDENCE.md` records the status of every upstream item. `config/` is the compile-time
configuration (`caesium_config`).

Three modules are not from upstream and transcribe no Coq file: `Context.lean` (steps under evaluation contexts, and
what it is to be stuck, without Iris), `Exec.lean` (an executable stepper) and `ExecSound.lean` (each step of the
stepper is a step of the relation). The integer operations of `base.lean` are checked against values computed by
Coq in the generated test module `RefinedCTest/Caesium/OperatorTable.lean`.

The semantics departs from upstream's in two places, both recorded in `CORRESPONDENCE.md`: the signed remainder, and
the arithmetic right shift of a negative operand, which is a configuration setting.

Opening the namespace brings in the language (`expr`, `stmt`, `function`, `state`, their constructors, the integer
types `i32`, `u64`, …) and the scoped notations of generated code (`use{ot} e`, `e1 +{ot1, ot2} e2`, `<[ k := v ]> m`,
`locinfo: l ; s`, …); `open scoped RefinedC.Caesium` brings in the notations alone. This layer can be imported on its
own. Start reading at `lang.lean`.
-/
