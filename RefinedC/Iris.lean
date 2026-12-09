import RefinedC.Iris.Language
import RefinedC.Iris.ByteLookup
import RefinedC.Iris.ScalarInit
import RefinedC.Iris.Readout
import RefinedC.Iris.AllocFacts
import RefinedC.Iris.BoundsFacts
import RefinedC.Iris.HeapFacts
import RefinedC.Iris.HeapFree
import RefinedC.Iris.AliveFacts
import RefinedC.Iris.HeapReadWrite
import RefinedC.Iris.LiftingCore
import RefinedC.Iris.CallLifting
import RefinedC.Iris.OpLifting
import RefinedC.Iris.HeapLifting
import RefinedC.Iris.StmtRules
import RefinedC.Iris.ControlLifting
import RefinedC.Iris.ExprBind
import RefinedC.Iris.ConditionalLifting
import RefinedC.Iris.CastLifting
import RefinedC.Iris.PointerLifting
import RefinedC.Iris.Atomic
import RefinedC.Iris.LangStructures
import RefinedC.Iris.CASLifting
import RefinedC.Iris.ArithmeticLifting
import RefinedC.Iris.PointerCompare
import RefinedC.Iris.SwitchCases
import RefinedC.Iris.RegionsInit
import RefinedC.Iris.tactics

/-!
# RefinedC.Iris: the program logic over Caesium

The layer between the Caesium semantics (`RefinedC.Caesium`) and the type system (`RefinedC.Typing`), on iris-lean:
the language instance, the ghost state and the heap resources (`heap_mapsto`, `loc_in_bounds`, `freeable`), the
weakest-precondition rules for expressions and statements, and the reflected syntax that the automation works on
(`W.expr` and `W.stmt`, `tactics.lean`).

The core types and judgements of the type system are declared here, in the namespace `RefinedC.Iris`, and not in
`RefinedC.Typing`: the type record `RefinedType` with `RType`, `with_refinement` and `TypeG` (`Type.lean`), the
integer type `int` (`IntType.lean`), `uninit` (`ByteType.lean`), the judgements `typed_stmt`, `typed_val_expr` and
`typed_value` (`Typing.lean`), and the notations `x @@ r`, `v ◁ᵥ ty`, `l ◁ₗ ty` and `l ◁ₗ{β} ty`. `RefinedC.Typing`
defines the other types and all the typing rules over them. A specification or a proof therefore needs
`RefinedC.Caesium`, `RefinedC.Iris` and `RefinedC.Typing` open together.

Opening the namespace brings in these declarations and notations (`open scoped RefinedC.Iris` for the notations
alone). Start reading at `Type.lean` and `Typing.lean`. `README.md` describes the rest of the layer and
`CORRESPONDENCE.md` relates each declaration to upstream's `theories/caesium` and `theories/typing`.
-/
