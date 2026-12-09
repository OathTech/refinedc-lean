import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.examples.tests.generated_code
import RefinedCExamples.examples.tests.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.examples.tests.generated_code RefinedCExamples.examples.tests.generated_spec
namespace RefinedCExamples.examples.tests.generated_proof_inline_global2

/- Generated from [examples/tests.c]. -/
section proof_inline_global2
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [inline_global2]. -/
  theorem type_inline_global2 (global_global global_inline_global1 : loc)  :
    GlobalG.global_locs (GF := GF) !! "global" = some global_global →
    (GlobalG.global_initialized_types (GF := GF))["global"]? = some (GlobalType.mk (Unit) (fun () => (((1) @@ (int (i32))) : RefinedType GF))) →
    ⊢ global_inline_global1 ◁ᵥ global_inline_global1 @@ inline_function_ptr (impl_inline_global1 global_global) -∗
    typed_function (GF := GF) (impl_inline_global2 global_inline_global1) (type_of_inline_global2 ) := by
    start_function "inline_global2" ([])
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "inline_global2" ["#0"]
end proof_inline_global2
end RefinedCExamples.examples.tests.generated_proof_inline_global2
