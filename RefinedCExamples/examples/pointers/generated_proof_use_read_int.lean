import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.examples.pointers.generated_code
import RefinedCExamples.examples.pointers.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.examples.pointers.generated_code RefinedCExamples.examples.pointers.generated_spec
namespace RefinedCExamples.examples.pointers.generated_proof_use_read_int

/- Generated from [examples/pointers.c]. -/
section proof_use_read_int
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [use_read_int]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_use_read_int (global_read_int : loc)  :
    ⊢ global_read_int ◁ᵥ global_read_int @@ function_ptr type_of_read_int -∗
    typed_function (GF := GF) (impl_use_read_int global_read_int) (type_of_use_read_int ) := by
    start_function "use_read_int" ([]) => local_local local_read
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "use_read_int" ["#0"]
end proof_use_read_int
end RefinedCExamples.examples.pointers.generated_proof_use_read_int
