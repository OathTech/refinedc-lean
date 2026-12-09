import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.examples.binary_search.generated_code
import RefinedCExamples.examples.binary_search.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
import RefinedC.Typing.Malloc
import RefinedCExamples.examples.binary_search.binary_search_extra
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.examples.binary_search.generated_code RefinedCExamples.examples.binary_search.generated_spec
open RefinedCExamples.examples.binary_search.binary_search_extra
namespace RefinedCExamples.examples.binary_search.generated_proof_compare_int

/- Generated from [examples/binary_search.c]. -/
section proof_compare_int
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [MallocG GF]

  /- Typing proof for [compare_int]. -/
  rc_omit_unused [GlobalG GF] [MallocG GF] in
  theorem type_compare_int  :
    ⊢ typed_function (GF := GF) impl_compare_int (type_of_compare_int ) := by
    start_function "compare_int" ([[[x y] px] py]) => arg_x arg_y local_xi local_yi
    prepare_parameters (x y px py)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "compare_int" ["#0"]
end proof_compare_int
end RefinedCExamples.examples.binary_search.generated_proof_compare_int
