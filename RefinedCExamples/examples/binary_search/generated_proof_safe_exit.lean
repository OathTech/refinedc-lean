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
namespace RefinedCExamples.examples.binary_search.generated_proof_safe_exit

/- Generated from [examples/binary_search.c]. -/
section proof_safe_exit
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [MallocG GF]

  /- Typing proof for [safe_exit]. -/
  rc_omit_unused [GlobalG GF] [MallocG GF] in
  theorem type_safe_exit  :
    ⊢ typed_function (GF := GF) impl_safe_exit (type_of_safe_exit ) := by
    start_function "safe_exit" ([])
    split_blocks ((
      <[ "#1" := iprop(True
    )]> 
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "safe_exit" ["#0", "#1"]
end proof_safe_exit
end RefinedCExamples.examples.binary_search.generated_proof_safe_exit
