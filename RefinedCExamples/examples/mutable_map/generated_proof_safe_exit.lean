import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.examples.mutable_map.generated_code
import RefinedCExamples.examples.mutable_map.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
import RefinedC.Typing.Malloc
import RefinedCExamples.examples.mutable_map.mutable_map_extra
import RefinedCExamples.examples.mutable_map.mutable_map_addition
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.examples.mutable_map.generated_code RefinedCExamples.examples.mutable_map.generated_spec
open RefinedCExamples.examples.mutable_map.mutable_map_extra RefinedCExamples.examples.mutable_map.mutable_map_addition
namespace RefinedCExamples.examples.mutable_map.generated_proof_safe_exit

/- Generated from [examples/mutable_map.c]. -/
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
end RefinedCExamples.examples.mutable_map.generated_proof_safe_exit
