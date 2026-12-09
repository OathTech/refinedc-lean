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
namespace RefinedCExamples.examples.mutable_map.generated_proof_compute_min_count

/- Generated from [examples/mutable_map.c]. -/
section proof_compute_min_count
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [MallocG GF]

  /- Typing proof for [compute_min_count]. -/
  rc_omit_unused [GlobalG GF] [MallocG GF] in
  theorem type_compute_min_count  :
    ⊢ typed_function (GF := GF) impl_compute_min_count (type_of_compute_min_count ) := by
    start_function "compute_min_count" (n) => arg_len
    prepare_parameters (n)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "compute_min_count" ["#0"]
end proof_compute_min_count
end RefinedCExamples.examples.mutable_map.generated_proof_compute_min_count
