import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.tutorial.t07_arrays.generated_code
import RefinedCExamples.tutorial.t07_arrays.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
import RefinedCExamples.tutorial.t07_arrays.t07_arrays_extra
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.tutorial.t07_arrays.generated_code RefinedCExamples.tutorial.t07_arrays.generated_spec
open RefinedCExamples.tutorial.t07_arrays.t07_arrays_extra
namespace RefinedCExamples.tutorial.t07_arrays.generated_proof_permute

/- Generated from [tutorial/t07_arrays.c]. -/
section proof_permute
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [permute]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_permute  :
    ⊢ typed_function (GF := GF) impl_permute (type_of_permute ) := by
    start_function "permute" ([[[[[ar elts] i] j] v1] v2]) => arg_ar arg_i arg_j local_k
    prepare_parameters (ar elts i j v1 v2)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "permute" ["#0"]
end proof_permute
end RefinedCExamples.tutorial.t07_arrays.generated_proof_permute
