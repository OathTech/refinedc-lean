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
namespace RefinedCExamples.tutorial.t07_arrays.generated_proof_use_permute

/- Generated from [tutorial/t07_arrays.c]. -/
section proof_use_permute
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [use_permute]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_use_permute (global_permute : loc)  :
    ⊢ global_permute ◁ᵥ global_permute @@ function_ptr type_of_permute -∗
    typed_function (GF := GF) (impl_use_permute global_permute) (type_of_use_permute ) := by
    start_function "use_permute" ([[ar elts] n]) => arg_ar arg_n
    prepare_parameters (ar elts n)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "use_permute" ["#0"]
end proof_use_permute
end RefinedCExamples.tutorial.t07_arrays.generated_proof_use_permute
