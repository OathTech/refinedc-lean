import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.tutorial.t03_list.generated_code
import RefinedCExamples.tutorial.t03_list.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
import RefinedC.LeanSupport.List
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.tutorial.t03_list.generated_code RefinedCExamples.tutorial.t03_list.generated_spec
open RefinedC.LeanSupport.List
namespace RefinedCExamples.tutorial.t03_list.generated_proof_is_empty

/- Generated from [tutorial/t03_list.c]. -/
section proof_is_empty
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [is_empty]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_is_empty  :
    ⊢ typed_function (GF := GF) impl_is_empty (type_of_is_empty ) := by
    start_function "is_empty" ([p l]) => arg_l
    prepare_parameters (p l)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "is_empty" ["#0"]
end proof_is_empty
end RefinedCExamples.tutorial.t03_list.generated_proof_is_empty
