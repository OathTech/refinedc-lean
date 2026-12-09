import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.examples.wrapping_add.generated_code
import RefinedCExamples.examples.wrapping_add.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
import RefinedCExamples.examples.wrapping_add.wrapping_rules
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.examples.wrapping_add.generated_code RefinedCExamples.examples.wrapping_add.generated_spec
open RefinedCExamples.examples.wrapping_add.wrapping_rules
namespace RefinedCExamples.examples.wrapping_add.generated_proof_wrapping_add

/- Generated from [examples/wrapping_add.c]. -/
section proof_wrapping_add
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [wrapping_add]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_wrapping_add  :
    ⊢ typed_function (GF := GF) impl_wrapping_add (type_of_wrapping_add ) := by
    start_function "wrapping_add" ([[a b] c]) => arg_a arg_b arg_c
    prepare_parameters (a b c)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "wrapping_add" ["#0"]
end proof_wrapping_add
end RefinedCExamples.examples.wrapping_add.generated_proof_wrapping_add
