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
namespace RefinedCExamples.examples.pointers.generated_proof_no_alias

/- Generated from [examples/pointers.c]. -/
section proof_no_alias
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [no_alias]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_no_alias  :
    ⊢ typed_function (GF := GF) impl_no_alias (type_of_no_alias ) := by
    start_function "no_alias" ([p q]) => arg_a arg_b local_old_b
    prepare_parameters (p q)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "no_alias" ["#0"]
end proof_no_alias
end RefinedCExamples.examples.pointers.generated_proof_no_alias
