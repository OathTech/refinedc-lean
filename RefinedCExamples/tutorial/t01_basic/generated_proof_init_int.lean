import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.tutorial.t01_basic.generated_code
import RefinedCExamples.tutorial.t01_basic.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.tutorial.t01_basic.generated_code RefinedCExamples.tutorial.t01_basic.generated_spec
namespace RefinedCExamples.tutorial.t01_basic.generated_proof_init_int

/- Generated from [tutorial/t01_basic.c]. -/
section proof_init_int
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [init_int]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_init_int  :
    ⊢ typed_function (GF := GF) impl_init_int (type_of_init_int ) := by
    start_function "init_int" (p) => arg_out
    prepare_parameters (p)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "init_int" ["#0"]
end proof_init_int
end RefinedCExamples.tutorial.t01_basic.generated_proof_init_int
