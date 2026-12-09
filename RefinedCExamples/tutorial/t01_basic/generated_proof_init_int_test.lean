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
namespace RefinedCExamples.tutorial.t01_basic.generated_proof_init_int_test

/- Generated from [tutorial/t01_basic.c]. -/
section proof_init_int_test
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [init_int_test]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_init_int_test (global_init_int : loc)  :
    ⊢ global_init_int ◁ᵥ global_init_int @@ function_ptr type_of_init_int -∗
    typed_function (GF := GF) (impl_init_int_test global_init_int) (type_of_init_int_test ) := by
    start_function "init_int_test" (p) => arg_out local_i
    prepare_parameters (p)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "init_int_test" ["#0"]
end proof_init_int_test
end RefinedCExamples.tutorial.t01_basic.generated_proof_init_int_test
