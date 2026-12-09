import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.tutorial.t02_evars.generated_code
import RefinedCExamples.tutorial.t02_evars.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.tutorial.t02_evars.generated_code RefinedCExamples.tutorial.t02_evars.generated_spec
namespace RefinedCExamples.tutorial.t02_evars.generated_proof_evar_create_return_int

/- Generated from [tutorial/t02_evars.c]. -/
section proof_evar_create_return_int
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [evar_create_return_int]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_evar_create_return_int  :
    ⊢ typed_function (GF := GF) impl_evar_create_return_int (type_of_evar_create_return_int ) := by
    start_function "evar_create_return_int" ([])
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "evar_create_return_int" ["#0"]
end proof_evar_create_return_int
end RefinedCExamples.tutorial.t02_evars.generated_proof_evar_create_return_int
