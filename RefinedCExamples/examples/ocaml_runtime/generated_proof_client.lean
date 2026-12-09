import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.examples.ocaml_runtime.generated_code
import RefinedCExamples.examples.ocaml_runtime.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.examples.ocaml_runtime.generated_code RefinedCExamples.examples.ocaml_runtime.generated_spec
namespace RefinedCExamples.examples.ocaml_runtime.generated_proof_client

/- Generated from [examples/ocaml_runtime.c]. -/
section proof_client
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [client]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_client  :
    ⊢ typed_function (GF := GF) impl_client (type_of_client ) := by
    start_function "client" ([]) => local_small_int local_large_int local_large_int_ptr local_v2 local_v1
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "client" ["#0"] [
      (liAllGoals (liTry (unfold_aligned_to; liRw [show (1 : Int) = Z.ones 1 from rfl, Z.land_ones _ 1 (by liOmega)]; liApply Int.emod_eq_zero_of_dvd; liRefine Int.dvd_trans ?_ ‹_›; solve_goal))),
    ]
end proof_client
end RefinedCExamples.examples.ocaml_runtime.generated_proof_client
