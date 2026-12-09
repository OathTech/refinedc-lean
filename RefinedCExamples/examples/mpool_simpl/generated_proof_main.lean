import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.examples.mpool_simpl.generated_code
import RefinedCExamples.examples.mpool_simpl.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.examples.mpool_simpl.generated_code RefinedCExamples.examples.mpool_simpl.generated_spec
namespace RefinedCExamples.examples.mpool_simpl.generated_proof_main

/- Generated from [examples/mpool_simpl.c]. -/
section proof_main
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [main]. -/
  theorem type_main (global_e1 global_e2 global_mpool_get global_mpool_init global_mpool_put : loc)  :
    GlobalG.global_locs (GF := GF) !! "e1" = some global_e1 →
    GlobalG.global_locs (GF := GF) !! "e2" = some global_e2 →
    ⊢ global_mpool_get ◁ᵥ global_mpool_get @@ function_ptr type_of_mpool_get -∗
    global_mpool_init ◁ᵥ global_mpool_init @@ function_ptr type_of_mpool_init -∗
    global_mpool_put ◁ᵥ global_mpool_put @@ function_ptr type_of_mpool_put -∗
    typed_function (GF := GF) (impl_main global_e1 global_e2 global_mpool_get global_mpool_init global_mpool_put) (type_of_main ) := by
    start_function "main" ([]) => local_p1 local_p2 local_p
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "main" ["#0"]
end proof_main
end RefinedCExamples.examples.mpool_simpl.generated_proof_main
