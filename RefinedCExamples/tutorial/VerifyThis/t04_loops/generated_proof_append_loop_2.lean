import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.tutorial.VerifyThis.t04_loops.generated_code
import RefinedCExamples.tutorial.VerifyThis.t04_loops.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
import RefinedC.LeanSupport.List
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.tutorial.VerifyThis.t04_loops.generated_code RefinedCExamples.tutorial.VerifyThis.t04_loops.generated_spec
open RefinedC.LeanSupport.List
namespace RefinedCExamples.tutorial.VerifyThis.t04_loops.generated_proof_append_loop_2

/- Generated from [tutorial/VerifyThis/t04_loops.c]. -/
section proof_append_loop_2
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [append_loop_2]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_append_loop_2  :
    ⊢ typed_function (GF := GF) impl_append_loop_2 (type_of_append_loop_2 ) := by
    start_function "append_loop_2" ([[p xs] ys]) => arg_l arg_k local_end
    prepare_parameters (p xs ys)
    split_blocks ((
      <[ "#1" := iprop(
        ∃ pl : loc,
        ∃ xs_suffix : List Int,
        arg_k ◁ₗ (ys @@ (list_t)) ∗
        local_end ◁ₗ (pl @@ (&own (xs_suffix @@ (list_t)))) ∗
        arg_l ◁ₗ (p @@ (&own (wand (pl ◁ₗ (xs_suffix ++ ys) @@ list_t) ((xs ++ ys) @@ (list_t)))))
    )]> 
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "append_loop_2" ["#0", "#1"]
end proof_append_loop_2
end RefinedCExamples.tutorial.VerifyThis.t04_loops.generated_proof_append_loop_2
