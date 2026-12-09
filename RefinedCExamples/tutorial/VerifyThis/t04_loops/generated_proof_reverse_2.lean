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
namespace RefinedCExamples.tutorial.VerifyThis.t04_loops.generated_proof_reverse_2

/- Generated from [tutorial/VerifyThis/t04_loops.c]. -/
section proof_reverse_2
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [reverse_2]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_reverse_2  :
    ⊢ typed_function (GF := GF) impl_reverse_2 (type_of_reverse_2 ) := by
    start_function "reverse_2" (xs) => arg_l local_reversed local_tmp
    prepare_parameters (xs)
    split_blocks ((
      <[ "#1" := iprop(
        ∃ l1 : List Int,
        ∃ l2 : List Int,
        local_tmp ◁ₗ uninit void* ∗
        local_reversed ◁ₗ (l1 @@ (list_t)) ∗
        arg_l ◁ₗ (l2 @@ (list_t)) ∗
        ⌜xs = l1.reverse ++ l2⌝
    )]> 
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "reverse_2" ["#0", "#1"]
end proof_reverse_2
end RefinedCExamples.tutorial.VerifyThis.t04_loops.generated_proof_reverse_2
