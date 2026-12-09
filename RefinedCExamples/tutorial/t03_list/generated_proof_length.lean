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
namespace RefinedCExamples.tutorial.t03_list.generated_proof_length

/- Generated from [tutorial/t03_list.c]. -/
section proof_length
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [length]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_length  :
    ⊢ typed_function (GF := GF) impl_length (type_of_length ) := by
    start_function "length" ([p l]) => arg_p local_len
    prepare_parameters (p l)
    split_blocks ((
      <[ "#1" := iprop(
        ∃ q : loc,
        ∃ l1 : List (RefinedType GF),
        arg_p ◁ₗ (q @@ (&own (l1 @@ (list_t)))) ∗
        local_len ◁ₗ ((l.length - l1.length) @@ (int (size_t))) ∗
        (p ◁ₗ (wand (q ◁ₗ l1 @@ list_t) (l @@ (list_t))))
    )]> 
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "length" ["#0", "#1"]
end proof_length
end RefinedCExamples.tutorial.t03_list.generated_proof_length
