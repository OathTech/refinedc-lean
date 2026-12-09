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
namespace RefinedCExamples.tutorial.t03_list.generated_proof_length_val

/- Generated from [tutorial/t03_list.c]. -/
section proof_length_val
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [length_val]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_length_val  :
    ⊢ typed_function (GF := GF) impl_length_val (type_of_length_val ) := by
    start_function "length_val" ([v l]) => arg_p local_len
    prepare_parameters (v l)
    split_blocks ((
      <[ "#1" := iprop(
        ∃ v2 : val,
        ∃ l1 : List (RefinedType GF),
        arg_p ◁ₗ (at_value (v2) (l1 @@ (list_t))) ∗
        local_len ◁ₗ ((l.length - l1.length) @@ (int (size_t))) ∗
        (v ◁ᵥ (wand_val (void*) (v2 ◁ᵥ l1 @@ list_t) (l @@ (list_t))))
    )]> 
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "length_val" ["#0", "#1"]
end proof_length_val
end RefinedCExamples.tutorial.t03_list.generated_proof_length_val
