import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import ExampleProject.src.t03_list.generated_code
import ExampleProject.src.t03_list.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open ExampleProject.src.t03_list.generated_code ExampleProject.src.t03_list.generated_spec
namespace ExampleProject.src.t03_list.generated_proof_append

/- Generated from [src/t03_list.c]. -/
section proof_append
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [append]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_append  :
    ⊢ typed_function (GF := GF) impl_append (type_of_append ) := by
    start_function "append" ([[p l1] l2]) => arg_l1 arg_l2 local_end
    prepare_parameters (p l1 l2)
    split_blocks ((
      <[ "#1" := iprop(
        ∃ pl : loc,
        ∃ l1_suffix : List (RefinedType GF),
        arg_l2 ◁ₗ (l2 @@ (list_t)) ∗
        local_end ◁ₗ (pl @@ (&own (l1_suffix @@ (list_t)))) ∗
        arg_l1 ◁ₗ (p @@ (&own (wand (pl ◁ₗ (l1_suffix ++ l2) @@ list_t) ((l1 ++ l2) @@ (list_t)))))
    )]> 
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "append" ["#0", "#1"]
end proof_append
end ExampleProject.src.t03_list.generated_proof_append
