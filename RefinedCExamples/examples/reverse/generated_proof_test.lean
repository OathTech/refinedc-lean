import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.examples.reverse.generated_code
import RefinedCExamples.examples.reverse.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
import RefinedC.LeanSupport.List
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.examples.reverse.generated_code RefinedCExamples.examples.reverse.generated_spec
open RefinedC.LeanSupport.List
namespace RefinedCExamples.examples.reverse.generated_proof_test

/- Generated from [examples/reverse.c]. -/
section proof_test
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [test]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_test (global_init global_pop global_push : loc)  :
    ⊢ global_init ◁ᵥ global_init @@ function_ptr type_of_init -∗
    global_pop ◁ᵥ global_pop @@ function_ptr type_of_pop -∗
    global_push ◁ᵥ global_push @@ function_ptr type_of_push -∗
    typed_function (GF := GF) (impl_test global_init global_pop global_push) (type_of_test ) := by
    start_function "test" ([]) => local_list local_local1 local_local1_node local_local3 local_local2 local_local4 local_local2_node
    split_blocks ((
      <[ "#1" := iprop(
        ∃ l1 : loc,
        ∃ l2 : loc,
        ∃ l3 : loc,
        ∃ l4 : loc,
        local_list ◁ₗ uninit void* ∗
        local_local3 ◁ₗ uninit void* ∗
        local_local4 ◁ₗ uninit void* ∗
        local_local1 ◁ₗ (place (l1)) ∗
        local_local1_node ◁ₗ (place (l2)) ∗
        local_local2 ◁ₗ (place (l3)) ∗
        local_local2_node ◁ₗ (place (l4))
    )]> 
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "test" ["#0", "#1"]
end proof_test
end RefinedCExamples.examples.reverse.generated_proof_test
