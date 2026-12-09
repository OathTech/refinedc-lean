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
namespace RefinedCExamples.tutorial.t03_list.generated_proof_test

/- Generated from [tutorial/t03_list.c]. -/
section proof_test
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [test]. -/
  theorem type_test (global_init global_is_empty global_member global_pop global_push global_reverse global_talloc global_tfree : loc)  :
    ⊢ global_init ◁ᵥ global_init @@ function_ptr type_of_init -∗
    global_is_empty ◁ᵥ global_is_empty @@ function_ptr type_of_is_empty -∗
    global_member ◁ᵥ global_member @@ function_ptr type_of_member -∗
    global_pop ◁ᵥ global_pop @@ function_ptr type_of_pop -∗
    global_push ◁ᵥ global_push @@ function_ptr type_of_push -∗
    global_reverse ◁ᵥ global_reverse @@ function_ptr type_of_reverse -∗
    global_talloc ◁ᵥ global_talloc @@ function_ptr type_of_talloc -∗
    global_tfree ◁ᵥ global_tfree @@ function_ptr type_of_tfree -∗
    typed_function (GF := GF) (impl_test global_init global_is_empty global_member global_pop global_push global_reverse global_talloc global_tfree) (type_of_test ) := by
    start_function "test" ([]) => local_list local_elem2 local_elem1 local_elem3
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "test" ["#0"] [
      (liAllGoals (simp_all <;> omega)),
    ]
end proof_test
end RefinedCExamples.tutorial.t03_list.generated_proof_test
