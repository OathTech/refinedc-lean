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
namespace RefinedCExamples.tutorial.t03_list.generated_proof_pop

/- Generated from [tutorial/t03_list.c]. -/
section proof_pop
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [pop]. -/
  theorem type_pop (global_tfree : loc)  :
    ⊢ global_tfree ◁ᵥ global_tfree @@ function_ptr type_of_tfree -∗
    typed_function (GF := GF) (impl_pop global_tfree) (type_of_pop ) := by
    start_function "pop" ([l p]) => arg_p local_node local_ret
    prepare_parameters (l p)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "pop" ["#0"]
end proof_pop
end RefinedCExamples.tutorial.t03_list.generated_proof_pop
