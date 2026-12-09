import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.examples.VerifyThis2021.challenge2.generated_code
import RefinedCExamples.examples.VerifyThis2021.challenge2.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
import RefinedCExamples.examples.VerifyThis2021.challenge2.defs
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.examples.VerifyThis2021.challenge2.generated_code RefinedCExamples.examples.VerifyThis2021.challenge2.generated_spec
open RefinedCExamples.examples.VerifyThis2021.challenge2.defs
namespace RefinedCExamples.examples.VerifyThis2021.challenge2.generated_proof_dll_to_bst

/- Generated from [examples/VerifyThis2021/challenge2.c]. -/
section proof_dll_to_bst
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [dll_to_bst]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_dll_to_bst (global_dll_to_bst_rec global_size_iter : loc)  :
    ⊢ global_dll_to_bst_rec ◁ᵥ global_dll_to_bst_rec @@ function_ptr type_of_dll_to_bst_rec -∗
    global_size_iter ◁ᵥ global_size_iter @@ function_ptr type_of_size_iter -∗
    typed_function (GF := GF) (impl_dll_to_bst global_dll_to_bst_rec global_size_iter) (type_of_dll_to_bst ) := by
    start_function "dll_to_bst" (l) => arg_head local_right local_n
    prepare_parameters (l)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "dll_to_bst" ["#0"] [
      tree_list_eq_full_length,
    ]
end proof_dll_to_bst
end RefinedCExamples.examples.VerifyThis2021.challenge2.generated_proof_dll_to_bst
