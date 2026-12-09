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
namespace RefinedCExamples.examples.VerifyThis2021.challenge2.generated_proof_dll_to_bst_rec

/- Generated from [examples/VerifyThis2021/challenge2.c]. -/
section proof_dll_to_bst_rec
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [dll_to_bst_rec]. -/
  -- maxHeartbeats 270000 for this theorem (the source's recipe.env): the list-to-tree recursion (two recursive calls under the list-to-tree relation, the three rc::lemmas) closes at about 220000 heartbeats (that rung closed three times) and stops at 210000 (bisection to about 5%, 2026-12-01); 270000 is 29% above the highest stop seen
  set_option maxHeartbeats 270000 in
  rc_omit_unused [GlobalG GF] in
  theorem type_dll_to_bst_rec (global_dll_to_bst_rec : loc)  :
    ⊢ global_dll_to_bst_rec ◁ᵥ global_dll_to_bst_rec @@ function_ptr type_of_dll_to_bst_rec -∗
    typed_function (GF := GF) (impl_dll_to_bst_rec global_dll_to_bst_rec) (type_of_dll_to_bst_rec ) := by
    start_function "dll_to_bst_rec" ([[l p] n]) => arg_head arg_right arg_n local_left local_temp local_root
    prepare_parameters (l p n)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "dll_to_bst_rec" ["#0"] [
      list_tree_eq_aux_Node_Z,
      list_tree_eq_aux_is_Some,
      list_tree_eq_aux_le,
    ]
end proof_dll_to_bst_rec
end RefinedCExamples.examples.VerifyThis2021.challenge2.generated_proof_dll_to_bst_rec
