import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.examples.btree.generated_code
import RefinedCExamples.examples.btree.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
import RefinedC.Typing.Malloc
import RefinedCExamples.examples.btree.btree_extra
import RefinedCExamples.examples.btree.btree_extra
import RefinedCExamples.examples.btree.btree_learn
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.examples.btree.generated_code RefinedCExamples.examples.btree.generated_spec
open RefinedCExamples.examples.btree.btree_extra RefinedCExamples.examples.btree.btree_learn
namespace RefinedCExamples.examples.btree.generated_proof_key_index

/- Generated from [examples/btree.c]. -/
section proof_key_index
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [MallocG GF]

  /- Typing proof for [key_index]. -/
  rc_omit_unused [GlobalG GF] [MallocG GF] in
  theorem type_key_index  :
    ⊢ typed_function (GF := GF) impl_key_index (type_of_key_index ) := by
    start_function "key_index" ([[[[p l] n] k] sz]) => arg_ar arg_n arg_k local_slot
    prepare_parameters (p l n k sz)
    split_blocks ((
      <[ "#1" := iprop(
        ∃ s : Nat,
        arg_ar ◁ₗ (p @@ (&own (array (it_layout i32) ((l at_type int i32) ++ List.replicate (sz - n) (uninit (it_layout i32)))))) ∗
        arg_n ◁ₗ (n @@ (int (i32))) ∗
        arg_k ◁ₗ (k @@ (int (i32))) ∗
        local_slot ◁ₗ (s @@ (int (i32))) ∗
        ⌜∀ i : Nat, ∀ v : Int, l[i]? = some v → (i : Int) < s → v < k⌝ ∗
        ⌜(s : Int) ≤ l.length⌝
    )]> 
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "key_index" ["#0", "#1"] [
      · (by_cases i = s <;> naive_solver liLia),
      · (solve_goal),
      · (liApply StronglySorted_insert_drop_take <;> solve_goal),
      · (solve_goal),
      · (liApply StronglySorted_app <;> solve_goal),
    ]
end proof_key_index
end RefinedCExamples.examples.btree.generated_proof_key_index
