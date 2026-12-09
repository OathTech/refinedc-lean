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
namespace RefinedCExamples.examples.btree.generated_proof_free_btree

/- Generated from [examples/btree.c]. -/
section proof_free_btree
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [MallocG GF]

  /- Typing proof for [free_btree]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_free_btree (global_free global_free_btree_nodes : loc)  :
    ⊢ global_free ◁ᵥ global_free @@ function_ptr type_of_free -∗
    global_free_btree_nodes ◁ᵥ global_free_btree_nodes @@ function_ptr type_of_free_btree_nodes -∗
    typed_function (GF := GF) (impl_free_btree global_free global_free_btree_nodes) (type_of_free_btree ) := by
    start_function "free_btree" ([]) => arg_t
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "free_btree" ["#0"]
end proof_free_btree
end RefinedCExamples.examples.btree.generated_proof_free_btree
