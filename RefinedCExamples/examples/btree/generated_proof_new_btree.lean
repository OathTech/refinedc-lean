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
namespace RefinedCExamples.examples.btree.generated_proof_new_btree

/- Generated from [examples/btree.c]. -/
section proof_new_btree
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [MallocG GF]

  /- Typing proof for [new_btree]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_new_btree (global_xmalloc : loc)  :
    ⊢ global_xmalloc ◁ᵥ global_xmalloc @@ function_ptr type_of_xmalloc -∗
    typed_function (GF := GF) (impl_new_btree global_xmalloc) (type_of_new_btree ) := by
    start_function "new_btree" ([]) => local_t
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "new_btree" ["#0"]
end proof_new_btree
end RefinedCExamples.examples.btree.generated_proof_new_btree
