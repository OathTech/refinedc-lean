import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.examples.paper_example_2_2.generated_code
import RefinedCExamples.examples.paper_example_2_2.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
import RefinedCExamples.examples.spinlock.spinlock_def
import RefinedC.Lithium.Multiset
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.examples.paper_example_2_2.generated_code RefinedCExamples.examples.paper_example_2_2.generated_spec
open RefinedCExamples.examples.spinlock.spinlock_def RefinedC.Lithium.Multiset
namespace RefinedCExamples.examples.paper_example_2_2.generated_proof_free

/- Generated from [examples/paper_example_2_2.c]. -/
section proof_free
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [LockG GF]

  /- Typing proof for [free]. -/
  -- maxHeartbeats 280000 for this theorem (the source's recipe.env): the complete ordered-multiset insertion proof closes at about 230000 heartbeats (that rung closed three times) and stops at 220000 (bisection to about 5%, 2026-12-01); 280000 is 27% above the highest stop seen
  set_option maxHeartbeats 280000 in
  rc_omit_unused [GlobalG GF] [LockG GF] in
  theorem type_free  :
    ⊢ typed_function (GF := GF) impl_free (type_of_free ) := by
    start_function "free" ([[s p] n]) => arg_list arg_data arg_sz local_cur local_entry
    prepare_parameters (s p n)
    split_blocks ((
      <[ "#1" := iprop(
        ∃ cp : loc,
        ∃ cs : gmultiset Nat,
        arg_data ◁ₗ (ty_of_rty (&own (uninit (n)))) ∗
        arg_sz ◁ₗ (n @@ (int (size_t))) ∗
        local_entry ◁ₗ uninit void* ∗
        local_cur ◁ₗ (cp @@ (&own (cs @@ (chunks_t)))) ∗
        arg_list ◁ₗ (p @@ (&own (wand (cp ◁ₗ ({n} + cs) @@ chunks_t) (({n} + s) @@ (chunks_t)))))
    )]> 
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "free" ["#0", "#1"] [
      (liAllGoals multiset_solver),
    ]
end proof_free
end RefinedCExamples.examples.paper_example_2_2.generated_proof_free
