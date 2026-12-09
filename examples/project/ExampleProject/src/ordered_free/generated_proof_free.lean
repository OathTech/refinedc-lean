import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import ExampleProject.src.ordered_free.generated_code
import ExampleProject.src.ordered_free.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
import ExampleProject.src.spinlock.spinlock_def
import RefinedC.Lithium.Multiset
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open ExampleProject.src.ordered_free.generated_code ExampleProject.src.ordered_free.generated_spec
open ExampleProject.src.spinlock.spinlock_def RefinedC.Lithium.Multiset
namespace ExampleProject.src.ordered_free.generated_proof_free

/- Generated from [src/ordered_free.c]. -/
section proof_free
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [LockG GF]

  /- Typing proof for [free]. -/
  -- maxHeartbeats 270000 for this theorem (rc-project.toml): the complete ordered-multiset insertion proof closes at about 220000 heartbeats (that rung closed three times) and stops at 210000 (bisection to about 5%, 2026-12-01); 270000 is 29% above the highest stop seen
  set_option maxHeartbeats 270000 in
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
end ExampleProject.src.ordered_free.generated_proof_free
