import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.tutorial.t05_main.generated_code
import RefinedCExamples.tutorial.t05_main.generated_spec
import RefinedCExamples.examples.spinlock.spinlock_def
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.tutorial.t05_main.generated_code RefinedCExamples.tutorial.t05_main.generated_spec
open RefinedCExamples.examples.spinlock.spinlock_def
namespace RefinedCExamples.tutorial.t05_main.generated_proof_main2

/- Generated from [tutorial/t05_main.c]. -/
section proof_main2
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [LockG GF]

  /- Typing proof for [main2]. -/
  rc_omit_unused [LockG GF] in
  theorem type_main2 (global_initialized global_latch_wait global_test : loc)  :
    GlobalG.global_locs (GF := GF) !! "initialized" = some global_initialized →
    (GlobalG.global_initialized_types (GF := GF))["initialized"]? = some (GlobalType.mk (Unit) (fun () => (((talloc_initialized) @@ (latch)) : RefinedType GF))) →
    ⊢ global_latch_wait ◁ᵥ global_latch_wait @@ function_ptr type_of_latch_wait -∗
    global_test ◁ᵥ global_test @@ function_ptr type_of_test -∗
    typed_function (GF := GF) (impl_main2 global_initialized global_latch_wait global_test) (type_of_main2 ) := by
    start_function "main2" ([])
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "main2" ["#0"]
end proof_main2
end RefinedCExamples.tutorial.t05_main.generated_proof_main2
