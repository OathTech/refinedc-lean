import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.examples.scheduler.src.fdsched.generated_code
import RefinedCExamples.examples.scheduler.src.fdsched.generated_spec
import RefinedCExamples.examples.scheduler.src.fdsched.scheduler_interface
import RefinedCExamples.examples.scheduler.src.fdsched.basic_definitions
import RefinedCExamples.examples.scheduler.src.fdsched.message_extra
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
import RefinedCExamples.examples.scheduler.src.fdsched.priority_extra
import RefinedCExamples.examples.scheduler.src.fdsched.scheduler_extra
import RefinedCExamples.examples.scheduler.src.fdsched.fdsched_extra
import RefinedCExamples.examples.scheduler.src.fdsched.fdsched_extra
import RefinedCExamples.examples.scheduler.src.fdsched.basic_definitions
import RefinedC.Typing.Malloc
import RefinedCExamples.examples.scheduler.src.fdsched.fdsched_extra
import RefinedCExamples.examples.scheduler.src.fdsched.priority_proof
import RefinedCExamples.examples.scheduler.src.fdsched.priority_addition
import RefinedCExamples.examples.scheduler.src.fdsched.scheduler_addition
import RefinedCExamples.examples.scheduler.src.fdsched.fdsched_proof
import RefinedC.LeanSupport.GroundBounds
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.examples.scheduler.src.fdsched.generated_code RefinedCExamples.examples.scheduler.src.fdsched.generated_spec
open RefinedCExamples.examples.scheduler.src.fdsched.scheduler_interface RefinedCExamples.examples.scheduler.src.fdsched.basic_definitions RefinedCExamples.examples.scheduler.src.fdsched.message_extra RefinedCExamples.examples.scheduler.src.fdsched.priority_extra RefinedCExamples.examples.scheduler.src.fdsched.scheduler_extra RefinedCExamples.examples.scheduler.src.fdsched.fdsched_extra RefinedCExamples.examples.scheduler.src.fdsched.priority_proof RefinedCExamples.examples.scheduler.src.fdsched.priority_addition RefinedCExamples.examples.scheduler.src.fdsched.scheduler_addition RefinedCExamples.examples.scheduler.src.fdsched.fdsched_proof
namespace RefinedCExamples.examples.scheduler.src.fdsched.generated_proof_highest_pending_priority

/- Generated from [examples/scheduler/src/fdsched.c]. -/
section proof_highest_pending_priority
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [MallocG GF]

  /- Typing proof for [highest_pending_priority]. -/
  open RefinedC.Typing.BuiltinsSpecs (type_of___builtin_ffsll)
  rc_omit_unused [GlobalG GF] [MallocG GF] in
  theorem type_highest_pending_priority (global___builtin_ffsll : loc)  :
    ⊢ global___builtin_ffsll ◁ᵥ global___builtin_ffsll @@ function_ptr type_of___builtin_ffsll -∗
    typed_function (GF := GF) (impl_highest_pending_priority global___builtin_ffsll) (type_of_highest_pending_priority ) := by
    start_function "highest_pending_priority" ([p bm]) => arg_bm local_i local_first_bit local_offset
    prepare_parameters (p bm)
    split_blocks ((
      <[ "#1" := iprop(
        ∃ lvl : Int,
        arg_bm ◁ₗ (p @@ (&own (bm @@ (prio_bitmap_t)))) ∗
        local_first_bit ◁ₗ uninit (it_layout i32) ∗
        local_i ◁ₗ (lvl @@ (int (i32))) ∗
        local_offset ◁ₗ ((lvl * 64 - 1) @@ (int (i32))) ∗
        ⌜0 ≤ lvl ∧ lvl ≤ 4⌝ ∗
        ⌜∀ (j : Int), 0 ≤ j → j < lvl * 64 → bm[j.toNat]? = some false⌝
    )]> 
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "highest_pending_priority" ["#0", "#1"] [
      · (have := Z_least_significant_one_lower_bound y; change (-2147483648 : Int) ≤ _; omega),
      · (have := Z_least_significant_one_upper_bound y 64 (encode_prio_bitmap_bound (show (encode_prio_bitmap bm)[lvl.toNat]? = some y by assumption)); change _ ≤ (2147483647 : Int); omega),
      · (rw [highest_pending_priority_found (lvl := lvl) (x := y) (by assumption) (by assumption) (by assumption) (by assumption) (by omega)]; omega),
      · (apply highest_pending_priority_not_in_element (lvl := lvl) (x := y) <;> first | assumption | omega),
      · (symm; apply highest_pending_priority_not_found (lvl := lvl) <;> first | assumption | omega),
    ]
end proof_highest_pending_priority
end RefinedCExamples.examples.scheduler.src.fdsched.generated_proof_highest_pending_priority
