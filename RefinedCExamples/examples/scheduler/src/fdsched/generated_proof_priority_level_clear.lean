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
namespace RefinedCExamples.examples.scheduler.src.fdsched.generated_proof_priority_level_clear

/- Generated from [examples/scheduler/src/fdsched.c]. -/
section proof_priority_level_clear
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [MallocG GF]

  /- Typing proof for [priority_level_clear]. -/
  rc_omit_unused [GlobalG GF] [MallocG GF] in
  theorem type_priority_level_clear  :
    ⊢ typed_function (GF := GF) impl_priority_level_clear (type_of_priority_level_clear ) := by
    start_function "priority_level_clear" ([[p priority] bm]) => arg_bm arg_prio local_bit local_word
    prepare_parameters (p priority bm)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "priority_level_clear" ["#0"] [
      (all_goals (first | exact priority_level_set_clear_rest bm priority false | apply priority_level_changed false <;> first | assumption | omega)),
    ]
end proof_priority_level_clear
end RefinedCExamples.examples.scheduler.src.fdsched.generated_proof_priority_level_clear
