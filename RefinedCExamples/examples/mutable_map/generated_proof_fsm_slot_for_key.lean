import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.examples.mutable_map.generated_code
import RefinedCExamples.examples.mutable_map.generated_spec
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
import RefinedC.Typing.Malloc
import RefinedCExamples.examples.mutable_map.mutable_map_extra
import RefinedCExamples.examples.mutable_map.mutable_map_addition
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.examples.mutable_map.generated_code RefinedCExamples.examples.mutable_map.generated_spec
open RefinedCExamples.examples.mutable_map.mutable_map_extra RefinedCExamples.examples.mutable_map.mutable_map_addition
namespace RefinedCExamples.examples.mutable_map.generated_proof_fsm_slot_for_key

/- Generated from [examples/mutable_map.c]. -/
section proof_fsm_slot_for_key
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [MallocG GF]

  /- Typing proof for [fsm_slot_for_key]. -/
  rc_omit_unused [GlobalG GF] [MallocG GF] in
  theorem type_fsm_slot_for_key  :
    ⊢ typed_function (GF := GF) impl_fsm_slot_for_key (type_of_fsm_slot_for_key ) := by
    start_function "fsm_slot_for_key" ([len key]) => arg_len arg_key
    prepare_parameters (len key)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "fsm_slot_for_key" ["#0"] [
      slot_for_key_ref_unfold_rem,
      alignment_quot_upper,
    ]
end proof_fsm_slot_for_key
end RefinedCExamples.examples.mutable_map.generated_proof_fsm_slot_for_key
