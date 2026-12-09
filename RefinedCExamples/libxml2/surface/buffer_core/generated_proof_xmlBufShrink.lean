import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.libxml2.surface.buffer_core.generated_code
import RefinedCExamples.libxml2.surface.buffer_core.generated_spec
import RefinedCExamples.libxml2.surface.buffer_core.buffer_storage
import RefinedCExamples.libxml2.surface.buffer_core.buffer_model
import RefinedCExamples.libxml2.surface.buffer_core.buffer_ops_model
import RefinedCExamples.libxml2.surface.buffer_core.buffer_ops_rules
import RefinedCExamples.libxml2.surface.buffer_core.buffer_ops_tactics
import RefinedCExamples.libxml2.surface.buffer_core.buffer_rules
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.libxml2.surface.buffer_core.generated_code RefinedCExamples.libxml2.surface.buffer_core.generated_spec
open RefinedCExamples.libxml2.surface.buffer_core.buffer_storage RefinedCExamples.libxml2.surface.buffer_core.buffer_model RefinedCExamples.libxml2.surface.buffer_core.buffer_ops_model RefinedCExamples.libxml2.surface.buffer_core.buffer_ops_rules RefinedCExamples.libxml2.surface.buffer_core.buffer_ops_tactics RefinedCExamples.libxml2.surface.buffer_core.buffer_rules
namespace RefinedCExamples.libxml2.surface.buffer_core.generated_proof_xmlBufShrink

/- Generated from [libxml2/surface/buffer_core.c]. -/
/- The source is taken from libxml2 v2.15.4 and keeps libxml2's terms (MIT; dict.c's own notice): see RefinedCExamples/libxml2/LICENSE.md and docs/licenses/libxml2-Copyright.txt. -/
section proof_xmlBufShrink
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [MallocG GF]

  /- Typing proof for [xmlBufShrink]. -/
  -- maxHeartbeats 6800000 for this theorem (the source's recipe.env): the shrink's proof (the buffer opened to its header and backing bytes, three field updates, the three early returns, the invariant restored by bc_shrink_tail) closes at about 5500000 heartbeats (that rung closed three times) and stops at 5300000 (bisection to about 5%, 2026-12-01); 6800000 is 28% above the highest stop seen
  set_option maxHeartbeats 6800000 in
  rc_omit_unused [GlobalG GF] in
  theorem type_xmlBufShrink  :
    ⊢ typed_function (GF := GF) impl_xmlBufShrink (type_of_xmlBufShrink ) := by
    start_function "xmlBufShrink" ([[p s] n]) => arg_buf arg_len
    prepare_parameters (p s n)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "xmlBufShrink" ["#0"] [
      (liAllGoals bc_shrink_tail),
    ]
end proof_xmlBufShrink
end RefinedCExamples.libxml2.surface.buffer_core.generated_proof_xmlBufShrink
