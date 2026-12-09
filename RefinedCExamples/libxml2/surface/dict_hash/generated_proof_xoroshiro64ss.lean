import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedC.Typing.GeneratedScript
import RefinedCExamples.libxml2.surface.dict_hash.generated_code
import RefinedCExamples.libxml2.surface.dict_hash.generated_spec
import RefinedCExamples.libxml2.surface.dict_hash.dict_hash_extra
import RefinedC.LeanSupport.GroundBounds
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT
open RefinedCExamples.libxml2.surface.dict_hash.generated_code RefinedCExamples.libxml2.surface.dict_hash.generated_spec
open RefinedCExamples.libxml2.surface.dict_hash.dict_hash_extra RefinedC.LeanSupport.GroundBounds
namespace RefinedCExamples.libxml2.surface.dict_hash.generated_proof_xoroshiro64ss

/- Generated from [libxml2/surface/dict_hash.c]. -/
/- The source is taken from libxml2 v2.15.4 and keeps libxml2's terms (MIT; dict.c's own notice): see RefinedCExamples/libxml2/LICENSE.md and docs/licenses/libxml2-Copyright.txt. -/
section proof_xoroshiro64ss
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [xoroshiro64ss]. -/
  -- maxHeartbeats 510000 for this theorem (the source's recipe.env): the generator step's proof (two reads and two writes of the state array, the rotations and wrapping products as u32 arithmetic) closes at about 410000 heartbeats (that rung closed three times) and stops at 400000 (bisection to about 5%, 2026-12-01); 510000 is 27% above the highest stop seen
  set_option maxHeartbeats 510000 in
  rc_omit_unused [GlobalG GF] in
  theorem type_xoroshiro64ss  :
    ⊢ typed_function (GF := GF) impl_xoroshiro64ss (type_of_xoroshiro64ss ) := by
    start_function "xoroshiro64ss" ([[p a] b]) => arg_s local_result local_s0 local_s1
    prepare_parameters (p a b)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "xoroshiro64ss" ["#0"]
end proof_xoroshiro64ss
end RefinedCExamples.libxml2.surface.dict_hash.generated_proof_xoroshiro64ss
