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
namespace RefinedCExamples.libxml2.surface.dict_hash.generated_proof_xmlDictCombineHash

/- Generated from [libxml2/surface/dict_hash.c]. -/
/- The source is taken from libxml2 v2.15.4 and keeps libxml2's terms (MIT; dict.c's own notice): see RefinedCExamples/libxml2/LICENSE.md and docs/licenses/libxml2-Copyright.txt. -/
section proof_xmlDictCombineHash
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [xmlDictCombineHash]. -/
  rc_omit_unused [GlobalG GF] in
  theorem type_xmlDictCombineHash  :
    ⊢ typed_function (GF := GF) impl_xmlDictCombineHash (type_of_xmlDictCombineHash ) := by
    start_function "xmlDictCombineHash" ([a b]) => arg_v1 arg_v2
    prepare_parameters (a b)
    split_blocks ((
      ∅
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "xmlDictCombineHash" ["#0"] [
      (liAllGoals (liTry (dict_combine_pure))),
    ]
end proof_xmlDictCombineHash
end RefinedCExamples.libxml2.surface.dict_hash.generated_proof_xmlDictCombineHash
