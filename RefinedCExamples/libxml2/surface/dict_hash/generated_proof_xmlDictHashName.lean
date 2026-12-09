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
namespace RefinedCExamples.libxml2.surface.dict_hash.generated_proof_xmlDictHashName

/- Generated from [libxml2/surface/dict_hash.c]. -/
/- The source is taken from libxml2 v2.15.4 and keeps libxml2's terms (MIT; dict.c's own notice): see RefinedCExamples/libxml2/LICENSE.md and docs/licenses/libxml2-Copyright.txt. -/
section proof_xmlDictHashName
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Typing proof for [xmlDictHashName]. -/
  -- maxHeartbeats 7700000 for this theorem (the source's recipe.env): the name hash's proof (the byte loop under its prefix invariant, the exit unfolding both accumulators through hashFinish, the side conditions by hash_name) closes at about 6300000 heartbeats (that rung closed three times) and stops at 6000000 (bisection to about 5%, 2026-12-01); 7700000 is 28% above the highest stop seen
  set_option maxHeartbeats 7700000 in
  rc_omit_unused [GlobalG GF] in
  theorem type_xmlDictHashName  :
    ⊢ typed_function (GF := GF) impl_xmlDictHashName (type_of_xmlDictHashName ) := by
    start_function "xmlDictHashName" ([[[[seed bytes] terminated] maxLen] p]) => arg_seed arg_data arg_maxLen arg_plen local_i local_h2 local_h1
    prepare_parameters (seed bytes terminated maxLen p)
    split_blocks ((
      <[ "#7" := iprop(
        arg_seed ◁ₗ (seed @@ (int (u32))) ∗
        arg_data ◁ₗ (ty_of_rty (&shr (array (u8) ((hashInput bytes terminated) at_type (int u8))))) ∗
        arg_maxLen ◁ₗ (maxLen @@ (int (size_t))) ∗
        arg_plen ◁ₗ (p @@ (&own (uninit (size_t)))) ∗
        local_i ◁ₗ ((min (bytes.length) (maxLen.toNat)) @@ (int (size_t))) ∗
        local_h1 ◁ₗ (ty_of_rty (int (u32))) ∗
        local_h2 ◁ₗ ((hashFinish (hashPrefix seed bytes (min (bytes.length) (maxLen.toNat)))) @@ (int (u32)))
    )]> (
      <[ "#4" := iprop(
        ∃ i : Nat,
        arg_seed ◁ₗ (seed @@ (int (u32))) ∗
        arg_data ◁ₗ (ty_of_rty (&shr (array (u8) ((hashInput bytes terminated) at_type (int u8))))) ∗
        arg_maxLen ◁ₗ (maxLen @@ (int (size_t))) ∗
        arg_plen ◁ₗ (p @@ (&own (uninit (size_t)))) ∗
        local_i ◁ₗ (i @@ (int (size_t))) ∗
        local_h1 ◁ₗ (((hashPrefix seed bytes i).1) @@ (int (u32))) ∗
        local_h2 ◁ₗ (((hashPrefix seed bytes i).2) @@ (int (u32))) ∗
        ⌜i ≤ bytes.length⌝ ∗
        ⌜(i : Int) ≤ maxLen⌝
    )]> (
      <[ "#10" := iprop(
        ∃ i : Nat,
        arg_seed ◁ₗ (seed @@ (int (u32))) ∗
        arg_data ◁ₗ (ty_of_rty (&shr (array (u8) ((hashInput bytes terminated) at_type (int u8))))) ∗
        arg_maxLen ◁ₗ (maxLen @@ (int (size_t))) ∗
        arg_plen ◁ₗ (p @@ (&own (uninit (size_t)))) ∗
        local_i ◁ₗ (i @@ (int (size_t))) ∗
        local_h1 ◁ₗ (((hashPrefix seed bytes (i + 1)).1) @@ (int (u32))) ∗
        local_h2 ◁ₗ (((hashPrefix seed bytes (i + 1)).2) @@ (int (u32))) ∗
        ⌜i < bytes.length⌝ ∗
        ⌜(i : Int) < maxLen⌝ ∗
        ⌜maxLen ≤ max_int size_t⌝
    )]> (
      <[ "#1" := iprop(
        arg_seed ◁ₗ (seed @@ (int (u32))) ∗
        arg_data ◁ₗ (ty_of_rty (&shr (array (u8) ((hashInput bytes terminated) at_type (int u8))))) ∗
        arg_maxLen ◁ₗ (maxLen @@ (int (size_t))) ∗
        arg_plen ◁ₗ (p @@ (&own (uninit (size_t)))) ∗
        local_i ◁ₗ uninit (it_layout size_t) ∗
        local_h1 ◁ₗ (((hashInit seed).1) @@ (int (u32))) ∗
        local_h2 ◁ₗ (((hashInit seed).2) @@ (int (u32)))
    )]> 
      ∅)))
    ) : gmap label (IProp GF)) (
      ([] : List Prop)
    )
    generated_proof_script "xmlDictHashName" ["#0", "#7", "#4", "#10", "#1"] [
      (liAllGoals (liTry (hash_name))),
    ]
end proof_xmlDictHashName
end RefinedCExamples.libxml2.surface.dict_hash.generated_proof_xmlDictHashName
