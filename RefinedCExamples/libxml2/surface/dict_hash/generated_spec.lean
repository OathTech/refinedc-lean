import RefinedC.Compat  -- the verifier's library: registers the proof search and the tactics
import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedCExamples.libxml2.surface.dict_hash.generated_code
import RefinedCExamples.libxml2.surface.dict_hash.dict_hash_extra
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedCExamples.libxml2.surface.dict_hash.generated_code
open RefinedCExamples.libxml2.surface.dict_hash.dict_hash_extra
namespace RefinedCExamples.libxml2.surface.dict_hash.generated_spec

/- Generated from [libxml2/surface/dict_hash.c]. -/
/- The source is taken from libxml2 v2.15.4 and keeps libxml2's terms (MIT; dict.c's own notice): see RefinedCExamples/libxml2/LICENSE.md and docs/licenses/libxml2-Copyright.txt. -/
section spec
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Specifications for function [xmlDictCombineHash]. -/
  def type_of_xmlDictCombineHash : Int × Int → FnParams GF :=
    fn(∀ (a, b) : Int × Int; (a @@ (int (u32))), (b @@ (int (u32))); True)
      → ∃ () : Unit, ((dictCombineHash a b) @@ (int (u32))); True

  /- Specifications for function [xoroshiro64ss]. -/
  def type_of_xoroshiro64ss : loc × Int × Int → FnParams GF :=
    fn(∀ (p, a, b) : loc × Int × Int; (p @@ (&own (array (u32) ([a @@ int u32, b @@ int u32])))); True)
      → ∃ () : Unit, ((rngResult a) @@ (int (u32))); (p ◁ₗ (array (u32) ([rngNext0 a b @@ int u32, rngNext1 a b @@ int u32])))

  /- Specifications for function [xmlDictHashName]. -/
  def type_of_xmlDictHashName : Int × (List Int) × Bool × Int × loc → FnParams GF :=
    fn(∀ (seed, bytes, terminated, maxLen, p) : Int × (List Int) × Bool × Int × loc; (seed @@ (int (u32))), (ty_of_rty (&shr (array (u8) ((hashInput bytes terminated) at_type (int u8))))), (maxLen @@ (int (size_t))), (p @@ (&own (uninit (size_t)))); ⌜Forall (fun x => x ≠ 0) bytes⌝ ∗ ⌜0 ≤ maxLen⌝ ∗ ⌜terminated = true ∨ maxLen ≤ (bytes.length : Int)⌝)
      → ∃ () : Unit, ((dictHashName seed bytes (maxLen.toNat)) @@ (int (u32))); (p ◁ₗ ((min (bytes.length) (maxLen.toNat)) @@ (int (size_t))))
end spec
end RefinedCExamples.libxml2.surface.dict_hash.generated_spec
