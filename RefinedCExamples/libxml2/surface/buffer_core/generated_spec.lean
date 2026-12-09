import RefinedC.Compat  -- the verifier's library: registers the proof search and the tactics
import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedCExamples.libxml2.surface.buffer_core.generated_code
import RefinedCExamples.libxml2.surface.buffer_core.buffer_storage
import RefinedCExamples.libxml2.surface.buffer_core.buffer_model
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedCExamples.libxml2.surface.buffer_core.generated_code
open RefinedCExamples.libxml2.surface.buffer_core.buffer_storage RefinedCExamples.libxml2.surface.buffer_core.buffer_model
namespace RefinedCExamples.libxml2.surface.buffer_core.generated_spec

/- Generated from [libxml2/surface/buffer_core.c]. -/
/- The source is taken from libxml2 v2.15.4 and keeps libxml2's terms (MIT; dict.c's own notice): see RefinedCExamples/libxml2/LICENSE.md and docs/licenses/libxml2-Copyright.txt. -/
section spec
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [MallocG GF]

  /- Specifications for function [xmlBufShrink]. -/
  def type_of_xmlBufShrink : (Option loc) × bcView × Int → FnParams GF :=
    fn(∀ (p, s, n) : (Option loc) × bcView × Int; (p @@ (optionalO (fun l =>
        l @@ (&own (bcBuffer (s))) ) (null))), (n @@ (int (size_t))); True)
      → ∃ () : Unit, ((bcShrinkCount p s n) @@ (int (size_t))); (optionalOwned p (bcBuffer (bcShrinkView p s n)))
end spec
end RefinedCExamples.libxml2.surface.buffer_core.generated_spec
