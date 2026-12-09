import RefinedC  -- the verifier's library: registers the proof search and the tactics
import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import ExampleProject.src.provider_code_import.generated_code
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open ExampleProject.src.provider_code_import.generated_code
namespace ExampleProject.src.provider_code_import.generated_spec

/- Generated from [src/provider_code_import.c]. -/
section spec
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [MallocG GF]

  /- Inlined code. -/

  open RefinedCExamples.libxml2.surface.buffer_core.buffer_model

  /- Specifications for function [keep_buffer]. -/
  def type_of_keep_buffer : bcView × loc → FnParams GF :=
    fn(∀ (s, p) : bcView × loc; (p @@ (&own (bcBuffer (s)))); True)
      → ∃ () : Unit, (void); (p ◁ₗ (bcBuffer (s)))
end spec
end ExampleProject.src.provider_code_import.generated_spec
