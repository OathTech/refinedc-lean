import RefinedC  -- the verifier's library: registers the proof search and the tactics
import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import ExampleProject.src.buffer_pointer_compare.generated_code
import RefinedCExamples.libxml2.surface.buffer_core.buffer_storage
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open ExampleProject.src.buffer_pointer_compare.generated_code
open RefinedCExamples.libxml2.surface.buffer_core.buffer_storage
namespace ExampleProject.src.buffer_pointer_compare.generated_spec

/- Generated from [src/buffer_pointer_compare.c]. -/
section spec
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Specifications for function [buffer_offsets_differ]. -/
  def type_of_buffer_offsets_differ : loc × Int × Int × (List (Option Int)) × OwnState → FnParams GF :=
    fn(∀ (base, i, j, raw, mode) : loc × Int × Int × (List (Option Int)) × OwnState; (ty_of_rty (&own (array_ptr (u8) (base) (i) (raw.length)))), (ty_of_rty (&own (array_ptr (u8) (base) (j) (raw.length)))); ⌜0 ≤ i ∧ i < raw.length ∧ 0 ≤ j ∧ j < raw.length⌝ ∗ (base ◁ₗ{mode} array u8 (byteCells raw)))
      → ∃ () : Unit, ((decide (i ≠ j)) @@ (boolean (i32))); (base ◁ₗ{mode} array u8 (byteCells raw))
end spec
end ExampleProject.src.buffer_pointer_compare.generated_spec
