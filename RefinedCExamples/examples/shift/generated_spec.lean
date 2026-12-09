import RefinedC.Compat  -- the verifier's library: registers the proof search and the tactics
import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedCExamples.examples.shift.generated_code
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedCExamples.examples.shift.generated_code
namespace RefinedCExamples.examples.shift.generated_spec

/- Generated from [examples/shift.c]. -/
section spec
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Specifications for function [times_two]. -/
  def type_of_times_two : Nat → FnParams GF :=
    fn(∀ x : Nat; (x @@ (int (u32))); ⌜2 * x ≤ max_int u32⌝)
      → ∃ () : Unit, ((2 * x) @@ (int (u32))); True

  /- Specifications for function [div_two]. -/
  def type_of_div_two : Nat → FnParams GF :=
    fn(∀ x : Nat; (x @@ (int (u32))); True)
      → ∃ () : Unit, ((Z.div x 2) @@ (int (u32))); True
end spec
end RefinedCExamples.examples.shift.generated_spec
