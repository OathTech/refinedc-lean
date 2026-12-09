import RefinedC.Compat  -- the verifier's library: registers the proof search and the tactics
import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedCExamples.examples.container_of.generated_code
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedCExamples.examples.container_of.generated_code
namespace RefinedCExamples.examples.container_of.generated_spec

/- Generated from [examples/container_of.c]. -/
section spec
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Specifications for function [container_of_test]. -/
  def type_of_container_of_test : Unit → FnParams GF :=
    fn(∀ () : Unit; True) → ∃ () : Unit, ((4) @@ (int (i32))); True
end spec
end RefinedCExamples.examples.container_of.generated_spec
