import RefinedC  -- the verifier's library: registers the proof search and the tactics
import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import ExampleProject.src.alignment_sar.generated_code
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open ExampleProject.src.alignment_sar.generated_code
namespace ExampleProject.src.alignment_sar.generated_spec

/- Generated from [src/alignment_sar.c]. -/
section spec
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Specifications for function [sar]. -/
  def type_of_sar : Int × Int → FnParams GF :=
    fn(∀ (x, k) : Int × Int; (x @@ (int (i32))), (k @@ (int (i32))); ⌜0 ≤ k⌝ ∗ ⌜k < 32⌝)
      → ∃ () : Unit, ((x ≫ k) @@ (int (i32))); True
end spec
end ExampleProject.src.alignment_sar.generated_spec
