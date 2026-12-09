import RefinedC  -- the verifier's library: registers the proof search and the tactics
import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import ExampleProject.src.array_compare_without_owner.generated_code
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open ExampleProject.src.array_compare_without_owner.generated_code
namespace ExampleProject.src.array_compare_without_owner.generated_spec

/- Generated from [src/array_compare_without_owner.c]. -/
section spec
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Specifications for function [without_owner]. -/
  def type_of_without_owner : loc × Int × Int × Nat → FnParams GF :=
    fn(∀ (base, i, j, n) : loc × Int × Int × Nat; (ty_of_rty (&own (array_ptr (u8) (base) (i) (n)))), (ty_of_rty (&own (array_ptr (u8) (base) (j) (n)))); ⌜0 ≤ i ∧ i < n ∧ 0 ≤ j ∧ j < n⌝)
      → ∃ () : Unit, ((decide (i ≠ j)) @@ (boolean (i32))); True
end spec
end ExampleProject.src.array_compare_without_owner.generated_spec
