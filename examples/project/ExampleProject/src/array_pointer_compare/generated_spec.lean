import RefinedC  -- the verifier's library: registers the proof search and the tactics
import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import ExampleProject.src.array_pointer_compare.generated_code
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open ExampleProject.src.array_pointer_compare.generated_code
namespace ExampleProject.src.array_pointer_compare.generated_spec

/- Generated from [src/array_pointer_compare.c]. -/
section spec
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Specifications for function [byte_offsets_differ]. -/
  def type_of_byte_offsets_differ : loc × Int × Int × Nat → FnParams GF :=
    fn(∀ (base, i, j, n) : loc × Int × Int × Nat; (ty_of_rty (&own (array_ptr (u8) (base) (i) (n)))), (ty_of_rty (&own (array_ptr (u8) (base) (j) (n)))); ⌜0 ≤ i ∧ i < n ∧ 0 ≤ j ∧ j < n⌝ ∗ (base ◁ₗ array u8 (List.replicate n (uninit u8))))
      → ∃ () : Unit, ((decide (i ≠ j)) @@ (boolean (i32))); (base ◁ₗ array u8 (List.replicate n (uninit u8)))

  /- Specifications for function [int_offsets_equal]. -/
  def type_of_int_offsets_equal : loc × Int × Int × (List Int) → FnParams GF :=
    fn(∀ (base, i, j, xs) : loc × Int × Int × (List Int); (ty_of_rty (&own (array_ptr (i32) (base) (i) (xs.length)))), (ty_of_rty (&own (array_ptr (i32) (base) (j) (xs.length)))); ⌜0 ≤ i ∧ i < xs.length ∧ 0 ≤ j ∧ j < xs.length⌝ ∗ (base ◁ₗ array i32 (xs.map (fun z => z @@ int i32))))
      → ∃ () : Unit, ((decide (i = j)) @@ (boolean (i32))); (base ◁ₗ array i32 (xs.map (fun z => z @@ int i32)))
end spec
end ExampleProject.src.array_pointer_compare.generated_spec
