import RefinedC  -- the verifier's library: registers the proof search and the tactics
import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import ExampleProject.src.example.generated_code
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open ExampleProject.src.example.generated_code
namespace ExampleProject.src.example.generated_spec

/- Generated from [src/example.c]. -/
section spec
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Specifications for function [add3]. -/
  def type_of_add3 : Nat × Nat × Nat → FnParams GF :=
    fn(∀ (nx, ny, nz) : Nat × Nat × Nat; (nx @@ (int (u32))), (ny @@ (int (u32))), (nz @@ (int (u32))); ⌜nx + ny ≤ max_int u32⌝ ∗ ⌜(nx + ny) + nz ≤ max_int u32⌝)
      → ∃ () : Unit, ((nx + ny + nz) @@ (int (u32))); True

  /- Specifications for function [main]. -/
  def type_of_main : Unit → FnParams GF :=
    fn(∀ () : Unit; True) → ∃ () : Unit, ((0) @@ (int (i32))); True
end spec
end ExampleProject.src.example.generated_spec
