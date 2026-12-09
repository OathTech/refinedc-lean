import RefinedC.Compat  -- the verifier's library: registers the proof search and the tactics
import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedCExamples.tutorial.t07_arrays.generated_code
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
import RefinedCExamples.tutorial.t07_arrays.t07_arrays_extra
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedCExamples.tutorial.t07_arrays.generated_code
open RefinedCExamples.tutorial.t07_arrays.t07_arrays_extra
namespace RefinedCExamples.tutorial.t07_arrays.generated_spec

/- Generated from [tutorial/t07_arrays.c]. -/
section spec
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- The specification of [__builtin_ffsll] is the library's (RefinedC.Typing.BuiltinsSpecs), which callers
     are checked against. This source's annotations for it must denote that specification: checked here. -/
  example : (RefinedC.Typing.BuiltinsSpecs.type_of___builtin_ffsll : Int → FnParams GF) = (
    fn(∀ x : Int; (x @@ (int (u64))); True)
      → ∃ () : Unit, ((Z_least_significant_one x + 1) @@ (int (i32))); True) := rfl

  /- Specifications for function [permute]. -/
  def type_of_permute : loc × (List Int) × Nat × Nat × Int × Int → FnParams GF :=
    fn(∀ (ar, elts, i, j, v1, v2) : loc × (List Int) × Nat × Nat × Int × Int; (ar @@ (&own (array (i32) (elts at_type (int i32))))), (i @@ (int (i32))), (j @@ (int (i32))); ⌜elts[i]? = some v1⌝ ∗ ⌜elts[j]? = some v2⌝ ∗ ⌜i ≠ j⌝)
      → ∃ () : Unit, (void); (ar ◁ₗ (array (i32) ((<[j := v1]> (<[i := v2]> elts)) at_type (int i32))))

  /- Specifications for function [use_permute]. -/
  def type_of_use_permute : loc × (List Int) × Nat → FnParams GF :=
    fn(∀ (ar, elts, n) : loc × (List Int) × Nat; (ar @@ (&own (array (i32) (elts at_type (int i32))))), (n @@ (int (i32))); ⌜2 < (elts.length : Int)⌝)
      → ∃ () : Unit, (void); (ar ◁ₗ (array (i32) (elts at_type (int i32))))

  /- Specifications for function [min_array]. -/
  def type_of_min_array : loc × (List Int) × Nat → FnParams GF :=
    fn(∀ (ar, elts, n) : loc × (List Int) × Nat; (ar @@ (&own (array (i32) (elts at_type (int i32))))), (n @@ (int (i32))); ⌜n ≤ elts.length⌝)
      → ∃ () : Unit, ((n ≠ 0) @@ (optional (∃ₜ i : Nat, constrained (i @@ (int (i32))) iprop(⌜index_of_min_list_Z (elts.take n) i⌝)) ((-1) @@ (int (i32))))); (ar ◁ₗ (array (i32) (elts at_type (int i32))))
end spec
end RefinedCExamples.tutorial.t07_arrays.generated_spec
