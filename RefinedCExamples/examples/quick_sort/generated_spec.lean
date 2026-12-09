import RefinedC.Compat  -- the verifier's library: registers the proof search and the tactics
import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedCExamples.examples.quick_sort.generated_code
import RefinedCExamples.examples.quick_sort.quick_sort_lemmas
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedCExamples.examples.quick_sort.generated_code
open RefinedCExamples.examples.quick_sort.quick_sort_lemmas
namespace RefinedCExamples.examples.quick_sort.generated_spec

/- Generated from [examples/quick_sort.c]. -/
section spec
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Specifications for function [partition]. -/
  def type_of_partition : loc × (List Int) × Nat × Nat → FnParams GF :=
    fn(∀ (a, es, lo, hi) : loc × (List Int) × Nat × Nat; (a @@ (&own (array (i32) (es at_type (int i32))))), (lo @@ (int (i32))), (hi @@ (int (i32))); ⌜es ≠ []⌝ ∗ ⌜lo < hi⌝ ∗ ⌜hi < es.length⌝)
      → ∃ (index, pivot, xs) : Nat × Int × (List Int), (index @@ (int (i32))); ⌜lo ≤ index⌝ ∗ ⌜index ≤ hi⌝ ∗ (a ◁ₗ (array (i32) (xs at_type (int i32)))) ∗ ⌜unchanged lo hi xs es⌝ ∗ ⌜List.Perm xs es⌝ ∗ ⌜xs[index]? = some pivot⌝ ∗ ⌜partitioned lo index index hi pivot xs⌝

  /- Specifications for function [qsort]. -/
  def type_of_qsort : loc × (List Int) × Int × Int → FnParams GF :=
    fn(∀ (a, es, lo, hi) : loc × (List Int) × Int × Int; (a @@ (&own (array (i32) (es at_type (int i32))))), (lo @@ (int (i32))), (hi @@ (int (i32))); ⌜lo ≥ 0⌝ ∗ ⌜hi < es.length⌝ ∗ ⌜es.length ≤ max_int i32⌝)
      → ∃ xs : (List Int), (void); (a ◁ₗ (array (i32) (xs at_type (int i32)))) ∗ ⌜unchanged lo hi xs es⌝ ∗ ⌜List.Perm xs es⌝ ∗ ⌜sorted lo hi xs⌝
end spec
end RefinedCExamples.examples.quick_sort.generated_spec
