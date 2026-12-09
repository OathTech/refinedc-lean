import RefinedC.Compat  -- the verifier's library: registers the proof search and the tactics
import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedCExamples.examples.intptr.generated_code
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedCExamples.examples.intptr.generated_code
namespace RefinedCExamples.examples.intptr.generated_spec

/- Generated from [examples/intptr.c]. -/
section spec
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- The specification of [__builtin_ffsll] is the library's (RefinedC.Typing.BuiltinsSpecs), which callers
     are checked against. This source's annotations for it must denote that specification: checked here. -/
  example : (RefinedC.Typing.BuiltinsSpecs.type_of___builtin_ffsll : Int → FnParams GF) = (
    fn(∀ x : Int; (x @@ (int (u64))); True)
      → ∃ () : Unit, ((Z_least_significant_one x + 1) @@ (int (i32))); True) := rfl

  /- Specifications for function [int_ptr1]. -/
  def type_of_int_ptr1 : loc → FnParams GF :=
    fn(∀ l : loc; (l @@ (&own (ty_of_rty (int (i32))))); True)
      → ∃ () : Unit, (l @@ (intptr (uintptr_t))); True

  /- Specifications for function [int_ptr2]. -/
  def type_of_int_ptr2 : loc → FnParams GF :=
    fn(∀ l : loc; (l @@ (&own (ty_of_rty (int (i32))))); True)
      → ∃ () : Unit, ((l.2) @@ (int (uintptr_t))); True

  /- Specifications for function [int_ptr3]. -/
  def type_of_int_ptr3 : loc → FnParams GF :=
    fn(∀ l : loc; (l @@ (&own (ty_of_rty (int (i32))))); True)
      → ∃ () : Unit, ((l.2) @@ (int (uintptr_t))); True

  /- Specifications for function [min_ptr_val1]. -/
  def type_of_min_ptr_val1 : loc × loc → FnParams GF :=
    fn(∀ (p1, p2) : loc × loc; (p1 @@ (&own (ty_of_rty (int (i32))))), (p2 @@ (&own (ty_of_rty (int (i32))))); True)
      → ∃ () : Unit, ((min p1.2 p2.2) @@ (int (uintptr_t))); True

  /- Specifications for function [min_ptr_val2]. -/
  def type_of_min_ptr_val2 : loc × loc → FnParams GF :=
    fn(∀ (p1, p2) : loc × loc; (p1 @@ (&own (ty_of_rty (int (i32))))), (p2 @@ (&own (ty_of_rty (int (i32))))); True)
      → ∃ () : Unit, ((bif decide (p1.2 ≤ p2.2) then p1 else p2) @@ (intptr (uintptr_t))); True

  /- Specifications for function [pointer_to_integer_comp_det]. -/
  def type_of_pointer_to_integer_comp_det : Unit → FnParams GF :=
    fn(∀ () : Unit; True) → ∃ () : Unit, (void); (True)

  /- Specifications for function [roundtrip1]. -/
  def type_of_roundtrip1 : loc → FnParams GF :=
    fn(∀ p : loc; (p @@ (&own (ty_of_rty (int (i32))))); True)
      → ∃ () : Unit, (p @@ (&own (place (p)))); True

  /- Specifications for function [roundtrip2]. -/
  def type_of_roundtrip2 : loc → FnParams GF :=
    fn(∀ p : loc; (p @@ (&own (ty_of_rty (int (i32))))); True)
      → ∃ id : prov, (((id, p.2)) @@ (&own (place ((id, p.2))))); True

  /- Specifications for function [roundtrip3]. -/
  def type_of_roundtrip3 : loc × Int → FnParams GF :=
    fn(∀ (p, n) : loc × Int; (p @@ (&own (n @@ (int (i32))))); True)
      → ∃ () : Unit, (p @@ (&own (n @@ (int (i32))))); True

  /- Specifications for function [roundtrip_and_read1]. -/
  def type_of_roundtrip_and_read1 : loc × Int → FnParams GF :=
    fn(∀ (l, n) : loc × Int; (l @@ (&own (n @@ (int (i32))))); True)
      → ∃ () : Unit, (n @@ (int (i32))); (l ◁ₗ (n @@ (int (i32))))

  /- Specifications for function [roundtrip_and_read2]. -/
  def type_of_roundtrip_and_read2 : loc × Int → FnParams GF :=
    fn(∀ (l, n) : loc × Int; (l @@ (&own (n @@ (int (i32))))); True)
      → ∃ () : Unit, (n @@ (int (i32))); (l ◁ₗ (n @@ (int (i32))))

  /- Specifications for function [roundtrip_and_read3]. -/
  def type_of_roundtrip_and_read3 : loc × Int → FnParams GF :=
    fn(∀ (p, n) : loc × Int; (p @@ (&own (n @@ (int (i32))))); True)
      → ∃ () : Unit, (n @@ (int (i32))); (p ◁ₗ (n @@ (int (i32))))

  /- Specifications for function [roundtrip_and_read4]. -/
  def type_of_roundtrip_and_read4 : loc × Int → FnParams GF :=
    fn(∀ (p, n) : loc × Int; (p @@ (&own (n @@ (int (i32))))); True)
      → ∃ () : Unit, (n @@ (int (i32))); (p ◁ₗ (n @@ (int (i32))))

  /- Specifications for function [roundtrip_and_read_past_the_end]. -/
  def type_of_roundtrip_and_read_past_the_end : Unit → FnParams GF :=
    fn(∀ () : Unit; True) → ∃ () : Unit, ((0) @@ (int (i32))); True

  /- Specifications for function [roundtrip_and_read_past_the_end_copy_alloc_id]. -/
  def type_of_roundtrip_and_read_past_the_end_copy_alloc_id : Unit → FnParams GF :=
    fn(∀ () : Unit; True) → ∃ () : Unit, ((0) @@ (int (i32))); True

  /- Specifications for function [cast_NULL]. -/
  def type_of_cast_NULL : Unit → FnParams GF :=
    fn(∀ () : Unit; True) → ∃ () : Unit, ((0) @@ (int (i32))); True
end spec
end RefinedCExamples.examples.intptr.generated_spec
