import RefinedC.Compat  -- the verifier's library: registers the proof search and the tactics
import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedCExamples.tutorial.t01_basic.generated_code
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedCExamples.tutorial.t01_basic.generated_code
namespace RefinedCExamples.tutorial.t01_basic.generated_spec

/- Generated from [tutorial/t01_basic.c]. -/
section spec
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- The specification of [__builtin_ffsll] is the library's (RefinedC.Typing.BuiltinsSpecs), which callers
     are checked against. This source's annotations for it must denote that specification: checked here. -/
  example : (RefinedC.Typing.BuiltinsSpecs.type_of___builtin_ffsll : Int → FnParams GF) = (
    fn(∀ x : Int; (x @@ (int (u64))); True)
      → ∃ () : Unit, ((Z_least_significant_one x + 1) @@ (int (i32))); True) := rfl

  /- Specifications for function [int_id]. -/
  def type_of_int_id : Unit → FnParams GF :=
    fn(∀ () : Unit; (ty_of_rty (int (i32))); True)
      → ∃ () : Unit, (ty_of_rty (int (i32))); True

  /- Specifications for function [int_id2]. -/
  def type_of_int_id2 : Int → FnParams GF :=
    fn(∀ n : Int; (n @@ (int (i32))); True)
      → ∃ () : Unit, (n @@ (int (i32))); True

  /- Specifications for function [add1]. -/
  def type_of_add1 : Int → FnParams GF :=
    fn(∀ n : Int; (n @@ (int (i32))); ⌜n + 1 ≤ max_int i32⌝)
      → ∃ () : Unit, ((n + 1) @@ (int (i32))); True

  /- Specifications for function [min]. -/
  def type_of_min : Int × Int → FnParams GF :=
    fn(∀ (a, b) : Int × Int; (a @@ (int (i32))), (b @@ (int (i32))); True)
      → ∃ () : Unit, ((min a b) @@ (int (i32))); True

  /- Specifications for function [looping_add]. -/
  def type_of_looping_add : Int × Int → FnParams GF :=
    fn(∀ (va, vb) : Int × Int; (va @@ (int (i32))), (vb @@ (int (i32))); ⌜va + vb ≤ max_int i32⌝ ∗ ⌜0 <= va⌝)
      → ∃ () : Unit, ((va + vb) @@ (int (i32))); True

  /- Specifications for function [int_ptrs]. -/
  def type_of_int_ptrs : loc × loc → FnParams GF :=
    fn(∀ (p1, p2) : loc × loc; (p1 @@ (&own (ty_of_rty (int (i32))))), (p2 @@ (&own (ty_of_rty (int (i32))))); True)
      → ∃ () : Unit, (void); (p1 ◁ₗ (ty_of_rty (int (i32)))) ∗ (p2 ◁ₗ (ty_of_rty (int (i32))))

  /- Specifications for function [call_int_ptrs]. -/
  def type_of_call_int_ptrs : Unit → FnParams GF :=
    fn(∀ () : Unit; True) → ∃ () : Unit, (void); ⌜True⌝

  /- Specifications for function [init_int]. -/
  def type_of_init_int : loc → FnParams GF :=
    fn(∀ p : loc; (p @@ (&own (uninit (i32)))); True)
      → ∃ () : Unit, (void); (p ◁ₗ ((1) @@ (int (i32))))

  /- Specifications for function [init_int_test]. -/
  def type_of_init_int_test : loc → FnParams GF :=
    fn(∀ p : loc; (p @@ (&own (uninit (i32)))); True)
      → ∃ () : Unit, (void); True

  /- Specifications for function [struct_test]. -/
  def type_of_struct_test : loc → FnParams GF :=
    fn(∀ p : loc; (p @@ (&own (uninit (struct_basic)))); True)
      → ∃ () : Unit, (void); (p ◁ₗ (struct (struct_basic) [ (2) @@ (int (i32)) , (0) @@ (int (i32)) ]))
end spec
end RefinedCExamples.tutorial.t01_basic.generated_spec
