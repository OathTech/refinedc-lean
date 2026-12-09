import RefinedC.Compat  -- the verifier's library: registers the proof search and the tactics
import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedCExamples.examples.pointers.generated_code
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedCExamples.examples.pointers.generated_code
namespace RefinedCExamples.examples.pointers.generated_spec

/- Generated from [examples/pointers.c]. -/
section spec
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- The specification of [__builtin_ffsll] is the library's (RefinedC.Typing.BuiltinsSpecs), which callers
     are checked against. This source's annotations for it must denote that specification: checked here. -/
  example : (RefinedC.Typing.BuiltinsSpecs.type_of___builtin_ffsll : Int → FnParams GF) = (
    fn(∀ x : Int; (x @@ (int (u64))); True)
      → ∃ () : Unit, ((Z_least_significant_one x + 1) @@ (int (i32))); True) := rfl

  /- Specifications for function [read_int]. -/
  def type_of_read_int : loc × Int → FnParams GF :=
    fn(∀ (p, n) : loc × Int; (p @@ (&own (n @@ (int (i32))))); True)
      → ∃ () : Unit, (n @@ (int (i32))); (p ◁ₗ (n @@ (int (i32))))

  /- Specifications for function [use_read_int]. -/
  def type_of_use_read_int : Unit → FnParams GF :=
    fn(∀ () : Unit; True) → ∃ () : Unit, (void); True

  /- Specifications for function [no_alias]. -/
  def type_of_no_alias : loc × loc → FnParams GF :=
    fn(∀ (p, q) : loc × loc; (p @@ (&own (ty_of_rty (int (i32))))), (q @@ (&own (ty_of_rty (int (i32))))); True)
      → ∃ () : Unit, (void); (p ◁ₗ ((1) @@ (int (i32)))) ∗ (q ◁ₗ (ty_of_rty (int (i32))))

  /- Specifications for function [local_vars]. -/
  def type_of_local_vars : Unit → FnParams GF :=
    fn(∀ () : Unit; (ty_of_rty (builtin_boolean)); True)
      → ∃ () : Unit, (void); True

  /- Specifications for function [ptrs]. -/
  def type_of_ptrs : loc → FnParams GF :=
    fn(∀ p : loc; (ty_of_rty (builtin_boolean)), (p @@ (&own (ty_of_rty (int (i32))))); True)
      → ∃ () : Unit, (void); True

  /- Specifications for function [ptrs2]. -/
  def type_of_ptrs2 : loc → FnParams GF :=
    fn(∀ p : loc; (ty_of_rty (builtin_boolean)), (p @@ (&own (ty_of_rty (int (i32))))); True)
      → ∃ () : Unit, (void); True

  /- Specifications for function [ptr_id]. -/
  def type_of_ptr_id : loc × (RefinedType GF) → FnParams GF :=
    fn(∀ (p, ty) : loc × (RefinedType GF); (p @@ (&own (ty))), (ty_of_rty (int (i32))); True)
      → ∃ () : Unit, (p @@ (&own (ty))); True

  /- Specifications for function [ptr_id_test]. -/
  def type_of_ptr_id_test : Unit → FnParams GF :=
    fn(∀ () : Unit; True) → ∃ () : Unit, (void); ⌜True⌝
end spec
end RefinedCExamples.examples.pointers.generated_spec
