import RefinedC.Compat  -- the verifier's library: registers the proof search and the tactics
import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedCExamples.tutorial.t09_switch.generated_code
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedCExamples.tutorial.t09_switch.generated_code
namespace RefinedCExamples.tutorial.t09_switch.generated_spec

/- Generated from [tutorial/t09_switch.c]. -/
section spec
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- The specification of [__builtin_ffsll] is the library's (RefinedC.Typing.BuiltinsSpecs), which callers
     are checked against. This source's annotations for it must denote that specification: checked here. -/
  example : (RefinedC.Typing.BuiltinsSpecs.type_of___builtin_ffsll : Int → FnParams GF) = (
    fn(∀ x : Int; (x @@ (int (u64))); True)
      → ∃ () : Unit, ((Z_least_significant_one x + 1) @@ (int (i32))); True) := rfl

  /- Specifications for function [test_switch]. -/
  def type_of_test_switch : Nat → FnParams GF :=
    fn(∀ i : Nat; (i @@ (int (i32))); True)
      → ∃ () : Unit, (((bif decide (i ≤ 4) then 4 else i : Nat)) @@ (int (i32))); True

  /- Specifications for function [test_switch_default]. -/
  def type_of_test_switch_default : Nat → FnParams GF :=
    fn(∀ i : Nat; (i @@ (int (i32))); ⌜(i : Int) + 1 ≤ max_int i32⌝)
      → ∃ () : Unit, (((bif decide (i ≤ 4) then 5 else i + 1 : Nat)) @@ (int (i32))); True

  /- Specifications for function [incr_less_than_5]. -/
  def type_of_incr_less_than_5 : Nat → FnParams GF :=
    fn(∀ i : Nat; (i @@ (int (i32))); True)
      → ∃ () : Unit, (((bif decide (i ≤ 4) then i + 1 else i : Nat)) @@ (int (i32))); True

  /- Specifications for function [duffs_identity]. -/
  def type_of_duffs_identity : Int → FnParams GF :=
    fn(∀ i : Int; (i @@ (int (i32))); ⌜0 < i⌝ ∗ ⌜i + 3 ≤ max_int i32⌝)
      → ∃ () : Unit, (i @@ (int (i32))); True
end spec
end RefinedCExamples.tutorial.t09_switch.generated_spec
