import RefinedC.Compat  -- the verifier's library: registers the proof search and the tactics
import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedCExamples.examples.wrapping_add.generated_code
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
import RefinedCExamples.examples.wrapping_add.wrapping_rules
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedCExamples.examples.wrapping_add.generated_code
open RefinedCExamples.examples.wrapping_add.wrapping_rules
namespace RefinedCExamples.examples.wrapping_add.generated_spec

/- Generated from [examples/wrapping_add.c]. -/
section spec
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- The specification of [__builtin_ffsll] is the library's (RefinedC.Typing.BuiltinsSpecs), which callers
     are checked against. This source's annotations for it must denote that specification: checked here. -/
  example : (RefinedC.Typing.BuiltinsSpecs.type_of___builtin_ffsll : Int → FnParams GF) = (
    fn(∀ x : Int; (x @@ (int (u64))); True)
      → ∃ () : Unit, ((Z_least_significant_one x + 1) @@ (int (i32))); True) := rfl

  /- Specifications for function [wrapping_add]. -/
  def type_of_wrapping_add : Int × Int × Int → FnParams GF :=
    fn(∀ (a, b, c) : Int × Int × Int; (a @@ (int (size_t))), (b @@ (int (size_t))), (c @@ (int (size_t))); ⌜(b + c < int_modulus size_t)⌝)
      → ∃ () : Unit, ((Z.modulo (a + (b + c)) (int_modulus size_t)) @@ (int (size_t))); True
end spec
end RefinedCExamples.examples.wrapping_add.generated_spec
