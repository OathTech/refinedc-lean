import RefinedC.Compat  -- the verifier's library: registers the proof search and the tactics
import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedCExamples.extra.t01_stop.generated_code
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedCExamples.extra.t01_stop.generated_code
namespace RefinedCExamples.extra.t01_stop.generated_spec

/- Generated from [extra/t01_stop.c]. -/
section spec
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- The specification of [__builtin_ffsll] is the library's (RefinedC.Typing.BuiltinsSpecs), which callers
     are checked against. This source's annotations for it must denote that specification: checked here. -/
  example : (RefinedC.Typing.BuiltinsSpecs.type_of___builtin_ffsll : Int → FnParams GF) = (
    fn(∀ x : Int; (x @@ (int (u64))); True)
      → ∃ () : Unit, ((Z_least_significant_one x + 1) @@ (int (i32))); True) := rfl

  /- Specifications for function [int_id_stop]. -/
  def type_of_int_id_stop : Unit → FnParams GF :=
    fn(∀ () : Unit; (ty_of_rty (int (i32))); True)
      → ∃ () : Unit, (ty_of_rty (&own (ty_of_rty (int (i32))))); True
end spec
end RefinedCExamples.extra.t01_stop.generated_spec
