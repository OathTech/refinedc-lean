import RefinedC.Compat  -- the verifier's library: registers the proof search and the tactics
import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedCExamples.extra.t01_side.generated_code
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
import RefinedCExamples.extra.t01_side.t01_side_extra
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedCExamples.extra.t01_side.generated_code
open RefinedCExamples.extra.t01_side.t01_side_extra
namespace RefinedCExamples.extra.t01_side.generated_spec

/- Generated from [extra/t01_side.c]. -/
section spec
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- The specification of [__builtin_ffsll] is the library's (RefinedC.Typing.BuiltinsSpecs), which callers
     are checked against. This source's annotations for it must denote that specification: checked here. -/
  example : (RefinedC.Typing.BuiltinsSpecs.type_of___builtin_ffsll : Int → FnParams GF) = (
    fn(∀ x : Int; (x @@ (int (u64))); True)
      → ∃ () : Unit, ((Z_least_significant_one x + 1) @@ (int (i32))); True) := rfl

  /- Specifications for function [pick_smaller]. -/
  def type_of_pick_smaller : Int × Int → FnParams GF :=
    fn(∀ (a, b) : Int × Int; (a @@ (int (i32))), (b @@ (int (i32))); True)
      → ∃ () : Unit, ((smaller a b) @@ (int (i32))); True

  /- Specifications for function [first_below]. -/
  def type_of_first_below : Int × Int → FnParams GF :=
    fn(∀ (a, b) : Int × Int; (a @@ (int (i32))), (b @@ (int (i32))); ⌜below a b⌝)
      → ∃ () : Unit, ((a) @@ (int (i32))); True
end spec
end RefinedCExamples.extra.t01_side.generated_spec
