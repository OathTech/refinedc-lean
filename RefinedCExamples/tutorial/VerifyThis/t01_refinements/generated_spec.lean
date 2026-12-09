import RefinedC.Compat  -- the verifier's library: registers the proof search and the tactics
import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedCExamples.tutorial.VerifyThis.t01_refinements.generated_code
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedCExamples.tutorial.VerifyThis.t01_refinements.generated_code
namespace RefinedCExamples.tutorial.VerifyThis.t01_refinements.generated_spec

/- Generated from [tutorial/VerifyThis/t01_refinements.c]. -/
section spec
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- The specification of [__builtin_ffsll] is the library's (RefinedC.Typing.BuiltinsSpecs), which callers
     are checked against. This source's annotations for it must denote that specification: checked here. -/
  example : (RefinedC.Typing.BuiltinsSpecs.type_of___builtin_ffsll : Int → FnParams GF) = (
    fn(∀ x : Int; (x @@ (int (u64))); True)
      → ∃ () : Unit, ((Z_least_significant_one x + 1) @@ (int (i32))); True) := rfl

  /- Function [avg_1] has been skipped. -/

  /- Specifications for function [avg_2]. -/
  def type_of_avg_2 : Unit → FnParams GF :=
    fn(∀ () : Unit; (ty_of_rty (int (u32))), (ty_of_rty (int (u32))); True)
      → ∃ () : Unit, (ty_of_rty (int (u32))); True

  /- Specifications for function [avg_3]. -/
  def type_of_avg_3 : Unit → FnParams GF :=
    fn(∀ () : Unit; (ty_of_rty (int (u32))), (ty_of_rty (int (u32))); True)
      → ∃ () : Unit, (ty_of_rty (int (u32))); True

  /- Specifications for function [avg_4]. -/
  def type_of_avg_4 : Int × Int → FnParams GF :=
    fn(∀ (na, nb) : Int × Int; (na @@ (int (u32))), (nb @@ (int (u32))); True)
      → ∃ r : Int, (r @@ (int (u32))); ⌜min na nb ≤ r⌝ ∗ ⌜r ≤ max na nb⌝ ∗ ⌜r = Z.div (na + nb) 2⌝

  /- Specifications for function [avg_5]. -/
  def type_of_avg_5 : Int × Int → FnParams GF :=
    fn(∀ (na, nb) : Int × Int; (na @@ (int (u32))), (nb @@ (int (u32))); True)
      → ∃ () : Unit, ((Z.div (na + nb) 2) @@ (int (u32))); True
end spec
end RefinedCExamples.tutorial.VerifyThis.t01_refinements.generated_spec
