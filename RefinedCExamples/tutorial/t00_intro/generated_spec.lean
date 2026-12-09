import RefinedC.Compat  -- the verifier's library: registers the proof search and the tactics
import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedCExamples.tutorial.t00_intro.generated_code
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
import RefinedCExamples.tutorial.t00_intro.binary_search_defs
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedCExamples.tutorial.t00_intro.generated_code
open RefinedCExamples.tutorial.t00_intro.binary_search_defs
namespace RefinedCExamples.tutorial.t00_intro.generated_spec

/- Generated from [tutorial/t00_intro.c]. -/
section spec
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- The specification of [__builtin_ffsll] is the library's (RefinedC.Typing.BuiltinsSpecs), which callers
     are checked against. This source's annotations for it must denote that specification: checked here. -/
  example : (RefinedC.Typing.BuiltinsSpecs.type_of___builtin_ffsll : Int → FnParams GF) = (
    fn(∀ x : Int; (x @@ (int (u64))); True)
      → ∃ () : Unit, ((Z_least_significant_one x + 1) @@ (int (i32))); True) := rfl

  /- Specifications for function [binary_search]. -/
  def type_of_binary_search : (List Int) × Int × loc → FnParams GF :=
    fn(∀ (ls, x, p) : (List Int) × Int × loc; (p @@ (&own (array (i32) (ls at_type int i32)))), ((ls.length) @@ (int (i32))), (x @@ (int (i32))); ⌜List.Pairwise (· ≤ ·) ls⌝)
      → ∃ () : Unit, ((x ∈ ls) @@ (optional (∃ₜ i : Nat, constrained (i @@ (int (i32))) iprop(⌜ls[i]? = some x⌝)) ((-1) @@ (int (i32))))); (p ◁ₗ (array (i32) (ls at_type int i32)))
end spec
end RefinedCExamples.tutorial.t00_intro.generated_spec
