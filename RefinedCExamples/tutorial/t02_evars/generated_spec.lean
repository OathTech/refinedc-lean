import RefinedC.Compat  -- the verifier's library: registers the proof search and the tactics
import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedCExamples.tutorial.t02_evars.generated_code
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedCExamples.tutorial.t02_evars.generated_code
namespace RefinedCExamples.tutorial.t02_evars.generated_spec

/- Generated from [tutorial/t02_evars.c]. -/
section spec
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Inlined code. -/

  instance (priority := 1001 - 0) simpl_both_20_mult_5 (n : Int) : SimplBoth (20 = n * 5) (n = 4) :=
    fun _ => ⟨⟨by omega, by omega⟩⟩

  /- The specification of [__builtin_ffsll] is the library's (RefinedC.Typing.BuiltinsSpecs), which callers
     are checked against. This source's annotations for it must denote that specification: checked here. -/
  example : (RefinedC.Typing.BuiltinsSpecs.type_of___builtin_ffsll : Int → FnParams GF) = (
    fn(∀ x : Int; (x @@ (int (u64))); True)
      → ∃ () : Unit, ((Z_least_significant_one x + 1) @@ (int (i32))); True) := rfl

  /- Specifications for function [evar_create]. -/
  def type_of_evar_create : Unit → FnParams GF :=
    fn(∀ () : Unit; True) → ∃ n : Int, (void); ⌜n > 0⌝

  /- Specifications for function [evar_create_sidecond]. -/
  def type_of_evar_create_sidecond : Unit → FnParams GF :=
    fn(∀ () : Unit; True)
      → ∃ () : Unit, (void); ⌜∃ n : Int, n > 0⌝

  /- Specifications for function [evar_create_return_int]. -/
  def type_of_evar_create_return_int : Unit → FnParams GF :=
    fn(∀ () : Unit; True) → ∃ n : Int, (n @@ (int (i32))); ⌜n > 0⌝

  /- Specifications for function [evar_instantiate_wrong]. -/
  def type_of_evar_instantiate_wrong : (List Int) → FnParams GF :=
    fn(∀ l : (List Int); True)
      → ∃ lret : (List Int), (void); ⌜lret = List.replicate l.length 0⌝ ∗ ⌜l.length = lret.length⌝

  /- Specifications for function [return_multiple_of_8]. -/
  def type_of_return_multiple_of_8 : Unit → FnParams GF :=
    fn(∀ () : Unit; True)
      → ∃ n : Int, (n @@ (int (i32))); ⌜8 ∣ n⌝

  /- Specifications for function [return_multiple_of_5]. -/
  def type_of_return_multiple_of_5 : Unit → FnParams GF :=
    fn(∀ () : Unit; True) → ∃ n : Int, ((n * 5) @@ (int (i32))); True
end spec
end RefinedCExamples.tutorial.t02_evars.generated_spec
