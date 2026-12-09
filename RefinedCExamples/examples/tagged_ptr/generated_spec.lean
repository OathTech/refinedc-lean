import RefinedC.Compat  -- the verifier's library: registers the proof search and the tactics
import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedCExamples.examples.tagged_ptr.generated_code
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedCExamples.examples.tagged_ptr.generated_code
namespace RefinedCExamples.examples.tagged_ptr.generated_spec

/- Generated from [examples/tagged_ptr.c]. -/
section spec
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Inlined code. -/

  notation "TAG_MOD" => (8 : Nat)

  /- The specification of [__builtin_ffsll] is the library's (RefinedC.Typing.BuiltinsSpecs), which callers
     are checked against. This source's annotations for it must denote that specification: checked here. -/
  example : (RefinedC.Typing.BuiltinsSpecs.type_of___builtin_ffsll : Int → FnParams GF) = (
    fn(∀ x : Int; (x @@ (int (u64))); True)
      → ∃ () : Unit, ((Z_least_significant_one x + 1) @@ (int (i32))); True) := rfl

  /- Specifications for function [tag_of]. -/
  def type_of_tag_of : (loc × Int) × (RefinedType GF) × val → FnParams GF :=
    fn(∀ (r, ty, v) : (loc × Int) × (RefinedType GF) × val; (at_value (v) (r @@ (&tagged (TAG_MOD) (ty)))); (type_alive_own ty))
      → ∃ () : Unit, ((r.2) @@ (int (u8))); (v ◁ᵥ (r @@ (&tagged (TAG_MOD) (ty)))) ∗ ⌜0 ≤ r.2 ∧ r.2 < TAG_MOD⌝

  /- Specifications for function [tag]. -/
  def type_of_tag : (loc × Int) × Int × (RefinedType GF) → FnParams GF :=
    fn(∀ (r, t, ty) : (loc × Int) × Int × (RefinedType GF); (r @@ (&tagged (TAG_MOD) (ty))), (t @@ (int (u8))); ⌜0 ≤ t ∧ t < TAG_MOD⌝ ∗ (type_alive_own ty))
      → ∃ () : Unit, (((r.1, t)) @@ (&tagged (TAG_MOD) (ty))); True

  /- Specifications for function [untag]. -/
  def type_of_untag : (loc × Int) × (RefinedType GF) → FnParams GF :=
    fn(∀ (r, ty) : (loc × Int) × (RefinedType GF); (r @@ (&tagged (TAG_MOD) (ty))); (type_alive_own ty))
      → ∃ () : Unit, ((r.1) @@ (&own (ty))); True

  /- Specifications for function [untag2]. -/
  def type_of_untag2 : (loc × Int) × (RefinedType GF) → FnParams GF :=
    fn(∀ (r, ty) : (loc × Int) × (RefinedType GF); (r @@ (&tagged (TAG_MOD) (ty))); (type_alive_own ty))
      → ∃ () : Unit, ((r.1) @@ (&own (ty))); True

  /- Specifications for function [test]. -/
  def type_of_test : Unit → FnParams GF :=
    fn(∀ () : Unit; True) → ∃ () : Unit, ((0) @@ (int (size_t))); True

  /- Specifications for function [is_aligned]. -/
  def type_of_is_aligned : loc × Int → FnParams GF :=
    fn(∀ (l, n) : loc × Int; (l @@ (&own (n @@ (int (i32))))); True)
      → ∃ () : Unit, ((decide (aligned_to l 8)) @@ (boolean (i32))); (l ◁ₗ (n @@ (int (i32))))
end spec
end RefinedCExamples.examples.tagged_ptr.generated_spec
