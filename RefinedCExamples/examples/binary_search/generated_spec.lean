import RefinedC.Compat  -- the verifier's library: registers the proof search and the tactics
import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedCExamples.examples.binary_search.generated_code
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
import RefinedC.Typing.Malloc
import RefinedCExamples.examples.binary_search.binary_search_extra
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedCExamples.examples.binary_search.generated_code
open RefinedCExamples.examples.binary_search.binary_search_extra
namespace RefinedCExamples.examples.binary_search.generated_spec

/- Generated from [examples/binary_search.c]. -/
section spec
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [MallocG GF]

  /- The specification of [__builtin_ffsll] is the library's (RefinedC.Typing.BuiltinsSpecs), which callers
     are checked against. This source's annotations for it must denote that specification: checked here. -/
  example : (RefinedC.Typing.BuiltinsSpecs.type_of___builtin_ffsll : Int → FnParams GF) = (
    fn(∀ x : Int; (x @@ (int (u64))); True)
      → ∃ () : Unit, ((Z_least_significant_one x + 1) @@ (int (i32))); True) := rfl

  /- Specifications for function [safe_exit]. -/
  def type_of_safe_exit : Unit → FnParams GF :=
    fn(∀ () : Unit; True) → ∃ () : Unit, (void); ⌜False⌝

  /- Specifications for function [malloc]. -/
  def type_of_malloc : Int → FnParams GF :=
    fn(∀ n : Int; (n @@ (int (size_t))); True)
      → ∃ () : Unit, (ty_of_rty (optionalO (fun _ : Unit =>
        ty_of_rty (&own (malloced (n) (uninit (ly_max_align n.toNat))))
      ) (null))); True

  /- Specifications for function [free]. -/
  def type_of_free : Int → FnParams GF :=
    fn(∀ n : Int; (ty_of_rty (&own (malloced_early (n) (uninit (ly_max_align n.toNat))))); True)
      → ∃ () : Unit, (void); True

  /- Specifications for function [xmalloc]. -/
  def type_of_xmalloc : Int → FnParams GF :=
    fn(∀ n : Int; (n @@ (int (size_t))); True)
      → ∃ () : Unit, (ty_of_rty (&own (malloced (n) (uninit (ly_max_align n.toNat))))); True

  /- Specifications for function [binary_search]. -/
  def type_of_binary_search : (Int → Int → Prop) × (List (loc × Int)) × Int × loc × (Int → RefinedType GF) × loc → FnParams GF :=
    fn(∀ (R, ls, x, p, ty, px) : (Int → Int → Prop) × (List (loc × Int)) × Int × loc × (Int → RefinedType GF) × loc; (ty_of_rty (function_ptr (fn(∀ (x, y, px, py) : Int × Int × loc × loc; px @@ &own (ty x), py @@ &own (ty y); True) → ∃ b : Bool, b @@ builtin_boolean; px ◁ₗ ty x ∗ py ◁ₗ ty y ∗ ⌜b = true ↔ R x y⌝))), (p @@ (&own (array (void*) (ls.map (fun x => (x.1 @@ &own (ty x.2) : RefinedType GF)))))), ((ls.length) @@ (int (size_t))), (px @@ (&own (ty x))); ⌜List.Pairwise R (ls.map Prod.snd)⌝ ∗ ⌜Transitive R⌝)
      → ∃ n : Nat, (n @@ (int (size_t))); ⌜∀ i y, i < n → (ls.map Prod.snd)[i]? = some y → R y x⌝ ∗ ⌜∀ i y, n ≤ i → (ls.map Prod.snd)[i]? = some y → ¬ R y x⌝ ∗ (p ◁ₗ (array (void*) (ls.map (fun x => (x.1 @@ &own (ty x.2) : RefinedType GF))))) ∗ (px ◁ₗ (ty (x)))

  /- Specifications for function [compare_int]. -/
  def type_of_compare_int : Int × Int × loc × loc → FnParams GF :=
    fn(∀ (x, y, px, py) : Int × Int × loc × loc; (px @@ (&own (x @@ (int (size_t))))), (py @@ (&own (y @@ (int (size_t))))); True)
      → ∃ b : Bool, (b @@ (builtin_boolean)); (px ◁ₗ (x @@ (int (size_t)))) ∗ (py ◁ₗ (y @@ (int (size_t)))) ∗ ⌜b = true ↔ x ≤ y⌝

  /- Specifications for function [test]. -/
  def type_of_test : Unit → FnParams GF :=
    fn(∀ () : Unit; ⌜True⌝) → ∃ () : Unit, (void); True
end spec
end RefinedCExamples.examples.binary_search.generated_spec
