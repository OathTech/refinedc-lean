import Cabs_to_ail
import Std.Data.TreeSet.Basic

namespace RefinedCFrontend

/-- Evidence retained from a C member declaration. AIL keeps only its strictest
    specifier and discards even that when constructing a flexible array member. -/
inductive MemberAlignment where
  | bytes (n : Nat)
  | byType

/-- Layout obligations that must survive Cabs desugaring into the exporter. -/
structure SourceLayout where
  memberAlignments : List (CerbLocation.Loc × MemberAlignment) := []
  /-- Cleared only when the translator has checked the typed sizeof operand. -/
  pendingSizeof : Std.TreeSet CerbLocation.Loc := ∅

/-- Read literal integer demands from the same decoder and built-in table as
    Cerberus. Arbitrary folded expressions can depend on unmodeled layouts. -/
private def alignmentLiteral : cabs_expression_ → Option Nat
  | .CabsEconst (.CabsInteger_const literal) => do
    let .IConstant (.ofNat n) _ _ := translate_integer_constant literal | none
    return n
  | .CabsEident id => do
    let .AilEconst (.ConstantInteger (.IConstant (.ofNat n) _ _)) ← translate_builtin_varnames id | none
    return n
  | _ => none

/-- A single type demand is checked on its resolved AIL type. For a list of
    numeric demands the largest is sufficient; zero has no effect in C. -/
def memberAlignmentDemand (specs : List alignment_specifier) : Except String MemberAlignment := do
  if let [.AS_type _] := specs then return .byType
  let mut largest := 0
  for spec in specs do
    let .AS_expr (.CabsExpression _ e) := spec
      | throw "multiple member alignment specifiers involving a type"
    let some n := alignmentLiteral e
      | throw "member alignment expression other than an integer literal or integer built-in"
    largest := max largest n
  return .bytes largest

end RefinedCFrontend
