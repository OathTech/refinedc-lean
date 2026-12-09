module

public import Iris.Std.List

/-!
Stable project names for the two `List.Forall₂` lemmas declared by both Iris and
Mathlib with different binder conventions. Forward fully explicitly so neither
the source interface nor the proof depends on the winning import's binder names
or implicitness. The dependency declarations themselves remain unchanged.
-/

public section

namespace RefinedC.Caesium.LeanSupport.Forall2

universe u v
variable {α : Type u} {β : Type v} {R S : α → β → Prop}

/-- Equal lengths, with project-owned names for the list arguments. -/
theorem length_eq {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys) :
    xs.length = ys.length :=
  @List.Forall₂.length_eq α β R xs ys h

/-- Map the relation, retaining Iris's implicit element arguments. -/
theorem imp (H : ∀ {a b}, R a b → S a b) {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) : List.Forall₂ S xs ys :=
  @List.Forall₂.imp α β R S (@H) xs ys h

end RefinedC.Caesium.LeanSupport.Forall2
