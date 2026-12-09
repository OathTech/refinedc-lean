import RefinedC.Lithium.Multiset
import RefinedC

/-! The reverse order of MathlibTests: mathematics before the public assembly. -/

namespace RefinedC.MathlibFirstTests

theorem forall2_implicit {R S : Nat → Nat → Prop} (H : ∀ {a b}, R a b → S a b)
    {xs ys : List Nat} (h : List.Forall₂ R xs ys) : List.Forall₂ S xs ys :=
  RefinedC.Caesium.LeanSupport.Forall2.imp H h

theorem forall2_explicit {R S : Nat → Nat → Prop} (H : ∀ a b, R a b → S a b)
    {xs ys : List Nat} (h : List.Forall₂ R xs ys) : List.Forall₂ S xs ys :=
  RefinedC.Caesium.LeanSupport.Forall2.imp (fun {a b} hab => H a b hab) h

theorem forall2_lengths {R : Nat → Nat → Prop}
    {xs ys : List Nat} (h : List.Forall₂ R xs ys) : xs.length = ys.length :=
  RefinedC.Caesium.LeanSupport.Forall2.length_eq (R := R) (xs := xs) (ys := ys) h

set_option maxHeartbeats 5000 in
@[instance_reducible] def unitWitness : Inhabited (OrderDual Unit) := by
  run_tac RefinedC.Lithium.liTypeclassesEauto

theorem duplicate_count (n : Nat) :
    _root_.Multiset.count n (({n} : RefinedC.Lithium.Multiset.gmultiset Nat) + {n}) = 2 := by
  simp

end RefinedC.MathlibFirstTests
