import RefinedC
import RefinedC.Lithium.Multiset
import Plausible.Sampleable

/-!
Mathlib compatibility through the public assembly and explicit model import.
The small budget catches repeated synonym-instance application. Ordinary nested
collections and composed wrappers must work without library-specific opacity
entries; the wrapped goals also check that the instances retain their uses.
-/

open RefinedC.Lithium

namespace RefinedC.MathlibTests

-- These calls must elaborate with either dependency's binder metadata loaded.
-- MathlibFirstTests repeats them with the public assembly imported last.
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
@[instance_reducible] def unitWitness : Inhabited Unit := by run_tac liTypeclassesEauto

set_option maxHeartbeats 5000 in
@[instance_reducible] def orderDualWitness : Inhabited (OrderDual Unit) := by run_tac liTypeclassesEauto

set_option maxHeartbeats 5000 in
@[instance_reducible] def noShrinkWitness : Inhabited (Plausible.NoShrink Unit) := by run_tac liTypeclassesEauto

set_option maxHeartbeats 5000 in
@[instance_reducible] def nestedListWitness : Inhabited (List (List Nat)) := by run_tac liTypeclassesEauto

set_option maxHeartbeats 5000 in
@[instance_reducible] def optionListWitness : Inhabited (Option (List Nat)) := by run_tac liTypeclassesEauto

set_option maxHeartbeats 5000 in
@[instance_reducible] def multisetListWitness : Inhabited (List (Multiset Nat)) := by run_tac liTypeclassesEauto

set_option maxHeartbeats 5000 in
@[instance_reducible] def composedWrapperWitness : Inhabited (Plausible.NoShrink (OrderDual Unit)) := by
  run_tac liTypeclassesEauto

set_option maxHeartbeats 5000 in
@[instance_reducible] def reversedWrapperWitness : Inhabited (OrderDual (Plausible.NoShrink Unit)) := by
  run_tac liTypeclassesEauto

-- The allocator's additive union preserves occurrences, including equal sizes.
-- Membership-only sets would accept the second equality and lose a chunk.
open RefinedC.Lithium.Multiset in
theorem duplicate_count (n : Nat) :
    _root_.Multiset.count n (({n} : gmultiset Nat) + {n}) = 2 := by
  simp

open RefinedC.Lithium.Multiset in
theorem duplicate_ne_singleton (n : Nat) :
    ({n} : gmultiset Nat) + {n} ≠ {n} := by
  intro h
  have := congrArg (_root_.Multiset.count n) h
  simp at this

end RefinedC.MathlibTests
