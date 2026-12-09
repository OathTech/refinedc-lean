import RefinedC.Compat  -- the verifier's library: registers the proof search and the tactics
import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedCExamples.examples.flags.generated_code
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedCExamples.examples.flags.generated_code
namespace RefinedCExamples.examples.flags.generated_spec

/- Generated from [examples/flags.c]. -/
section spec
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Inlined code. -/

  structure Flags where
    flag1 : Bool
    flag2 : Bool

  def nat_encodes_flags (n : Int) (fs : Flags) : Prop :=
    Z.testbit n 0 = fs.flag1 ∧
    Z.testbit n 1 = fs.flag2 ∧
    ∀ k : Int, k > 1 → ¬ Z.testbit n k

  /- Definition of type [flags]. -/
  def flags_rec : (Flags → RefinedType GF) → (Flags → RefinedType GF) := (fun _self f =>
    ∃ₜ (n : Nat),
    constrained (struct struct_flags [
      (n @@ (int (u8)))
    ]) iprop(
      ⌜nat_encodes_flags n f⌝
    )
  )
  hint_opaque flags_rec : typeclass_instances

  @[li_instance] instance flags_rec_le : TypeMono (GF := GF) flags_rec := by solve_type_proper

  -- upstream's name repeats its module's namespace component; iris-lean's dupNamespace linter is off for this declaration only
  set_option linter.iris.dupNamespace false in
  def flags : RType GF (Flags) := {
    rty r__ := flags_rec (type_fixpoint flags_rec) r__
  }

  rc_omit_unused [GlobalG GF] in
  theorem flags_unfold (f : Flags):
    TypeEquiv (GF := GF) (f @@ flags) (
      ∃ₜ (n : Nat),
      constrained (struct struct_flags [
        (n @@ (int (u8)))
      ]) iprop(
        ⌜nat_encodes_flags n f⌝
      )
    )
  := by apply (type_fixpoint_unfold2 flags_rec f)

  @[reducible] def flags_simplify_hyp_place_inst_generated (f : Flags) :=
    [instance simplify_hyp_place_eq _ _ (flags_unfold (GF := GF) f) with 100]
  attribute [instance 1001 - 0, li_instance] flags_simplify_hyp_place_inst_generated
  @[reducible] def flags_simplify_goal_place_inst_generated (f : Flags) :=
    [instance simplify_goal_place_eq _ _ (flags_unfold (GF := GF) f) with 100]
  attribute [instance 1001 - 0, li_instance] flags_simplify_goal_place_inst_generated

  @[reducible] def flags_simplify_hyp_val_inst_generated (f : Flags) :=
    [instance simplify_hyp_val_eq _ _ (flags_unfold (GF := GF) f) with 100]
  attribute [instance 1001 - 0, li_instance] flags_simplify_hyp_val_inst_generated
  @[reducible] def flags_simplify_goal_val_inst_generated (f : Flags) :=
    [instance simplify_goal_val_eq _ _ (flags_unfold (GF := GF) f) with 100]
  attribute [instance 1001 - 0, li_instance] flags_simplify_goal_val_inst_generated

  /- Specifications for function [sum]. -/
  def type_of_sum : Flags × Nat × Nat → FnParams GF :=
    fn(∀ (fs, n1, n2) : Flags × Nat × Nat; (fs @@ (flags)), (n1 @@ (int (u32))), (n2 @@ (int (u32))); ⌜(n1 : Int) + n2 ≤ max_int u32⌝)
      → ∃ () : Unit, (((if fs.flag1 then n1 else 0) + (if fs.flag2 then n2 else 0)) @@ (int (u32))); True
end spec

hint_opaque flags_rec : typeclass_instances
hint_opaque flags : typeclass_instances
end RefinedCExamples.examples.flags.generated_spec
