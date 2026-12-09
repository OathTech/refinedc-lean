import RefinedC.Compat  -- the verifier's library: registers the proof search and the tactics
import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedCExamples.tutorial.t06_struct.generated_code
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedCExamples.tutorial.t06_struct.generated_code
namespace RefinedCExamples.tutorial.t06_struct.generated_spec

/- Generated from [tutorial/t06_struct.c]. -/
section spec
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Definition of type [color]. -/
  def color_rec : (Nat × Nat × Nat → RefinedType GF) → (Nat × Nat × Nat → RefinedType GF) := (fun _self patt__ =>
    let r := patt__.1;
    let g := patt__.2.1;
    let b := patt__.2.2;
    struct struct_color [
      (r @@ (int (u8))) ,
      (g @@ (int (u8))) ,
      (b @@ (int (u8)))
    ]
  )
  hint_opaque color_rec : typeclass_instances

  @[li_instance] instance color_rec_le : TypeMono (GF := GF) color_rec := by solve_type_proper

  def color : RType GF (Nat × Nat × Nat) := {
    rty r__ := color_rec (type_fixpoint color_rec) r__
  }

  rc_omit_unused [GlobalG GF] in
  theorem color_unfold (patt__ : Nat × Nat × Nat):
    TypeEquiv (GF := GF) (patt__ @@ color) (
      let r := patt__.1;
      let g := patt__.2.1;
      let b := patt__.2.2;
      struct struct_color [
        (r @@ (int (u8))) ,
        (g @@ (int (u8))) ,
        (b @@ (int (u8)))
      ]
    )
  := by apply (type_fixpoint_unfold2 color_rec patt__)

  @[reducible] def color_simplify_hyp_place_inst_generated (patt__ : Nat × Nat × Nat) :=
    [instance simplify_hyp_place_eq _ _ (color_unfold (GF := GF) patt__) with 100]
  attribute [instance 1001 - 0, li_instance] color_simplify_hyp_place_inst_generated
  @[reducible] def color_simplify_goal_place_inst_generated (patt__ : Nat × Nat × Nat) :=
    [instance simplify_goal_place_eq _ _ (color_unfold (GF := GF) patt__) with 100]
  attribute [instance 1001 - 0, li_instance] color_simplify_goal_place_inst_generated

  @[reducible] def color_simplify_hyp_val_inst_generated (patt__ : Nat × Nat × Nat) :=
    [instance simplify_hyp_val_eq _ _ (color_unfold (GF := GF) patt__) with 100]
  attribute [instance 1001 - 0, li_instance] color_simplify_hyp_val_inst_generated
  @[reducible] def color_simplify_goal_val_inst_generated (patt__ : Nat × Nat × Nat) :=
    [instance simplify_goal_val_eq _ _ (color_unfold (GF := GF) patt__) with 100]
  attribute [instance 1001 - 0, li_instance] color_simplify_goal_val_inst_generated

  /- Specifications for function [rgb]. -/
  def type_of_rgb : Nat × Nat × Nat → FnParams GF :=
    fn(∀ (r, g, b) : Nat × Nat × Nat; (r @@ (int (u8))), (g @@ (int (u8))), (b @@ (int (u8))); True)
      → ∃ () : Unit, (((r, g, b)) @@ (color)); True

  /- Specifications for function [red]. -/
  def type_of_red : Nat → FnParams GF :=
    fn(∀ r : Nat; (r @@ (int (u8))); True)
      → ∃ () : Unit, ((((r, 0, 0) : Nat × Nat × Nat)) @@ (color)); True

  /- Specifications for function [green]. -/
  def type_of_green : Nat → FnParams GF :=
    fn(∀ g : Nat; (g @@ (int (u8))); True)
      → ∃ () : Unit, ((((0, g, 0) : Nat × Nat × Nat)) @@ (color)); True

  /- Specifications for function [blue]. -/
  def type_of_blue : Nat → FnParams GF :=
    fn(∀ b : Nat; (b @@ (int (u8))); True)
      → ∃ () : Unit, ((((0, 0, b) : Nat × Nat × Nat)) @@ (color)); True

  /- Specifications for function [getblue]. -/
  def type_of_getblue : Nat × Nat × Nat → FnParams GF :=
    fn(∀ (r, g, b) : Nat × Nat × Nat; (((r, g, b)) @@ (color)); True)
      → ∃ () : Unit, ((b) @@ (int (u8))); True

  /- Specifications for function [set_red]. -/
  def type_of_set_red : loc × (Nat × Nat × Nat) × Nat → FnParams GF :=
    fn(∀ (p, c, r) : loc × (Nat × Nat × Nat) × Nat; (p @@ (&own (c @@ (color)))), (r @@ (int (u8))); True)
      → ∃ () : Unit, (void); (p ◁ₗ (((r, c.2.1, c.2.2)) @@ (color)))

  /- Specifications for function [set_green]. -/
  def type_of_set_green : loc × (Nat × Nat × Nat) × Nat → FnParams GF :=
    fn(∀ (p, c, g) : loc × (Nat × Nat × Nat) × Nat; (p @@ (&own (c @@ (color)))), (g @@ (int (u8))); True)
      → ∃ () : Unit, (void); (p ◁ₗ (((c.1, g, c.2.2)) @@ (color)))

  /- Specifications for function [set_blue]. -/
  def type_of_set_blue : loc × (Nat × Nat × Nat) × Nat → FnParams GF :=
    fn(∀ (p, c, b) : loc × (Nat × Nat × Nat) × Nat; (p @@ (&own (c @@ (color)))), (b @@ (int (u8))); True)
      → ∃ () : Unit, (void); (p ◁ₗ (((c.1, c.2.1, b)) @@ (color)))

  /- Specifications for function [argtest]. -/
  def type_of_argtest : Unit → FnParams GF :=
    fn(∀ () : Unit; True) → ∃ () : Unit, (void); ⌜True⌝
end spec

hint_opaque color_rec : typeclass_instances
hint_opaque color : typeclass_instances
end RefinedCExamples.tutorial.t06_struct.generated_spec
