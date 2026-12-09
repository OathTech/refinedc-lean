import RefinedC.Compat  -- the verifier's library: registers the proof search and the tactics
import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedCExamples.examples.queue.generated_code
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
import RefinedC.Typing.Malloc
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedCExamples.examples.queue.generated_code
namespace RefinedCExamples.examples.queue.generated_spec

/- Generated from [examples/queue.c]. -/
section spec
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [MallocG GF]

  /- Definition of type [queue_elem]. -/
  def queue_elem_rec : ((RefinedType GF) × (RefinedType GF) → RefinedType GF) → ((RefinedType GF) × (RefinedType GF) → RefinedType GF) := (fun _self patt__ =>
    let ty := patt__.1;
    let cont := patt__.2;
    (ty_of_rty (&own (malloced (ly_size struct_queue_elem) (
      struct struct_queue_elem [
        (ty_of_rty (&own (ty))) ,
        (cont)
      ]
    ))))
  )
  hint_opaque queue_elem_rec : typeclass_instances

  @[li_instance] instance queue_elem_rec_le : TypeMono (GF := GF) queue_elem_rec := by solve_type_proper

  def queue_elem (cont : RefinedType GF) : RType GF ((RefinedType GF)) := {
    rty r__ := queue_elem_rec (type_fixpoint queue_elem_rec) (r__, cont)
  }

  rc_omit_unused [GlobalG GF] in
  theorem queue_elem_unfold (cont : RefinedType GF) (ty : (RefinedType GF)):
    TypeEquiv (GF := GF) (ty @@ queue_elem cont) (
      (ty_of_rty (&own (malloced (ly_size struct_queue_elem) (
        struct struct_queue_elem [
          (ty_of_rty (&own (ty))) ,
          (cont)
        ]
      ))))
    )
  := by apply (type_fixpoint_unfold2 queue_elem_rec (ty, cont))

  @[reducible] def queue_elem_simplify_hyp_place_inst_generated (cont : RefinedType GF) (ty : (RefinedType GF)) :=
    [instance simplify_hyp_place_eq _ _ (queue_elem_unfold (GF := GF) (cont : RefinedType GF) ty) with 100]
  attribute [instance 1001 - 0, li_instance] queue_elem_simplify_hyp_place_inst_generated
  @[reducible] def queue_elem_simplify_goal_place_inst_generated (cont : RefinedType GF) (ty : (RefinedType GF)) :=
    [instance simplify_goal_place_eq _ _ (queue_elem_unfold (GF := GF) (cont : RefinedType GF) ty) with 100]
  attribute [instance 1001 - 0, li_instance] queue_elem_simplify_goal_place_inst_generated

  @[reducible] def queue_elem_simplify_hyp_val_inst_generated (cont : RefinedType GF) (ty : (RefinedType GF)) :=
    [instance simplify_hyp_val_eq _ _ (queue_elem_unfold (GF := GF) (cont : RefinedType GF) ty) with 100]
  attribute [instance 1001 - 0, li_instance] queue_elem_simplify_hyp_val_inst_generated
  @[reducible] def queue_elem_simplify_goal_val_inst_generated (cont : RefinedType GF) (ty : (RefinedType GF)) :=
    [instance simplify_goal_val_eq _ _ (queue_elem_unfold (GF := GF) (cont : RefinedType GF) ty) with 100]
  attribute [instance 1001 - 0, li_instance] queue_elem_simplify_goal_val_inst_generated

  /- Definition of type [queue]. -/
  def queue_rec : ((List (RefinedType GF)) → RefinedType GF) → ((List (RefinedType GF)) → RefinedType GF) := (fun _self tys =>
    (∃ₜ p, own_constrained (tyown_constraint (p) (null)) (ty_of_rty (&own (
      struct struct_queue [
        (ty_of_rty (tyfold (tys.map (fun ty x => ty @@ queue_elem x)) (place (p)))) ,
        (ty_of_rty (&own (place (p))))
      ]
    ))))
  )
  hint_opaque queue_rec : typeclass_instances

  @[li_instance] instance queue_rec_le : TypeMono (GF := GF) queue_rec := by solve_type_proper

  -- upstream's name repeats its module's namespace component; iris-lean's dupNamespace linter is off for this declaration only
  set_option linter.iris.dupNamespace false in
  def queue : RType GF ((List (RefinedType GF))) := {
    rty r__ := queue_rec (type_fixpoint queue_rec) r__
  }

  rc_omit_unused [GlobalG GF] in
  theorem queue_unfold (tys : (List (RefinedType GF))):
    TypeEquiv (GF := GF) (tys @@ queue) (
      (∃ₜ p, own_constrained (tyown_constraint (p) (null)) (ty_of_rty (&own (
        struct struct_queue [
          (ty_of_rty (tyfold (tys.map (fun ty x => ty @@ queue_elem x)) (place (p)))) ,
          (ty_of_rty (&own (place (p))))
        ]
      ))))
    )
  := by apply (type_fixpoint_unfold2 queue_rec tys)

  @[reducible] def queue_simplify_hyp_place_inst_generated (tys : (List (RefinedType GF))) :=
    [instance simplify_hyp_place_eq _ _ (queue_unfold (GF := GF) tys) with 100]
  attribute [instance 1001 - 0, li_instance] queue_simplify_hyp_place_inst_generated
  @[reducible] def queue_simplify_goal_place_inst_generated (tys : (List (RefinedType GF))) :=
    [instance simplify_goal_place_eq _ _ (queue_unfold (GF := GF) tys) with 100]
  attribute [instance 1001 - 0, li_instance] queue_simplify_goal_place_inst_generated

  @[reducible] def queue_simplify_hyp_val_inst_generated (tys : (List (RefinedType GF))) :=
    [instance simplify_hyp_val_eq _ _ (queue_unfold (GF := GF) tys) with 100]
  attribute [instance 1001 - 0, li_instance] queue_simplify_hyp_val_inst_generated
  @[reducible] def queue_simplify_goal_val_inst_generated (tys : (List (RefinedType GF))) :=
    [instance simplify_goal_val_eq _ _ (queue_unfold (GF := GF) tys) with 100]
  attribute [instance 1001 - 0, li_instance] queue_simplify_goal_val_inst_generated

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

  /- Specifications for function [init_queue]. -/
  def type_of_init_queue : Unit → FnParams GF :=
    fn(∀ () : Unit; True) → ∃ () : Unit, (([]) @@ (queue)); True

  /- Specifications for function [is_empty]. -/
  def type_of_is_empty : loc × (List (RefinedType GF)) → FnParams GF :=
    fn(∀ (p, tys) : loc × (List (RefinedType GF)); (p @@ (&own ((tys) @@ (queue)))); True)
      → ∃ () : Unit, ((decide (tys ≠ [])) @@ (builtin_boolean)); (p ◁ₗ ((tys) @@ (queue)))

  /- Specifications for function [enqueue]. -/
  def type_of_enqueue : loc × (List (RefinedType GF)) × (RefinedType GF) → FnParams GF :=
    fn(∀ (p, tys, ty) : loc × (List (RefinedType GF)) × (RefinedType GF); (p @@ (&own ((tys) @@ (queue)))), (ty_of_rty (&own (ty))); True)
      → ∃ () : Unit, (void); (p ◁ₗ ((tys ++ [ty]) @@ (queue)))

  /- Specifications for function [dequeue]. -/
  def type_of_dequeue : loc × (List (RefinedType GF)) → FnParams GF :=
    fn(∀ (p, tys) : loc × (List (RefinedType GF)); (p @@ (&own ((tys) @@ (queue)))); True)
      → ∃ () : Unit, ((maybe2_cons tys) @@ (optionalO (fun patt__ =>
        let ty := patt__.1;
        let _ := patt__.2;
        ty_of_rty (&own (ty)) ) null)); (p ◁ₗ ((tys.tail) @@ (queue)))
end spec

hint_opaque queue_elem_rec : typeclass_instances
hint_opaque queue_elem : typeclass_instances
hint_opaque queue_rec : typeclass_instances
hint_opaque queue : typeclass_instances
end RefinedCExamples.examples.queue.generated_spec
