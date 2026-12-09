import RefinedC.Compat  -- the verifier's library: registers the proof search and the tactics
import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedCExamples.examples.btree.generated_code
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
import RefinedC.Typing.Malloc
import RefinedCExamples.examples.btree.btree_extra
import RefinedCExamples.examples.btree.btree_extra
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedCExamples.examples.btree.generated_code
open RefinedCExamples.examples.btree.btree_extra
namespace RefinedCExamples.examples.btree.generated_spec

/- Generated from [examples/btree.c]. -/
section spec
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]
  variable [MallocG GF]

  /- Inlined code. -/

  -- B-tree order, should match the defined ORDER in C.
  def ORDER : Nat := 5

  /- Definition of type [btree_t]. -/
  def btree_t_rec : ((btree_rfmt GF) → RefinedType GF) → ((btree_rfmt GF) → RefinedType GF) := (fun _self r =>
    (∃ₜ patt__ : Nat × List Int × List (RefinedType GF) × List (btree_rfmt GF), let n := patt__.1;
    let ks := patt__.2.1;
    let vs := patt__.2.2.1;
    let cs := patt__.2.2.2;
    constrained ((br_map r ≠ ∅) @@ (optional (ty_of_rty (&own (
      constrained (struct struct_btree [
        (n @@ (int (i32))) ,
        (array_p (i32) (ks at_type int i32) (ORDER - 1 - n)) ,
        (array_p (void*) ((fun ty => (ty_of_rty (&own ty) : RefinedType GF)) <$> vs) (ORDER - 1 - n)) ,
        (array_p (void*) (cs at_type  (tyexists (fun rfmt__ => _self (rfmt__))) ) (ORDER - 1 - n)) ,
        ((br_height r) @@ (int (i32)))
      ]) iprop(
        ⌜ks.length = n⌝ ∗
        ⌜vs.length = n⌝ ∗
        ⌜cs.length = n + 1⌝
      )
    ))) null)) iprop(⌜btree_invariant ORDER r n ks vs cs⌝))
  )
  hint_opaque btree_t_rec : typeclass_instances

  @[li_instance] instance btree_t_rec_le : TypeMono (GF := GF) btree_t_rec := by solve_type_proper

  def btree_t : RType GF ((btree_rfmt GF)) := {
    rty r__ := btree_t_rec (type_fixpoint btree_t_rec) r__
  }

  rc_omit_unused [GlobalG GF] [MallocG GF] in
  theorem btree_t_unfold (r : (btree_rfmt GF)):
    TypeEquiv (GF := GF) (r @@ btree_t) (
      (∃ₜ patt__ : Nat × List Int × List (RefinedType GF) × List (btree_rfmt GF), let n := patt__.1;
      let ks := patt__.2.1;
      let vs := patt__.2.2.1;
      let cs := patt__.2.2.2;
      constrained ((br_map r ≠ ∅) @@ (optional (ty_of_rty (&own (
        constrained (struct struct_btree [
          (n @@ (int (i32))) ,
          (array_p (i32) (ks at_type int i32) (ORDER - 1 - n)) ,
          (array_p (void*) ((fun ty => (ty_of_rty (&own ty) : RefinedType GF)) <$> vs) (ORDER - 1 - n)) ,
          (array_p (void*) (cs at_type  (tyexists (fun rfmt__ => rfmt__ @@ btree_t)) ) (ORDER - 1 - n)) ,
          ((br_height r) @@ (int (i32)))
        ]) iprop(
          ⌜ks.length = n⌝ ∗
          ⌜vs.length = n⌝ ∗
          ⌜cs.length = n + 1⌝
        )
      ))) null)) iprop(⌜btree_invariant ORDER r n ks vs cs⌝))
    )
  := by apply (type_fixpoint_unfold2 btree_t_rec r)

  @[reducible] def btree_t_simplify_hyp_place_inst_generated (r : (btree_rfmt GF)) :=
    [instance simplify_hyp_place_eq _ _ (btree_t_unfold (GF := GF) r) with 100]
  attribute [instance 1001 - 0, li_instance] btree_t_simplify_hyp_place_inst_generated
  @[reducible] def btree_t_simplify_goal_place_inst_generated (r : (btree_rfmt GF)) :=
    [instance simplify_goal_place_eq _ _ (btree_t_unfold (GF := GF) r) with 100]
  attribute [instance 1001 - 0, li_instance] btree_t_simplify_goal_place_inst_generated

  @[reducible] def btree_t_simplify_hyp_val_inst_generated (r : (btree_rfmt GF)) :=
    [instance simplify_hyp_val_eq _ _ (btree_t_unfold (GF := GF) r) with 100]
  attribute [instance 1001 - 0, li_instance] btree_t_simplify_hyp_val_inst_generated
  @[reducible] def btree_t_simplify_goal_val_inst_generated (r : (btree_rfmt GF)) :=
    [instance simplify_goal_val_eq _ _ (btree_t_unfold (GF := GF) r) with 100]
  attribute [instance 1001 - 0, li_instance] btree_t_simplify_goal_val_inst_generated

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

  /- Specifications for function [new_btree]. -/
  def type_of_new_btree : Unit → FnParams GF :=
    fn(∀ () : Unit; True)
      → ∃ () : Unit, (ty_of_rty (&own ((BRroot 0 ∅) @@ (btree_t)))); True

  /- Specifications for function [free_btree]. -/
  def type_of_free_btree : Unit → FnParams GF :=
    fn(∀ () : Unit; (ty_of_rty (&own (malloced (layout.ly_size void*) (ty_of_rty (btree_t))))); True)
      → ∃ () : Unit, (void); True

  /- Specifications for function [btree_member]. -/
  def type_of_btree_member : loc × Nat × (gmap Int (RefinedType GF)) × Int → FnParams GF :=
    fn(∀ (p, h, m, k) : loc × Nat × (gmap Int (RefinedType GF)) × Int; (p @@ (&own ((BRroot h m) @@ (btree_t)))), (k @@ (int (i32))); True)
      → ∃ () : Unit, ((decide (m[k]? ≠ none)) @@ (builtin_boolean)); (p ◁ₗ ((BRroot h m) @@ (btree_t)))

  /- Specifications for function [btree_find]. -/
  def type_of_btree_find : loc × Nat × (gmap Int (RefinedType GF)) × Int → FnParams GF :=
    fn(∀ (p, h, m, k) : loc × Nat × (gmap Int (RefinedType GF)) × Int; (p @@ (&own ((BRroot h m) @@ (btree_t)))), (k @@ (int (i32))); True)
      → ∃ v : loc, ((m[k]?) @@ (optionalO (fun ty =>   v @@ (&own (ty))
      ) null)); (p ◁ₗ ((BRroot h (make_sp v k m)) @@ (btree_t)))

  /- Specifications for function [btree_insert]. -/
  def type_of_btree_insert : loc × (RefinedType GF) × loc × Nat × (gmap Int (RefinedType GF)) × Int → FnParams GF :=
    fn(∀ (v, ty, p, h, m, k) : loc × (RefinedType GF) × loc × Nat × (gmap Int (RefinedType GF)) × Int; (k @@ (int (i32))), (v @@ (&own (ty))), (p @@ (&own ((BRroot h m) @@ (btree_t)))); True)
      → ∃ new_h : Nat, (void); (p ◁ₗ ((BRroot new_h (<[k := ty]> m)) @@ (btree_t)))

  /- Specifications for function [free_btree_nodes]. -/
  def type_of_free_btree_nodes : loc → FnParams GF :=
    fn(∀ p : loc; (p @@ (&own (ty_of_rty (btree_t)))); True)
      → ∃ () : Unit, (void); (p ◁ₗ (null))

  /- Specifications for function [key_index]. -/
  def type_of_key_index : loc × (List Int) × Nat × Int × Nat → FnParams GF :=
    fn(∀ (p, l, n, k, sz) : loc × (List Int) × Nat × Int × Nat; (p @@ (&own (array (it_layout i32) ((l at_type int i32) ++ List.replicate (sz - n) (uninit (it_layout i32)))))), (n @@ (int (i32))), (k @@ (int (i32))); ⌜n = l.length⌝ ∗ ⌜StronglySorted (· < ·) l⌝)
      → ∃ s : Nat, (s @@ (int (i32))); ⌜(s : Int) ≤ n⌝ ∗ ⌜k ∈ l → l[s]? = some k⌝ ∗ ⌜¬ k ∈ l → StronglySorted (· < ·) (l.take s ++ k :: l.drop s)⌝ ∗ (p ◁ₗ (array (it_layout i32) ((l at_type int i32) ++ List.replicate (sz - n) (uninit (it_layout i32)))))

  /- Function [insert_br] has been skipped. -/

  /- Specifications for function [btree_make_root]. -/
  def type_of_btree_make_root : (btree_rfmt GF) × (btree_rfmt GF) × Int × loc × (RefinedType GF) → FnParams GF :=
    fn(∀ (rl, rr, k, v, ty) : (btree_rfmt GF) × (btree_rfmt GF) × Int × loc × (RefinedType GF); (rl @@ (btree_t)), (rr @@ (btree_t)), (k @@ (int (i32))), (v @@ (&own (ty))); ⌜br_height rl + 1 ≤ max_int i32⌝ ∗ ⌜br_height rl = br_height rr⌝ ∗ ⌜br_max rl = k - 1⌝ ∗ ⌜br_min rr = k + 1⌝ ∗ ⌜br_min rl = min_int i32⌝ ∗ ⌜br_max rr = max_int i32⌝)
      → ∃ () : Unit, ((BR true (br_height rl + 1) (br_min rl) (br_max rr) (<[k := ty]> ∅ ∪ (br_map (non_root rl) ∪ br_map (non_root rr)))) @@ (btree_t)); True
end spec

hint_opaque btree_t_rec : typeclass_instances
hint_opaque btree_t : typeclass_instances
end RefinedCExamples.examples.btree.generated_spec
