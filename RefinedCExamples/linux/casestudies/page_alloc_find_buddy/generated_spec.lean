import RefinedC.Compat  -- the verifier's library: registers the proof search and the tactics
import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedCExamples.linux.casestudies.page_alloc_find_buddy.generated_code
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
import RefinedCExamples.linux.casestudies.page_alloc_find_buddy.page_alloc_def
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedCExamples.linux.casestudies.page_alloc_find_buddy.generated_code
open RefinedCExamples.linux.casestudies.page_alloc_find_buddy.page_alloc_def
namespace RefinedCExamples.linux.casestudies.page_alloc_find_buddy.generated_spec

/- Generated from [linux/casestudies/page_alloc_find_buddy.c]. -/
/- The source is under GPL-2.0 terms (Linux-derived; upstream RefinedC's linux/ folder): see RefinedCExamples/linux/LICENSE.md and docs/licenses/GPL-2.0.txt. -/
section spec
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Inlined code. -/

  def HYP_MAX_ORDER : Nat := Int.toNat 11
  def HYP_NO_ORDER : Int := max_int u32

  /- Definition of type [hyp_page]. -/
  def hyp_page_rec : (Int × Int → RefinedType GF) → (Int × Int → RefinedType GF) := (fun _self patt__ =>
    let refcount := patt__.1;
    let order := patt__.2;
    struct struct_hyp_page [
      (refcount @@ (int (u16))) ,
      (order @@ (int (u16)))
    ]
  )
  hint_opaque hyp_page_rec : typeclass_instances

  @[li_instance] instance hyp_page_rec_le : TypeMono (GF := GF) hyp_page_rec := by solve_type_proper

  def hyp_page : RType GF (Int × Int) := {
    rty r__ := hyp_page_rec (type_fixpoint hyp_page_rec) r__
  }

  rc_omit_unused [GlobalG GF] in
  theorem hyp_page_unfold (patt__ : Int × Int):
    TypeEquiv (GF := GF) (patt__ @@ hyp_page) (
      let refcount := patt__.1;
      let order := patt__.2;
      struct struct_hyp_page [
        (refcount @@ (int (u16))) ,
        (order @@ (int (u16)))
      ]
    )
  := by apply (type_fixpoint_unfold2 hyp_page_rec patt__)

  @[reducible] def hyp_page_simplify_hyp_place_inst_generated (patt__ : Int × Int) :=
    [instance simplify_hyp_place_eq _ _ (hyp_page_unfold (GF := GF) patt__) with 100]
  attribute [instance 1001 - 0, li_instance] hyp_page_simplify_hyp_place_inst_generated
  @[reducible] def hyp_page_simplify_goal_place_inst_generated (patt__ : Int × Int) :=
    [instance simplify_goal_place_eq _ _ (hyp_page_unfold (GF := GF) patt__) with 100]
  attribute [instance 1001 - 0, li_instance] hyp_page_simplify_goal_place_inst_generated

  @[reducible] def hyp_page_simplify_hyp_val_inst_generated (patt__ : Int × Int) :=
    [instance simplify_hyp_val_eq _ _ (hyp_page_unfold (GF := GF) patt__) with 100]
  attribute [instance 1001 - 0, li_instance] hyp_page_simplify_hyp_val_inst_generated
  @[reducible] def hyp_page_simplify_goal_val_inst_generated (patt__ : Int × Int) :=
    [instance simplify_goal_val_eq _ _ (hyp_page_unfold (GF := GF) patt__) with 100]
  attribute [instance 1001 - 0, li_instance] hyp_page_simplify_goal_val_inst_generated

  /- Definition of type [hyp_pool]. -/
  def hyp_pool_rec : ((List (Int × Int)) × Nat × loc × Int × Int → RefinedType GF) → ((List (Int × Int)) × Nat × loc × Int × Int → RefinedType GF) := (fun _self patt__ =>
    let pages := patt__.1;
    let npages := patt__.2.1;
    let vmemmap := patt__.2.2.1;
    let range_start_idx := patt__.2.2.2.1;
    let max_order := patt__.2.2.2.2;
    ∃ₜ (range_start : Int) (range_end : Int),
    constrained (struct struct_hyp_pool [
      (own_constrained (nonshr_constraint (vmemmap ◁ₗ  (array (struct_hyp_page) (pages at_type hyp_page))  )) (range_start @@ (int (u64)))) ,
      (range_end @@ (int (u64))) ,
      (max_order @@ (int (u16)))
    ]) iprop(
      (initialized "__hyp_vmemmap" vmemmap) ∗
      ⌜(pages.length : Int) = range_start_idx + npages⌝ ∗
      ⌜range_start = range_start_idx ≪ PAGE_SHIFT⌝ ∗
      ⌜range_end = range_start + (npages : Int) ≪ PAGE_SHIFT⌝ ∗
      ⌜0 ≤ range_start_idx⌝
    )
  )
  hint_opaque hyp_pool_rec : typeclass_instances

  @[li_instance] instance hyp_pool_rec_le : TypeMono (GF := GF) hyp_pool_rec := by solve_type_proper

  def hyp_pool : RType GF ((List (Int × Int)) × Nat × loc × Int × Int) := {
    rty r__ := hyp_pool_rec (type_fixpoint hyp_pool_rec) r__
  }

  theorem hyp_pool_unfold (patt__ : (List (Int × Int)) × Nat × loc × Int × Int):
    TypeEquiv (GF := GF) (patt__ @@ hyp_pool) (
      let pages := patt__.1;
      let npages := patt__.2.1;
      let vmemmap := patt__.2.2.1;
      let range_start_idx := patt__.2.2.2.1;
      let max_order := patt__.2.2.2.2;
      ∃ₜ (range_start : Int) (range_end : Int),
      constrained (struct struct_hyp_pool [
        (own_constrained (nonshr_constraint (vmemmap ◁ₗ  (array (struct_hyp_page) (pages at_type hyp_page))  )) (range_start @@ (int (u64)))) ,
        (range_end @@ (int (u64))) ,
        (max_order @@ (int (u16)))
      ]) iprop(
        (initialized "__hyp_vmemmap" vmemmap) ∗
        ⌜(pages.length : Int) = range_start_idx + npages⌝ ∗
        ⌜range_start = range_start_idx ≪ PAGE_SHIFT⌝ ∗
        ⌜range_end = range_start + (npages : Int) ≪ PAGE_SHIFT⌝ ∗
        ⌜0 ≤ range_start_idx⌝
      )
    )
  := by apply (type_fixpoint_unfold2 hyp_pool_rec patt__)

  @[reducible] def hyp_pool_simplify_hyp_place_inst_generated (patt__ : (List (Int × Int)) × Nat × loc × Int × Int) :=
    [instance simplify_hyp_place_eq _ _ (hyp_pool_unfold (GF := GF) patt__) with 100]
  attribute [instance 1001 - 0, li_instance] hyp_pool_simplify_hyp_place_inst_generated
  @[reducible] def hyp_pool_simplify_goal_place_inst_generated (patt__ : (List (Int × Int)) × Nat × loc × Int × Int) :=
    [instance simplify_goal_place_eq _ _ (hyp_pool_unfold (GF := GF) patt__) with 100]
  attribute [instance 1001 - 0, li_instance] hyp_pool_simplify_goal_place_inst_generated

  @[reducible] def hyp_pool_simplify_hyp_val_inst_generated (patt__ : (List (Int × Int)) × Nat × loc × Int × Int) :=
    [instance simplify_hyp_val_eq _ _ (hyp_pool_unfold (GF := GF) patt__) with 100]
  attribute [instance 1001 - 0, li_instance] hyp_pool_simplify_hyp_val_inst_generated
  @[reducible] def hyp_pool_simplify_goal_val_inst_generated (patt__ : (List (Int × Int)) × Nat × loc × Int × Int) :=
    [instance simplify_goal_val_eq _ _ (hyp_pool_unfold (GF := GF) patt__) with 100]
  attribute [instance 1001 - 0, li_instance] hyp_pool_simplify_goal_val_inst_generated

  /- The specification of [__builtin_ffsll] is the library's (RefinedC.Typing.BuiltinsSpecs), which callers
     are checked against. This source's annotations for it must denote that specification: checked here. -/
  example : (RefinedC.Typing.BuiltinsSpecs.type_of___builtin_ffsll : Int → FnParams GF) = (
    fn(∀ x : Int; (x @@ (int (u64))); True)
      → ∃ () : Unit, ((Z_least_significant_one x + 1) @@ (int (i32))); True) := rfl

  /- Function [hyp_phys_to_virt] has been skipped. -/

  /- Function [hyp_virt_to_phys] has been skipped. -/

  /- Function [hyp_alloc_pages] has been skipped. -/

  /- Function [hyp_get_page] has been skipped. -/

  /- Function [hyp_put_page] has been skipped. -/

  /- Function [hyp_pool_init] has been skipped. -/

  /- Specifications for function [__find_buddy]. -/
  -- upstream's name carries `__`; the style name check is off for this declaration only
  set_option linter.iris.style.nameCheck false in
  def type_of___find_buddy : loc × loc × Int × loc × (List (Int × Int)) × Nat × Int × Int × Int → FnParams GF :=
    fn(∀ (pool, pageloc, page, vmemmap, pages, npages, range_start_idx, order, max_order) : loc × loc × Int × loc × (List (Int × Int)) × Nat × Int × Int × Int; (pool @@ (&own (((pages, npages, vmemmap, range_start_idx, max_order)) @@ (hyp_pool)))), (pageloc @@ (&own (array_ptr (struct_hyp_page) (vmemmap) (page) (pages.length)))), (order @@ (int (u32))); ⌜0 ≤ page ≪ 12 ∧ page ≪ 12 ≤ max_int ptrdiff_t⌝ ∗ ⌜0 < pages.length⌝ ∗ ⌜0 ≤ order ∧ order ≤ HYP_MAX_ORDER⌝)
      → ∃ () : Unit, ((range_start_idx ≤ find_buddy vmemmap order page ∧ find_buddy vmemmap order page < range_start_idx + npages) @@ (optional (ty_of_rty (&own (array_ptr (struct_hyp_page) (vmemmap) (find_buddy vmemmap order page) (pages.length)))) (null))); (pool ◁ₗ (((pages, npages, vmemmap, range_start_idx, max_order)) @@ (hyp_pool))) ∗ (pageloc ◁ₗ (array_ptr (struct_hyp_page) (vmemmap) (page) (pages.length)))
end spec

hint_opaque hyp_page_rec : typeclass_instances
hint_opaque hyp_page : typeclass_instances
hint_opaque hyp_pool_rec : typeclass_instances
hint_opaque hyp_pool : typeclass_instances
end RefinedCExamples.linux.casestudies.page_alloc_find_buddy.generated_spec
