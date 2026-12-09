import RefinedC.Compat  -- the verifier's library: registers the proof search and the tactics
import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedCExamples.linux.pkvm.early_alloc.generated_code
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedCExamples.linux.pkvm.early_alloc.generated_code
namespace RefinedCExamples.linux.pkvm.early_alloc.generated_spec

/- Generated from [linux/pkvm/early_alloc.c]. -/
/- The source is under GPL-2.0 terms (Linux-derived; upstream RefinedC's linux/ folder): see RefinedCExamples/linux/LICENSE.md and docs/licenses/GPL-2.0.txt. -/

/- Inlined code (prelude). -/

notation "PAGE_SHIFT" => 12
notation "PAGE_SIZE" => 4096

def PAGES (n : Nat) : layout :=
  ly_with_align (n * Int.toNat PAGE_SIZE) (Int.toNat PAGE_SIZE)

notation "PAGE" => PAGES 1

section spec
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Definition of type [region]. -/
  def region_rec : (loc × Int × Int → RefinedType GF) → (loc × Int × Int → RefinedType GF) := (fun _self patt__ =>
    let base := patt__.1;
    let given := patt__.2.1;
    let remaining := patt__.2.2;
    let z_cur : Int := base.2 + given * PAGE_SIZE;
    let z_end : Int := base.2 + (given + remaining) * PAGE_SIZE;
    constrained (struct struct_region [
      (z_end @@ (int (u64))) ,
      (z_cur @@ (int (u64))) ,
      (own_constrained (nonshr_constraint ((base.1, z_cur) ◁ₗ uninit (PAGES remaining.toNat))) (base @@ (intptr (u64))))
    ]) iprop(
      ⌜0 ≤ given⌝ ∗
      ⌜0 ≤ remaining⌝ ∗
      (alloc_global base) ∗
      ⌜base.2 + (given + remaining) * PAGE_SIZE ≤ max_int u64⌝
    )
  )
  hint_opaque region_rec : typeclass_instances

  @[li_instance] instance region_rec_le : TypeMono (GF := GF) region_rec := by solve_type_proper

  def region : RType GF (loc × Int × Int) := {
    rty r__ := region_rec (type_fixpoint region_rec) r__
  }

  rc_omit_unused [GlobalG GF] in
  theorem region_unfold (patt__ : loc × Int × Int):
    TypeEquiv (GF := GF) (patt__ @@ region) (
      let base := patt__.1;
      let given := patt__.2.1;
      let remaining := patt__.2.2;
      let z_cur : Int := base.2 + given * PAGE_SIZE;
      let z_end : Int := base.2 + (given + remaining) * PAGE_SIZE;
      constrained (struct struct_region [
        (z_end @@ (int (u64))) ,
        (z_cur @@ (int (u64))) ,
        (own_constrained (nonshr_constraint ((base.1, z_cur) ◁ₗ uninit (PAGES remaining.toNat))) (base @@ (intptr (u64))))
      ]) iprop(
        ⌜0 ≤ given⌝ ∗
        ⌜0 ≤ remaining⌝ ∗
        (alloc_global base) ∗
        ⌜base.2 + (given + remaining) * PAGE_SIZE ≤ max_int u64⌝
      )
    )
  := by apply (type_fixpoint_unfold2 region_rec patt__)

  @[reducible] def region_simplify_hyp_place_inst_generated (patt__ : loc × Int × Int) :=
    [instance simplify_hyp_place_eq _ _ (region_unfold (GF := GF) patt__) with 100]
  attribute [instance 1001 - 0, li_instance] region_simplify_hyp_place_inst_generated
  @[reducible] def region_simplify_goal_place_inst_generated (patt__ : loc × Int × Int) :=
    [instance simplify_goal_place_eq _ _ (region_unfold (GF := GF) patt__) with 100]
  attribute [instance 1001 - 0, li_instance] region_simplify_goal_place_inst_generated

  @[reducible] def region_simplify_hyp_val_inst_generated (patt__ : loc × Int × Int) :=
    [instance simplify_hyp_val_eq _ _ (region_unfold (GF := GF) patt__) with 100]
  attribute [instance 1001 - 0, li_instance] region_simplify_hyp_val_inst_generated
  @[reducible] def region_simplify_goal_val_inst_generated (patt__ : loc × Int × Int) :=
    [instance simplify_goal_val_eq _ _ (region_unfold (GF := GF) patt__) with 100]
  attribute [instance 1001 - 0, li_instance] region_simplify_goal_val_inst_generated

  /- The specification of [__builtin_ffsll] is the library's (RefinedC.Typing.BuiltinsSpecs), which callers
     are checked against. This source's annotations for it must denote that specification: checked here. -/
  example : (RefinedC.Typing.BuiltinsSpecs.type_of___builtin_ffsll : Int → FnParams GF) = (
    fn(∀ x : Int; (x @@ (int (u64))); True)
      → ∃ () : Unit, ((Z_least_significant_one x + 1) @@ (int (i32))); True) := rfl

  /- Specifications for function [memset]. -/
  def type_of_memset : loc × Int → FnParams GF :=
    fn(∀ (p, n) : loc × Int; (ty_of_rty (&own (place (p)))), ((0) @@ (int (u8))), (n @@ (int (u64))); (p ◁ₗ (uninit (ly_with_align n.toNat (Int.toNat PAGE_SIZE)))))
      → ∃ () : Unit, (void); (p ◁ₗ (zeroed (ly_with_align n.toNat (Int.toNat PAGE_SIZE))))

  /- Specifications for function [hyp_early_alloc_nr_used_pages]. -/
  def type_of_hyp_early_alloc_nr_used_pages : loc × Int × Int → FnParams GF :=
    fn(∀ (base, given, remaining) : loc × Int × Int; (global_with_type "mem" OwnState.Own (((base, given, remaining)) @@ (region))))
      → ∃ () : Unit, (given @@ (int (size_t))); (global_with_type "mem" OwnState.Own (((base, given, remaining)) @@ (region)))

  /- Specifications for function [hyp_early_alloc_contig]. -/
  def type_of_hyp_early_alloc_contig : loc × Int × Int × Int → FnParams GF :=
    fn(∀ (base, given, remaining, n) : loc × Int × Int × Int; (n @@ (int (u32))); (global_with_type "mem" OwnState.Own (((base, given, remaining)) @@ (region))) ∗ ⌜0 < n ∧ n ≤ remaining⌝ ∗ ⌜n ≪ PAGE_SHIFT ≤ max_int u32⌝)
      → ∃ () : Unit, (ty_of_rty (&own (zeroed (PAGES (n.toNat))))); (global_with_type "mem" OwnState.Own (((base, given + n, remaining - n)) @@ (region)))

  /- Specifications for function [hyp_early_alloc_page]. -/
  def type_of_hyp_early_alloc_page : loc × Int × Int → FnParams GF :=
    fn(∀ (base, given, remaining) : loc × Int × Int; (uninit (void*)); (global_with_type "mem" OwnState.Own (((base, given, remaining)) @@ (region))) ∗ ⌜0 < remaining⌝)
      → ∃ () : Unit, (ty_of_rty (&own (zeroed (PAGE)))); (global_with_type "mem" OwnState.Own (((base, given + 1, remaining - 1)) @@ (region)))

  /- Specifications for function [hyp_early_alloc_init]. -/
  def type_of_hyp_early_alloc_init : loc × Int × Int → FnParams GF :=
    fn(∀ (l, n, s) : loc × Int × Int; (l @@ (&own (uninit (PAGES (n.toNat))))), (s @@ (int (u64))); ⌜s = n * PAGE_SIZE⌝ ∗ (alloc_global l) ∗ (global_with_type "mem" OwnState.Own (uninit (struct_region))))
      → ∃ () : Unit, (void); (global_with_type "mem" OwnState.Own (((l, 0, n)) @@ (region)))
end spec

hint_opaque region_rec : typeclass_instances
hint_opaque region : typeclass_instances
end RefinedCExamples.linux.pkvm.early_alloc.generated_spec
