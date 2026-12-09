import RefinedC.Compat  -- the verifier's library: registers the proof search and the tactics
import RefinedC.Typing
import RefinedC.Typing.GeneratedContext
import RefinedCExamples.linux.casestudies.pgtable.generated_code
import RefinedCExamples.linux.casestudies.pgtable.pgtable_lemmas
import RefinedC.Caesium.builtins_specs
import RefinedC.Typing.BuiltinsSpecs
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI
open RefinedCExamples.linux.casestudies.pgtable.generated_code
open RefinedCExamples.linux.casestudies.pgtable.pgtable_lemmas
namespace RefinedCExamples.linux.casestudies.pgtable.generated_spec

/- Generated from [linux/casestudies/pgtable.c]. -/
/- The source is under GPL-2.0 terms (Linux-derived; upstream RefinedC's linux/ folder): see RefinedCExamples/linux/LICENSE.md and docs/licenses/GPL-2.0.txt. -/
section spec
  variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]

  /- Definition of type [kvm_pgtable_mm_ops]. -/
  def kvm_pgtable_mm_ops_rec : (mm_callbacks → RefinedType GF) → (mm_callbacks → RefinedType GF) := (fun _self mm_ops =>
    struct struct_kvm_pgtable_mm_ops [
      (ty_of_rty (function_ptr (fn(∀ (p, a) : loc × Int; p @@ &own (a @@ int u64); True) → ∃ () : Unit, (mm_ops.virt_to_phys a) @@ bitfield_raw u64; True)))
    ]
  )
  hint_opaque kvm_pgtable_mm_ops_rec : typeclass_instances

  @[li_instance] instance kvm_pgtable_mm_ops_rec_le : TypeMono (GF := GF) kvm_pgtable_mm_ops_rec := by solve_type_proper

  def kvm_pgtable_mm_ops : RType GF (mm_callbacks) := {
    rty r__ := kvm_pgtable_mm_ops_rec (type_fixpoint kvm_pgtable_mm_ops_rec) r__
  }

  rc_omit_unused [GlobalG GF] in
  theorem kvm_pgtable_mm_ops_unfold (mm_ops : mm_callbacks):
    TypeEquiv (GF := GF) (mm_ops @@ kvm_pgtable_mm_ops) (
      struct struct_kvm_pgtable_mm_ops [
        (ty_of_rty (function_ptr (fn(∀ (p, a) : loc × Int; p @@ &own (a @@ int u64); True) → ∃ () : Unit, (mm_ops.virt_to_phys a) @@ bitfield_raw u64; True)))
      ]
    )
  := by apply (type_fixpoint_unfold2 kvm_pgtable_mm_ops_rec mm_ops)

  @[reducible] def kvm_pgtable_mm_ops_simplify_hyp_place_inst_generated (mm_ops : mm_callbacks) :=
    [instance simplify_hyp_place_eq _ _ (kvm_pgtable_mm_ops_unfold (GF := GF) mm_ops) with 100]
  attribute [instance 1001 - 0, li_instance] kvm_pgtable_mm_ops_simplify_hyp_place_inst_generated
  @[reducible] def kvm_pgtable_mm_ops_simplify_goal_place_inst_generated (mm_ops : mm_callbacks) :=
    [instance simplify_goal_place_eq _ _ (kvm_pgtable_mm_ops_unfold (GF := GF) mm_ops) with 100]
  attribute [instance 1001 - 0, li_instance] kvm_pgtable_mm_ops_simplify_goal_place_inst_generated

  @[reducible] def kvm_pgtable_mm_ops_simplify_hyp_val_inst_generated (mm_ops : mm_callbacks) :=
    [instance simplify_hyp_val_eq _ _ (kvm_pgtable_mm_ops_unfold (GF := GF) mm_ops) with 100]
  attribute [instance 1001 - 0, li_instance] kvm_pgtable_mm_ops_simplify_hyp_val_inst_generated
  @[reducible] def kvm_pgtable_mm_ops_simplify_goal_val_inst_generated (mm_ops : mm_callbacks) :=
    [instance simplify_goal_val_eq _ _ (kvm_pgtable_mm_ops_unfold (GF := GF) mm_ops) with 100]
  attribute [instance 1001 - 0, li_instance] kvm_pgtable_mm_ops_simplify_goal_val_inst_generated

  /- Definition of type [hyp_map_data]. -/
  def hyp_map_data_rec : (Int × Attr × mm_callbacks × loc → RefinedType GF) → (Int × Attr × mm_callbacks × loc → RefinedType GF) := (fun _self patt__ =>
    let phys := patt__.1;
    let attr := patt__.2.1;
    let mm_ops := patt__.2.2.1;
    let o := patt__.2.2.2;
    struct struct_hyp_map_data [
      (phys @@ (int (u64))) ,
      (attr @@ (bitfield (Attr))) ,
      (o @@ (&own (mm_ops @@ (kvm_pgtable_mm_ops))))
    ]
  )
  hint_opaque hyp_map_data_rec : typeclass_instances

  @[li_instance] instance hyp_map_data_rec_le : TypeMono (GF := GF) hyp_map_data_rec := by solve_type_proper

  def hyp_map_data : RType GF (Int × Attr × mm_callbacks × loc) := {
    rty r__ := hyp_map_data_rec (type_fixpoint hyp_map_data_rec) r__
  }

  rc_omit_unused [GlobalG GF] in
  theorem hyp_map_data_unfold (patt__ : Int × Attr × mm_callbacks × loc):
    TypeEquiv (GF := GF) (patt__ @@ hyp_map_data) (
      let phys := patt__.1;
      let attr := patt__.2.1;
      let mm_ops := patt__.2.2.1;
      let o := patt__.2.2.2;
      struct struct_hyp_map_data [
        (phys @@ (int (u64))) ,
        (attr @@ (bitfield (Attr))) ,
        (o @@ (&own (mm_ops @@ (kvm_pgtable_mm_ops))))
      ]
    )
  := by apply (type_fixpoint_unfold2 hyp_map_data_rec patt__)

  @[reducible] def hyp_map_data_simplify_hyp_place_inst_generated (patt__ : Int × Attr × mm_callbacks × loc) :=
    [instance simplify_hyp_place_eq _ _ (hyp_map_data_unfold (GF := GF) patt__) with 100]
  attribute [instance 1001 - 0, li_instance] hyp_map_data_simplify_hyp_place_inst_generated
  @[reducible] def hyp_map_data_simplify_goal_place_inst_generated (patt__ : Int × Attr × mm_callbacks × loc) :=
    [instance simplify_goal_place_eq _ _ (hyp_map_data_unfold (GF := GF) patt__) with 100]
  attribute [instance 1001 - 0, li_instance] hyp_map_data_simplify_goal_place_inst_generated

  @[reducible] def hyp_map_data_simplify_hyp_val_inst_generated (patt__ : Int × Attr × mm_callbacks × loc) :=
    [instance simplify_hyp_val_eq _ _ (hyp_map_data_unfold (GF := GF) patt__) with 100]
  attribute [instance 1001 - 0, li_instance] hyp_map_data_simplify_hyp_val_inst_generated
  @[reducible] def hyp_map_data_simplify_goal_val_inst_generated (patt__ : Int × Attr × mm_callbacks × loc) :=
    [instance simplify_goal_val_eq _ _ (hyp_map_data_unfold (GF := GF) patt__) with 100]
  attribute [instance 1001 - 0, li_instance] hyp_map_data_simplify_goal_val_inst_generated

  /- The specification of [__builtin_ffsll] is the library's (RefinedC.Typing.BuiltinsSpecs), which callers
     are checked against. This source's annotations for it must denote that specification: checked here. -/
  example : (RefinedC.Typing.BuiltinsSpecs.type_of___builtin_ffsll : Int → FnParams GF) = (
    fn(∀ x : Int; (x @@ (int (u64))); True)
      → ∃ () : Unit, ((Z_least_significant_one x + 1) @@ (int (i32))); True) := rfl

  /- Specifications for function [BIT]. -/
  def type_of_BIT : Int → FnParams GF :=
    fn(∀ i : Int; (i @@ (int (i32))); ⌜0 ≤ i ∧ i < 64⌝)
      → ∃ () : Unit, ((bf_mask_cons i 1 bf_nil) @@ (bitfield_raw (u64))); True

  /- Specifications for function [GENMASK]. -/
  def type_of_GENMASK : Int × Int → FnParams GF :=
    fn(∀ (h, l) : Int × Int; (h @@ (int (i32))), (l @@ (int (i32))); ⌜0 ≤ l⌝ ∗ ⌜l < h ∧ h < 64⌝)
      → ∃ () : Unit, ((bf_mask_cons l (h - l + 1) bf_nil) @@ (bitfield_raw (u64))); True

  /- Specifications for function [FIELD_GET]. -/
  def type_of_FIELD_GET : Int × Int × Int × Int → FnParams GF :=
    fn(∀ (r, a, k, res) : Int × Int × Int × Int; ((bf_mask_cons a k bf_nil) @@ (bitfield_raw (u64))), (r @@ (bitfield_raw (u64))); ⌜0 ≤ a⌝ ∗ ⌜0 < k⌝ ∗ ⌜a + k ≤ 64⌝ ∗ ⌜normalize_bitfield_eq (bf_slice a k r) res⌝)
      → ∃ () : Unit, (res @@ (int (u64))); True

  /- Specifications for function [FIELD_PREP]. -/
  def type_of_FIELD_PREP : Int × Int × Int → FnParams GF :=
    fn(∀ (a, k, v) : Int × Int × Int; ((bf_mask_cons a k bf_nil) @@ (bitfield_raw (u64))), (v @@ (int (u64))); ⌜0 ≤ a⌝ ∗ ⌜0 < k⌝ ∗ ⌜a + k ≤ 64⌝ ∗ ⌜0 ≤ v ∧ v < Z.pow 2 k⌝)
      → ∃ () : Unit, ((bf_cons a k v bf_nil) @@ (bitfield_raw (u64))); True

  /- Specifications for function [kvm_pte_valid]. -/
  def type_of_kvm_pte_valid : Pte → FnParams GF :=
    fn(∀ pte : Pte; (pte @@ (bitfield (Pte))); ⌜bitfield_wf pte⌝)
      → ∃ () : Unit, ((pte_valid pte) @@ (builtin_boolean)); True

  /- Specifications for function [kvm_pte_table]. -/
  def type_of_kvm_pte_table : Pte × Int → FnParams GF :=
    fn(∀ (pte, level) : Pte × Int; (pte @@ (bitfield (Pte))), (level @@ (int (u32))); ⌜bitfield_wf pte⌝)
      → ∃ () : Unit, ((bif decide (level = max_level - 1) then false     else bif !(pte_valid pte) then false     else decide (pte_type pte = pte_type_table)) @@ (builtin_boolean)); True

  /- Specifications for function [kvm_set_invalid_pte]. -/
  def type_of_kvm_set_invalid_pte : Pte × loc → FnParams GF :=
    fn(∀ (pte, p) : Pte × loc; (p @@ (&own (pte @@ (bitfield (Pte))))); ⌜bitfield_wf pte⌝)
      → ∃ () : Unit, (void); (p ◁ₗ (({ pte with pte_valid := false }) @@ (bitfield (Pte))))

  /- Specifications for function [kvm_phys_to_pte]. -/
  def type_of_kvm_phys_to_pte : Int → FnParams GF :=
    fn(∀ pa : Int; (pa @@ (int (u64))); True)
      → ∃ () : Unit, ((mk_pte_addr (addr_of pa)) @@ (bitfield (Pte))); True

  /- Specifications for function [kvm_set_table_pte]. -/
  def type_of_kvm_set_table_pte : loc × loc × loc × Pte × Int × mm_callbacks → FnParams GF :=
    fn(∀ (p, q, o, pte, va, mm_ops) : loc × loc × loc × Pte × Int × mm_callbacks; (p @@ (&own (pte @@ (bitfield (Pte))))), (q @@ (&own (va @@ (int (u64))))), (o @@ (&own (mm_ops @@ (kvm_pgtable_mm_ops)))); ⌜bitfield_wf pte⌝ ∗ ⌜pte_valid pte⌝)
      → ∃ pa : Int, (void); ⌜mm_ops.virt_to_phys va = pa⌝ ∗ (p ◁ₗ (({ mk_pte_addr (addr_of pa) with pte_type := pte_type_table, pte_valid := true }) @@ (bitfield (Pte))))

  /- Specifications for function [kvm_set_valid_leaf_pte]. -/
  def type_of_kvm_set_valid_leaf_pte : loc × Pte × Int × Pte × Int × Int × Pte → FnParams GF :=
    fn(∀ (p, pte, pa, attr, level, type, pte1) : loc × Pte × Int × Pte × Int × Int × Pte; (p @@ (&own (pte @@ (bitfield (Pte))))), (pa @@ (int (u64))), (attr @@ (bitfield (Pte))), (level @@ (int (u32))); ⌜bitfield_wf pte⌝ ∗ ⌜bitfield_wf attr⌝ ∗ ⌜type = (bif decide (level = max_level - 1) then pte_type_page else pte_type_block)⌝ ∗ ⌜pte1 = { mk_pte_addr (addr_of pa) with pte_valid := true, pte_type := type, pte_leaf_attr_lo := pte_leaf_attr_lo attr, pte_leaf_attr_hi := pte_leaf_attr_hi attr }⌝)
      → ∃ () : Unit, ((bif pte_valid pte then decide (bitfield_repr pte = bitfield_repr pte1) else true) @@ (builtin_boolean)); (p ◁ₗ ((bif pte_valid pte then pte else pte1) @@ (bitfield (Pte))))

  /- Specifications for function [hyp_map_set_prot_attr]. -/
  def type_of_hyp_map_set_prot_attr : Prot × Int × Attr × Attr × Int × Int × Bool × Bool × mm_callbacks × loc × loc → FnParams GF :=
    fn(∀ (prot, phys, a, attr, mtype, ap, xn, err, mm_ops, o, d) : Prot × Int × Attr × Attr × Int × Int × Bool × Bool × mm_callbacks × loc × loc; (prot @@ (bitfield (Prot))), (d @@ (&own (((phys, a, mm_ops, o)) @@ (hyp_map_data)))); ⌜bitfield_wf prot⌝ ∗ ⌜mtype = (bif prot_device prot then mtype_device else mtype_normal)⌝ ∗ ⌜ap = (bif prot_w prot then ap_rw else ap_ro)⌝ ∗ ⌜xn = !(prot_x prot)⌝ ∗ ⌜err = (!(prot_r prot) || (prot_x prot && (prot_w prot || prot_device prot)))⌝ ∗ ⌜attr = { attr_lo_s1_attridx := mtype, attr_lo_s1_ap := ap, attr_lo_s1_sh := sh_is, attr_lo_s1_af := true, attr_hi_s1_xn := xn } ⌝)
      → ∃ () : Unit, ((bif err then -err_code else 0) @@ (int (i32))); (d ◁ₗ ((bif err then (phys, a, mm_ops, o) else (phys, attr, mm_ops, o)) @@ (hyp_map_data)))
end spec

hint_opaque kvm_pgtable_mm_ops_rec : typeclass_instances
hint_opaque kvm_pgtable_mm_ops : typeclass_instances
hint_opaque hyp_map_data_rec : typeclass_instances
hint_opaque hyp_map_data : typeclass_instances
end RefinedCExamples.linux.casestudies.pgtable.generated_spec
