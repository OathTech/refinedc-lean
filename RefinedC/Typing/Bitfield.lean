import RefinedC.Typing.IntExtras
import RefinedC.Typing.ProgramSubsumption
import RefinedC.Lithium.bitfield
import RefinedC.Caesium.bitfield
/-!
FOLLOWED: RefinedC 2e89846b, typing/bitfield.v (BSD). The two records, the `BitfieldDesc` class, the rules — the
arithmetic ones continuing through `li_tactic (normalize_bitfield …)` as upstream's (the split definition in
`RefinedC/Lithium/bitfield.lean`) — and the registrations through `i2p` at upstream's costs. The private
lemma is proof tooling.
-/
namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode Iris.ProgramLogic
variable {GF : BundledGFunctors} [TypeG GF]
/-- bitfield.v:10: upstream's record over `bv @ int it`. -/
def bitfield_raw_type (it : int_type) (bv : Int) : RefinedType GF where
  ty_has_op_type ot _ := is_int_ot ot it
  ty_own β l := (bv @@ int it).ty_own β l
  ty_own_val v := (bv @@ int it).ty_own_val v
  ty_share l E h := (bv @@ int it).ty_share l E h
  ty_shr_pers l := (bv @@ int it).ty_shr_pers l
  ty_aligned ot mt l h := (bv @@ int it).ty_aligned ot mt l h
  ty_size_eq ot mt v h := (bv @@ int it).ty_size_eq ot mt v h
  ty_deref ot mt l h := (bv @@ int it).ty_deref ot mt l h
  ty_ref ot mt l v h := (bv @@ int it).ty_ref ot mt l v h
  ty_memcast_compat v ot mt st h := (bv @@ int it).ty_memcast_compat v ot mt st h
def bitfield_raw (it : int_type) : RType GF Int := ⟨bitfield_raw_type it⟩
@[li_instance] instance (priority := 1001 - 0) bitfield_raw_copyable (bv : Int) (it : int_type) : Copyable (bv @@ bitfield_raw (GF := GF) it) :=
  int_copyable bv it
class BitfieldDesc (R : Type) where
  bitfield_it : int_type
  bitfield_repr : R → Int
  bitfield_wf : R → Prop
export BitfieldDesc (bitfield_it bitfield_repr bitfield_wf)
/-- bitfield.v:56: upstream's record, its place ownership over `bitfield_repr bv @ bitfield_raw bitfield_it` and its
value ownership over `bitfield_repr bv @ int bitfield_it` (a record, as `bitfield_raw_type` is). -/
def bitfield_type {R : Type} [BitfieldDesc R] (bv : R) : RefinedType GF where
  ty_has_op_type ot _ := is_int_ot ot (bitfield_it (R := R))
  ty_own β l := ((bitfield_repr bv) @@ bitfield_raw (bitfield_it (R := R))).ty_own β l
  ty_own_val v := ((bitfield_repr bv) @@ int (bitfield_it (R := R))).ty_own_val v
  ty_share l E h := ((bitfield_repr bv) @@ bitfield_raw (bitfield_it (R := R))).ty_share l E h
  ty_shr_pers l := ((bitfield_repr bv) @@ bitfield_raw (bitfield_it (R := R))).ty_shr_pers l
  ty_aligned ot mt l h := ((bitfield_repr bv) @@ bitfield_raw (bitfield_it (R := R))).ty_aligned ot mt l h
  ty_size_eq ot mt v h := ((bitfield_repr bv) @@ int (bitfield_it (R := R))).ty_size_eq ot mt v h
  ty_deref ot mt l h := ((bitfield_repr bv) @@ bitfield_raw (bitfield_it (R := R))).ty_deref ot mt l h
  ty_ref ot mt l v h := ((bitfield_repr bv) @@ bitfield_raw (bitfield_it (R := R))).ty_ref ot mt l v h
  ty_memcast_compat v ot mt st h := ((bitfield_repr bv) @@ int (bitfield_it (R := R))).ty_memcast_compat v ot mt st h
def bitfield (R : Type) [BitfieldDesc R] : RType GF R := ⟨bitfield_type⟩
@[li_instance] instance (priority := 1001 - 0) bitfield_copyable {R : Type} [BitfieldDesc R] (bv : R) : Copyable (bv @@ bitfield (GF := GF) _) :=
  int_copyable (bitfield_repr bv) (bitfield_it (R := R))

theorem subsume_val_int_bitfield_raw {A : Type} (M : LiModal GF) (it : int_type) (v : val)
    (n : Int) (bv : A → Int) (T : A → IProp GF) :
    iprop(∃ x,⌜n = bv x⌝ ∗ T x) ⊢ subsume ((n @@ int it).ty_own_val v) M
      (fun x => ((bv x) @@ bitfield_raw it).ty_own_val v) T := by
  dsimp only [subsume,with_refinement_mk, bitfield_raw, bitfield_raw_type]
  iintro ⟨%x,%he,HT⟩ H; subst n
  iapply M.li_modal_intro; iexists x; iframe H HT
/-- bitfield.v:102, `[instance subsume_val_int_bitfield_raw]`; cost 0. -/
@[reducible] def subsume_val_int_bitfield_raw_inst := [instance subsume_val_int_bitfield_raw]
attribute [instance 1001 - 0, li_instance] subsume_val_int_bitfield_raw_inst

theorem subsume_val_bitfield_raw_int {A : Type} (M : LiModal GF) (it : int_type) (v : val)
    (n : A → Int) (bv : Int) (T : A → IProp GF) :
    iprop(∃ x,⌜bv = n x⌝ ∗ T x) ⊢ subsume ((bv @@ bitfield_raw it).ty_own_val v) M
      (fun x => ((n x) @@ int it).ty_own_val v) T :=
  subsume_val_int_bitfield_raw M it v bv n T
/-- bitfield.v:108, `[instance subsume_val_bitfield_raw_int]`; cost 0. -/
@[reducible] def subsume_val_bitfield_raw_int_inst := [instance subsume_val_bitfield_raw_int]
attribute [instance 1001 - 0, li_instance] subsume_val_bitfield_raw_int_inst

/-- bitfield.v:113: the continuation through `li_tactic (normalize_bitfield bv)` as upstream's. -/
theorem type_arithop_bitfield_raw (bv1 bv2 : Int) (op : bin_op) (bv : Int) (it : int_type) (v1 v2 : val)
    (hop : int_arithop_result it bv1 bv2 op = some bv) (T : val → RefinedType GF → IProp GF) :
    iprop(⌜bv1 ∈ it⌝ -∗ ⌜bv2 ∈ it⌝ -∗ ⌜int_arithop_sidecond it bv1 bv2 bv op⌝ ∗
      li_tactic (normalize_bitfield bv) (fun norm => T (i2v norm it) (norm @@ bitfield_raw it))) ⊢
      typed_bin_op v1 ((bv1 @@ bitfield_raw it).ty_own_val v1)
        v2 ((bv2 @@ bitfield_raw it).ty_own_val v2) op (IntOp it) (IntOp it) T := by
  unfold li_tactic normalize_bitfield
  exact type_arithop_int_int bv1 bv2 bv op it v1 v2 hop T
/-- bitfield.v:127–139, `[instance type_arithop_bitfield_raw bv1 bv2 AndOp (Z.land bv1 bv2)]` and the four others;
cost 0 each. -/
@[reducible] def type_and_bitfield_raw_inst (bv1 bv2 : Int) := [instance type_arithop_bitfield_raw (GF := GF) bv1 bv2 AndOp (Z.land bv1 bv2)]
attribute [instance 1001 - 0, li_instance] type_and_bitfield_raw_inst
@[reducible] def type_or_bitfield_raw_inst (bv1 bv2 : Int) := [instance type_arithop_bitfield_raw (GF := GF) bv1 bv2 OrOp (Z.lor bv1 bv2)]
attribute [instance 1001 - 0, li_instance] type_or_bitfield_raw_inst
@[reducible] def type_xor_bitfield_raw_inst (bv1 bv2 : Int) := [instance type_arithop_bitfield_raw (GF := GF) bv1 bv2 RefinedC.Caesium.XorOp (Z.lxor bv1 bv2)]
attribute [instance 1001 - 0, li_instance] type_xor_bitfield_raw_inst
@[reducible] def type_shl_bitfield_raw_inst (bv1 bv2 : Int) := [instance type_arithop_bitfield_raw (GF := GF) bv1 bv2 ShlOp (bv1 ≪ bv2)]
attribute [instance 1001 - 0, li_instance] type_shl_bitfield_raw_inst
@[reducible] def type_shr_bitfield_raw_inst (bv1 bv2 : Int) := [instance type_arithop_bitfield_raw (GF := GF) bv1 bv2 ShrOp (bv1 ≫ bv2)]
attribute [instance 1001 - 0, li_instance] type_shr_bitfield_raw_inst

theorem type_not_bitfield_raw (bv : Int) (it : int_type) (v : val) (T : val → RefinedType GF → IProp GF) :
    let bv' := if it.it_signed then Z.lnot bv else Z_lunot (bits_per_int it) bv
    iprop(⌜bv ∈ it⌝ -∗ T (i2v bv' it) (bv' @@ bitfield_raw it)) ⊢
      typed_un_op v ((bv @@ bitfield_raw it).ty_own_val v) NotIntOp (IntOp it) T :=
  type_not_int bv it v T
/-- bitfield.v:156, `[instance type_not_bitfield_raw]`; cost 0. -/
@[reducible] def type_not_bitfield_raw_inst := [instance type_not_bitfield_raw]
attribute [instance 1001 - 0, li_instance] type_not_bitfield_raw_inst

theorem type_relop_bitfield_raw (bv1 bv2 : Int) (op : bin_op) (b : Bool) (it : int_type) (v1 v2 : val)
    (hop : (match op with
      | EqOp rit => some (decide (bv1 = bv2), rit)
      | NeOp rit => some (decide (bv1 ≠ bv2), rit)
      | LtOp rit => some (decide (bv1 < bv2), rit)
      | GtOp rit => some (decide (bv1 > bv2), rit)
      | LeOp rit => some (decide (bv1 ≤ bv2), rit)
      | GeOp rit => some (decide (bv1 ≥ bv2), rit)
      | _ => none : Option (Bool × int_type)) = some (b, i32)) (T : val → RefinedType GF → IProp GF) :
    iprop(⌜bv1 ∈ it⌝ -∗ ⌜bv2 ∈ it⌝ -∗ T (i2v (bool_to_Z b) i32) (b @@ boolean i32)) ⊢
      typed_bin_op v1 ((bv1 @@ bitfield_raw it).ty_own_val v1)
        v2 ((bv2 @@ bitfield_raw it).ty_own_val v2) op (IntOp it) (IntOp it) T :=
  type_relop_int_int bv1 bv2 op b it v1 v2 T hop
/-- bitfield.v:180–183, `[instance type_relop_bitfield_raw bv1 bv2 (EqOp i32) (bool_decide (bv1 = bv2))]` and the `NeOp`
one; cost 0 each. -/
@[reducible] def type_eq_bitfield_raw_inst (bv1 bv2 : Int) := [instance type_relop_bitfield_raw (GF := GF) bv1 bv2 (EqOp i32) (decide (bv1 = bv2))]
attribute [instance 1001 - 0, li_instance] type_eq_bitfield_raw_inst
@[reducible] def type_ne_bitfield_raw_inst (bv1 bv2 : Int) := [instance type_relop_bitfield_raw (GF := GF) bv1 bv2 (NeOp i32) (decide (bv1 ≠ bv2))]
attribute [instance 1001 - 0, li_instance] type_ne_bitfield_raw_inst

/-- bitfield.v:189: the continuation through `li_tactic (normalize_bitfield bv')` as upstream's. -/
theorem type_arithop_bitfield_raw_int (bv n : Int) (op : bin_op) (bv' : Int) (it : int_type) (v1 v2 : val)
    (hop : int_arithop_result it bv n op = some bv') (T : val → RefinedType GF → IProp GF) :
    iprop(⌜bv ∈ it⌝ -∗ ⌜n ∈ it⌝ -∗ ⌜int_arithop_sidecond it bv n bv' op⌝ ∗
      li_tactic (normalize_bitfield bv') (fun norm => T (i2v norm it) (norm @@ bitfield_raw it))) ⊢
      typed_bin_op v1 ((bv @@ bitfield_raw it).ty_own_val v1)
        v2 ((n @@ int it).ty_own_val v2) op (IntOp it) (IntOp it) T := by
  unfold li_tactic normalize_bitfield
  exact type_arithop_int_int bv n bv' op it v1 v2 hop T
/-- bitfield.v:204–207, `[instance type_arithop_bitfield_raw_int bv n ShlOp (bv ≪ n)]` and the `ShrOp` one; cost 0
each. -/
@[reducible] def type_shl_bitfield_raw_int_inst (bv n : Int) := [instance type_arithop_bitfield_raw_int (GF := GF) bv n ShlOp (bv ≪ n)]
attribute [instance 1001 - 0, li_instance] type_shl_bitfield_raw_int_inst
@[reducible] def type_shr_bitfield_raw_int_inst (bv n : Int) := [instance type_arithop_bitfield_raw_int (GF := GF) bv n ShrOp (bv ≫ n)]
attribute [instance 1001 - 0, li_instance] type_shr_bitfield_raw_int_inst

/-- bitfield.v:211: the continuation through `li_tactic (normalize_bitfield bv')` as upstream's. -/
theorem type_arithop_int_bitfield_raw (n bv : Int) (op : bin_op) (bv' : Int) (it : int_type) (v1 v2 : val)
    (hop : int_arithop_result it n bv op = some bv') (T : val → RefinedType GF → IProp GF) :
    iprop(⌜n ∈ it⌝ -∗ ⌜bv ∈ it⌝ -∗ ⌜int_arithop_sidecond it n bv bv' op⌝ ∗
      li_tactic (normalize_bitfield bv') (fun norm => T (i2v norm it) (norm @@ bitfield_raw it))) ⊢
      typed_bin_op v1 ((n @@ int it).ty_own_val v1)
        v2 ((bv @@ bitfield_raw it).ty_own_val v2) op (IntOp it) (IntOp it) T := by
  unfold li_tactic normalize_bitfield
  exact type_arithop_int_int n bv bv' op it v1 v2 hop T
/-- bitfield.v:226, `[instance type_arithop_int_bitfield_raw n bv AndOp (Z.land n bv)]`; cost 0. -/
@[reducible] def type_and_int_bitfield_raw_inst (n bv : Int) := [instance type_arithop_int_bitfield_raw (GF := GF) n bv AndOp (Z.land n bv)]
attribute [instance 1001 - 0, li_instance] type_and_int_bitfield_raw_inst

private theorem relop_int_post (bv : Int) (op : bin_op) (b : Bool) (it : int_type) (v1 v2 : val)
    (hop : (match op with
      | EqOp rit => some (decide (0 = bv), rit)
      | NeOp rit => some (decide (0 ≠ bv), rit)
      | LtOp rit => some (decide (0 < bv), rit)
      | GtOp rit => some (decide (0 > bv), rit)
      | LeOp rit => some (decide (0 ≤ bv), rit)
      | GeOp rit => some (decide (0 ≥ bv), rit)
      | _ => none : Option (Bool × int_type)) = some (b, i32)) (T : val → RefinedType GF → IProp GF) :
    T (i2v (bool_to_Z b) i32) ((bool_to_Z b) @@ int i32) ⊢
      typed_bin_op v1 ((0 @@ int it).ty_own_val v1)
        v2 ((bv @@ bitfield_raw it).ty_own_val v2) op (IntOp it) (IntOp it) T := by
  unfold typed_bin_op
  dsimp only [with_refinement_mk, bitfield_raw, bitfield_raw_type]
  iintro HT H1 H2
  iapply type_val_expr_mono_strong
  have h := type_relop_int_int (GF := GF) 0 bv op b it v1 v2
    (fun w ty => iprop(∃ ty',subsume (ty.ty_own_val w) lm_id (fun _ : Unit => ty'.ty_own_val w) (fun _ => T w ty'))) hop
  unfold typed_bin_op at h
  iapply h $$ [HT] H1 H2
  iintro _ _
  iexists ((bool_to_Z b) @@ int i32)
  dsimp only [subsume,lm_id,id]
  iintro _; iexists (); iframe HT
  dsimp only [with_refinement_mk, int, int_inner_type]
  exact pure_intro (i2v_bool_Some b i32)

theorem type_bitfield_raw_is_false (it : int_type) (v1 v2 : val) (bv : Int) (T : val → RefinedType GF → IProp GF) :
    iprop(∃ a b,⌜bv = bf_cons a 1 (bool_to_Z b) bf_nil⌝ ∗ ⌜0 ≤ a⌝ ∗
      T (i2v (bool_to_Z (!b)) i32) ((bool_to_Z (!b)) @@ int i32)) ⊢
      typed_bin_op v1 ((0 @@ int it).ty_own_val v1)
        v2 ((bv @@ bitfield_raw it).ty_own_val v2) (EqOp i32) (IntOp it) (IntOp it) T := by
  iintro ⟨%a,%b,%he,%ha,HT⟩
  have hb : decide (0 = bv) = !b := by
    have h := bf_cons_bool_singleton_false_iff a b ha
    rw [← he] at h
    cases b with
    | false =>
      change decide (0 = bv) = true
      exact decide_eq_true (h.mpr rfl).symm
    | true =>
      change decide (0 = bv) = false
      apply decide_eq_false
      intro hz
      have hc := h.mp hz.symm
      cases hc
  iapply relop_int_post bv (EqOp i32) (!b) it v1 v2 (by simp only [hb]) T $$ HT
/-- bitfield.v:246, `[instance type_bitfield_raw_is_false]`; cost 0. -/
@[reducible] def type_bitfield_raw_is_false_inst := [instance type_bitfield_raw_is_false]
attribute [instance 1001 - 0, li_instance] type_bitfield_raw_is_false_inst

theorem type_bitfield_raw_is_true (it : int_type) (v1 v2 : val) (bv : Int) (T : val → RefinedType GF → IProp GF) :
    iprop(∃ a b,⌜bv = bf_cons a 1 (bool_to_Z b) bf_nil⌝ ∗ ⌜0 ≤ a⌝ ∗
      T (i2v (bool_to_Z b) i32) ((bool_to_Z b) @@ int i32)) ⊢
      typed_bin_op v1 ((0 @@ int it).ty_own_val v1)
        v2 ((bv @@ bitfield_raw it).ty_own_val v2) (NeOp i32) (IntOp it) (IntOp it) T := by
  iintro ⟨%a,%b,%he,%ha,HT⟩
  have hb : decide (0 ≠ bv) = b := by
    have h := bf_cons_bool_singleton_true_iff a b ha
    rw [← he] at h
    cases b with
    | false =>
      apply decide_eq_false
      intro hz
      have hc := h.mp (Ne.symm hz)
      cases hc
    | true => exact decide_eq_true (Ne.symm (h.mpr rfl))
  iapply relop_int_post bv (NeOp i32) b it v1 v2 (by simp only [hb]) T $$ HT
/-- bitfield.v:265, `[instance type_bitfield_raw_is_true]`; cost 0. -/
@[reducible] def type_bitfield_raw_is_true_inst := [instance type_bitfield_raw_is_true]
attribute [instance 1001 - 0, li_instance] type_bitfield_raw_is_true_inst

theorem type_if_bitfield_raw (it : int_type) (n : Int) (v : val) (T1 T2 : IProp GF) :
    case_if (n ≠ 0) (li_trace (trace_if_int.TraceIfInt n, true) T1) (li_trace (trace_if_int.TraceIfInt n, false) T2) ⊢
      typed_if (IntOp it) v ((n @@ bitfield_raw it).ty_own_val v) T1 T2 :=
  type_if_int it n v T1 T2
/-- bitfield.v:274, `[instance type_if_bitfield_raw]`; cost 0. -/
@[reducible] def type_if_bitfield_raw_inst := [instance type_if_bitfield_raw]
attribute [instance 1001 - 0, li_instance] type_if_bitfield_raw_inst

theorem simplify_hyp_place_bitfield {R : Type} [BitfieldDesc R] (l : loc) (β : OwnState) (bv : R)
    (M : LiModal GF) (T : IProp GF) :
    iprop(((bitfield_repr bv) @@ bitfield_raw (bitfield_it (R := R))).ty_own β l -∗ M.li_modal T) ⊢
      simplify_hyp ((bv @@ bitfield _).ty_own β l) M T := .rfl
/-- bitfield.v:283, `[instance simplify_hyp_place_bitfield with 0%N]`; cost 0. -/
@[reducible] def simplify_hyp_place_bitfield_inst := [instance simplify_hyp_place_bitfield with 0]
attribute [instance 1001 - 0, li_instance] simplify_hyp_place_bitfield_inst

theorem simplify_goal_place_bitfield {R : Type} [BitfieldDesc R] (l : loc) (β : OwnState) (bv : R)
    (M : LiModal GF) (T : IProp GF) :
    iprop(((bitfield_repr bv) @@ bitfield_raw (bitfield_it (R := R))).ty_own β l ∗ T) ⊢
      simplify_goal M ((bv @@ bitfield _).ty_own β l) T := by
  unfold simplify_goal
  refine Entails.trans ?_ (M.li_modal_intro _)
  dsimp only [with_refinement_mk, bitfield, bitfield_type,with_refinement_mk, bitfield_raw, bitfield_raw_type]
  iintro ⟨H,HT⟩; iframe HT; iexact H
/-- bitfield.v:290, `[instance simplify_goal_place_bitfield with 0%N]`; cost 0. -/
@[reducible] def simplify_goal_place_bitfield_inst := [instance simplify_goal_place_bitfield with 0]
attribute [instance 1001 - 0, li_instance] simplify_goal_place_bitfield_inst

theorem simplify_hyp_val_bitfield {R : Type} [BitfieldDesc R] (v : val) (bv : R) (M : LiModal GF) (T : IProp GF) :
    iprop(((bitfield_repr bv) @@ bitfield_raw (bitfield_it (R := R))).ty_own_val v -∗ M.li_modal T) ⊢
      simplify_hyp ((bv @@ bitfield _).ty_own_val v) M T := .rfl
/-- bitfield.v:297, `[instance simplify_hyp_val_bitfield with 0%N]`; cost 0. -/
@[reducible] def simplify_hyp_val_bitfield_inst := [instance simplify_hyp_val_bitfield with 0]
attribute [instance 1001 - 0, li_instance] simplify_hyp_val_bitfield_inst

theorem simplify_goal_val_bitfield {R : Type} [BitfieldDesc R] (v : val) (bv : R) (M : LiModal GF) (T : IProp GF) :
    iprop(((bitfield_repr bv) @@ bitfield_raw (bitfield_it (R := R))).ty_own_val v ∗ T) ⊢
      simplify_goal M ((bv @@ bitfield _).ty_own_val v) T := by
  unfold simplify_goal
  refine Entails.trans ?_ (M.li_modal_intro _)
  dsimp only [with_refinement_mk, bitfield, bitfield_type,with_refinement_mk, bitfield_raw, bitfield_raw_type]
  iintro ⟨H,HT⟩; iframe HT; iexact H
/-- bitfield.v:304, `[instance simplify_goal_val_bitfield with 0%N]`; cost 0. -/
@[reducible] def simplify_goal_val_bitfield_inst := [instance simplify_goal_val_bitfield with 0]
attribute [instance 1001 - 0, li_instance] simplify_goal_val_bitfield_inst
end RefinedC.Typing
