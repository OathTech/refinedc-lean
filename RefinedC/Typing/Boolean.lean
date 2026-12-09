import RefinedC.Typing.IntFacts
import RefinedC.Typing.Memcast
import RefinedC.Typing.ProgramJudgements
import RefinedC.Iris.CastLifting

/-!
FOLLOWED: RefinedC 2e89846b, typing/boolean.v:7–150, 224–274 (BSD).
The strict/relaxed representation and complete type record are retained.
Case-destruct and trace wrappers are expanded; pure side conditions are explicit.
Known miss (the refinement spelling, found 2026-10-21): the rules and instances
are stated on `generic_boolean_type stn it b`, upstream's on
`b @ generic_boolean stn it`; definitionally equal, syntactically different,
which instance search and rule matching observe; a package-wide pass.
-/

namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode

inductive BoolStrictness where
  | StrictBool
  | RelaxedBool

def represents_boolean (stn : BoolStrictness) (n : Int) (b : Bool) : Prop :=
  match stn with
  | .StrictBool => n = bool_to_Z b
  | .RelaxedBool => decide (n ≠ 0) = b

def is_bool_ot (ot : op_type) (it : int_type) (stn : BoolStrictness) : Prop :=
  match ot with
  | BoolOp => it = u8 ∧ stn = .StrictBool
  | IntOp it' => it = it'
  | UntypedOp ly => ly = it_layout it
  | _ => False

theorem represents_boolean_eq (stn : BoolStrictness) (n : Int) (b : Bool)
    (h : represents_boolean stn n b) : decide (n ≠ 0) = b := by
  cases stn with
  | StrictBool => change n = bool_to_Z b at h; rw [h]; cases b <;> decide
  | RelaxedBool => exact h

theorem is_bool_ot_layout (ot : op_type) (it : int_type) (stn : BoolStrictness)
    (h : is_bool_ot ot it stn) : ot_layout ot = it_layout it := by
  cases ot <;> simp_all [is_bool_ot, ot_layout]
  rfl

private theorem bool_memcast_id (v : val) (ot : op_type) (stn : BoolStrictness)
    (it : int_type) (n : Int) (b : Bool) (hot : is_bool_ot ot it stn)
    (hv : val_to_Z v it = some n) (hb : represents_boolean stn n b) : mem_cast_id v ot := by
  cases ot <;> simp only [is_bool_ot] at hot
  all_goals try contradiction
  · obtain ⟨rfl, rfl⟩ := hot
    apply mem_cast_id_bool v b
    apply (val_to_bool_iff_val_to_Z v b).mpr
    simpa only [represents_boolean] using hb ▸ hv
  · subst it
    exact mem_cast_id_int _ _ _ hv
  · intro st; simp only [mem_cast, Option.getD_some]

variable {GF : BundledGFunctors}

theorem mem_cast_compat_bool (P : val → IProp GF) (v : val) (ot : op_type)
    (stn : BoolStrictness) (it : int_type) (st : gset addr × heap_state) (mt : MemcastCompat)
    (hot : is_bool_ot ot it stn)
    (h : P v ⊢ ⌜∃ n b, val_to_Z v it = some n ∧ represents_boolean stn n b⌝) :
    P v ⊢ match mt with
      | .MCNone => True
      | .MCCopy => P (mem_cast v ot st)
      | .MCId => ⌜mem_cast_id v ot⌝ := by
  apply mem_cast_compat_id
  iintro H
  ihave %hv := h $$ H
  obtain ⟨n, b, hv, hb⟩ := hv
  exact pure_intro (bool_memcast_id v ot stn it n b hot hv hb)

variable [TypeG GF]

def generic_boolean_type (stn : BoolStrictness) (it : int_type) (b : Bool) : RefinedType GF where
  ty_has_op_type ot _ := is_bool_ot ot it stn
  ty_own β l := iprop(∃ v n, ⌜val_to_Z v it = some n⌝ ∗ ⌜represents_boolean stn n b⌝ ∗
    ⌜has_layout_loc l (it_layout it)⌝ ∗ heap_mapsto_own_state l β v)
  ty_own_val v := iprop(∃ n, ⌜val_to_Z v it = some n⌝ ∗ ⌜represents_boolean stn n b⌝)
  ty_share l E _ := by
    iintro ⟨%v, %n, %hv, %hb, %hl, H⟩
    imod heap_mapsto_own_state_share l v E $$ H with H
    imodintro; iexists v, n; iframe H %hv %hb %hl
  ty_shr_pers _ := inferInstance
  ty_aligned ot _ l hot := by
    rw [is_bool_ot_layout ot it stn hot]
    iintro ⟨%v, %n, _, _, H, _⟩; iexact H
  ty_size_eq ot _ v hot := by
    iintro ⟨%n, %hv, _⟩
    rw [is_bool_ot_layout ot it stn hot]
    exact pure_intro (val_to_Z_length v it n hv)
  ty_deref _ _ _ _ := by
    dsimp only [heap_mapsto_own_state]
    iintro ⟨%v, %n, %hv, %hb, _, H⟩
    iexists v; iframe H
    iexists n; iframe %hv %hb
  ty_ref ot _ l v hot := by
    dsimp only [heap_mapsto_own_state]
    rw [is_bool_ot_layout ot it stn hot]
    iintro %hl H ⟨%n, %hv, %hb⟩
    iexists v, n; iframe H %hv %hb %hl
  ty_memcast_compat v ot mt st hot := by
    apply mem_cast_compat_bool _ v ot stn it st mt hot
    iintro ⟨%n, %hv, %hb⟩
    exact pure_intro ⟨n, b, hv, hb⟩

def generic_boolean (stn : BoolStrictness) (it : int_type) : RType GF Bool :=
  ⟨generic_boolean_type stn it⟩

/-- boolean.v:106: `Notation boolean := (generic_boolean StrictBool)`. A Boolean held in the integer type `it`,
refined by a `Bool`: the value is the integer 1 for `true` and 0 for `false`. -/
abbrev boolean (it : int_type) : RType GF Bool := generic_boolean .StrictBool it
abbrev builtin_boolean : RType GF Bool := generic_boolean .StrictBool u8

@[li_instance] instance (priority := 1001 - 0) generic_boolean_copyable (b : Bool) (stn : BoolStrictness) (it : int_type) :
    Copyable (b @@ generic_boolean (GF := GF) stn it) where
  copy_own_persistent _ := by dsimp only [with_refinement_mk, generic_boolean, generic_boolean_type]; infer_instance
  copy_shr_acc E ot l hE hot := by
    dsimp only [with_refinement_mk, generic_boolean, generic_boolean_type] at hot ⊢
    rw [is_bool_ot_layout ot it stn hot]
    iintro ⟨%v, %n, %hv, %hb, Hly, Hl⟩
    imod heap_mapsto_own_state_to_mt l v E .Shr hE $$ Hl with ⟨%q, _, Hl⟩
    imodintro; iframe Hly; iexists q, v; iframe Hl
    isplit
    · iintro !>; iexists n; iframe %hv %hb
    · iintro _; imodintro; itrivial

@[li_instance] instance (priority := 1001 - 0) alloc_alive_generic_boolean (b : Bool) (stn : BoolStrictness) (it : int_type) (β : OwnState) :
    AllocAlive (b @@ generic_boolean (GF := GF) stn it) β iprop(True) where
  alloc_alive_alive l := by
    dsimp only [with_refinement_mk, generic_boolean, generic_boolean_type]
    iintro _ ⟨%v, %n, %hv, _, _, Hl⟩
    have hlen := val_to_Z_length v it n hv
    have hpos := bytes_per_int_gt_0 it
    iapply heap_mapsto_own_state_alloc l β v (by rw [hlen]; omega_loc) $$ Hl

@[li_instance] instance (priority := 1001 - 0) generic_boolean_timeless (l : loc) (b : Bool) (stn : BoolStrictness) (it : int_type) :
    Timeless ((b @@ generic_boolean (GF := GF) stn it).ty_own .Own l) := by
  dsimp only [with_refinement_mk, generic_boolean, generic_boolean_type, heap_mapsto_own_state]
  infer_instance

/-- boolean.v:116: the trace payload of `type_if_generic_boolean`'s `li_trace`. -/
inductive trace_if_bool where
  | TraceIfBool (b : Bool)

theorem type_if_generic_boolean (stn : BoolStrictness) (it : int_type) (ot : op_type)
    (b : Bool) (v : val) (T1 T2 : IProp GF) :
    iprop(⌜match ot with | BoolOp => it = u8 ∧ stn = .StrictBool | IntOp it' => it = it' | _ => False⌝ ∗
      case_destruct b (fun b' _ => li_trace (trace_if_bool.TraceIfBool b, b') (if b' then T1 else T2))) ⊢
      typed_if ot v ((b @@ generic_boolean stn it).ty_own_val v) T1 T2 := by
  unfold typed_if case_destruct li_trace
  dsimp only [with_refinement_mk, generic_boolean, generic_boolean_type]
  iintro ⟨%hot, %_, HT⟩ ⟨%n, %hv, %hb⟩
  imodintro
  cases ot with
  | BoolOp =>
    obtain ⟨rfl, rfl⟩ := hot
    iexists b; iframe HT
    apply pure_intro
    apply (val_to_bool_iff_val_to_Z v b).mpr
    simpa only [represents_boolean] using hb ▸ hv
  | IntOp it' =>
    subst it'
    iexists n; iframe %hv
    have he := represents_boolean_eq stn n b hb
    have hif : (if n ≠ 0 then T1 else T2) = (if b then T1 else T2) := by
      rw [← he]; simp only [decide_eq_true_eq]
    rw [hif]; iexact HT
  | PtrOp => contradiction
  | StructOp _ _ => contradiction
  | UntypedOp _ => contradiction

theorem type_assert_generic_boolean (v : val) (stn : BoolStrictness) (it : int_type)
    (ot : op_type) (b : Bool) (s : stmt) (fn : function) (ls : List loc)
    (R : val → RefinedType GF → IProp GF) (Q : gmap label stmt) :
    iprop(⌜match ot with | BoolOp => it = u8 ∧ stn = .StrictBool | IntOp it' => it = it' | _ => False⌝ ∗
      ⌜b = true⌝ ∗ typed_stmt s fn ls R Q) ⊢
      typed_assert ot v ((b @@ generic_boolean stn it).ty_own_val v) s fn ls R Q := by
  unfold typed_assert
  dsimp only [with_refinement_mk, generic_boolean, generic_boolean_type]
  iintro ⟨%hot, %hb, HT⟩ ⟨%n, %hv, %hn⟩
  imodintro
  cases ot with
  | BoolOp =>
    obtain ⟨rfl, rfl⟩ := hot
    iexists b; iframe HT %hb
    apply pure_intro
    apply (val_to_bool_iff_val_to_Z v b).mpr
    simpa only [represents_boolean] using hn ▸ hv
  | IntOp it' =>
    subst it'
    iexists n; iframe HT %hv
    exact pure_intro (of_decide_eq_true ((represents_boolean_eq stn n b hn).trans hb))
  | PtrOp => contradiction
  | StructOp _ _ => contradiction
  | UntypedOp _ => contradiction

theorem type_val_builtin_boolean (b : Bool) (T : RefinedType GF → IProp GF) :
    T (b @@ builtin_boolean) ⊢ typed_value (val_of_bool b) T := by
  unfold typed_value
  iintro HT
  iexists b @@ builtin_boolean
  iframe HT
  dsimp only [with_refinement_mk, builtin_boolean, generic_boolean, generic_boolean_type]
  iexists bool_to_Z b
  isplit
  · exact pure_intro ((val_to_bool_iff_val_to_Z _ _).mp (val_to_of_bool b))
  · exact pure_intro rfl

theorem type_cast_boolean (b : Bool) (it1 it2 : int_type) (v : val)
    (T : val → RefinedType GF → IProp GF) :
    (∀ v, T v (b @@ boolean it2)) ⊢
    typed_un_op v ((b @@ boolean it1).ty_own_val v)
      (CastOp (IntOp it2)) (IntOp it1) T := by
  unfold typed_un_op typed_val_expr
  dsimp only [with_refinement_mk, boolean, generic_boolean, generic_boolean_type, represents_boolean]
  iintro HT ⟨%n, %hv, %hb⟩ %Φ HΦ
  subst n
  obtain ⟨v', hv'⟩ := val_of_Z_bool_is_Some (val_to_byte_prov v) it2 b
  iapply wp_cast_int Φ v v' (bool_to_Z b) ⊤ it1 it2 hv hv'
  iintro !>
  ihave HT := HT $$ %v'
  iapply HΦ $$ [ ] HT
  dsimp only [with_refinement_mk, boolean, generic_boolean, generic_boolean_type]
  iexists bool_to_Z b
  isplit
  · exact pure_intro (val_to_of_Z _ _ _ _ hv')
  · exact pure_intro rfl

theorem type_cast_boolean_builtin_boolean (b : Bool) (it : int_type) (v : val)
    (T : val → RefinedType GF → IProp GF) :
    (∀ v, T v (b @@ builtin_boolean)) ⊢
    typed_un_op v ((b @@ boolean it).ty_own_val v)
      (CastOp BoolOp) (IntOp it) T := by
  unfold typed_un_op typed_val_expr
  dsimp only [with_refinement_mk, builtin_boolean, boolean, generic_boolean, generic_boolean_type, represents_boolean]
  iintro HT ⟨%n, %hv, %hb⟩ %Φ HΦ
  subst n
  iapply wp_cast_int_bool Φ v (bool_to_Z b) ⊤ it hv
  iintro !>
  have he : decide (bool_to_Z b ≠ 0) = b := by cases b <;> decide
  rw [he]
  ihave HT := HT $$ %(val_of_bool b)
  iapply HΦ $$ [ ] HT
  dsimp only [with_refinement_mk, builtin_boolean, boolean, generic_boolean, generic_boolean_type]
  iexists bool_to_Z b
  isplit
  · exact pure_intro ((val_to_bool_iff_val_to_Z _ _).mp (val_to_of_bool b))
  · exact pure_intro rfl

theorem type_cast_builtin_boolean_boolean (b : Bool) (it : int_type) (v : val)
    (T : val → RefinedType GF → IProp GF) :
    (∀ v, T v (b @@ boolean it)) ⊢
    typed_un_op v ((b @@ builtin_boolean).ty_own_val v)
      (CastOp (IntOp it)) BoolOp T := by
  unfold typed_un_op typed_val_expr
  dsimp only [with_refinement_mk, builtin_boolean, boolean, generic_boolean, generic_boolean_type, represents_boolean]
  iintro HT ⟨%n, %hv, %hb⟩ %Φ HΦ
  subst n
  obtain ⟨v', hv'⟩ := val_of_Z_bool_is_Some none it b
  iapply wp_cast_bool_int Φ b v v' ⊤ it ((val_to_bool_iff_val_to_Z _ _).mpr hv) hv'
  iintro !>
  ihave HT := HT $$ %v'
  iapply HΦ $$ [ ] HT
  dsimp only [with_refinement_mk, builtin_boolean, boolean, generic_boolean, generic_boolean_type]
  iexists bool_to_Z b
  isplit
  · exact pure_intro (val_to_of_Z _ _ _ _ hv')
  · exact pure_intro rfl

/-! boolean.v:130, 144, 233, 248, 259, 272: the registrations. -/

@[reducible] def type_if_generic_boolean_inst := [instance type_if_generic_boolean]
attribute [instance 1001 - 0, li_instance] type_if_generic_boolean_inst
@[reducible] def type_assert_generic_boolean_inst := [instance type_assert_generic_boolean]
attribute [instance 1001 - 0, li_instance] type_assert_generic_boolean_inst
@[reducible] def type_cast_boolean_inst := [instance type_cast_boolean]
attribute [instance 1001 - 0, li_instance] type_cast_boolean_inst
@[reducible] def type_val_builtin_boolean_inst := [instance type_val_builtin_boolean]
attribute [instance 1001 - 0, li_instance] type_val_builtin_boolean_inst
@[reducible] def type_cast_boolean_builtin_boolean_inst := [instance type_cast_boolean_builtin_boolean]
attribute [instance 1001 - 0, li_instance] type_cast_boolean_builtin_boolean_inst
@[reducible] def type_cast_builtin_boolean_boolean_inst := [instance type_cast_builtin_boolean_boolean]
attribute [instance 1001 - 0, li_instance] type_cast_builtin_boolean_boolean_inst

end RefinedC.Typing
