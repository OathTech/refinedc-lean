import RefinedC.Typing.Padded
import RefinedC.Typing.ProgramSubsumption
import RefinedC.Typing.IntFacts
import RefinedC.Iris.PointerLifting
/-!
FOLLOWED: RefinedC 2e89846b, typing/union.v:9–260 (BSD).
Active and tagged unions retain padding, reconstruction and valid tag lookup.
The tag, variant and tagged-union records alias the complete integer, padded
and struct records with identical fields. The `[instance …]` definitions are instances through `i2p` at upstream's
costs, the trace payload `trace_union` and the `case_destruct`/`li_trace` form of `type_binop_tunion_tag_int` the
upstream's, `type_place_variant`'s premise stdpp's `TCEq` as iris-lean's `Iris.Std.TCEq`.
-/
namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode Iris.ProgramLogic
variable {GF : BundledGFunctors} [TypeG GF]
def active_union (ul : union_layout) (f : var_name) (ty : RefinedType GF) : RefinedType GF where
  ty_has_op_type _ _ := False
  ty_own β l := iprop(∃ ly,⌜layout_of_union_member f ul = some ly⌝ ∗ (padded ty ly (ul_layout ul)).ty_own β l)
  ty_own_val _ := iprop(True)
  ty_share l E h := by
    iintro ⟨%ly,Hly,H⟩
    imod (padded ty ly (ul_layout ul)).ty_share l E h $$ H with H
    imodintro; iexists ly; iframe Hly H
  ty_shr_pers _ := inferInstance
  ty_aligned _ _ _ h := h.elim
  ty_size_eq _ _ _ h := h.elim
  ty_deref _ _ _ h := h.elim
  ty_ref _ _ _ _ h := h.elim
  ty_memcast_compat _ _ _ _ h := h.elim

omit [TypeG GF] in
private theorem member_le_max (l : List Nat) (n : Nat) (h : n ∈ l) : n ≤ max_list l := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

private theorem union_member_layout_le (ul : union_layout) (n : var_name) (ly : layout)
    (h : layout_of_union_member n ul = some ly) : ly ⊑ ul_layout ul := by
  have hm := layout_of_union_member_in_ul n ul ly h
  constructor
  · exact member_le_max _ _ (List.mem_map.mpr ⟨ly,hm,rfl⟩)
  · exact member_le_max _ _ (List.mem_map.mpr ⟨ly,hm,rfl⟩)

theorem type_place_uninit_union (K : List (place_ectx_item GF)) (β : OwnState) (ul : union_layout)
    (n : var_name) (l : loc)
    (T : loc → OwnState → RefinedType GF → (RefinedType GF → RefinedType GF) → (RefinedType GF → IProp GF) → IProp GF) :
    iprop(∃ ly,⌜layout_of_union_member n ul = some ly⌝ ∗
      typed_place (.GetMemberUnionPCtx ul n :: K) l β (active_union ul n (uninit ly)) T) ⊢
      typed_place (.GetMemberUnionPCtx ul n :: K) l β (uninit (ul_layout ul)) T := by
  unfold typed_place
  iintro ⟨%ly,%hly,HP⟩ %Φ H HΦ
  iapply HP $$ [H] HΦ
  dsimp only [active_union]
  iexists ly; iframe %hly
  iapply apply_subsume_place_true l β (uninit (ul_layout ul)) l β (padded (uninit ly) ly (ul_layout ul)) $$ H
  iapply subsume_uninit_padded
  iexists ()
  isplit; exact pure_intro (union_member_layout_le ul n ly hly)
  itrivial
/-- union.v:32, `[instance type_place_uninit_union]`; cost 0. -/
@[reducible] def type_place_uninit_union_inst := [instance type_place_uninit_union]
attribute [instance 1001 - 0, li_instance] type_place_uninit_union_inst

theorem type_place_active_union (K : List (place_ectx_item GF)) (β : OwnState) (ul : union_layout)
    (n : var_name) (l : loc) (ty : RefinedType GF)
    (T : loc → OwnState → RefinedType GF → (RefinedType GF → RefinedType GF) → (RefinedType GF → IProp GF) → IProp GF) :
    typed_place K (GetMemberUnionLoc l ul n) β ty
      (fun l2 β2 ty2 typ R => T l2 β2 ty2 (fun t => active_union ul n (typ t)) R) ⊢
      typed_place (.GetMemberUnionPCtx ul n :: K) l β (active_union ul n ty) T := by
  unfold typed_place
  dsimp only [active_union,padded,place_to_wp,List.foldr_cons,place_item_to_wp,GetMemberUnionLoc]
  iintro HP %Φ ⟨%ly,%hly,%hle,Hly,#Hb,Hty,Hpad⟩ HΦ
  iapply wp_get_member_union _ (val_of_loc l) l ul n ⊤ (val_to_of_loc l) $$ Hb
  iexists l; isplit; exact pure_intro rfl
  iapply HP $$ Hty [Hly Hpad HΦ]
  iintro %l2 %β2 %ty2 %typ %R Hl Hc HT
  iapply HΦ $$ Hl [Hly Hpad Hc] HT
  iintro %ty' H
  imod Hc $$ H with ⟨H,HR⟩
  imodintro; iframe HR
  dsimp only [active_union,padded]
  iexists ly; iframe H Hpad Hly Hb %hly %hle
/-- union.v:50, `[instance type_place_active_union]`; cost 0. -/
@[reducible] def type_place_active_union_inst := [instance type_place_active_union]
attribute [instance 1001 - 0, li_instance] type_place_active_union_inst

structure tunion_info (GF : BundledGFunctors) [TypeG GF] (A : Type) where
  ti_base_layout : struct_layout
  ti_tag_field_name : String
  ti_union_field_name : String
  ti_union_layout : union_layout
  ti_tag : A → Nat
  ti_type : A → RefinedType GF
  ti_base_layout_members : ti_base_layout.sl_members =
    [(some ti_tag_field_name,it_layout size_t),(some ti_union_field_name,ul_layout ti_union_layout)]
  ti_tags_valid (r : A) : is_Some (ti_union_layout.ul_members !! ti_tag r)
variable {A : Type}
def ti_member (ti : tunion_info GF A) (r : A) : var_name × layout :=
  (ti.ti_union_layout.ul_members !! ti.ti_tag r).getD ("",void_layout)

theorem index_of_ti_member (ti : tunion_info GF A) (x : A) :
    index_of_union (ti_member ti x).1 ti.ti_union_layout = some (ti.ti_tag x) := by
  obtain ⟨⟨n,ly⟩,h⟩ := ti.ti_tags_valid x
  simp only [ti_member,h,Option.getD_some]
  exact index_of_union_lookup ti.ti_union_layout (ti.ti_tag x) n ly h

theorem layout_of_member_ti_member (ti : tunion_info GF A) (x : A) (ly : layout)
    (h : layout_of_union_member (ti_member ti x).1 ti.ti_union_layout = some ly) : ly = (ti_member ti x).2 := by
  rw [layout_of_union_member,index_of_ti_member] at h
  obtain ⟨⟨n,ly'⟩,he⟩ := ti.ti_tags_valid x
  simp only [ti_member,he,Option.getD_some]
  simpa only [Bind.bind,Option.bind,he,Functor.map,Option.map_some,Option.some.injEq] using h.symm

/-- union.v:92: upstream's record over `ti.(ti_tag) x @ int size_t`. -/
def tunion_tag (ti : tunion_info GF A) (x : A) : RefinedType GF where
  ty_has_op_type ot _ := is_int_ot ot size_t
  ty_own β l := ((ti.ti_tag x : Int) @@ int size_t).ty_own β l
  ty_own_val v := ((ti.ti_tag x : Int) @@ int size_t).ty_own_val v
  ty_share l E h := ((ti.ti_tag x : Int) @@ int size_t).ty_share l E h
  ty_shr_pers l := ((ti.ti_tag x : Int) @@ int size_t).ty_shr_pers l
  ty_aligned ot mt l h := ((ti.ti_tag x : Int) @@ int size_t).ty_aligned ot mt l h
  ty_size_eq ot mt v h := ((ti.ti_tag x : Int) @@ int size_t).ty_size_eq ot mt v h
  ty_deref ot mt l h := ((ti.ti_tag x : Int) @@ int size_t).ty_deref ot mt l h
  ty_ref ot mt l v h := ((ti.ti_tag x : Int) @@ int size_t).ty_ref ot mt l v h
  ty_memcast_compat v ot mt st h := ((ti.ti_tag x : Int) @@ int size_t).ty_memcast_compat v ot mt st h
@[li_instance] instance (priority := 1001 - 0) copyable_tunion_tag (ti : tunion_info GF A) (x : A) : Copyable (tunion_tag ti x) := int_copyable _ _

theorem subsume_int_tunion_tag {B : Type} (M : LiModal GF) (ti : tunion_info GF A) (x : B → A)
    (n : Int) (l : loc) (β : OwnState) (T : B → IProp GF) :
    iprop(∃ y,⌜(ti.ti_tag (x y) : Int) = n⌝ ∗ T y) ⊢
      subsume ((n @@ int size_t).ty_own β l) M (fun y => (tunion_tag ti (x y)).ty_own β l) T := by
  dsimp only [subsume,tunion_tag]
  iintro ⟨%y,%he,HT⟩ H; subst n
  iapply M.li_modal_intro; iexists y; iframe H HT
/-- union.v:116, `[instance subsume_int_tunion_tag]`; cost 0. -/
@[reducible] def subsume_int_tunion_tag_inst := [instance subsume_int_tunion_tag]
attribute [instance 1001 - 0, li_instance] subsume_int_tunion_tag_inst

theorem subsume_tunion_tag {B : Type} (M : LiModal GF) (ti : tunion_info GF A) (x1 : A) (x2 : B → A)
    (l : loc) (β : OwnState) (T : B → IProp GF) :
    iprop(∃ y,⌜ti.ti_tag x1 = ti.ti_tag (x2 y)⌝ ∗ T y) ⊢
      subsume ((tunion_tag ti x1).ty_own β l) M (fun y => (tunion_tag ti (x2 y)).ty_own β l) T := by
  dsimp only [subsume,tunion_tag]
  iintro ⟨%y,%he,HT⟩ H
  iapply M.li_modal_intro; iexists y; rw [← he]; iframe H HT
/-- union.v:123, `[instance subsume_tunion_tag]`; cost 0. -/
@[reducible] def subsume_tunion_tag_inst := [instance subsume_tunion_tag]
attribute [instance 1001 - 0, li_instance] subsume_tunion_tag_inst

/-- union.v:126: `Inductive trace_union := TraceUnion (info : tunion_info A)`, the trace payload. -/
inductive trace_union (GF : BundledGFunctors) [TypeG GF] (A : Type) where
  | TraceUnion (info : tunion_info GF A)

/-- union.v:129, in upstream's `case_destruct`/`li_trace` form. -/
theorem type_binop_tunion_tag_int (op : bin_op) (it : int_type) (ti : tunion_info GF A) (x : A)
    (v1 : val) (n : Int) (v2 : val) (T : val → RefinedType GF → IProp GF) :
    case_destruct x (fun x' _ => li_trace (trace_union.TraceUnion ti, x')
      (typed_bin_op v1 (((ti.ti_tag x' : Int) @@ int size_t).ty_own_val v1)
        v2 ((n @@ int it).ty_own_val v2) op (IntOp size_t) (IntOp it) T)) ⊢
      typed_bin_op v1 ((tunion_tag ti x).ty_own_val v1) v2 ((n @@ int it).ty_own_val v2) op (IntOp size_t) (IntOp it) T := by
  dsimp only [case_destruct, li_trace, tunion_tag]
  iintro ⟨%_,H⟩; iexact H
/-- union.v:134–145, `[instance type_binop_tunion_tag_int (EqOp i32)]` and the five other comparisons; cost 0 each. -/
@[reducible] def type_binop_tunion_tag_int_eq_inst := [instance type_binop_tunion_tag_int (GF := GF) (A := A) (EqOp i32)]
attribute [instance 1001 - 0, li_instance] type_binop_tunion_tag_int_eq_inst
@[reducible] def type_binop_tunion_tag_int_ne_inst := [instance type_binop_tunion_tag_int (GF := GF) (A := A) (NeOp i32)]
attribute [instance 1001 - 0, li_instance] type_binop_tunion_tag_int_ne_inst
@[reducible] def type_binop_tunion_tag_int_gt_inst := [instance type_binop_tunion_tag_int (GF := GF) (A := A) (GtOp i32)]
attribute [instance 1001 - 0, li_instance] type_binop_tunion_tag_int_gt_inst
@[reducible] def type_binop_tunion_tag_int_lt_inst := [instance type_binop_tunion_tag_int (GF := GF) (A := A) (LtOp i32)]
attribute [instance 1001 - 0, li_instance] type_binop_tunion_tag_int_lt_inst
@[reducible] def type_binop_tunion_tag_int_ge_inst := [instance type_binop_tunion_tag_int (GF := GF) (A := A) (GeOp i32)]
attribute [instance 1001 - 0, li_instance] type_binop_tunion_tag_int_ge_inst
@[reducible] def type_binop_tunion_tag_int_le_inst := [instance type_binop_tunion_tag_int (GF := GF) (A := A) (LeOp i32)]
attribute [instance 1001 - 0, li_instance] type_binop_tunion_tag_int_le_inst

/-- union.v:149: upstream's record over `padded ty (ti_member ti x).2 (ul_layout ti.(ti_union_layout))`
(a record, as `tunion_tag` is). -/
def variant (ti : tunion_info GF A) (x : A) (ty : RefinedType GF) : RefinedType GF where
  ty_has_op_type ot _ :=
    ot = UntypedOp (ul_layout ti.ti_union_layout) ∧ ty.ty_has_op_type (UntypedOp (ti_member ti x).2) .MCNone
  ty_own β l := (padded ty (ti_member ti x).2 (ul_layout ti.ti_union_layout)).ty_own β l
  ty_own_val v := (padded ty (ti_member ti x).2 (ul_layout ti.ti_union_layout)).ty_own_val v
  ty_share l E h := (padded ty (ti_member ti x).2 (ul_layout ti.ti_union_layout)).ty_share l E h
  ty_shr_pers l := (padded ty (ti_member ti x).2 (ul_layout ti.ti_union_layout)).ty_shr_pers l
  ty_aligned ot mt l h := (padded ty (ti_member ti x).2 (ul_layout ti.ti_union_layout)).ty_aligned ot mt l h
  ty_size_eq ot mt v h := (padded ty (ti_member ti x).2 (ul_layout ti.ti_union_layout)).ty_size_eq ot mt v h
  ty_deref ot mt l h := (padded ty (ti_member ti x).2 (ul_layout ti.ti_union_layout)).ty_deref ot mt l h
  ty_ref ot mt l v h := (padded ty (ti_member ti x).2 (ul_layout ti.ti_union_layout)).ty_ref ot mt l v h
  ty_memcast_compat v ot mt st h :=
    (padded ty (ti_member ti x).2 (ul_layout ti.ti_union_layout)).ty_memcast_compat v ot mt st h
/-- union.v:225: upstream's `rtype` whose `rty r` is the record over `struct ti.(ti_base_layout) [tunion_tag ti r;
variant ti r (ti.(ti_type) r)]` (a record, as `tunion_tag` is; upstream's TODO on extracting the
inner type is upstream's). -/
def tunion (ti : tunion_info GF A) : RType GF A :=
  ⟨fun r =>
    { ty_has_op_type := is_struct_ot ti.ti_base_layout [tunion_tag ti r, variant ti r (ti.ti_type r)]
      ty_own β l := (struct ti.ti_base_layout [tunion_tag ti r, variant ti r (ti.ti_type r)]).ty_own β l
      ty_own_val v := (struct ti.ti_base_layout [tunion_tag ti r, variant ti r (ti.ti_type r)]).ty_own_val v
      ty_share l E h := (struct ti.ti_base_layout [tunion_tag ti r, variant ti r (ti.ti_type r)]).ty_share l E h
      ty_shr_pers l := (struct ti.ti_base_layout [tunion_tag ti r, variant ti r (ti.ti_type r)]).ty_shr_pers l
      ty_aligned ot mt l h :=
        (struct ti.ti_base_layout [tunion_tag ti r, variant ti r (ti.ti_type r)]).ty_aligned ot mt l h
      ty_size_eq ot mt v h :=
        (struct ti.ti_base_layout [tunion_tag ti r, variant ti r (ti.ti_type r)]).ty_size_eq ot mt v h
      ty_deref ot mt l h := (struct ti.ti_base_layout [tunion_tag ti r, variant ti r (ti.ti_type r)]).ty_deref ot mt l h
      ty_ref ot mt l v h :=
        (struct ti.ti_base_layout [tunion_tag ti r, variant ti r (ti.ti_type r)]).ty_ref ot mt l v h
      ty_memcast_compat v ot mt st h :=
        (struct ti.ti_base_layout [tunion_tag ti r, variant ti r (ti.ti_type r)]).ty_memcast_compat v ot mt st h }⟩

theorem subsume_active_union_variant {B : Type} (M : LiModal GF) (ti : tunion_info GF A) (ul : union_layout)
    (x : B → A) (l : loc) (β : OwnState) (ty1 : RefinedType GF) (ty2 : B → RefinedType GF) (n : var_name)
    (T : B → IProp GF) :
    iprop(ty1.ty_own β (GetMemberUnionLoc l ul n) -∗ M.li_modal (iprop(∃ y,⌜ti.ti_union_layout = ul⌝ ∗
      ⌜(ti_member ti (x y)).1 = n⌝ ∗ (ty2 y).ty_own β (GetMemberUnionLoc l ul n) ∗ T y))) ⊢
      subsume ((active_union ul n ty1).ty_own β l) M (fun y => (variant ti (x y) (ty2 y)).ty_own β l) T := by
  dsimp only [subsume,active_union,GetMemberUnionLoc,variant]
  iintro HT ⟨%ly,%hly,H⟩
  ihave ⟨H,Hpad⟩ := padded_focus l β ty1 (ul_layout ul) ly $$ H
  ihave HM := HT $$ H
  iapply M.li_modal_bind; iframe HM
  iintro ⟨%y,%hul,%hn,H,HT⟩
  subst ul
  rw [← hn] at hly
  have he := layout_of_member_ti_member ti (x y) ly hly
  subst ly
  iapply M.li_modal_intro; iexists y; iframe HT
  iapply Hpad $$ %(ty2 y) H
/-- union.v:173, `[instance subsume_active_union_variant]`; cost 0. -/
@[reducible] def subsume_active_union_variant_inst := [instance subsume_active_union_variant]
attribute [instance 1001 - 0, li_instance] subsume_active_union_variant_inst

theorem subsume_variant_variant {B : Type} (M : LiModal GF) (ti : tunion_info GF A) (x1 : A) (x2 : B → A)
    (l : loc) (β : OwnState) (ty1 : RefinedType GF) (ty2 : B → RefinedType GF) (T : B → IProp GF) :
    iprop(ty1.ty_own β (GetMemberUnionLoc l ti.ti_union_layout (ti_member ti x1).1) -∗
      M.li_modal (iprop(∃ y,⌜ti.ti_tag x1 = ti.ti_tag (x2 y)⌝ ∗
        (ty2 y).ty_own β (GetMemberUnionLoc l ti.ti_union_layout (ti_member ti x1).1) ∗ T y))) ⊢
      subsume ((variant ti x1 ty1).ty_own β l) M (fun y => (variant ti (x2 y) (ty2 y)).ty_own β l) T := by
  dsimp only [subsume,variant,GetMemberUnionLoc]
  iintro HT H
  ihave ⟨H,Hpad⟩ := padded_focus l β ty1 (ul_layout ti.ti_union_layout) (ti_member ti x1).2 $$ H
  ihave HM := HT $$ H
  iapply M.li_modal_bind; iframe HM
  iintro ⟨%y,%htag,H,HT⟩
  have hm : ti_member ti x1 = ti_member ti (x2 y) := by unfold ti_member; rw [htag]
  iapply M.li_modal_intro; iexists y; iframe HT
  rw [← hm]
  iapply Hpad $$ %(ty2 y) H
/-- union.v:187, `[instance subsume_variant_variant]`; cost 0. -/
@[reducible] def subsume_variant_variant_inst := [instance subsume_variant_variant]
attribute [instance 1001 - 0, li_instance] subsume_variant_variant_inst

/-- union.v:190, with upstream's class premise `{Heq : TCEq (ti_member ti x).1 n}` (stdpp's `TCEq`, iris-lean's
`Iris.Std.TCEq`). -/
theorem type_place_variant (K : List (place_ectx_item GF)) (β : OwnState) (ul : union_layout)
    (n : var_name) (l : loc) (ty : RefinedType GF) (ti : tunion_info GF A) (x : A)
    [Iris.Std.TCEq (ti_member ti x).1 n]
    (T : loc → OwnState → RefinedType GF → (RefinedType GF → RefinedType GF) → (RefinedType GF → IProp GF) → IProp GF) :
    iprop(⌜ul = ti.ti_union_layout⌝ ∗ typed_place K (GetMemberUnionLoc l ul n) β ty
      (fun l2 β2 ty2 typ R => T l2 β2 ty2 (fun t => variant ti x (typ t)) R)) ⊢
      typed_place (.GetMemberUnionPCtx ul n :: K) l β (variant ti x ty) T := by
  unfold typed_place
  iintro ⟨%hul,HP⟩
  subst ul
  dsimp only [variant,padded,place_to_wp,List.foldr_cons,place_item_to_wp,GetMemberUnionLoc]
  iintro %Φ ⟨%hle,Hly,#Hb,Hty,Hpad⟩ HΦ
  iapply wp_get_member_union _ (val_of_loc l) l ti.ti_union_layout n ⊤ (val_to_of_loc l) $$ Hb
  iexists l; isplit; exact pure_intro rfl
  iapply HP $$ Hty [Hly Hpad HΦ]
  iintro %l2 %β2 %ty2 %typ %R Hl Hc HT
  iapply HΦ $$ Hl [Hly Hpad Hc] HT
  iintro %ty' H
  imod Hc $$ H with ⟨H,HR⟩
  imodintro; iframe HR
  dsimp only [variant,padded]
  iframe H Hpad Hly Hb %hle
/-- union.v:206–207, `[instance type_place_variant]` at `| 20` (its `TCEq` premise selects the member; the `| 50` rule
below handles the other members). -/
@[reducible] def type_place_variant_inst := [instance type_place_variant]
attribute [instance 1001 - 20, li_instance] type_place_variant_inst

theorem type_place_variant_neq (K : List (place_ectx_item GF)) (ul : union_layout) (n : var_name)
    (l : loc) (ty : RefinedType GF) (ti : tunion_info GF A) (x : A)
    (T : loc → OwnState → RefinedType GF → (RefinedType GF → RefinedType GF) → (RefinedType GF → IProp GF) → IProp GF) :
    iprop(⌜ul = ti.ti_union_layout⌝ ∗ ⌜ty.ty_has_op_type (UntypedOp (ti_member ti x).2) .MCNone⌝ ∗
      ∀ v,ty.ty_own_val v -∗ typed_place (.GetMemberUnionPCtx ul n :: K) l .Own (uninit (ul_layout ul)) T) ⊢
      typed_place (.GetMemberUnionPCtx ul n :: K) l .Own (variant ti x ty) T := by
  iintro ⟨%hul,%hot,HP⟩
  subst ul
  iapply typed_place_subsume _ l (variant ti x ty) (uninit (ul_layout ti.ti_union_layout)) .Own T
  dsimp only [variant]
  iapply subsume_padded_uninit
  isplit; exact pure_intro hot
  iintro %v Hv
  dsimp only [subsume,lm_id,id]
  iintro H; iexists (); iframe H
  iapply HP $$ %v Hv
/-- union.v:217–218, `[instance type_place_variant_neq]` at `| 50`. -/
@[reducible] def type_place_variant_neq_inst := [instance type_place_variant_neq]
attribute [instance 1001 - 50, li_instance] type_place_variant_neq_inst

theorem simplify_hyp_tunion (ti : tunion_info GF A) (x : A) (l : loc) (β : OwnState) (M : LiModal GF) (T : IProp GF) :
    iprop((struct ti.ti_base_layout [tunion_tag ti x,variant ti x (ti.ti_type x)]).ty_own β l -∗ M.li_modal T) ⊢
      simplify_hyp ((x @@ tunion ti).ty_own β l) M T := .rfl

theorem simplify_goal_tunion (ti : tunion_info GF A) (x : A) (l : loc) (β : OwnState) (M : LiModal GF) (T : IProp GF) :
    iprop((struct ti.ti_base_layout [tunion_tag ti x,variant ti x (ti.ti_type x)]).ty_own β l ∗ T) ⊢
      simplify_goal M ((x @@ tunion ti).ty_own β l) T := by
  unfold simplify_goal
  refine Entails.trans ?_ (M.li_modal_intro _)
  dsimp only [with_refinement_mk, tunion]
  iintro ⟨H,HT⟩; iframe HT; iexact H
/-- union.v:251, `[instance simplify_hyp_tunion with 0%N]`; cost 0. -/
@[reducible] def simplify_hyp_tunion_inst := [instance simplify_hyp_tunion with 0]
attribute [instance 1001 - 0, li_instance] simplify_hyp_tunion_inst
/-- union.v:260, `[instance simplify_goal_tunion with 0%N]`; cost 0. -/
@[reducible] def simplify_goal_tunion_inst := [instance simplify_goal_tunion with 0]
attribute [instance 1001 - 0, li_instance] simplify_goal_tunion_inst
end RefinedC.Typing
