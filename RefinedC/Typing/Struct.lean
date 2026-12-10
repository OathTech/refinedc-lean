import RefinedC.Typing.TypeRelations
import RefinedC.Iris.ByteType
import RefinedC.Typing.TypeOwnership
import RefinedC.Typing.Memcast
import RefinedC.Typing.TypeClasses

/-!
FOLLOWED: RefinedC 2e89846b, typing/struct.v:10–176,248–267 (BSD).
Full struct type, including padding and all type-record obligations. Source
Proper instances become pointwise logical laws; AllocAlive takes the explicit
member witness represented by TCExists in Coq. Aggregate access and memcast
proofs factor into structural inductions without changing the predicates.
-/

namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode
variable {GF : BundledGFunctors} [TypeG GF]

def is_struct_ot (sl : struct_layout) (tys : List (RefinedType GF)) (ot : op_type) (mt : MemcastCompat) : Prop :=
  (field_names sl.sl_members).length = tys.length ∧
  match ot with
  | StructOp sl' ots => sl' = sl ∧ mt ≠ .MCId ∧ ots.length = tys.length ∧
    (((tys.zip (field_members sl.sl_members)).zip ots).foldr
      (fun x acc => (x.1.1.ty_has_op_type x.2 mt ∧ ot_layout x.2 = x.1.2.2) ∧ acc) True)
  | UntypedOp ly => ly = layout_of sl ∧
    ((tys.zip (field_members sl.sl_members)).foldr
      (fun x acc => x.1.ty_has_op_type (UntypedOp x.2.2) mt ∧ acc) True)
  | _ => False

theorem is_struct_ot_layout (sl : struct_layout) (tys : List (RefinedType GF)) (ot : op_type) (mt : MemcastCompat)
    (h : is_struct_ot sl tys ot mt) : ot_layout ot = layout_of sl := by
  cases ot <;> simp_all [is_struct_ot, ot_layout]

private theorem untyped_supported (ms : field_list) (tys : List (RefinedType GF)) (mt : MemcastCompat)
    (hlen : (field_names ms).length = tys.length)
    (hfold : (tys.zip (field_members ms)).foldr
      (fun x acc => x.1.ty_has_op_type (UntypedOp x.2.2) mt ∧ acc) True) :
    Forall2 (fun m ty => ∃ ot mt, ot_layout ot = m.2 ∧ ty.ty_has_op_type ot mt)
      ms (pad_struct ms tys uninit) := by
  induction ms generalizing tys with
  | nil => exact .nil
  | cons m ms ih =>
    obtain ⟨n, ly⟩ := m
    cases n with
    | none =>
      simp only [field_names, omap, List.filterMap_cons] at hlen
      simp only [field_members, omap, List.filterMap_cons] at hfold
      apply List.Forall₂.cons
      · exact ⟨UntypedOp ly, .MCNone, rfl, rfl⟩
      · exact ih tys hlen hfold
    | some n =>
      cases tys with
      | nil => simp [field_names, omap] at hlen
      | cons ty tys =>
        simp only [field_names, omap, List.filterMap_cons, List.length_cons] at hlen
        simp only [field_members, omap, List.filterMap_cons] at hfold
        apply List.Forall₂.cons
        · exact ⟨UntypedOp ly, mt, rfl, hfold.1⟩
        · exact ih tys (Nat.succ.inj hlen) hfold.2

private theorem typed_supported (ms : field_list) (tys : List (RefinedType GF))
    (ots : List op_type) (mt : MemcastCompat)
    (hlen : (field_names ms).length = tys.length) (hots : ots.length = tys.length)
    (hfold : ((tys.zip (field_members ms)).zip ots).foldr
      (fun x acc => (x.1.1.ty_has_op_type x.2 mt ∧ ot_layout x.2 = x.1.2.2) ∧ acc) True) :
    Forall2 (fun m ty => ∃ ot mt, ot_layout ot = m.2 ∧ ty.ty_has_op_type ot mt)
      ms (pad_struct ms tys uninit) := by
  induction ms generalizing tys ots with
  | nil => exact .nil
  | cons m ms ih =>
    obtain ⟨n, ly⟩ := m
    cases n with
    | none =>
      simp only [field_names, omap, List.filterMap_cons] at hlen
      simp only [field_members, omap, List.filterMap_cons] at hfold
      apply List.Forall₂.cons
      · exact ⟨UntypedOp ly, .MCNone, rfl, rfl⟩
      · exact ih tys ots hlen hots hfold
    | some n =>
      cases tys with
      | nil => simp [field_names, omap] at hlen
      | cons ty tys =>
        cases ots with
        | nil => simp at hots
        | cons ot ots =>
          simp only [field_names, omap, List.filterMap_cons, List.length_cons] at hlen
          simp only [field_members, omap, List.filterMap_cons] at hfold
          apply List.Forall₂.cons
          · exact ⟨ot, mt, hfold.1.2, hfold.1.1⟩
          · exact ih tys ots (Nat.succ.inj hlen) (Nat.succ.inj hots) hfold.2

theorem is_struct_ot_forall (sl : struct_layout) (tys : List (RefinedType GF))
    (ot : op_type) (mt : MemcastCompat) (h : is_struct_ot sl tys ot mt) :
    ot_layout ot = layout_of sl ∧
    Forall2 (fun m ty => ∃ ot mt, ot_layout ot = m.2 ∧ ty.ty_has_op_type ot mt)
      sl.sl_members (pad_struct sl.sl_members tys uninit) := by
  refine ⟨is_struct_ot_layout sl tys ot mt h, ?_⟩
  cases ot with
  | BoolOp => exact h.2.elim
  | IntOp _ => exact h.2.elim
  | PtrOp => exact h.2.elim
  | StructOp sl' ots => exact typed_supported sl.sl_members tys ots mt h.1 h.2.2.2.1 h.2.2.2.2
  | UntypedOp _ => exact untyped_supported sl.sl_members tys mt h.1 h.2.2

def struct_values (ms : field_list) (tys : List (RefinedType GF)) (v : val) : IProp GF := iprop%
  ⌜v.length = sum_list ((ms.map Prod.snd).map ly_size)⌝ ∗
    [∗list] v';ty ∈ reshape ((ms.map Prod.snd).map ly_size) v;tys, ty.ty_own_val v'

private theorem member_offset_zero (m : Option var_name × layout) (ms : field_list) :
    offset_of_idx (m :: ms) 0 = 0 := rfl

private theorem member_offset_succ (m : Option var_name × layout) (ms : field_list) (i : Nat) :
    offset_of_idx (m :: ms) (i + 1) = m.2.ly_size + offset_of_idx ms i := rfl

private theorem sum_cons (n : Nat) (ns : List Nat) : sum_list (n :: ns) = n + sum_list ns := rfl

private theorem struct_deref (ms : field_list) (tys : List (RefinedType GF)) (l : loc)
    (ht : Forall2 (fun m ty => ∃ ot mt, ot_layout ot = m.2 ∧ ty.ty_has_op_type ot mt) ms tys) :
    loc_in_bounds l (sum_list ((ms.map Prod.snd).map ly_size)) ∗
      ([∗list] i ↦ ty ∈ tys, ty.ty_own .Own (l +ₗ (offset_of_idx ms i : Int))) ⊢
      ∃ v, heap_mapsto l 1 v ∗ struct_values ms tys v := by
  induction ht generalizing l with
  | nil =>
    simp only [List.map_nil, sum_list, List.sum_nil, BigSepL.bigSepL_nil.to_eq]
    iintro ⟨Hb, _⟩
    iexists []
    rw [(heap_mapsto_nil l 1).to_eq]
    iframe Hb
    unfold struct_values
    simp only [List.map_nil, reshape, BigSepL2.bigSepL2_nil.to_eq]
    isplit; exact pure_intro rfl
    itrivial
  | @cons m ty ms tys ht hts ih =>
    obtain ⟨ot, mt, hly, hot⟩ := ht
    simp only [List.map_cons, BigSepL.bigSepL_cons.to_eq, member_offset_zero,
      Int.natCast_zero, shift_loc_0, member_offset_succ, ← shift_loc_assoc_nat]
    iintro ⟨#Hb, Hty, Htys⟩
    ihave ⟨%v, Hl, Hv⟩ := ty.ty_deref ot mt l hot $$ Hty
    ihave %hlen := ty.ty_size_eq ot mt v hot $$ Hv
    change v.length = (ot_layout ot).ly_size at hlen
    rw [hly] at hlen
    ihave Htail := ih (l +ₗ (m.2.ly_size : Int)) $$ [Htys]
    · iframe Htys
      isimp only [sum_cons, ← (loc_in_bounds_split l m.2.ly_size _).to_eq] at Hb
      icases Hb with ⟨_, Hb⟩; iexact Hb
    icases Htail with ⟨%vs, Hls, Hvs⟩
    isimp only [struct_values] at Hvs
    icases Hvs with ⟨%hlenvs, Hvs⟩
    iexists (v ++ vs)
    rw [(heap_mapsto_app l v vs 1).to_eq, hlen]
    iframe Hl Hls
    unfold struct_values
    simp only [List.map_cons, reshape, List.take_left' hlen, List.drop_left' hlen,
      BigSepL2.bigSepL2_cons.to_eq]
    iframe Hv Hvs
    exact pure_intro (by rw [List.length_append, hlen, hlenvs]; rfl)

private theorem struct_ref (ms : field_list) (tys : List (RefinedType GF)) (l : loc) (v : val)
    (ht : Forall2 (fun m ty => ∃ ot mt, ot_layout ot = m.2 ∧ ty.ty_has_op_type ot mt) ms tys)
    (hl : check_fields_aligned_alt ms l) :
    heap_mapsto l 1 v ⊢ struct_values ms tys v -∗
      loc_in_bounds l (sum_list ((ms.map Prod.snd).map ly_size)) ∗
        [∗list] i ↦ ty ∈ tys, ty.ty_own .Own (l +ₗ (offset_of_idx ms i : Int)) := by
  induction ht generalizing l v with
  | nil =>
    simp only [List.map_nil, sum_list, List.sum_nil, BigSepL.bigSepL_nil.to_eq]
    iintro Hl _
    isplit
    · iapply heap_mapsto_loc_in_bounds_0 l 1 v $$ Hl
    · itrivial
  | @cons m ty ms tys ht hts ih =>
    obtain ⟨ot, mt, hly, hot⟩ := ht
    unfold struct_values
    simp only [List.map_cons, reshape, BigSepL2.bigSepL2_cons.to_eq,
      BigSepL.bigSepL_cons.to_eq, member_offset_zero, Int.natCast_zero, shift_loc_0,
      member_offset_succ, ← shift_loc_assoc_nat]
    iintro Hl ⟨%hv, Hty, Htys⟩
    have hlen : (v.take m.2.ly_size).length = m.2.ly_size := by
      rw [List.length_take, Nat.min_eq_left]
      rw [sum_cons] at hv
      omega
    ihave #Hb := heap_mapsto_loc_in_bounds l 1 v $$ Hl
    ihave Hsplit := (heap_mapsto_app l (v.take m.2.ly_size) (v.drop m.2.ly_size) 1).mp
    isimp only [List.take_append_drop, hlen] at Hsplit
    ihave ⟨Hl1, Hl2⟩ := Hsplit $$ Hl
    isplitl []
    · isimp only [hv] at Hb; iexact Hb
    isplitl [Hl1 Hty]
    · have hl0 : has_layout_loc l (ot_layout ot) := by rw [hly]; exact hl.1
      iapply ty.ty_ref ot mt l (v.take m.2.ly_size) hot $$ %hl0 Hl1 Hty
    · ihave Htail := ih (l +ₗ (m.2.ly_size : Int)) (v.drop m.2.ly_size) hl.2 $$ Hl2 [Htys]
      · unfold struct_values
        iframe Htys
        exact pure_intro (by rw [List.length_drop, hv, sum_cons, Nat.add_sub_cancel_left])
      · icases Htail with ⟨_, Htail⟩; iexact Htail

private theorem value_sizes (ms : field_list) (tys : List (RefinedType GF))
    (ht : Forall2 (fun m ty => ∃ ot mt, ot_layout ot = m.2 ∧ ty.ty_has_op_type ot mt) ms tys)
    (vs : List val) :
    ([∗list] v;ty ∈ vs;tys, ty.ty_own_val v) ⊢ ⌜Forall2 (fun v m => has_layout_val v m.2) vs ms⌝ := by
  induction ht generalizing vs with
  | nil =>
    iintro H
    ihave %hlen := BigSepL2.bigSepL2_length $$ H
    have he : vs = [] := by cases vs <;> simp_all
    subst vs
    exact pure_intro .nil
  | @cons m ty ms tys ht hts ih =>
    obtain ⟨ot, mt, hly, hot⟩ := ht
    cases vs with
    | nil =>
      iintro H
      ihave %hlen := BigSepL2.bigSepL2_length $$ H
      simp only [List.length_nil, List.length_cons] at hlen
      omega
    | cons v vs =>
      rw [BigSepL2.bigSepL2_cons.to_eq]
      iintro ⟨Hv, Hvs⟩
      ihave %hv := ty.ty_size_eq ot mt v hot $$ Hv
      ihave %hvs := ih vs $$ Hvs
      exact pure_intro (.cons (by rw [← hly]; exact hv) hvs)

private theorem pair_lookup {A B : Type} {R : A → B → Prop} {xs : List A} {ys : List B}
    (h : Forall2 R xs ys) (i : Nat) (x : A) (y : B)
    (hx : xs[i]? = some x) (hy : ys[i]? = some y) : R x y := by
  induction h generalizing i with
  | nil => simp at hx
  | @cons a b axs bs h hs ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hy
      subst x; subst y; exact h
    | succ i => exact ih i hx hy

private theorem cast_values (ms : field_list) (tys : List (RefinedType GF))
    (ots : List op_type) (st : gset addr × heap_state)
    (hlen : (field_names ms).length = tys.length) (hots : ots.length = tys.length)
    (hfold : ((tys.zip (field_members ms)).zip ots).foldr
      (fun x acc => (x.1.1.ty_has_op_type x.2 .MCCopy ∧ ot_layout x.2 = x.1.2.2) ∧ acc) True)
    (vs : List val) :
    ([∗list] v;ty ∈ vs;pad_struct ms tys uninit, ty.ty_own_val v) ⊢
    [∗list] v;ty ∈ zip_with (fun (f : val → val) v => f v)
      (pad_struct ms (ots.map (fun ot v => mem_cast v ot st)) (fun ly _ => replicate ly.ly_size MPoison)) vs;
      pad_struct ms tys uninit, ty.ty_own_val v := by
  induction ms generalizing tys ots vs with
  | nil =>
    simp only [pad_struct, zip_with, List.zipWith_nil_left]
    iintro _
    iapply BigSepL2.bigSepL2_nil.mpr; itrivial
  | cons m ms ih =>
    obtain ⟨n, ly⟩ := m
    cases vs with
    | nil =>
      iintro H
      ihave %hlen := BigSepL2.bigSepL2_length $$ H
      simp only [List.length_nil, pad_struct, List.length_cons] at hlen
      omega
    | cons v vs =>
      cases n with
      | none =>
        simp only [field_names, omap, List.filterMap_cons] at hlen
        simp only [field_members, omap, List.filterMap_cons] at hfold
        simp only [pad_struct, zip_with, List.zipWith_cons_cons, BigSepL2.bigSepL2_cons.to_eq]
        iintro ⟨_, Hvs⟩
        isplitl []
        · dsimp only [uninit, bytewise]
          isplit
          · exact pure_intro (by simp [has_layout_val, replicate])
          · exact pure_intro (fun _ _ => True.intro)
        · iapply ih tys ots hlen hots hfold vs $$ Hvs
      | some n =>
        cases tys with
        | nil => simp [field_names, omap] at hlen
        | cons ty tys =>
          cases ots with
          | nil => simp at hots
          | cons ot ots =>
            simp only [field_names, omap, List.filterMap_cons, List.length_cons] at hlen
            simp only [field_members, omap, List.filterMap_cons] at hfold
            simp only [pad_struct, List.map_cons, head, tail, List.head?_cons, List.tail_cons, Option.getD_some,
              zip_with, List.zipWith_cons_cons, BigSepL2.bigSepL2_cons.to_eq]
            iintro ⟨Hv, Hvs⟩
            isplitl [Hv]
            · iapply ty.ty_memcast_compat v ot .MCCopy st hfold.1.1 $$ Hv
            · iapply ih tys ots (Nat.succ.inj hlen) (Nat.succ.inj hots) hfold.2 vs $$ Hvs

/-- struct.v:54: `struct`. A struct of layout `sl` whose fields have the types `tys`, in the order of the layout's
named members; the padding between them is `uninit`. A location of this type owns each field at its offset. -/
def struct (sl : struct_layout) (tys : List (RefinedType GF)) : RefinedType GF where
  ty_has_op_type := is_struct_ot sl tys
  ty_own β l := iprop(⌜has_layout_loc l (layout_of sl)⌝ ∗
    ⌜(field_names sl.sl_members).length = tys.length⌝ ∗
    loc_in_bounds l (sum_list ((sl.sl_members.map Prod.snd).map ly_size)) ∗
    [∗list] i ↦ ty ∈ pad_struct sl.sl_members tys uninit,
      ty.ty_own β (l +ₗ (offset_of_idx sl.sl_members i : Int)))
  ty_own_val v := iprop(⌜has_layout_val v (layout_of sl)⌝ ∗
    ⌜(field_names sl.sl_members).length = tys.length⌝ ∗
    [∗list] v';ty ∈ reshape ((sl.sl_members.map Prod.snd).map ly_size) v;
      pad_struct sl.sl_members tys uninit, ty.ty_own_val v')
  ty_share l E hE := by
    iintro ⟨Hly, Hcount, Hb, Htys⟩
    iframe Hly Hcount Hb
    iapply BigSepL2.bigSepL_fupd
    iapply BigSepL.bigSepL_impl $$ Htys
    iintro !> %i %ty %_ Hty
    iapply ty.ty_share _ E hE $$ Hty
  ty_shr_pers _ := inferInstance
  ty_aligned ot mt _ h := by
    rw [is_struct_ot_layout sl tys ot mt h]
    iintro ⟨Hly, _⟩; iexact Hly
  ty_size_eq ot mt _ h := by
    rw [is_struct_ot_layout sl tys ot mt h]
    iintro ⟨Hv, _⟩; iexact Hv
  ty_deref ot mt l h := by
    iintro ⟨_, Hcount, Hb, Htys⟩
    ihave ⟨%v, Hl, Hvs⟩ := struct_deref sl.sl_members (pad_struct sl.sl_members tys uninit) l
      (is_struct_ot_forall sl tys ot mt h).2 $$ [Hb Htys]
    · iframe Hb Htys
    · iexists v; iframe Hl Hcount
      isimp only [struct_values] at Hvs
      icases Hvs with ⟨%hv, Hvs⟩
      iframe Hvs
      exact pure_intro hv
  ty_ref ot mt l v h := by
    rw [is_struct_ot_layout sl tys ot mt h]
    iintro %hl Hl ⟨%hv, Hcount, Htys⟩
    iframe %hl Hcount
    iapply struct_ref sl.sl_members (pad_struct sl.sl_members tys uninit) l v
      (is_struct_ot_forall sl tys ot mt h).2 (check_fields_aligned_alt_correct sl l hl) $$ Hl [Htys]
    unfold struct_values
    iframe Htys
    exact pure_intro hv
  ty_memcast_compat v ot mt st h := by
    cases ot with
    | BoolOp => exact h.2.elim
    | IntOp _ => exact h.2.elim
    | PtrOp => exact h.2.elim
    | UntypedOp _ =>
      cases mt with
      | MCNone => iintro _; itrivial
      | MCCopy => simp only [mem_cast, Option.getD_some]; exact .rfl
      | MCId => iintro _; exact pure_intro (fun _ => by simp only [mem_cast, Option.getD_some])
    | StructOp sl' ots =>
      have heq := h.2.1
      subst sl'
      cases mt with
      | MCNone => iintro _; itrivial
      | MCId => exact (h.2.2.1 rfl).elim
      | MCCopy =>
        iintro ⟨%hv, %hcount, Hvs⟩
        ihave %hsizes := value_sizes sl.sl_members (pad_struct sl.sl_members tys uninit)
          (is_struct_ot_forall sl tys (StructOp sl ots) .MCCopy h).2
          (reshape ((sl.sl_members.map Prod.snd).map ly_size) v) $$ Hvs
        have hm : ∀ (i : Nat) (v' : val) (n : var_name) (ly : layout),
            reshape ((sl.sl_members.map Prod.snd).map ly_size) v !! i = some v' →
            sl.sl_members !! i = some (some n, ly) → has_layout_val v' ly := by
          intro i v' n ly hv' hm'
          exact pair_lookup hsizes i v' (some n, ly) hv' hm'
        have hc := mem_cast_struct_reshape sl v st ots (h.2.2.2.1.trans h.1.symm) hv hm
        isplit
        · exact pure_intro (by rw [has_layout_val, mem_cast_length]; exact hv)
        iframe %hcount
        rw [hc]
        iapply cast_values sl.sl_members tys ots st h.1 h.2.2.2.1 h.2.2.2.2 $$ Hvs

private theorem type_list_lengths {xs ys : List (RefinedType GF)} (h : Forall2 TypeLe xs ys) :
    xs.length = ys.length := by
  induction h with
  | nil => rfl
  | @cons _ _ _ _ _ _ ih => exact congrArg Nat.succ ih

private theorem pad_types_le (ms : field_list) {xs ys : List (RefinedType GF)} (h : Forall2 TypeLe xs ys) :
    Forall2 TypeLe (pad_struct ms xs uninit) (pad_struct ms ys uninit) := by
  induction ms generalizing xs ys with
  | nil => exact .nil
  | cons m ms ih =>
    obtain ⟨n, ly⟩ := m
    cases n with
    | none =>
      exact .cons (type_le_refl (uninit ly)) (ih h)
    | some n =>
      cases h with
      | nil =>
        exact .cons (type_le_refl (uninit ly)) (ih .nil)
      | @cons x y xs ys h hs => exact .cons h (ih hs)

private theorem cells_le (β : OwnState) (f : Nat → loc)
    {xs ys : List (RefinedType GF)} (h : Forall2 TypeLe xs ys) :
    ([∗list] i ↦ ty ∈ xs, ty.ty_own β (f i)) ⊢ [∗list] i ↦ ty ∈ ys, ty.ty_own β (f i) := by
  induction h generalizing f with
  | nil => exact .rfl
  | @cons x y xs ys h hs ih =>
    simp only [BigSepL.bigSepL_cons.to_eq]
    iintro ⟨H, Hs⟩
    isplitl [H]
    · iapply h.own β (f 0) $$ H
    · iapply ih (fun i => f (i + 1)) $$ Hs

private theorem values_le (vs : List val) {xs ys : List (RefinedType GF)}
    (h : Forall2 TypeLe xs ys) :
    ([∗list] v;ty ∈ vs;xs, ty.ty_own_val v) ⊢ [∗list] v;ty ∈ vs;ys, ty.ty_own_val v := by
  induction h generalizing vs with
  | nil => exact .rfl
  | @cons x y xs ys h hs ih =>
    cases vs with
    | nil =>
      iintro H
      ihave %hlen := BigSepL2.bigSepL2_length $$ H
      simp only [List.length_nil, List.length_cons] at hlen
      omega
    | cons v vs =>
      simp only [BigSepL2.bigSepL2_cons.to_eq]
      iintro ⟨H, Hs⟩
      isplitl [H]
      · iapply h.value v $$ H
      · iapply ih vs $$ Hs

@[li_proper struct] theorem struct_le (sl : struct_layout) {xs ys : List (RefinedType GF)} (h : Forall2 TypeLe xs ys) :
    TypeLe (struct sl xs) (struct sl ys) := by
  have hlen := type_list_lengths h
  constructor
  · intro β l
    dsimp only [struct]
    iintro ⟨Hly, %hc, Hb, Htys⟩
    have hc' : (field_names sl.sl_members).length = ys.length := hc.trans hlen
    iframe Hly Hb %hc'
    iapply cells_le β _ (pad_types_le sl.sl_members h) $$ Htys
  · intro v
    dsimp only [struct]
    iintro ⟨Hv, %hc, Htys⟩
    have hc' : (field_names sl.sl_members).length = ys.length := hc.trans hlen
    iframe Hv %hc'
    iapply values_le _ (pad_types_le sl.sl_members h) $$ Htys

@[li_proper struct] theorem struct_proper (sl : struct_layout) {xs ys : List (RefinedType GF)} (h : Forall2 TypeEquiv xs ys) :
    TypeEquiv (struct sl xs) (struct sl ys) :=
  type_le_equiv_list (struct sl) (fun _ _ h => struct_le sl h) xs ys h

@[li_instance] instance (priority := 1001 - 0) struct_loc_in_bounds (sl : struct_layout) (tys : List (RefinedType GF)) (β : OwnState) :
    LocInBounds (struct sl tys) β (layout_of sl).ly_size where
  loc_in_bounds_in_bounds l := by
    dsimp only [struct, layout_of]
    iintro ⟨_, _, H, _⟩; iexact H

private theorem pad_member (ms : field_list) (tys : List (RefinedType GF))
    (hlen : (field_names ms).length = tys.length) (ty : RefinedType GF) (ht : ty ∈ tys) :
    ty ∈ pad_struct ms tys uninit := by
  induction ms generalizing tys with
  | nil =>
    have he : tys = [] := List.length_eq_zero_iff.mp hlen.symm
    subst tys; cases ht
  | cons m ms ih =>
    obtain ⟨n, ly⟩ := m
    cases n with
    | none =>
      apply List.mem_cons_of_mem
      exact ih tys hlen ht
    | some n =>
      cases tys with
      | nil => cases ht
      | cons ty' tys =>
        rcases List.mem_cons.mp ht with he | ht
        · subst ty; exact List.mem_cons_self
        · apply List.mem_cons_of_mem
          exact ih tys (Nat.succ.inj hlen) ht

set_option synthInstance.checkSynthOrder false in
/-- struct.v:253: `Global Instance struct_alloc_alive` with upstream's class premise, stdpp's `TCExists` (the counterpart
in `RefinedC/Lithium/base.lean`); cost 1. `AllocAlive`'s out-parameter `P` is determined inside the premise, through the
counterpart's predicate (Coq's `!` mode admits the evar there); Lean's static synthesis-order check reads that position as
an undetermined input and rejects the instance, so the check is off for this one declaration (listed in `AGENTS.md`);
resolution itself assigns `P` through the premise. -/
@[li_instance] instance (priority := 1001 - 1) struct_alloc_alive (sl : struct_layout) (tys : List (RefinedType GF))
    (β : OwnState) (P : IProp GF) [h : TCExists (fun ty => AllocAlive ty β P) tys] :
    AllocAlive (struct sl tys) β P := by
  have hex : ∃ ty, ty ∈ tys ∧ AllocAlive ty β P := by
    induction h with
    | TCExists_cons_hd x l => exact ⟨x, List.mem_cons_self, ‹_›⟩
    | TCExists_cons_tl x l ih =>
      obtain ⟨ty, ht, hA⟩ := ih
      exact ⟨ty, List.mem_cons_of_mem x ht, hA⟩
  constructor
  intro l
  obtain ⟨ty, ht, hA⟩ := hex
  letI := hA
  dsimp only [struct]
  iintro HP ⟨_, %hlen, _, Htys⟩
  obtain ⟨i, hi, hty⟩ := List.mem_iff_getElem.mp (pad_member sl.sl_members tys hlen ty ht)
  have hlookup := List.getElem?_eq_some_iff.mpr ⟨hi, hty⟩
  ihave Hty := BigSepL.bigSepL_lookup hlookup $$ Htys
  ihave Halive := AllocAlive.alloc_alive_alive (ty := ty) _ $$ HP Hty
  iapply alloc_alive_loc_mono (l +ₗ (offset_of_idx sl.sl_members i : Int)) l rfl $$ Halive

end RefinedC.Typing
