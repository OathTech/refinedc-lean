import RefinedC.Typing.Struct
import RefinedC.Typing.TypeBase
/-!
FOLLOWED: RefinedC 2e89846b, typing/struct.v:178–242,268–329 (BSD).
Owned/shared field focus and value focus preserve unnamed padding in reconstruction.
The subsumption iterators are explicit folds with their source length premises;
source map/list policies and generic modalities are unchanged.
-/
namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode
variable {GF : BundledGFunctors} [TypeG GF]
private def struct_named_own (ms : field_list) (tys : List (RefinedType GF)) (l : loc) (β : OwnState) : IProp GF :=
  iprop([∗list] n;ty ∈ field_names ms;tys,ty.ty_own β (l +ₗ ((offset_of ms n).getD 0 : Int)))
private theorem named_tail_eq (ms : field_list) (n : Option var_name) (ly : layout)
    (tys : List (RefinedType GF)) (l : loc) (β : OwnState)
    (hn : ∀ x ∈ field_names ms,n ≠ some x) :
    iprop([∗list] x;ty ∈ field_names ms;tys,ty.ty_own β (l +ₗ ((offset_of ((n,ly) :: ms) x).getD 0 : Int))) =
      struct_named_own ms tys (l +ₗ (ly.ly_size : Int)) β := by
  unfold struct_named_own
  apply BiEntails.to_eq
  apply BigSepL2.bigSepL2_eqv
  intro i x ty hx _
  have hx' : x ∈ field_names ms := List.mem_of_getElem? hx
  rw [offset_of_cons x n ly ms (Or.inr hx'),ite_eq_right (hn x hx'),← shift_loc_assoc_nat]
  exact .rfl

private theorem named_none (ms : field_list) (ly : layout) (tys : List (RefinedType GF)) (l : loc) (β : OwnState) :
    struct_named_own ((none,ly)::ms) tys l β =
    iprop([∗list] x;ty ∈ field_names ms;tys,ty.ty_own β (l +ₗ ((offset_of ((none,ly)::ms) x).getD 0 : Int))) := rfl
private theorem named_cons (ms : field_list) (n : var_name) (ly : layout) (ty : RefinedType GF)
    (tys : List (RefinedType GF)) (l : loc) (β : OwnState) :
    struct_named_own ((some n,ly)::ms) (ty::tys) l β =
    iprop(ty.ty_own β (l +ₗ ((offset_of ((some n,ly)::ms) n).getD 0 : Int)) ∗
      [∗list] x;t ∈ field_names ms;tys,t.ty_own β (l +ₗ ((offset_of ((some n,ly)::ms) x).getD 0 : Int))) := rfl
private theorem named_length (ms : field_list) (tys : List (RefinedType GF)) (l : loc) (β : OwnState) :
    struct_named_own ms tys l β ⊢ ⌜(field_names ms).length = tys.length⌝ := BigSepL2.bigSepL2_length

private theorem struct_pad_focus (ms : field_list) (tys : List (RefinedType GF)) (l : loc) (β : OwnState)
    (hlen : (field_names ms).length = tys.length) (hnd : (field_names ms).Nodup) :
    iprop([∗list] i ↦ ty ∈ pad_struct ms tys uninit,ty.ty_own β (l +ₗ (offset_of_idx ms i : Int))) ⊢
      iprop(struct_named_own ms tys l β ∗ ∀ tys',struct_named_own ms tys' l β -∗
        [∗list] i ↦ ty ∈ pad_struct ms tys' uninit,ty.ty_own β (l +ₗ (offset_of_idx ms i : Int))) := by
  induction ms generalizing tys l with
  | nil =>
    have he : tys = [] := by cases tys <;> simp_all [field_names,omap]
    subst tys
    dsimp only [pad_struct,struct_named_own,field_names,omap,List.filterMap_nil]
    simp only [BigSepL.bigSepL_nil.to_eq,BigSepL2.bigSepL2_nil.to_eq]
    iintro _; isplit
    · itrivial
    · iintro %tys _; itrivial
  | cons m ms ih =>
    obtain ⟨n,ly⟩ := m
    have hz : offset_of_idx ((n,ly) :: ms) 0 = 0 := rfl
    have hs : ∀ i,offset_of_idx ((n,ly) :: ms) (i+1) = ly.ly_size + offset_of_idx ms i := fun _ => rfl
    cases n with
    | none =>
      change (field_names ms).length = tys.length at hlen
      change (field_names ms).Nodup at hnd
      have htail := named_tail_eq ms none ly tys l β (by intros; simp)
      dsimp only [pad_struct]
      simp only [BigSepL.bigSepL_cons.to_eq,hz,hs,Int.natCast_zero,shift_loc_0,← shift_loc_assoc_nat]
      iintro ⟨Hpad,Htys⟩
      ihave ⟨Htys,Hclose⟩ := ih tys (l +ₗ (ly.ly_size : Int)) hlen hnd $$ Htys
      isplitl [Htys]
      · rw [named_none,htail]; iexact Htys
      · iintro %tys' Htys
        isimp only [named_none,named_tail_eq ms none ly tys' l β (by intros; simp)] at Htys
        iframe Hpad
        iapply Hclose $$ Htys
    | some n =>
      change (n :: field_names ms).Nodup at hnd
      obtain ⟨hn,hnd⟩ := List.nodup_cons.mp hnd
      cases tys with
      | nil => simp [field_names,omap] at hlen
      | cons ty tys =>
        have hlen' : (field_names ms).length = tys.length := Nat.succ.inj hlen
        have hn' : ∀ x ∈ field_names ms, some n ≠ some x := by
          intro x hx he; exact hn (Option.some.inj he ▸ hx)
        dsimp only [pad_struct,head,tail,List.head?_cons,List.tail_cons,Option.getD_some]
        simp only [BigSepL.bigSepL_cons.to_eq,hz,hs,Int.natCast_zero,shift_loc_0,← shift_loc_assoc_nat]
        iintro ⟨Hty,Htys⟩
        ihave ⟨Htys,Hclose⟩ := ih tys (l +ₗ (ly.ly_size : Int)) hlen' hnd $$ Htys
        have hnzero : (offset_of ((some n,ly)::ms) n).getD 0 = 0 := by rw [offset_of_cons' n (some n) ly ms,ite_eq_left rfl]; rfl
        isplitl [Hty Htys]
        · rw [named_cons]
          simp only [hnzero,Int.natCast_zero,shift_loc_0]
          rw [named_tail_eq ms (some n) ly tys l β hn']
          iframe Hty Htys
        · iintro %tys' Htys
          ihave %hlen2 := named_length ((some n,ly)::ms) tys' l β $$ Htys
          cases tys' with
          | nil => simp [field_names,omap] at hlen2
          | cons ty' tys' =>
            isimp only [named_cons,
              hnzero,Int.natCast_zero,shift_loc_0] at Htys
            icases Htys with ⟨Hty,Htys⟩
            isimp only [named_tail_eq ms (some n) ly tys' l β hn'] at Htys
            dsimp only [pad_struct,head,tail,List.head?_cons,List.tail_cons,Option.getD_some]
            iframe Hty
            iapply Hclose $$ Htys

theorem struct_focus (l : loc) (β : OwnState) (sl : struct_layout) (tys : List (RefinedType GF)) :
    (struct sl tys).ty_own β l ⊢
    iprop(([∗list] n;ty ∈ field_names sl.sl_members;tys,ty.ty_own β (GetMemberLoc l sl n)) ∗
      ∀ tys',([∗list] n;ty ∈ field_names sl.sl_members;tys',ty.ty_own β (GetMemberLoc l sl n)) -∗
        (struct sl tys').ty_own β l) := by
  dsimp only [struct]
  iintro ⟨%hly,%hlen,#Hb,Hs⟩
  ihave ⟨Hs,Hclose⟩ := struct_pad_focus sl.sl_members tys l β hlen (of_decide_eq_true sl.sl_nodup) $$ Hs
  unfold struct_named_own GetMemberLoc
  isplitl [Hs]
  · iexact Hs
  · iintro %tys' Hs
    ihave %hlen' := BigSepL2.bigSepL2_length $$ Hs
    iframe Hb %hly %hlen'
    iapply Hclose $$ Hs

private theorem struct_pad_focus_value (ms : field_list) (tys : List (RefinedType GF)) (vs : List val)
    (hlen : (field_names ms).length = tys.length) :
    iprop([∗list] v;ty ∈ vs;pad_struct ms tys uninit,ty.ty_own_val v) ⊢
    iprop(∃ vs',([∗list] v;ty ∈ vs';tys,ty.ty_own_val v) ∗
      ∀ tys',([∗list] v;ty ∈ vs';tys',ty.ty_own_val v) -∗
        [∗list] v;ty ∈ vs;pad_struct ms tys' uninit,ty.ty_own_val v) := by
  induction ms generalizing tys vs with
  | nil =>
    have he : tys = [] := by cases tys <;> simp_all [field_names,omap]
    subst tys
    dsimp only [pad_struct]
    iintro H
    ihave %hlenv := BigSepL2.bigSepL2_length $$ H
    have he : vs = [] := by cases vs <;> simp_all
    subst vs
    iexists ([] : List val)
    isplit
    · rw [BigSepL2.bigSepL2_nil.to_eq]; itrivial
    · iintro %tys' _; rw [BigSepL2.bigSepL2_nil.to_eq]; itrivial
  | cons m ms ih =>
    obtain ⟨n,ly⟩ := m
    cases vs with
    | nil =>
      dsimp only [pad_struct]
      iintro H
      ihave %h := BigSepL2.bigSepL2_length $$ H
      simp only [List.length_nil,List.length_cons] at h
      omega
    | cons v vs =>
      cases n with
      | none =>
        dsimp only [pad_struct]
        rw [BigSepL2.bigSepL2_cons.to_eq]
        iintro ⟨Hpad,Htys⟩
        ihave ⟨%vs',Htys,Hclose⟩ := ih tys vs hlen $$ Htys
        iexists vs'; iframe Htys
        iintro %tys' Htys
        rw [BigSepL2.bigSepL2_cons.to_eq]
        iframe Hpad
        iapply Hclose $$ Htys
      | some n =>
        cases tys with
        | nil => simp [field_names,omap] at hlen
        | cons ty tys =>
          dsimp only [pad_struct,head,tail,List.head?_cons,List.tail_cons,Option.getD_some]
          rw [BigSepL2.bigSepL2_cons.to_eq]
          iintro ⟨Hty,Htys⟩
          ihave ⟨%vs',Htys,Hclose⟩ := ih tys vs (Nat.succ.inj hlen) $$ Htys
          iexists v :: vs'
          isplitl [Hty Htys]
          · rw [BigSepL2.bigSepL2_cons.to_eq]; iframe Hty Htys
          · iintro %tys' Htys
            cases tys' with
            | nil =>
              ihave %h := BigSepL2.bigSepL2_length $$ Htys
              simp only [List.length_nil,List.length_cons] at h
              omega
            | cons ty' tys' =>
              isimp only [BigSepL2.bigSepL2_cons.to_eq] at Htys
              icases Htys with ⟨Hty,Htys⟩
              dsimp only [pad_struct,head,tail,List.head?_cons,List.tail_cons,Option.getD_some]
              rw [BigSepL2.bigSepL2_cons.to_eq]
              iframe Hty
              iapply Hclose $$ Htys

theorem struct_focus_val (v : val) (sl : struct_layout) (tys : List (RefinedType GF)) :
    (struct sl tys).ty_own_val v ⊢
    iprop(∃ vs,([∗list] v;ty ∈ vs;tys,ty.ty_own_val v) ∗
      ∀ tys',([∗list] v;ty ∈ vs;tys',ty.ty_own_val v) -∗ (struct sl tys').ty_own_val v) := by
  dsimp only [struct]
  iintro ⟨%hly,%hlen,Hs⟩
  ihave ⟨%vs,Hs,Hclose⟩ := struct_pad_focus_value sl.sl_members tys _ hlen $$ Hs
  ihave %hlenv := BigSepL2.bigSepL2_length $$ Hs
  iexists vs; iframe Hs
  iintro %tys' Hs
  ihave %hlen' := BigSepL2.bigSepL2_length $$ Hs
  iframe %hly
  isplit; · exact pure_intro (hlen.trans (hlenv.symm.trans hlen'))
  iapply Hclose $$ Hs

omit [TypeG GF] in
private theorem inhale_fold_apply {A : Type} (xs : List A) (P : A → IProp GF) (T : IProp GF) :
    xs.foldr (fun x R => iprop(P x -∗ R)) T ⊢ iprop(([∗list] x ∈ xs,P x) -∗ T) := by
  induction xs with
  | nil => dsimp only [List.foldr_nil]; iintro HT _; iexact HT
  | cons x xs ih =>
    dsimp only [List.foldr_cons]
    rw [BigSepL.bigSepL_cons.to_eq]
    iintro HT ⟨Hx,Hxs⟩
    ihave HT := HT $$ Hx
    iapply ih $$ HT Hxs
omit [TypeG GF] in
private theorem exhale_fold_elim {A : Type} (xs : List A) (P : A → IProp GF) (T : IProp GF) :
    xs.foldr (fun x R => iprop(P x ∗ R)) T ⊢ iprop(([∗list] x ∈ xs,P x) ∗ T) := by
  induction xs with
  | nil => rw [BigSepL.bigSepL_nil.to_eq]; exact emp_sep.mpr
  | cons x xs ih =>
    dsimp only [List.foldr_cons]
    rw [BigSepL.bigSepL_cons.to_eq]
    iintro ⟨Hx,HT⟩
    ihave ⟨Hxs,HT⟩ := ih $$ HT
    iframe Hx Hxs HT
omit [TypeG GF] in
private theorem zipped_own {A B : Type} (xs : List A) (ys : List B) (P : A → B → IProp GF)
    (hlen : xs.length = ys.length) :
    iprop([∗list] p ∈ xs.zip ys,P p.1 p.2) ⊢ iprop([∗list] x;y ∈ xs;ys,P x y) := by
  iintro H
  iapply BigSepL2.bigSepL2_alt.mpr
  isplit
  · exact pure_intro hlen
  · iexact H

/-- struct.v:268, in upstream's syntax. -/
theorem struct_mono {A : Type} (M : LiModal GF) (sl : struct_layout) (tys1 : List (RefinedType GF))
    (tys2 : A → List (RefinedType GF)) (l : loc) (β : OwnState) (T : A → IProp GF) :
    subsume ((struct sl tys1).ty_own β l) M (fun x => (struct sl (tys2 x)).ty_own β l) T :-
      iterate: ((field_names sl.sl_members).zip tys1) {{e T,
        inhale (e.2.ty_own β (GetMemberLoc l sl e.1)); return T}};
      ‖M‖ ∃ x, exhale ⌜tys1.length = (tys2 x).length⌝;
      iterate: ((field_names sl.sl_members).zip (tys2 x)) {{e T,
        exhale (e.2.ty_own β (GetMemberLoc l sl e.1)); return T}};
      return T x := by
  liFromSyntaxProof
  unfold subsume
  iintro HG Hl
  ihave ⟨Hs,Hclose⟩ := struct_focus l β sl tys1 $$ Hl
  ihave %hlen := BigSepL2.bigSepL2_length $$ Hs
  ihave Hs := BigSepL2.bigSepL2_alt.mp $$ Hs
  ihave Hs := and_elim_r $$ Hs
  ihave HG := inhale_fold_apply _ _ _ $$ HG Hs
  iapply M.li_modal_bind; iframe HG
  iintro ⟨%x,%he,HG⟩
  ihave ⟨Hs,HT⟩ := exhale_fold_elim _ _ _ $$ HG
  ihave Hs := zipped_own _ _ (fun n ty => ty.ty_own β (GetMemberLoc l sl n)) (hlen.trans he) $$ Hs
  iapply M.li_modal_intro; iexists x; iframe HT
  iapply Hclose $$ Hs


/-- struct.v:299. -/
@[reducible] def struct_mono_inst := [instance struct_mono]
attribute [instance 1001 - 0, li_instance] struct_mono_inst

/-- Proof tooling (not an item): upstream's `iterate: tys1 with []` loop, unfolded, applied to the values. -/
private theorem introduce_struct_values_apply (tys : List (RefinedType GF)) (T : List val → IProp GF)
    (acc vs : List val) (hlen : vs.length = tys.length) :
    tys.foldr (fun ty cont vs => iprop(∀ v,ty.ty_own_val v -∗ cont (vs ++ [v]))) T acc ⊢
      iprop(([∗list] v;ty ∈ vs;tys,ty.ty_own_val v) -∗ T (acc ++ vs)) := by
  induction tys generalizing vs acc with
  | nil =>
    have he : vs = [] := by cases vs <;> simp_all
    subst vs
    dsimp only [List.foldr_nil]
    rw [List.append_nil]
    iintro HT _; iexact HT
  | cons ty tys ih =>
    cases vs with
    | nil => simp at hlen
    | cons v vs =>
      dsimp only [List.foldr_cons]
      rw [BigSepL2.bigSepL2_cons.to_eq]
      iintro HT ⟨Hv,Hvs⟩
      ihave HT := HT $$ %v Hv
      have he : (acc ++ [v]) ++ vs = acc ++ v :: vs := by simp only [List.append_assoc,List.cons_append,List.nil_append]
      rw [← he]
      iapply ih (acc ++ [v]) vs (Nat.succ.inj hlen) $$ HT Hvs

/-- struct.v:302, in upstream's syntax. -/
theorem struct_mono_val {A : Type} (M : LiModal GF) (sl : struct_layout) (tys1 : List (RefinedType GF))
    (tys2 : A → List (RefinedType GF)) (v : val) (T : A → IProp GF) :
    subsume ((struct sl tys1).ty_own_val v) M (fun x => (struct sl (tys2 x)).ty_own_val v) T :-
      vs ← iterate: tys1 with [] {{e T vs, ∀ v, inhale (e.ty_own_val v); return T (vs ++ [v])}};
      ‖M‖ ∃ x, exhale ⌜tys1.length = (tys2 x).length⌝;
      iterate: (vs.zip (tys2 x)) {{e T, exhale (e.2.ty_own_val e.1); return T}};
      return T x := by
  liFromSyntaxProof
  unfold subsume
  iintro HG Hv
  ihave ⟨%vs,Hs,Hclose⟩ := struct_focus_val v sl tys1 $$ Hv
  ihave %hlen := BigSepL2.bigSepL2_length $$ Hs
  ihave HG := introduce_struct_values_apply tys1 _ [] vs hlen $$ HG Hs
  isimp only [List.nil_append] at HG
  iapply M.li_modal_bind; iframe HG
  iintro ⟨%x,%he,HG⟩
  ihave ⟨Hs,HT⟩ := exhale_fold_elim _ _ _ $$ HG
  ihave Hs := zipped_own _ _ (fun v ty => ty.ty_own_val v) (hlen.trans he) $$ Hs
  iapply M.li_modal_intro; iexists x; iframe HT
  iapply Hclose $$ Hs


/-- struct.v:334. -/
@[reducible] def struct_mono_val_inst := [instance struct_mono_val]
attribute [instance 1001 - 0, li_instance] struct_mono_val_inst

end RefinedC.Typing
