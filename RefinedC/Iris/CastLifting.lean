import RefinedC.Iris.OpLifting
import RefinedC.Iris.AliveFacts
import RefinedC.Iris.LiftingCore

/-!
FOLLOWED: RefinedC 2e89846b, caesium/lifting.v:337–538 (BSD).
Casts retain the general and liveness-sensitive source contracts. The private
integer-cast helper exposes the exact port relation, including fallback provenance.
-/

namespace RefinedC.Iris
open RefinedC.Caesium _root_.Iris Iris.BI Iris.ProofMode Iris.ProgramLogic
variable {GF : BundledGFunctors} [RefinedCG GF]

theorem wp_neg_int (Φ : val → IProp GF) (v v' : val) (n : Int) (E : CoPset) (it : int_type)
    (hv : val_to_Z v it = some n) (hv' : val_of_Z (-n) it none = some v') :
    ▷ Φ v' ⊢ WP (to_rtexpr (UnOp NegOp (IntOp it) (Val v))) @ E {{ Φ }} := by
  apply wp_unop_det_pure
  intro σ w
  constructor
  · intro h; cases h with
    | NegOpI _ _ _ _ n' hn hw =>
      have he := Option.some.inj (hn.symm.trans hv)
      subst n'
      exact Option.some.inj (hw.symm.trans hv')
  · intro hw; subst w; exact NegOpI it σ v v' n hv hv'

theorem wp_cast_int (Φ : val → IProp GF) (v v' : val) (i : Int) (E : CoPset)
    (its itt : int_type) (hv : val_to_Z v its = some i)
    (hv' : val_of_Z i itt (val_to_byte_prov v) = some v') :
    ▷ Φ v' ⊢ WP (to_rtexpr (UnOp (CastOp (IntOp itt)) (IntOp its) (Val v))) @ E {{ Φ }} := by
  apply wp_unop_det_pure
  intro σ w
  constructor
  · intro h; cases h with
    | CastOpII _ _ _ _ _ i' hi hw =>
      have he := Option.some.inj (hi.symm.trans hv)
      subst i'
      exact Option.some.inj (hw.symm.trans hv')
  · intro hw; subst w; exact CastOpII itt its σ v v' i hv hv'

theorem wp_cast_loc (Φ : val → IProp GF) (v : val) (l : loc) (E : CoPset)
    (hv : val_to_loc v = some l) :
    ▷ Φ v ⊢ WP (to_rtexpr (UnOp (CastOp PtrOp) PtrOp (Val v))) @ E {{ Φ }} := by
  apply wp_unop_det_pure
  intro σ w
  constructor
  · intro h; cases h; rfl
  · intro hw; subst w; exact CastOpPP σ v l hv

theorem wp_cast_bool_int (Φ : val → IProp GF) (b : Bool) (v v' : val) (E : CoPset)
    (it : int_type) (hv : val_to_bool v = some b) (hv' : val_of_Z (bool_to_Z b) it none = some v') :
    ▷ Φ v' ⊢ WP (to_rtexpr (UnOp (CastOp (IntOp it)) BoolOp (Val v))) @ E {{ Φ }} := by
  apply wp_unop_det_pure
  intro σ w
  constructor
  · intro h; cases h with
    | CastOpBI _ _ _ _ b' hb hw =>
      have he := Option.some.inj (hb.symm.trans hv)
      subst b'
      exact Option.some.inj (hw.symm.trans hv')
  · intro hw; subst w; exact CastOpBI it σ v v' b hv hv'

theorem wp_cast_int_bool (Φ : val → IProp GF) (v : val) (n : Int) (E : CoPset)
    (it : int_type) (hv : val_to_Z v it = some n) :
    ▷ Φ (val_of_bool (decide (n ≠ 0))) ⊢
      WP (to_rtexpr (UnOp (CastOp BoolOp) (IntOp it) (Val v))) @ E {{ Φ }} := by
  apply wp_unop_det_pure
  intro σ w
  have hc : cast_to_bool (IntOp it) v σ.st_heap = some (decide (n ≠ 0)) := by
    simp only [cast_to_bool, hv]; rfl
  constructor
  · intro h; cases h with
    | CastOpB _ _ _ _ b hb hw =>
      have he := Option.some.inj (hb.symm.trans hc)
      subst b
      exact hw
  · intro hw; subst w; exact CastOpB (IntOp it) σ v _ _ hc rfl

theorem wp_cast_NULL_bool (Φ : val → IProp GF) (E : CoPset) :
    ▷ Φ (val_of_bool false) ⊢
      WP (to_rtexpr (UnOp (CastOp BoolOp) PtrOp (Val NULL))) @ E {{ Φ }} := by
  apply wp_unop_det_pure
  intro σ w
  have hc : cast_to_bool PtrOp NULL σ.st_heap = some false := by
    simp only [cast_to_bool, NULL, val_to_of_loc]
    change (heap_loc_eq NULL_loc NULL_loc σ.st_heap >>= fun b => some (!b)) = _
    rw [heap_loc_eq_NULL_NULL]
    rfl
  constructor
  · intro h; cases h with
    | CastOpB _ _ _ _ b hb hw =>
      have he := Option.some.inj (hb.symm.trans hc)
      subst b
      exact hw
  · intro hw; subst w; exact CastOpB PtrOp σ NULL _ false hc rfl

theorem wp_cast_null_int (Φ : val → IProp GF) (v : val) (E : CoPset) (it : int_type)
    (hv : val_of_Z 0 it none = some v) :
    ▷ Φ v ⊢ WP (to_rtexpr (UnOp (CastOp (IntOp it)) PtrOp (Val NULL))) @ E {{ Φ }} := by
  apply wp_unop_det_pure
  intro σ w
  constructor
  · intro h
    cases h with
    | CastOpPI _ _ _ _ l p hl hp _ _ =>
      have he : l = NULL_loc := Option.some.inj (hl.symm.trans (val_to_of_loc NULL_loc))
      subst l
      cases hp
    | CastOpPIFn _ _ _ _ l hl hp _ _ =>
      have he : l = NULL_loc := Option.some.inj (hl.symm.trans (val_to_of_loc NULL_loc))
      subst l
      cases hp
    | CastOpPINull _ _ _ _ _ _ _ hw => exact Option.some.inj (hw.symm.trans hv)
  · intro hw; subst w; exact CastOpPINull it σ NULL v NULL_loc (val_to_of_loc NULL_loc) rfl hv

private def int_cast_loc (σ : state) (v : val) (a : Int) : loc :=
  let l := (ProvAlloc (val_to_byte_prov v), a)
  if decide (valid_ptr l σ.st_heap) then l else
    if decide (a = 0) then NULL_loc else
      if decide (is_Some (σ.st_fntbl !! l.2)) then (ProvFnPtr, a) else (ProvAlloc none, a)

private theorem int_cast_eval (σ : state) (v : val) (a : Int) (it : int_type)
    (hv : val_to_Z v it = some a) (w : val) :
    eval_un_op (CastOp PtrOp) (IntOp it) σ v w ↔ w = val_of_loc (int_cast_loc σ v a) := by
  constructor
  · intro h
    cases h with
    | CastOpIP _ _ _ _ l l' a' ha hl hl' hw =>
      have he := Option.some.inj (ha.symm.trans hv)
      subst a' l l'
      exact hw.symm
  · intro hw
    exact CastOpIP it σ v w _ _ a hv rfl rfl hw.symm

private theorem int_cast_loc_addr (σ : state) (v : val) (a : Int) :
    (int_cast_loc σ v a).2 = a := by
  simp only [int_cast_loc, decide_eq_true_eq]
  split
  · rfl
  · split
    · rename_i h; simp only [NULL_loc, h]
    · split <;> rfl

theorem wp_cast_int_ptr_weak (Φ : val → IProp GF) (v : val) (a : Int) (E : CoPset)
    (it : int_type) (hv : val_to_Z v it = some a) :
    (∀ p, ▷ Φ (val_of_loc (p, a))) ⊢
      WP (to_rtexpr (UnOp (CastOp PtrOp) (IntOp it) (Val v))) @ E {{ Φ }} := by
  iintro H
  iapply wp_unop
  iintro %σ Hσ
  iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
  iintro HE
  isplit
  · ipureintro
    exact ⟨_, (int_cast_eval σ v a it hv _).mpr rfl⟩
  iintro !> %w %hw
  have he := (int_cast_eval σ v a it hv w).mp hw
  subst w
  imod HE
  imodintro
  iframe Hσ
  have he : int_cast_loc σ v a = ((int_cast_loc σ v a).1, a) := by
    exact Prod.ext rfl (int_cast_loc_addr σ v a)
  rw [he]
  iapply H

private theorem zero_not_valid (σ : heap_state) (p : prov) : ¬ valid_ptr (p, 0) σ := by
  intro h
  have hb := valid_ptr_in_allocation_range _ _ h
  change 1 ≤ (0 : Int) ∧ _ at hb
  omega

theorem wp_cast_int_null (Φ : val → IProp GF) (v : val) (E : CoPset) (it : int_type)
    (hv : val_to_Z v it = some 0) :
    ▷ Φ (val_of_loc NULL_loc) ⊢
      WP (to_rtexpr (UnOp (CastOp PtrOp) (IntOp it) (Val v))) @ E {{ Φ }} := by
  apply wp_unop_det_pure
  intro σ w
  rw [int_cast_eval σ v 0 it hv w]
  simp only [int_cast_loc, zero_not_valid, decide_false, Bool.false_eq_true, ite_false,
    decide_true, ite_true]

theorem wp_cast_ptr_int (Φ : val → IProp GF) (v v' : val) (l : loc) (it : int_type)
    (p : Option alloc_id) (hv : val_to_loc v = some l) (hp : l.1 = ProvAlloc p)
    (hv' : val_of_Z l.2 it p = some v') :
    alloc_alive_loc l ∧ ▷ Φ v' ⊢
      WP (to_rtexpr (UnOp (CastOp (IntOp it)) PtrOp (Val v))) {{ Φ }} := by
  classical
  iintro H
  iapply wp_unop_det v'
  iintro %σ Hσ
  by_cases ha : block_alive l σ.st_heap
  · icases H with ⟨-, H⟩
    iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
    iintro HE
    isplit
    · ipureintro
      intro w
      constructor
      · intro hs
        cases hs with
        | CastOpPI _ _ _ _ l' p' hl' hp' hw _ =>
          have he := Option.some.inj (hl'.symm.trans hv)
          subst l'
          have he := prov.ProvAlloc.inj (hp'.symm.trans hp)
          subst p'
          exact Option.some.inj (hw.symm.trans hv')
        | CastOpPIFn _ _ _ _ l' hl' hp' _ _ =>
          have he := Option.some.inj (hl'.symm.trans hv)
          subst l'
          rw [hp] at hp'
          cases hp'
        | CastOpPINull _ _ _ _ l' hl' hn _ =>
          have he := Option.some.inj (hl'.symm.trans hv)
          subst l' l
          cases hp
      · intro hw; subst w; exact CastOpPI it σ v v' l p hv hp hv' ha
    iintro !>
    imod HE
    imodintro
    iframe Hσ H
  · icases H with ⟨Ha, -⟩
    imod alloc_alive_loc_to_block_alive l σ $$ Ha Hσ with %h
    exact False.elim (ha h)

theorem wp_cast_int_ptr_alive (Φ : val → IProp GF) (v : val) (a : Int) (p : alloc_id)
    (l : loc) (it : int_type) (hv : val_to_Z v it = some a)
    (hp : val_to_byte_prov v = some p) (hl : l = (ProvAlloc (some p), a)) :
    loc_in_bounds l 0 ⊢ alloc_alive_loc l ∧ ▷ Φ (val_of_loc l) -∗
      WP (to_rtexpr (UnOp (CastOp PtrOp) (IntOp it) (Val v))) {{ Φ }} := by
  classical
  subst l
  iintro Hb H
  iapply wp_unop_det (val_of_loc (ProvAlloc (some p), a))
  iintro %σ Hσ
  by_cases ha : valid_ptr (ProvAlloc (some p), a) σ.st_heap
  · icases H with ⟨-, H⟩
    iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
    iintro HE
    isplit
    · ipureintro
      intro w
      rw [int_cast_eval σ v a it hv w]
      simp only [int_cast_loc, hp, ha, decide_true, ite_true]
    iintro !>
    imod HE
    imodintro
    iframe Hσ H
  · icases H with ⟨Ha, -⟩
    imod alloc_alive_loc_to_valid_ptr _ σ $$ Hb Ha Hσ with %h
    exact False.elim (ha h)

theorem wp_cast_ptr_bool (Φ : val → IProp GF) (v : val) (l : loc) (p : Option alloc_id)
    (hv : val_to_loc v = some l) (_hp : l.1 = ProvAlloc p) :
    loc_in_bounds l 0 ⊢ alloc_alive_loc l ∧ ▷ Φ (val_of_bool true) -∗
      WP (to_rtexpr (UnOp (CastOp BoolOp) PtrOp (Val v))) {{ Φ }} := by
  classical
  iintro Hb H
  iapply wp_unop_det (val_of_bool true)
  iintro %σ Hσ
  ihave %hb := loc_in_bounds_to_heap_loc_in_bounds $$ Hb Hσ
  by_cases ha : block_alive l σ.st_heap
  · icases H with ⟨-, H⟩
    iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
    iintro HE
    isplit
    · ipureintro
      have hc : cast_to_bool PtrOp v σ.st_heap = some true := by
        simp only [cast_to_bool, hv]
        change (heap_loc_eq l NULL_loc σ.st_heap >>= fun b => some (!b)) = _
        rw [heap_loc_eq_alloc_NULL l σ.st_heap hb]
        rfl
      intro w
      constructor
      · intro hs; cases hs with
        | CastOpB _ _ _ _ b hb hw =>
          have he := Option.some.inj (hb.symm.trans hc)
          subst b
          exact hw
      · intro hw; subst w; exact CastOpB PtrOp σ v _ true hc rfl
    iintro !>
    imod HE
    imodintro
    iframe Hσ H
  · icases H with ⟨Ha, -⟩
    imod alloc_alive_loc_to_block_alive l σ $$ Ha Hσ with %h
    exact False.elim (ha h)

theorem wp_copy_alloc_id (Φ : val → IProp GF) (it : int_type) (a : Int) (l : loc)
    (v1 v2 : val) (ha : val_to_Z v1 it = some a) (hl : val_to_loc v2 = some l) :
    loc_in_bounds (l.1, a) 0 ⊢ alloc_alive_loc l ∧ ▷ Φ (val_of_loc (l.1, a)) -∗
      WP (to_rtexpr (CopyAllocId (IntOp it) (Val v1) (Val v2))) {{ Φ }} := by
  classical
  iintro Hb H
  iapply wp_lift_expr_step_fupd ⊤ _ Φ (by simp only [to_rtexpr, to_val])
  iintro %σ Hσ
  by_cases hv : valid_ptr (l.1, a) σ.st_heap
  · icases H with ⟨-, H⟩
    iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
    iintro HE
    isplit
    · ipureintro; exact ⟨[], _, σ, [], CopyAllocIdS σ v1 v2 a it l ha hl hv⟩
    iintro %obs %e' %σ' %forks %hs _ !> !>
    cases hs with
    | CopyAllocIdS _ _ _ a' _ l' ha' hl' _ =>
      have hea := Option.some.inj (ha'.symm.trans ha)
      have hel := Option.some.inj (hl'.symm.trans hl)
      subst a' l'
      imod HE
      imodintro
      isplit; exact pure_intro rfl
      iframe Hσ
      iapply wp_value (v := val_of_loc (l.1, a))
        ⟨by simp only [ToVal.ofVal, of_val, coerce_rtexpr, to_rtexpr]⟩
      iexact H
  · icases H with ⟨Ha, -⟩
    ihave Ha' := alloc_alive_loc_mono l (l.1, a) rfl $$ Ha
    imod alloc_alive_loc_to_valid_ptr (l.1, a) σ $$ Hb Ha' Hσ with %h
    exact False.elim (hv h)

end RefinedC.Iris
