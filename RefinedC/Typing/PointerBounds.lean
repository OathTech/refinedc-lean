import RefinedC.Typing.OwnedPointer
import RefinedC.Typing.Singleton
import RefinedC.Typing.IntFacts
import RefinedC.Typing.ProgramContext
import RefinedC.Iris.CastLifting
/-!
FOLLOWED: RefinedC 2e89846b, typing/own.v:375–427 (BSD).
Complete bounded-pointer record and logical conversion rules, with the source
spatial order, full ownership mode and generic modalities retained.
-/
namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode Iris.ProgramLogic
variable {GF : BundledGFunctors} [TypeG GF]
def ptr_type (n : Nat) (p : loc) : RefinedType GF where
  ty_has_op_type ot _ := is_ptr_ot ot
  ty_own β l := iprop(⌜has_layout_loc l void_ptr⌝ ∗ loc_in_bounds p n ∗ heap_mapsto_own_state l β (val_of_loc p))
  ty_own_val v := iprop(⌜v = val_of_loc p⌝ ∗ loc_in_bounds p n)
  ty_share l E _ := by
    iintro ⟨Hly,Hb,H⟩
    imod heap_mapsto_own_state_share l (val_of_loc p) E $$ H with H
    imodintro; iframe Hly Hb H
  ty_shr_pers _ := inferInstance
  ty_aligned ot _ _ hot := by
    rw [is_ptr_ot_layout ot hot]
    iintro ⟨H,_,_⟩; iexact H
  ty_size_eq ot _ v hot := by
    rw [is_ptr_ot_layout ot hot]
    iintro ⟨%hv,_⟩; subst v
    exact pure_intro (val_of_loc_n_length bytes_per_addr p)
  ty_deref _ _ _ _ := by
    dsimp only [heap_mapsto_own_state]
    iintro ⟨_,Hb,H⟩; iexists (val_of_loc p); iframe H Hb; exact pure_intro rfl
  ty_ref ot _ _ v hot := by
    rw [is_ptr_ot_layout ot hot]
    dsimp only [heap_mapsto_own_state]
    iintro Hly H ⟨%hv,Hb⟩; subst v; iframe Hly H Hb
  ty_memcast_compat v ot mt st hot := by
    apply mem_cast_compat_loc _ v ot st mt hot
    iintro ⟨%hv,_⟩; exact pure_intro ⟨p,hv⟩
def ptr (n : Nat) : RType GF loc := ⟨ptr_type n⟩
/-- own.v:392: `Instance ptr_loc_in_bounds` without `Global`, local to `Section ptr`: not in the hint database after it
closes, so a theorem here, not an instance. -/
theorem ptr_loc_in_bounds (p : loc) (n : Nat) (β : OwnState) : LocInBounds (p @@ ptr (GF := GF) n) β bytes_per_addr where
  loc_in_bounds_in_bounds l := by
    dsimp only [with_refinement_mk, ptr, ptr_type]
    iintro ⟨_,_,H⟩
    ihave H := heap_mapsto_own_state_loc_in_bounds l β (val_of_loc p) $$ H
    have hlen : (val_of_loc p).length = bytes_per_addr := val_of_loc_n_length bytes_per_addr p
    isimp only [hlen] at H
    iexact H

theorem simplify_ptr_hyp_place (p l : loc) (n : Nat) (M : LiModal GF) (T : IProp GF) :
    iprop(loc_in_bounds p n -∗ (value PtrOp (val_of_loc p)).ty_own .Own l -∗ M.li_modal T) ⊢
      simplify_hyp ((p @@ ptr n).ty_own .Own l) M T := by
  dsimp only [simplify_hyp,with_refinement_mk, ptr, ptr_type,value,heap_mapsto_own_state]
  iintro HT ⟨Hly,Hb,H⟩
  iapply HT $$ Hb
  dsimp only [ot_layout]
  iframe Hly H
  isplit
  · exact pure_intro (val_of_loc_n_length bytes_per_addr p)
  · exact pure_intro (mem_cast_id_loc p)


/-- own.v:406: `[instance simplify_ptr_hyp_place with 0%N]`. -/
@[reducible] def simplify_ptr_hyp_place_inst := [instance simplify_ptr_hyp_place with 0]
attribute [instance 1001 - 0, li_instance] simplify_ptr_hyp_place_inst

theorem simplify_ptr_goal_val (p l : loc) (n : Nat) (M : LiModal GF) (T : IProp GF) :
    iprop(⌜l = p⌝ ∗ loc_in_bounds l n ∗ T) ⊢ simplify_goal M ((l @@ ptr n).ty_own_val (val_of_loc p)) T := by
  unfold simplify_goal
  refine Entails.trans ?_ (M.li_modal_intro _)
  dsimp only [with_refinement_mk, ptr, ptr_type]
  iintro ⟨%he,Hb,HT⟩; subst p; iframe HT; iframe Hb; exact pure_intro rfl


/-- own.v:412: `[instance simplify_ptr_goal_val with 10%N]`. -/
@[reducible] def simplify_ptr_goal_val_inst := [instance simplify_ptr_goal_val with 10]
attribute [instance 1001 - 0, li_instance] simplify_ptr_goal_val_inst

theorem subsume_own_ptr {A : Type} (M : LiModal GF) (p l1 : loc) (l2 : A → loc)
    (ty : RefinedType GF) (n : A → Nat) (T : A → IProp GF) :
    iprop(ty.ty_own .Own l1 -∗ M.li_modal (iprop(∃ x,⌜l1 = l2 x⌝ ∗ loc_in_bounds l1 (n x) ∗ T x))) ⊢
      subsume ((l1 @@ frac_ptr .Own ty).ty_own .Own p) M (fun x => ((l2 x) @@ ptr (n x)).ty_own .Own p) T := by
  dsimp only [subsume,with_refinement_mk, frac_ptr, frac_ptr_type,own_state_min,with_refinement_mk, ptr, ptr_type]
  iintro HT ⟨Hly,Hm,H⟩
  ihave HM := HT $$ H
  iapply M.li_modal_bind; iframe HM
  iintro ⟨%x,%he,Hb,HT⟩
  iapply M.li_modal_intro; iexists x; rw [← he]; iframe Hly Hm Hb HT

/-- own.v:424. -/
@[reducible] def subsume_own_ptr_inst := [instance subsume_own_ptr]
attribute [instance 1001 - 0, li_instance] subsume_own_ptr_inst

end RefinedC.Typing
