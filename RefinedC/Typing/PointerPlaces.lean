import RefinedC.Typing.Places
import RefinedC.Typing.OwnedPointer
import RefinedC.Typing.TypeOwnership
import RefinedC.Iris.HeapLifting
import RefinedC.Iris.CastLifting

/-!
FOLLOWED: RefinedC 2e89846b, typing/own.v:57–70,194–205 (BSD).
The source place reconstruction keeps the pointer slot and updates its pointee
type. Arbitrary Own/Shr modes retain the original minimum ownership state.
-/

namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode Iris.ProgramLogic
variable {GF : BundledGFunctors} [TypeG GF]

-- Source own.v place rules.
theorem type_place_frac (p : loc) (β : OwnState) (K : List (place_ectx_item GF))
    (β1 : OwnState) (ty1 : RefinedType GF) (l : loc) (mc : Bool)
    (T : loc → OwnState → RefinedType GF → (RefinedType GF → RefinedType GF) →
      (RefinedType GF → IProp GF) → IProp GF) :
    typed_place K p (own_state_min β1 β) ty1
      (fun l2 β2 ty2 typ R => T l2 β2 ty2 (fun t => p @@ frac_ptr β (typ t)) R) ⊢
    typed_place (.DerefPCtx Na1Ord PtrOp mc :: K) l β1 (p @@ frac_ptr β ty1) T := by
  unfold typed_place
  dsimp only [with_refinement_mk, frac_ptr, frac_ptr_type, place_to_wp, List.foldr_cons, place_item_to_wp]
  iintro HP %Φ ⟨%hly, Hm, Hl⟩ HΦ
  iapply fupd_wp
  imod heap_mapsto_own_state_to_mt l (val_of_loc p) ⊤ β1 CoPset.subseteq_top $$ Hm with ⟨%q, %hq, Hm⟩
  iapply wp_deref (val_of_loc p) _ (val_of_loc l) l PtrOp q ⊤ Na1Ord mc (Or.inr rfl)
    (val_to_of_loc l) hly (val_to_loc_length _ ⟨p, val_to_of_loc p⟩) $$ Hm [HP Hl HΦ]
  iintro !> %st Hm
  have hm : (if mc then mem_cast (val_of_loc p) PtrOp st else val_of_loc p) = val_of_loc p := by
    rw [mem_cast_id_loc p st]; cases mc <;> rfl
  rw [hm]
  iexists p
  isplit; exact pure_intro rfl
  iapply HP $$ Hl [Hm HΦ]
  iintro %l2 %β2 %ty2 %typ %R Hl Hc HT
  iapply HΦ $$ Hl [Hm Hc] HT
  iintro %ty' Hl
  imod Hc $$ Hl with ⟨Hl, HR⟩
  imod heap_mapsto_own_state_from_mt l (val_of_loc p) ⊤ β1 q hq $$ Hm with Hm
  imodintro
  dsimp only [with_refinement_mk, frac_ptr, frac_ptr_type]
  iframe Hm Hl HR %hly


/-- own.v:70. -/
@[reducible] def type_place_frac_inst := [instance type_place_frac]
attribute [instance 1001 - 0, li_instance] type_place_frac_inst

theorem type_place_cast_ptr_ptr (K : List (place_ectx_item GF)) (l : loc) (ty : RefinedType GF) (β : OwnState)
    (T : loc → OwnState → RefinedType GF → (RefinedType GF → RefinedType GF) →
      (RefinedType GF → IProp GF) → IProp GF) :
    typed_place K l β ty T ⊢ typed_place (.UnOpPCtx (CastOp PtrOp) :: K) l β ty T := by
  unfold typed_place
  dsimp only [place_to_wp, List.foldr_cons, place_item_to_wp]
  iintro HP %Φ Hl HΦ
  iapply wp_cast_loc _ (val_of_loc l) l ⊤ (val_to_of_loc l)
  iintro !>
  iexists l
  isplit; exact pure_intro rfl
  iapply HP $$ Hl HΦ


/-- own.v:205. -/
@[reducible] def type_place_cast_ptr_ptr_inst := [instance type_place_cast_ptr_ptr]
attribute [instance 1001 - 0, li_instance] type_place_cast_ptr_ptr_inst

end RefinedC.Typing
