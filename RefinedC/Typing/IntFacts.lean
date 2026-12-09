import RefinedC.Typing.TypeOwnership
import RefinedC.Typing.TypeClasses
import RefinedC.Iris.IntType

/-!
FOLLOWED: RefinedC 2e89846b, typing/int.v:25–46,52–73 (BSD).
The integer type itself is transcribed elsewhere. These facts add refinement packaging, arbitrary ownership-state bounds/liveness, Copyable and full-ownership Timeless.
-/

namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode
variable {GF : BundledGFunctors} [TypeG GF]

theorem int_loc_in_bounds (l : loc) (β : OwnState) (n : Int) (it : int_type) :
    (n @@ int (GF := GF) it).ty_own β l ⊢ loc_in_bounds l (bytes_per_int it) := by
  dsimp only [with_refinement_mk, int, int_inner_type]
  iintro ⟨%v, %hv, _, Hl⟩
  have hlen := val_to_Z_length v it n hv
  rw [← hlen]
  iapply heap_mapsto_own_state_loc_in_bounds l β v $$ Hl

@[li_instance] instance (priority := 1001 - 0) loc_in_bounds_int (n : Int) (it : int_type) (β : OwnState) :
    LocInBounds (n @@ int (GF := GF) it) β (bytes_per_int it) :=
  ⟨fun l => int_loc_in_bounds l β n it⟩

@[li_instance] instance (priority := 1001 - 0) alloc_alive_int (n : Int) (it : int_type) (β : OwnState) :
    AllocAlive (n @@ int (GF := GF) it) β iprop(True) where
  alloc_alive_alive l := by
    dsimp only [with_refinement_mk, int, int_inner_type]
    iintro _ ⟨%v, %hv, _, Hl⟩
    have hlen := val_to_Z_length v it n hv
    have hpos := bytes_per_int_gt_0 it
    iapply heap_mapsto_own_state_alloc l β v (by rw [hlen]; omega_loc) $$ Hl

theorem ty_own_int_in_range (l : loc) (β : OwnState) (n : Int) (it : int_type) :
    (n @@ int (GF := GF) it).ty_own β l ⊢ ⌜n ∈ it⌝ := by
  dsimp only [with_refinement_mk, int, int_inner_type]
  iintro ⟨%v, %hv, _, _⟩
  exact pure_intro (val_to_Z_in_range v it n hv)

@[li_instance] instance (priority := 1001 - 0) int_copyable (n : Int) (it : int_type) : Copyable (n @@ int (GF := GF) it) where
  copy_own_persistent _ := by dsimp only [with_refinement_mk, int, int_inner_type]; infer_instance
  copy_shr_acc E ot l hE hot := by
    dsimp only [with_refinement_mk, int, int_inner_type] at hot ⊢
    rw [is_int_ot_layout it ot hot]
    iintro ⟨%v, %hv, Hly, Hl⟩
    imod heap_mapsto_own_state_to_mt l v E .Shr hE $$ Hl with ⟨%q, _, Hl⟩
    imodintro; iframe Hly; iexists q, v; iframe Hl
    isplit
    · iintro !>; exact pure_intro hv
    · iintro _; imodintro; itrivial

@[li_instance] instance (priority := 1001 - 0) int_timeless (l : loc) (n : Int) (it : int_type) :
    Timeless ((n @@ int (GF := GF) it).ty_own .Own l) := by
  dsimp only [with_refinement_mk, int, int_inner_type, heap_mapsto_own_state]
  infer_instance

end RefinedC.Typing
