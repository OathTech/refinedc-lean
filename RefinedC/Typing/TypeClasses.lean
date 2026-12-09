import RefinedC.Typing.TypeBase
import RefinedC.Iris.AliveFacts

/-!
FOLLOWED: RefinedC 2e89846b, typing/type.v:367–433,526–531 (BSD).
Copyable, location bounds and liveness retain the source logical fields; the hint modes
(`LocInBounds + + + + -`, `AllocAlive + + + + -`) are the output parameters. Refinement
erasure preserves Copyable. `AllocAlive_simpl_and` with upstream's `AllocAlive` and `IsEx` class premises over
Lithium's `SimplAndUnsafe`.
-/

namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode
variable {GF : BundledGFunctors} [TypeG GF]

class Copyable (ty : RefinedType GF) : Prop where
  copy_own_persistent (v : val) : Persistent (ty.ty_own_val v)
  copy_shr_acc (E : CoPset) (ot : op_type) (l : loc) :
    mtE ⊆ E → ty.ty_has_op_type ot .MCCopy →
    ty.ty_own .Shr l ⊢ |={E}=> ⌜has_layout_loc l (ot_layout ot)⌝ ∗
      ∃ q v, heap_mapsto l q v ∗ ▷ ty.ty_own_val v ∗ (▷ heap_mapsto l q v ={E}=∗ True)

attribute [instance 1001 - 1, li_instance] Copyable.copy_own_persistent

class LocInBounds (ty : RefinedType GF) (β : OwnState) (n : outParam Nat) : Prop where
  loc_in_bounds_in_bounds (l : loc) : ty.ty_own β l ⊢ loc_in_bounds l n

theorem movable_loc_in_bounds (ty : RefinedType GF) (l : loc) (ot : op_type) (mt : MemcastCompat)
    (h : ty.ty_has_op_type ot mt) : ty.ty_own .Own l ⊢ loc_in_bounds l (ot_layout ot).ly_size := by
  iintro H
  ihave ⟨%v, Hl, Hv⟩ := ty.ty_deref ot mt l h $$ H
  ihave %hv := ty.ty_size_eq ot mt v h $$ Hv
  rw [← hv]
  iapply heap_mapsto_loc_in_bounds l 1 v $$ Hl

@[li_instance] instance (priority := 1001 - 0) intro_persistent_loc_in_bounds (l : loc) (n : Nat) :
    IntroPersistent (loc_in_bounds (GF := GF) l n) (loc_in_bounds l n) where
  ip_persistent := by iintro #H; iintro !>; iexact H

class AllocAlive (ty : RefinedType GF) (β : OwnState) (P : outParam (IProp GF)) : Prop where
  alloc_alive_alive (l : loc) : P ⊢ ty.ty_own β l -∗ alloc_alive_loc l

def type_alive (ty : RefinedType GF) (β : OwnState) : IProp GF :=
  iprop(□ ∀ l, ty.ty_own β l -∗ alloc_alive_loc l)

abbrev type_alive_own (ty : RefinedType GF) : IProp GF := type_alive ty .Own

theorem movable_alloc_alive (ty : RefinedType GF) (l : loc) (ot : op_type) (mt : MemcastCompat)
    (hn : (ot_layout ot).ly_size ≠ 0) (h : ty.ty_has_op_type ot mt) :
    ty.ty_own .Own l ⊢ alloc_alive_loc l := by
  iintro H
  ihave ⟨%v, Hl, Hv⟩ := ty.ty_deref ot mt l h $$ H
  ihave %hv := ty.ty_size_eq ot mt v h $$ Hv
  iapply heap_mapsto_alive l 1 v (by rw [hv]; exact hn) $$ Hl

@[li_instance] instance (priority := 1001 - 0) intro_persistent_alloc_global (l : loc) :
    IntroPersistent (alloc_global (GF := GF) l) (alloc_global l) where
  ip_persistent := by iintro #H; iintro !>; iexact H

@[li_instance] instance (priority := 1001 - 0) intro_persistent_type_alive (ty : RefinedType GF) (β : OwnState) :
    IntroPersistent (type_alive ty β) (type_alive ty β) where
  ip_persistent := by unfold type_alive; iintro #H; iintro !>; iexact H

/-- type.v:430; cost 2 (the `AllocAlive` and `IsEx` premises). -/
@[li_instance] instance (priority := 1001 - 2) AllocAlive_simpl_and (ty : RefinedType GF) (β : OwnState) (P P' : IProp GF)
    [AllocAlive ty β P'] [IsEx P] : SimplAndUnsafe (AllocAlive ty β P) (P = P') :=
  ⟨fun h => by subst h; infer_instance⟩

@[li_instance] instance (priority := 1001 - 1) copyable_ty_of_rty {A : Type} (r : RType GF A) [∀ x, Copyable (x @@ r)] :
    Copyable (ty_of_rty r) where
  copy_own_persistent _ := by dsimp only [ty_of_rty]; infer_instance
  copy_shr_acc E ot l hE hot := by
    dsimp only [ty_of_rty] at hot ⊢
    iintro ⟨%x, H⟩
    imod Copyable.copy_shr_acc E ot l hE (hot x) $$ H with ⟨Hly, %q, %v, Hl, Hv, Hclose⟩
    imodintro; iframe Hly; iexists q, v; iframe Hl Hclose
    iintro !>; iexists x; iexact Hv


/-! type.v:381, 403: `Hint Mode LocInBounds + + + + -`, `Hint Mode AllocAlive + + + + -`. -/
attribute [li_hint_mode + + + + -] LocInBounds
attribute [li_hint_mode + + + + -] AllocAlive

end RefinedC.Typing
