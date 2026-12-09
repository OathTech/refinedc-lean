import RefinedC.Typing.TypeRelations
import RefinedC.Typing.TypeClasses
import RefinedC.Typing.Memcast

/-!
FOLLOWED: RefinedC 2e89846b, typing/own.v:11–41,126–129 (BSD).
The source fractional-pointer record retains pointee ownership in both Own and Shr modes. Proper instances are pointwise laws.
-/

namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode
variable {GF : BundledGFunctors} [TypeG GF]

private theorem ptr_memcast_id (l : loc) (ot : op_type) (hot : is_ptr_ot ot) :
    mem_cast_id (val_of_loc l) ot := by
  cases ot <;> simp only [is_ptr_ot] at hot
  all_goals try contradiction
  · exact mem_cast_id_loc l
  · intro st
    simp only [mem_cast, Option.getD_some]

def frac_ptr_type (β : OwnState) (ty : RefinedType GF) (p : loc) : RefinedType GF where
  ty_has_op_type ot _ := is_ptr_ot ot
  ty_own β' l := iprop(⌜has_layout_loc l void_ptr⌝ ∗ heap_mapsto_own_state l β' (val_of_loc p) ∗
    ty.ty_own (own_state_min β' β) p)
  ty_own_val v := iprop(⌜v = val_of_loc p⌝ ∗ ty.ty_own β p)
  ty_share l E hE := by
    dsimp only [own_state_min]
    iintro ⟨Hly, Hl, Hp⟩
    imod heap_mapsto_own_state_share l (val_of_loc p) E $$ Hl with Hl
    cases β with
    | Own =>
      imod ty.ty_share p E hE $$ Hp with Hp
      imodintro; iframe Hly Hl Hp
    | Shr => imodintro; iframe Hly Hl Hp
  ty_shr_pers _ := by cases β <;> dsimp only [own_state_min] <;> infer_instance
  ty_aligned ot _ _ hot := by
    rw [is_ptr_ot_layout ot hot]
    iintro ⟨H, _, _⟩; iexact H
  ty_size_eq ot _ v hot := by
    rw [is_ptr_ot_layout ot hot]
    iintro ⟨%hv, _⟩
    subst v
    ipureintro
    exact val_to_loc_length _ ⟨p, val_to_of_loc p⟩
  ty_deref _ _ _ _ := by
    dsimp only [own_state_min, heap_mapsto_own_state]
    iintro ⟨_, Hl, Hp⟩
    iexists (val_of_loc p)
    iframe Hl Hp
    exact pure_intro rfl
  ty_ref ot _ l v hot := by
    rw [is_ptr_ot_layout ot hot]
    dsimp only [own_state_min, heap_mapsto_own_state]
    iintro Hly Hl ⟨%hv, Hp⟩
    subst v
    iframe Hly Hl Hp
  ty_memcast_compat v ot mt st hot := by
    iintro ⟨%hv, Hp⟩
    subst v
    have hm := ptr_memcast_id p ot hot
    cases mt with
    | MCNone => itrivial
    | MCCopy =>
      isplit
      · exact pure_intro (hm st)
      · iexact Hp
    | MCId => exact pure_intro hm

/-- own.v:34: `frac_ptr`. Refined by the location pointed to: `v ◁ᵥ l @@ frac_ptr β ty` says that `v` is the pointer
to `l` and gives ownership of `l` at `ty` in the state `β`. The notations below are its three spellings: `&own ty` is
an owned pointer (`frac_ptr Own ty`), `&shr ty` a shared one, `&frac{β} ty` the general form. -/
def frac_ptr (β : OwnState) (ty : RefinedType GF) : RType GF loc := ⟨frac_ptr_type β ty⟩


/-- own.v:364–366: `&frac{ β }`, `&own`, `&shr` (the `bi_scope` notations the specifications use). -/
scoped notation:max "&frac{" β "}" => frac_ptr β
scoped notation:max "&own" => frac_ptr OwnState.Own
scoped notation:max "&shr" => frac_ptr OwnState.Shr

/-- own.v:29: `Proper ((=) ==> (⊑) ==> (=) ==> (⊑)) frac_ptr_type` — the conclusion over the head `frac_ptr_type` the
instance names (the `p @@ frac_ptr β ty1` spelling, the same term up
to δ, meets no goal under `f_equiv'`'s `apply` after `unfold_type_equiv`'s `@@` arm; the `(=)` premises folded into the
shared `β` and `p`). -/
@[li_proper frac_ptr_type] theorem frac_ptr_type_le (β : OwnState) {ty1 ty2 : RefinedType GF} (h : TypeLe ty1 ty2) (p : loc) :
    TypeLe (frac_ptr_type β ty1 p) (frac_ptr_type β ty2 p) := by
  constructor
  · intro β' l
    dsimp only [frac_ptr_type]
    iintro ⟨Hly, Hl, Hp⟩; iframe Hly Hl
    iapply h.own (own_state_min β' β) p $$ Hp
  · intro v
    dsimp only [frac_ptr_type]
    iintro ⟨Hv, Hp⟩; iframe Hv
    iapply h.own β p $$ Hp

/-- own.v:31: `Proper ((=) ==> (≡) ==> (=) ==> (≡)) frac_ptr_type` (the conclusion over the head, as above). -/
@[li_proper frac_ptr_type] theorem frac_ptr_type_proper (β : OwnState) {ty1 ty2 : RefinedType GF} (h : TypeEquiv ty1 ty2) (p : loc) :
    TypeEquiv (frac_ptr_type β ty1 p) (frac_ptr_type β ty2 p) :=
  Iris.Std.antisymm (frac_ptr_type_le β (type_le_of_equiv h) p)
    (frac_ptr_type_le β (type_le_of_equiv (type_equiv_symm h)) p)

@[li_instance] instance (priority := 1001 - 0) frac_ptr_loc_in_bounds (p : loc) (ty : RefinedType GF) (β1 β2 : OwnState) :
    LocInBounds (p @@ frac_ptr β1 ty) β2 bytes_per_addr where
  loc_in_bounds_in_bounds l := by
    dsimp only [with_refinement_mk, frac_ptr, frac_ptr_type]
    iintro ⟨_, Hl, _⟩
    ihave Hb := heap_mapsto_own_state_loc_in_bounds l β2 (val_of_loc p) $$ Hl
    have hlen : (val_of_loc p).length = bytes_per_addr := val_of_loc_n_length bytes_per_addr p
    isimp only [hlen] at Hb
    iexact Hb

theorem own_val_to_own_place (l : loc) (ty : RefinedType GF) (β : OwnState) (T : IProp GF) :
    ty.ty_own β l ∗ T ⊢ (l @@ frac_ptr β ty).ty_own_val (val_of_loc l) ∗ T := by
  dsimp only [with_refinement_mk, frac_ptr, frac_ptr_type]
  iintro ⟨H, HT⟩
  iframe H HT
  exact pure_intro rfl

end RefinedC.Typing
