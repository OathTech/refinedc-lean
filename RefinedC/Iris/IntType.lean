import RefinedC.Iris.TypeShare
import RefinedC.Iris.ScalarResources

/-! FOLLOWED: RefinedC 2e89846b, typing/int.v:10–26 and
typing/type.v:346–355 (BSD). All obligations of the integer type are proved;
the Own resource is the same one initialized and read out in increment 2. -/

namespace RefinedC.Iris
open RefinedC.Caesium _root_.Iris Iris.BI Iris.ProofMode
variable {GF : BundledGFunctors} [TypeG GF]

theorem int_memcast_id (it : int_type) (n : Int) (ot : op_type) (v : val)
    (hot : is_int_ot ot it) (hv : val_to_Z v it = some n) : mem_cast_id v ot := by
  cases ot <;> simp only [is_int_ot] at hot
  all_goals try contradiction
  · subst_vars
    exact mem_cast_id_int _ _ _ hv
  · intro st
    simp only [mem_cast, Option.getD_some]

def int_inner_type (it : int_type) (n : Int) : RefinedType GF where
  ty_has_op_type ot _ := is_int_ot ot it
  ty_own β l := iprop(∃ v, ⌜val_to_Z v it = some n⌝ ∗ ⌜has_layout_loc l (it_layout it)⌝ ∗
    heap_mapsto_own_state l β v)
  ty_own_val v := iprop(⌜val_to_Z v it = some n⌝)
  ty_share l E _ := by
    iintro ⟨%v, %hv, %hl, H⟩
    imod heap_mapsto_own_state_share l v E $$ H with H
    imodintro
    iexists v
    iframe H %hv %hl
  ty_shr_pers _ := inferInstance
  ty_aligned ot _ l hot := by
    rw [is_int_ot_layout it ot hot]
    iintro ⟨%v, _, H, _⟩
    iexact H
  ty_size_eq ot _ v hot := by
    iintro %hv
    ipureintro
    rw [is_int_ot_layout it ot hot]
    exact val_to_Z_length v it n hv
  ty_deref _ _ _ _ := by
    dsimp only [heap_mapsto_own_state]
    iintro ⟨%v, %hv, _, H⟩
    iexists v
    iframe H %hv
  ty_ref ot _ l v hot := by
    dsimp only [heap_mapsto_own_state]
    rw [is_int_ot_layout it ot hot]
    iintro %hl H %hv
    iexists v
    iframe H %hv %hl
  ty_memcast_compat v ot mt st hot := by
    iintro %hv
    have hm := int_memcast_id it n ot v hot hv
    cases mt with
    | MCNone => itrivial
    | MCCopy => exact pure_intro (by rw [hm]; exact hv)
    | MCId => exact pure_intro hm

/-- int.v:25: `Definition int (it : int_type) : rtype _ := RType (int_inner_type it)`. The integers of the C integer type
`it`, refined by the mathematical integer held: `v ◁ᵥ n @@ int it` says that `v` decodes to `n` at `it`
(`val_to_Z v it = some n`), so `n` is in the type's range. Declared in `RefinedC.Iris`, not `RefinedC.Typing`. -/
def int (it : int_type) : RType GF Int := ⟨int_inner_type it⟩


theorem int_owned_i32 (g : loc) (n : Int) :
    (n @@ int (GF := GF) i32).ty_own .Own g ⊣⊢ IntOwn g n := by
  dsimp only [with_refinement_mk, int, int_inner_type, heap_mapsto_own_state, IntOwn]
  exact .rfl

end RefinedC.Iris
