import RefinedC.Iris.TypeShare
import RefinedC.Iris.Typing

/-! FOLLOWED: RefinedC 2e89846b, typing/bytes.v:12–32, 175–186 (BSD).
The bytewise/uninitialized type is a dependency of typed_function's local-slot
resources. The selected scalar has no such slots. -/

namespace RefinedC.Iris
open RefinedC.Caesium _root_.Iris Iris.BI Iris.ProofMode
variable {GF : BundledGFunctors} [TypeG GF]

def bytewise (P : mbyte → Prop) (ly : layout) : RefinedType GF where
  ty_has_op_type ot _ := ot = UntypedOp ly
  ty_own β l := iprop(∃ v, ⌜has_layout_val v ly⌝ ∗ ⌜has_layout_loc l ly⌝ ∗
    ⌜∀ b ∈ v, P b⌝ ∗ heap_mapsto_own_state l β v)
  ty_own_val v := iprop(⌜has_layout_val v ly⌝ ∗ ⌜∀ b ∈ v, P b⌝)
  ty_share l E _ := by
    iintro ⟨%v, %hv, %hl, %hP, H⟩
    imod heap_mapsto_own_state_share l v E $$ H with H
    imodintro
    iexists v
    iframe H %hv %hl %hP
  ty_shr_pers _ := inferInstance
  ty_aligned ot _ _ hot := by
    subst ot
    dsimp only [ot_layout]
    iintro ⟨%v, _, H, _⟩
    iexact H
  ty_size_eq ot _ _ hot := by
    subst ot
    dsimp only [ot_layout]
    iintro ⟨H, _⟩
    iexact H
  ty_deref _ _ _ _ := by
    dsimp only [heap_mapsto_own_state]
    iintro ⟨%v, %hv, _, %hP, H⟩
    iexists v
    iframe H %hv %hP
  ty_ref ot _ _ v hot := by
    subst ot
    dsimp only [heap_mapsto_own_state, ot_layout]
    iintro %hl H ⟨%hv, %hP⟩
    iexists v
    iframe H %hv %hl %hP
  ty_memcast_compat v ot mt _ hot := by
    subst ot
    cases mt with
    | MCNone => iintro _; itrivial
    | MCCopy => simp only [mem_cast, Option.getD_some]; exact .rfl
    | MCId => iintro _; exact pure_intro (fun _ => by simp only [mem_cast, Option.getD_some])

/-- bytes.v:175: `Notation uninit := (bytewise (λ _, True))`; an `abbrev`, reducible, so that the search unfolds it as the
upstream's notation is its body. `uninit ly` is the type of memory of layout `ly` with no claim about its bytes, such as a
local variable's slot at function entry (`typed_function`). -/
abbrev uninit (ly : layout) : RefinedType GF := bytewise (fun _ => True) ly

theorem uninit_own_spec (l : loc) (ly : layout) :
    (uninit (GF := GF) ly).ty_own .Own l ⊣⊢ heap_mapsto_layout l 1 ly := by
  dsimp only [uninit, bytewise, heap_mapsto_own_state, heap_mapsto_layout]
  constructor
  · iintro ⟨%v, %hv, %hl, _, H⟩
    iexists v
    iframe H %hv %hl
  · iintro ⟨%v, %hv, %hl, H⟩
    iexists v
    iframe H %hv %hl
    exact pure_intro (fun _ _ => True.intro)

end RefinedC.Iris
