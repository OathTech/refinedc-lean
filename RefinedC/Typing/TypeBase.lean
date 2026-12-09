import RefinedC.Lithium
import RefinedC.Iris.TypeShare
import RefinedC.Iris.HeapFacts

/-!
FOLLOWED: RefinedC 2e89846b, typing/type.v:125–153,306–314,329–349,
450–509 (BSD). Refinement erasure existentially hides the index while
universally quantifying the operation-type obligation, including empty indexes.
Every field of the source type record is retained through RefinedType.
-/

namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode

def own_state_min : OwnState → OwnState → OwnState
  | .Own, β => β
  | .Shr, _ => .Shr

@[li_instance] instance (priority := 1001 - 0) own_state_min_left_id : Iris.Std.LeftId Eq OwnState.Own own_state_min := ⟨rfl⟩
@[li_instance] instance (priority := 1001 - 0) own_state_min_right_id : Iris.Std.RightId Eq OwnState.Own own_state_min :=
  ⟨by intro β; cases β <;> rfl⟩

variable {GF : BundledGFunctors} [TypeG GF]

def heap_mapsto_own_state_layout (l : loc) (β : OwnState) (ly : layout) : IProp GF := iprop%
  ∃ v, ⌜has_layout_val v ly⌝ ∗ ⌜has_layout_loc l ly⌝ ∗ heap_mapsto_own_state l β v

/-- type.v:142: `l ↦[β]|ly|` (Coq level 20). -/
scoped notation:50 l:51 " ↦[" β "]|" ly:51 "|" => heap_mapsto_own_state_layout l β ly

theorem heap_mapsto_own_state_loc_in_bounds (l : loc) (β : OwnState) (v : val) :
    heap_mapsto_own_state (GF := GF) l β v ⊢ loc_in_bounds l v.length := by
  cases β with
  | Own => exact heap_mapsto_loc_in_bounds l 1 v
  | Shr =>
    dsimp only [heap_mapsto_own_state]
    iintro ⟨H, _⟩; iexact H

theorem ty_memcast_compat_copy (v : val) (ot : op_type) (ty : RefinedType GF)
    (st : gset addr × heap_state) (h : ty.ty_has_op_type ot .MCCopy) :
    ty.ty_own_val v ⊢ ty.ty_own_val (mem_cast v ot st) :=
  ty.ty_memcast_compat v ot .MCCopy st h

theorem ty_memcast_compat_id (v : val) (ot : op_type) (ty : RefinedType GF)
    (h : ty.ty_has_op_type ot .MCId) : ty.ty_own_val v ⊢ ⌜mem_cast_id v ot⌝ :=
  ty.ty_memcast_compat v ot .MCId (∅, ⟨∅, ∅⟩) h

def is_ptr_ot : op_type → Prop
  | PtrOp => True
  | UntypedOp ly => ly = void_ptr
  | _ => False

def is_value_ot (ot ot' : op_type) : Prop :=
  match ot' with
  | UntypedOp ly => ly = ot_layout ot
  | _ => ot' = ot

theorem is_ptr_ot_layout (ot : op_type) (h : is_ptr_ot ot) : ot_layout ot = void_ptr := by
  cases ot <;> simp_all [is_ptr_ot, ot_layout]

theorem is_value_ot_layout (ot ot' : op_type) (h : is_value_ot ot ot') :
    ot_layout ot' = ot_layout ot := by
  cases ot' <;> dsimp only [is_value_ot] at h
  all_goals first | exact congrArg ot_layout h | exact h

def tytrue : RefinedType GF where
  ty_has_op_type _ _ := False
  ty_own _ _ := iprop(True)
  ty_own_val _ := iprop(True)
  ty_share _ _ _ := by iintro _; imodintro; ipureintro; trivial
  ty_shr_pers _ := inferInstance
  ty_aligned _ _ _ h := h.elim
  ty_size_eq _ _ _ h := h.elim
  ty_deref _ _ _ h := h.elim
  ty_ref _ _ _ _ h := h.elim
  ty_memcast_compat _ _ _ _ h := h.elim

@[li_instance] instance (priority := 1001 - 0) inhabited_type : Inhabited (RefinedType GF) := ⟨tytrue⟩

/-- type.v:478: `ty_of_rty`. The refinement type `r` at some refinement: ownership at `ty_of_rty r` is ownership at
`x @@ r` for an existentially quantified `x`. A specification that names a refinement type without a refinement
(`int<i32>` where `n @ int<i32>` gives one) is printed with it. -/
def ty_of_rty {A : Type} (r : RType GF A) : RefinedType GF where
  ty_has_op_type ot mt := ∀ x, (x @@ r).ty_has_op_type ot mt
  ty_own β l := iprop(∃ x, (x @@ r).ty_own β l)
  ty_own_val v := iprop(∃ x, (x @@ r).ty_own_val v)
  ty_share l E hE := by
    iintro ⟨%x, H⟩
    imod (x @@ r).ty_share l E hE $$ H with H
    imodintro; iexists x; iexact H
  ty_shr_pers _ := inferInstance
  ty_aligned ot mt l h := by
    iintro ⟨%x, H⟩; iapply (x @@ r).ty_aligned ot mt l (h x) $$ H
  ty_size_eq ot mt v h := by
    iintro ⟨%x, H⟩; iapply (x @@ r).ty_size_eq ot mt v (h x) $$ H
  ty_deref ot mt l h := by
    iintro ⟨%x, H⟩
    ihave ⟨%v, Hl, Hv⟩ := (x @@ r).ty_deref ot mt l (h x) $$ H
    iexists v; iframe Hl; iexists x; iexact Hv
  ty_ref ot mt l v h := by
    iintro Hly Hl ⟨%x, Hv⟩
    iexists x
    iapply (x @@ r).ty_ref ot mt l v (h x) $$ Hly Hl Hv
  ty_memcast_compat v ot mt st h := by
    iintro ⟨%x, H⟩
    cases mt with
    | MCNone => ipureintro; trivial
    | MCCopy =>
      iexists x
      iapply (x @@ r).ty_memcast_compat v ot .MCCopy st (h x) $$ H
    | MCId => iapply (x @@ r).ty_memcast_compat v ot .MCId st (h x) $$ H

instance {A : Type} : CoeOut (RType GF A) (RefinedType GF) := ⟨ty_of_rty⟩

/-- type.v:533: `` l `at_type` ty `` is `with_refinement ty <$> l` (Coq level 50), the list `fmap` as the counterpart
dictionary carries it (`f <$> l` ↦ `List.map f l`, `RefinedC/Caesium/COUNTERPART-DICTIONARY.md`), so that the normalisation set's
`length_fmap` entry (`List.length_map`, `RefinedC/Lithium/normalize.lean`) meets it as upstream's meets `fmap`: spelled
`Functor.map`, `kabstract` does not unfold it at the `rewrite`'s reducible transparency, and
`permute`'s bounds side condition keeps `(elts at_type int i32).length` where upstream's tail has `length elts`.
Lean-forced token: a notation atom cannot contain backquotes, so the infix is `at_type`. -/
scoped notation:45 l:46 " at_type " ty:46 => List.map (with_refinement ty) l

/-! RefinedC's `Arguments ty_own ty_own_val : simpl never` (typing/type.v:298,300) and `Arguments ly_size : simpl never`
(caesium/layout.v:86) for the `simpl` counterpart's projection rule (`RefinedC.Lithium.liSimplTac`; the table is `base.lean`'s
`simpl_never`, Iris's connectives registered in `proof_state.lean`), registered here where both the counterpart and the
projections are visible. -/
simpl_never RefinedC.Iris.RefinedType.ty_own
simpl_never RefinedC.Iris.RefinedType.ty_own_val
simpl_never RefinedC.Caesium.layout.ly_size
/-! type.v:236 `Arguments heap_mapsto_own_state : simpl never`, type.v:476 `Arguments with_refinement : simpl never`. -/
simpl_never RefinedC.Iris.heap_mapsto_own_state
simpl_never RefinedC.Iris.with_refinement
/-! caesium/layout.v:87: `Arguments sizeof _ /` — "unfold sizeof when applied to 1 argument"; the `simpl` counterpart's directive
table (`simpl_arguments`), registered here as `ly_size`'s `simpl never` is: the Lithium package does not
import `RefinedC.Caesium.layout`. -/
simpl_arguments RefinedC.Caesium.sizeof _ /


open Lean Elab Tactic in
/-- type.v:535: `Hint Extern 1 (AssumeInj (=) (=) (with_refinement _)) => exact: I : typeclass_instances` ("must be an
Hint Extern since simple apply is not able to apply the instance"): the class's one field is `True`; single-success. -/
@[li_hint_extern 1 (RefinedC.Lithium.AssumeInj (@Eq _) (@Eq _) (with_refinement _)) : typeclass_instances, li_extern_single_success]
def assume_inj_with_refinement_hint : TacticM Unit := do
  liAbortToImplError "assume_inj_with_refinement_hint" <| evalTactic (← `(tactic| exact ⟨trivial⟩))

end RefinedC.Typing
