import RefinedC.Iris.Lifting
import Iris.Instances.Lib.Invariants
import RefinedC.Caesium.LeanSupport.LithiumInstances

/-!
FOLLOWED: RefinedC 2e89846b, typing/type.v:8–10, 119–143, 246–301,
327–337, 437–439 (BSD). The type record retains its sharing, layout, dereference,
reference and memcast obligations. Shared ownership is a dependency of that
record; the scalar contract and readout still use full ownership only.
-/

namespace RefinedC.Iris
open RefinedC.Caesium _root_.Iris Iris.BI Iris.ProofMode

/-- type.v:8–10: `Class typeG Σ := TypeG { type_heapG :: refinedcG Σ }`. The ghost state the type system needs
(`RefinedCG`: the heap, the allocations and the function table) in the resource collection `GF`. Every type, judgement
and rule is stated under `[TypeG GF]`; a specification or proof module declares
`variable {GF : BundledGFunctors} [TypeG GF]`, and the adequacy theorems supply the instance. -/
class TypeG (GF : BundledGFunctors) where
  type_heapG : RefinedCG GF

attribute [reducible, instance] TypeG.type_heapG

def shrN : Namespace := ndot nroot "shrN"
def mtN : Namespace := ndot nroot "mtN"
def mtE : CoPset := ↑mtN

/-- type.v:122: `Inductive own_state`. How a location is owned: exclusively (`Own`) or shared (`Shr`). -/
inductive OwnState where
  | Own | Shr

inductive MemcastCompat where
  | MCNone | MCCopy | MCId

variable {GF : BundledGFunctors} [TypeG GF]

def heap_mapsto_own_state (l : loc) (β : OwnState) (v : val) : IProp GF :=
  match β with
  | .Own => heap_mapsto l 1 v
  | .Shr => iprop(loc_in_bounds l v.length ∗
      [∗list] i ↦ b ∈ v, inv mtN (iprop(∃ q, heap_mapsto (l +ₗ (i : Int)) q [b])))

/-- type.v:138: `l ↦[β] v` (Coq level 20). -/
scoped notation:50 l:51 " ↦[" β "] " v:51 => heap_mapsto_own_state l β v

/-- type.v:249: `Record type`. A RefinedC type: the ownership of a location that holds it (`ty_own β l`, written
`l ◁ₗ{β} ty`, and `l ◁ₗ ty` for `Own`), the ownership of a value of it (`ty_own_val v`, written `v ◁ᵥ ty`), the
operand types at which it can be read and written (`ty_has_op_type`), and the laws that connect them: sharing,
alignment, size, reading a value out of a location (`ty_deref`), storing one (`ty_ref`) and compatibility with memory
casts. The library's types (`int`, `RefinedC.Typing.struct`, …) are values of this record; a new type is defined from
them or by giving the fields. -/
structure RefinedType (GF : BundledGFunctors) [TypeG GF] where
  ty_has_op_type : op_type → MemcastCompat → Prop
  ty_own : OwnState → loc → IProp GF
  ty_own_val : val → IProp GF
  ty_share (l : loc) (E : CoPset) : (↑shrN : CoPset) ⊆ E →
    ty_own .Own l ⊢ |={E}=> ty_own .Shr l
  ty_shr_pers (l : loc) : Persistent (ty_own .Shr l)
  ty_aligned (ot : op_type) (mt : MemcastCompat) (l : loc) : ty_has_op_type ot mt →
    ty_own .Own l ⊢ ⌜has_layout_loc l (ot_layout ot)⌝
  ty_size_eq (ot : op_type) (mt : MemcastCompat) (v : val) : ty_has_op_type ot mt →
    ty_own_val v ⊢ ⌜has_layout_val v (ot_layout ot)⌝
  ty_deref (ot : op_type) (mt : MemcastCompat) (l : loc) : ty_has_op_type ot mt →
    ty_own .Own l ⊢ ∃ v, heap_mapsto l 1 v ∗ ty_own_val v
  ty_ref (ot : op_type) (mt : MemcastCompat) (l : loc) (v : val) : ty_has_op_type ot mt →
    ⊢ ⌜has_layout_loc l (ot_layout ot)⌝ -∗ heap_mapsto l 1 v -∗ ty_own_val v -∗ ty_own .Own l
  ty_memcast_compat (v : val) (ot : op_type) (mt : MemcastCompat) (st : gset addr × heap_state) :
    ty_has_op_type ot mt → ty_own_val v ⊢
      match mt with
      | .MCNone => iprop(True)
      | .MCCopy => ty_own_val (mem_cast v ot st)
      | .MCId => iprop(⌜mem_cast_id v ot⌝)

attribute [instance 1001 - 0, li_instance] RefinedType.ty_shr_pers

/-- type.v:437–439: `l ◁ₗ{β} ty`, `l ◁ₗ ty`, `v ◁ᵥ ty` (Coq level 15). -/
scoped notation:50 l:51 " ◁ₗ{" β "} " ty:51 => RefinedType.ty_own ty β l
scoped notation:50 l:51 " ◁ₗ " ty:51 => RefinedType.ty_own ty OwnState.Own l
scoped notation:50 v:51 " ◁ᵥ " ty:51 => RefinedType.ty_own_val ty v

def is_int_ot (ot : op_type) (it : int_type) : Prop :=
  match ot with
  | IntOp it' => it = it'
  | UntypedOp ly => ly = it_layout it
  | _ => False

theorem is_int_ot_layout (it : int_type) (ot : op_type) (h : is_int_ot ot it) :
    ot_layout ot = it_layout it := by
  cases ot <;> simp_all [is_int_ot, ot_layout]

/-! type.v:450–475: the refinement types (`rtype`, `with_refinement`, `x @ r`), here beside the type record (the
module split of `type.v` is the known layout miss); the integer type's `int` (int.v) lives beside `int_inner_type`. -/

/-- type.v:464: `Record rtype`. A refinement type: a family of types indexed by a mathematical value of type `A`, the
refinement. `int it : RType GF Int` is the integers of C type `it`, indexed by the integer held. `x @@ r`
(`with_refinement`) is the member at `x`; `RefinedC.Typing.ty_of_rty r` is the type that forgets the refinement. -/
structure RType (GF : BundledGFunctors) [TypeG GF] (A : Type) where
  rty : A → RefinedType GF

/-- type.v:474: `with_refinement`. The refinement type `r` at the refinement `x`, written `x @@ r` (upstream's
`x @ r`): `n @@ int i32` is the type of an `int` that holds `n`. -/
def with_refinement {A : Type} (r : RType GF A) (x : A) : RefinedType GF := r.rty x

/-- type.v:475: `x @ r` (Coq level 14, tighter than `◁ₗ`). Lean-forced token: Lean's `@` is the explicit-argument
keyword, and a trailing `@` notation makes `List.map @id [1, 2]` ambiguous, so the token
is `@@`. -/
scoped notation:60 x:61 " @@ " r:61 => with_refinement r x

/-- The unfolding of `with_refinement` on a refinement type whose definition is exposed, for proofs: `dsimp only
[with_refinement_mk, r, r_type]` unfolds exactly the refinement `r`, where `dsimp only [with_refinement, …]` would unfold
every refinement in the goal (iris-lean's `iapply` and `iframe` match syntactically where Coq's `iApply` unifies up to
conversion, so a proof cannot leave the other refinements in the `.rty` form). Proof machinery, not an item. -/
theorem with_refinement_mk {A : Type} (f : A → RefinedType GF) (x : A) : (x @@ (⟨f⟩ : RType GF A)) = f x := rfl


end RefinedC.Iris
