import RefinedC.Typing

/-!
The storage dependency slice of the buffer application, c6abac5d,
RefinedCLibxml2/buf/proofs/storage/storage_extra.v (this project's own file; BSD-3-Clause, as the repository is).
No allocator implementation is supplied here. Unknown bytes remain explicit.
-/
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing Iris Iris.BI Iris.ProofMode Iris.ProgramLogic
namespace RefinedCExamples.libxml2.surface.buffer_core.buffer_storage

def storageSlice (bs : List (Option Int)) (start count : Int) := (bs.drop start.toNat).take count.toNat

section bytes
variable {GF : BundledGFunctors} [TypeG GF]
def byteCell (b : Option Int) : RefinedType GF := match b with | some z => z @@ int u8 | none => uninit u8
def byteCells (bs : List (Option Int)) : List (RefinedType GF) := bs.map byteCell
hint_opaque byteCells : typeclass_instances
-- The upstream model deliberately keeps descriptors separate from byte ownership.
attribute [-instance] simplify_hyp_array_ptr_inst

@[li_instance] instance (priority := 1001 - 0) storage_ptr_persistent (l : loc) (β : OwnState)
    (ly : layout) (base : loc) (idx : Int) (len : Nat) :
    Persistent iprop(l ◁ₗ{β} array_ptr (GF := GF) ly base idx len) := by
  unfold array_ptr
  infer_instance
theorem storage_alias_loc (l : loc) (β : OwnState) (ly : layout) (base : loc) (idx : Int) (len : Nat)
    (M : LiModal GF) (T : IProp GF) :
    iprop(⌜l = base offset{ly}ₗ idx⌝ -∗ l ◁ₗ{β} array_ptr ly base idx len -∗ M.li_modal T) ⊢
      simplify_hyp iprop(l ◁ₗ{β} array_ptr ly base idx len) M T := by
  unfold simplify_hyp array_ptr
  iintro HT ⟨%heq, Hp⟩
  iapply HT $$ %heq [Hp]
  isplit
  · exact pure_intro heq
  · iexact Hp

def optionalOwned (p : Option loc) (ty : RefinedType GF) : IProp GF :=
  match p with | some l => iprop(l ◁ₗ ty) | none => iprop(True)
end bytes

section owned_storage
variable {GF : BundledGFunctors} [TypeG GF] [MallocG GF]
def bufStorage (m : Option loc) (flags : Int) (bs : List (Option Int)) : IProp GF :=
  match m with
  | none => iprop(⌜bs = []⌝)
  | some base => if decide (Z.land flags 4 ≠ 0)
      then iprop(base ◁ₗ{OwnState.Shr} array u8 (byteCells bs))
      else iprop(base ◁ₗ malloced bs.length (array u8 (byteCells bs)))
def bufOwned (m : Option loc) (flags : Int) (bs : List (Option Int)) (ty : RefinedType GF) : RefinedType GF :=
  own_constrained (nonshr_constraint (bufStorage m flags bs)) ty
end owned_storage
hint_opaque bufStorage : typeclass_instances
-- storage_extra.v:237,755: Global Opaque (distinct from Typeclasses Opaque).
attribute [irreducible] bufStorage optionalOwned

end RefinedCExamples.libxml2.surface.buffer_core.buffer_storage
