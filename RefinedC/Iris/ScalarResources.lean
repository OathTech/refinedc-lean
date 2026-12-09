import RefinedC.Iris.GhostState
import RefinedC.Iris.Physical

/-!
FOLLOWED: RefinedC 2e89846b, typing/int.v:10–14, full-owned `ty_own`
expansion; caesium/ghost_state.v:58–59,92–93,121–122,136–149 (BSD).
SnapshotOwn follows the finite frame of `Physical.lean`'s snapshot contract. IntOwn is
the expanded resource predicate; the typing structure and its derivation are the typing package's.
-/

namespace RefinedC.Iris
open RefinedC.Caesium _root_.Iris Iris.BI

variable {GF : BundledGFunctors} [HeapG GF]

def IntOwn (g : loc) (n : Int) : IProp GF := iprop%
  ∃ bs, ⌜val_to_Z bs i32 = some n⌝ ∗ ⌜has_layout_loc g (it_layout i32)⌝ ∗ heap_mapsto g 1 bs

def SnapshotOwn (S : Snapshot) : IProp GF := iprop%
  ([∗map] a ↦ ib ∈ S.bytes,
    heap_mapsto_mbyte_st (RSt 0) (ProvAlloc (some ib.1), a) ib.1 1 ib.2) ∗
  ([∗map] id ↦ al ∈ S.allocs, alloc_meta id al ∗ alloc_alive id (.own 1) al.al_alive) ∗
  ([∗map] a ↦ fn ∈ S.funcs, fntbl_entry (fn_loc a) fn)

end RefinedC.Iris
