import RefinedC.Iris.Lifting
import Iris.ProgramLogic.Adequacy

/-! FOLLOWED: RefinedC 2e89846b, typing/adequacy.v:10–24 (BSD).
The memory initializer's collection is extended with the candidate's three world
satisfaction functors and later-credit authority; no ghost resource is assumed
to exist without its membership and allocation proof. -/

namespace RefinedC.Iris
open RefinedC.Caesium _root_.Iris Iris.Algebra Iris.Std

def refinedcGF : BundledGFunctors
  | 0 => heapGF 0
  | 1 => heapGF 1
  | 2 => heapGF 2
  | 3 => heapGF 3
  | 4 => ⟨InvMapF⟩
  | 5 => ⟨constOF CoPsetDisjL⟩
  | 6 => ⟨constOF (DisjointLeibnizSet PosSet)⟩
  | 7 => ⟨Auth.AuthURF (constOF Credit)⟩
  | _ => ⟨constOF Unit⟩

instance refinedcGF_heap : HeapPreG refinedcGF where
  toByteHeapG := ⟨⟨0, rfl⟩⟩
  metaG := ⟨⟨1, rfl⟩⟩
  aliveG := ⟨⟨2, rfl⟩⟩
  fntblG := ⟨⟨3, rfl⟩⟩

instance refinedcGF_inv : InvGpreS refinedcGF where
  toWsatGpreS := ⟨⟨4, rfl⟩, ⟨5, rfl⟩, ⟨6, rfl⟩⟩
  toLcGpreS := ⟨⟨7, rfl⟩⟩

end RefinedC.Iris
