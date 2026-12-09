import RefinedC.Typing.Bytes

/-! Extension: liveness of an allocation from ownership of a nonempty `bytewise` representation.
Upstream RefinedC has no such instance for `bytewise`; with it a rule whose premise asks for
`alloc_alive_loc` (a pointer difference, a pointer comparison) finds its witness in owned bytes. -/

namespace RefinedC.LeanSupport.BytewiseAlive
open RefinedC.Caesium RefinedC.Iris RefinedC.Typing RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode
variable {GF : BundledGFunctors} [TypeG GF]

/-- Owning a nonempty byte representation witnesses liveness, in either ownership mode. -/
@[li_instance] instance alloc_alive_bytewise (P : mbyte → Prop) (ly : layout) (β : OwnState) :
    AllocAlive (bytewise (GF := GF) P ly) β iprop(⌜ly.ly_size ≠ 0⌝) where
  alloc_alive_alive l := by
    dsimp only [bytewise]
    iintro %hn ⟨%v, %hv, _, _, Hl⟩
    have hlen : v.length = ly.ly_size := hv
    iapply heap_mapsto_own_state_alloc l β v (by rwa [hlen]) $$ Hl

end RefinedC.LeanSupport.BytewiseAlive
