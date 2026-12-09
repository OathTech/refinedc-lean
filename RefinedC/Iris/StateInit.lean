import RefinedC.Iris.GhostState
import RefinedC.Iris.ByteSlice

/-!
FOLLOWED: RefinedC 2e89846b, typing/adequacy.v:52–60 and the function
fragment persistence in that proof; caesium/ghost_state.v:177–197 (BSD).
This factors allocation for an arbitrary invariant-satisfying physical state,
instead of Coq adequacy's empty initial heap. It does not assume ownership.
-/

namespace RefinedC.Iris
open RefinedC.Caesium _root_.Iris Iris.Algebra Iris.BI Iris.ProofMode Iris.Std

theorem ghost_map_alloc_persistent {GF : BundledGFunctors}
    {K V : Type} {M : Type → Type} [LawfulFiniteMap M K] [DecidableEq K]
    [GhostMapG GF K V M] (m : M V) :
    ⊢@{IProp GF} |==> ∃ γ, ghost_map_auth γ (.own 1) m ∗
      [∗map] k ↦ v ∈ m, ghost_map_elem γ .discard k v := by
  imod ghost_map_alloc m with ⟨%γ, Hauth, Hfrag⟩
  iexists γ
  iframe Hauth
  iapply BigSepM.bigSepM_bupd
  iapply BigSepM.bigSepM_impl $$ Hfrag
  iintro !> %k %v %_ H
  iapply ghost_map_elem_persist $$ H

def MetaFragments {GF : BundledGFunctors} [HeapG GF] (am : allocs) : IProp GF := iprop%
  [∗map] id ↦ al ∈ am, alloc_meta id al

def AliveFragments {GF : BundledGFunctors} [HeapG GF] (am : allocs) : IProp GF := iprop%
  [∗map] id ↦ al ∈ am, alloc_alive id (.own 1) al.al_alive

def FunctionFragments {GF : BundledGFunctors} [HeapG GF] (fns : gmap addr function) : IProp GF := iprop%
  [∗map] a ↦ fn ∈ fns, fntbl_entry (fn_loc a) fn

instance {GF : BundledGFunctors} [HeapG GF] (am : allocs) : Persistent (MetaFragments (GF := GF) am) := by
  unfold MetaFragments
  infer_instance

instance {GF : BundledGFunctors} [HeapG GF] (fns : gmap addr function) :
    Persistent (FunctionFragments (GF := GF) fns) := by
  unfold FunctionFragments
  infer_instance

theorem state_init {GF : BundledGFunctors} [pre : HeapPreG GF] (σ : state)
    (hinv : heap_state_invariant σ.st_heap) :
    ⊢@{IProp GF} |==> ∃ G : HeapG GF,
      @state_ctx GF G σ ∗
      ([∗map] a ↦ hc ∈ σ.st_heap.hs_heap, @byte_at GF G.toByteHeapG (G.heap_name) a hc) ∗
      @MetaFragments GF G σ.st_heap.hs_allocs ∗
      @AliveFragments GF G σ.st_heap.hs_allocs ∗
      @FunctionFragments GF G σ.st_fntbl := by
  imod byte_heap_init σ.st_heap.hs_heap with ⟨%γh, Hheap, Hbytes⟩
  imod ghost_map_alloc_persistent (to_alloc_meta_map σ.st_heap.hs_allocs) with ⟨%γm, Hmeta, Hms⟩
  imod ghost_map_alloc (to_alloc_alive_map σ.st_heap.hs_allocs) with ⟨%γa, Halive, Has⟩
  imod ghost_map_alloc_persistent σ.st_fntbl with ⟨%γf, Hfn, Hfs⟩
  let G : HeapG GF := { toHeapPreG := pre, heap_name := γh, meta_name := γm, alive_name := γa, fntbl_name := γf }
  imodintro
  iexists G
  dsimp only [G]
  isplitl [Hheap Hmeta Halive Hfn]
  · unfold state_ctx heap_state_ctx heap_ctx alloc_meta_ctx alloc_alive_ctx fntbl_ctx
    iframe Hheap Hmeta Halive Hfn
    ipureintro
    exact hinv
  isplitl [Hbytes]
  · unfold byte_at
    iexact Hbytes
  isplitl [Hms]
  · unfold MetaFragments alloc_meta
    unfold to_alloc_meta_map
    iapply (BIBase.BiEntails.of_eq (BigOpM.bigOpM_map_eq (op := BIBase.sep) to_alloc_metaR
      (fun id v => ghost_map_elem (GF := GF) γm .discard id v) σ.st_heap.hs_allocs)).mp $$ Hms
  isplitl [Has]
  · unfold AliveFragments alloc_alive
    unfold to_alloc_alive_map
    iapply (BIBase.BiEntails.of_eq (BigOpM.bigOpM_map_eq (op := BIBase.sep) al_alive
      (fun id v => ghost_map_elem (GF := GF) γa (.own 1) id v) σ.st_heap.hs_allocs)).mp $$ Has
  · unfold FunctionFragments fntbl_entry
    iapply BigSepM.bigSepM_impl $$ Hfs
    iintro !> %a %fn %_ H
    iexists a
    iframe H
    ipureintro
    rfl

end RefinedC.Iris
