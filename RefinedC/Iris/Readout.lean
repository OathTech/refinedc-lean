import RefinedC.Iris.ByteLookup
import RefinedC.Iris.GhostLookup
import RefinedC.Iris.ScalarResources

/-!
FOLLOWED: RefinedC 2e89846b, caesium/ghost_state.v's byte, metadata,
liveness and function lookup lemmas (BSD). The aggregate physical readouts
are new, for `Physical.lean`'s contract. They use agreement and the physical
heap invariant, with no evaluation or reachability premise.
-/

namespace RefinedC.Iris
open RefinedC.Caesium _root_.Iris Iris.BI Iris.ProofMode

variable {GF : BundledGFunctors} [HeapG GF]

theorem int_readout (σ : state) (g : loc) (n : Int) :
    ⊢@{IProp GF} state_ctx σ -∗ IntOwn g n -∗ ⌜PhysicalInt σ g n⌝ := by
  unfold state_ctx heap_state_ctx IntOwn heap_mapsto loc_in_bounds
  iintro ⟨⟨%hinv, Hheap, Hmeta, _⟩, _⟩
    ⟨%bs, %hdecode, %halign, ⟨%id, %al, %hprov, %hstart, %hend, _, Hbound⟩, Hbytes⟩
  ihave %hm := alloc_meta_lookup $$ Hmeta Hbound
  obtain ⟨al', hal', hrange, _⟩ := hm
  ihave %hb : ⌜∀ (i : Nat) b, bs[i]? = some b →
      σ.st_heap.hs_heap !! (g.2 + (i : Int)) = some (HeapCell id (RSt 0) b)⌝ $$ [Hheap Hbytes]
  · iintro %i %b %hi
    ihave Hbyte := BigSepL.bigSepL_lookup hi $$ Hbytes
    unfold heap_mapsto_mbyte
    icases Hbyte with ⟨%id', %hp, Hbyte⟩
    have heq : id' = id := by
      have hp' : g.1 = ProvAlloc (some id') := hp
      rw [hprov] at hp'
      cases hp'
      rfl
    subst id'
    ihave %hbyte := heap_mapsto_mbyte_lookup_1 $$ Hheap Hbyte
    ipureintro
    exact hbyte
  ipureintro
  have hlen := val_to_Z_length bs i32 n hdecode
  have hpos : 0 < bs.length := by rw [hlen]; decide
  have hzero : bs[0]? = some bs[0] := List.getElem?_eq_some_iff.mpr ⟨hpos, rfl⟩
  obtain ⟨live, hlive, ha⟩ := hinv.2.1 _ _ (hb 0 _ hzero)
  have heq : live = al' := Option.some.inj (hlive.symm.trans hal')
  subst live
  refine ⟨id, al', bs, hprov, hal', ha, hinv.2.2.1 id al' hal', ?_, ?_, halign, hlen, hdecode, hb⟩
  · simpa only [hrange.1] using hstart
  · simpa only [al_end, hrange.1, hrange.2, hlen] using hend

theorem snapshot_readout (σ : state) (S : Snapshot) :
    ⊢@{IProp GF} state_ctx σ -∗ SnapshotOwn S -∗ ⌜SnapshotHolds S σ⌝ := by
  unfold state_ctx heap_state_ctx SnapshotOwn
  iintro ⟨⟨_, Hheap, Hmeta, Halive⟩, Hfn⟩ ⟨Hbytes, Halloc, Hfuncs⟩
  ihave %hb : ⌜∀ (a : addr) (id : alloc_id) (b : mbyte), S.bytes !! a = some (id, b) →
      σ.st_heap.hs_heap !! a = some (HeapCell id (RSt 0) b)⌝ $$ [Hheap Hbytes]
  · iintro %a %id %b %ha
    ihave Hbyte := BigSepM.bigSepM_lookup ha $$ Hbytes
    iapply heap_mapsto_mbyte_lookup_1 $$ Hheap Hbyte
  ihave %hal : ⌜∀ (id : alloc_id) (al : allocation), S.allocs !! id = some al → σ.st_heap.hs_allocs !! id = some al⌝
      $$ [Hmeta Halive Halloc]
  · iintro %id %al %ha
    ihave ⟨Hm, Ha⟩ := BigSepM.bigSepM_lookup ha $$ Halloc
    ihave %hm := alloc_meta_lookup $$ Hmeta Hm
    ihave %ha' := alloc_alive_lookup $$ Halive Ha
    ipureintro
    obtain ⟨am, hm, hrange, hkind⟩ := hm
    obtain ⟨aa, haa, halive⟩ := ha'
    have heq : aa = am := Option.some.inj (haa.symm.trans hm)
    subst aa
    have heq : am = al := by
      cases am; cases al
      simp only [alloc_same_range] at hrange
      cases hrange.1; cases hrange.2; cases hkind; cases halive
      rfl
    simpa only [heq] using hm
  ihave %hf : ⌜∀ (a : addr) (fn : function), S.funcs !! a = some fn → σ.st_fntbl !! a = some fn⌝ $$ [Hfn Hfuncs]
  · iintro %a %fn %ha
    ihave Hentry := BigSepM.bigSepM_lookup ha $$ Hfuncs
    ihave %ht := fntbl_entry_lookup $$ Hfn Hentry
    ipureintro
    obtain ⟨a', heq, ht⟩ := ht
    have heq' : a = a' := congrArg Prod.snd heq
    simpa only [heq'] using ht
  ipureintro
  exact ⟨hb, hal, hf⟩

/-- Both observations share the same authoritative physical state. -/
theorem scalar_readout (σ : state) (g : loc) (n : Int) (S : Snapshot) :
    ⊢@{IProp GF} state_ctx σ -∗ IntOwn g n -∗ SnapshotOwn S -∗
      ⌜PhysicalInt σ g n ∧ SnapshotHolds S σ⌝ := by
  iintro Hstate Hint Hsnap
  iapply pure_and.mp
  isplit
  · iapply int_readout $$ Hstate Hint
  · iapply snapshot_readout $$ Hstate Hsnap

end RefinedC.Iris
