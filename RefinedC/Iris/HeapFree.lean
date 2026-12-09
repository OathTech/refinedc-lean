import RefinedC.Iris.HeapAlloc

/-!
FOLLOWED: RefinedC 2e89846b, caesium/ghost_state.v:765–805, 894–926 (BSD).
Full ownership permits deletion of the byte fragments. Block freeing also
consumes liveness and retains the persistent allocation metadata.
-/

namespace RefinedC.Iris
open scoped RefinedC.Iris
open RefinedC.Caesium _root_.Iris Iris.Algebra Iris.CMRA Iris.BI Iris.ProofMode Iris.Std

variable {GF : BundledGFunctors} [HeapG GF]

private theorem heap_free_byte (h : heap) (l : loc) (aid : alloc_id) (b : mbyte) :
    ⊢@{IProp GF} heap_ctx h -∗ heap_mapsto_mbyte_st (RSt 0) l aid 1 b ==∗
      heap_ctx (RefinedC.Caesium.delete l.2 h) := by
  have hv : ORA.Exclusive (to_heap_cellR (HeapCell aid (RSt 0) b)) := by
    dsimp only [to_heap_cellR]; infer_instance
  letI := hv
  have hu := Auth.auth_update_dealloc
    (Heap.delete_singleton_local_update (m := to_heapUR h) (i := l.2)
      (to_heap_cellR (HeapCell aid (RSt 0) b)))
  dsimp only [to_heap_cellR] at hu
  unfold heap_ctx heap_mapsto_mbyte_st byte_ctx byte_mapsto_st
  rw [to_heapUR_delete]
  iintro Hh Hb
  imod iOwn_update_op (E := ByteHeapG.heapElem) hu $$ [$Hh $Hb] with H
  imodintro; iexact H

theorem heap_free_free_st (l : loc) (h : heap) (v : val) (aid : alloc_id)
    (hp : l.1 = ProvAlloc (some aid)) :
    heap_ctx (GF := GF) h ∗
      ([∗list] i ↦ b ∈ v, heap_mapsto_mbyte_st (RSt 0) (l +ₗ (i : Int)) aid 1 b) ⊢
      |==> heap_ctx (heap_free l.2 v.length h) := by
  induction v generalizing l h with
  | nil =>
    simp only [List.length_nil, heap_free, BigSepL.bigSepL_nil.to_eq]
    iintro ⟨H, _⟩; imodintro; iexact H
  | cons b v ih =>
    rw [BigSepL.bigSepL_cons.to_eq]
    simp only [Int.natCast_zero, shift_loc_0, Int.natCast_add, Int.natCast_one,
      List.length_cons, heap_free]
    rw [heap_free_delete]
    iintro ⟨Hh, Hb, Hbs⟩
    imod heap_free_byte h l aid b $$ Hh Hb with Hh
    have ih' := ih (l +ₗ 1) (RefinedC.Caesium.delete l.2 h) hp
    dsimp only [shift_loc, Z.succ] at ih' ⊢
    iapply ih'
    simp only [Int.add_assoc, Int.add_comm (1 : Int)]
    iframe Hh Hbs

theorem heap_free_free (l : loc) (v : val) (h : heap) :
    ⊢@{IProp GF} heap_ctx h -∗ heap_mapsto l 1 v ==∗ heap_ctx (heap_free l.2 v.length h) := by
  iintro Hh Hl
  ihave %hp := heap_mapsto_has_alloc_id $$ Hl
  obtain ⟨aid, hp⟩ := hp
  iapply heap_free_free_st l h v aid hp
  iframe Hh
  unfold heap_mapsto
  icases Hl with ⟨_, Hbs⟩
  iapply BigSepL.bigSepL_impl $$ Hbs
  iintro !> %i %b %_ H
  unfold heap_mapsto_mbyte
  icases H with ⟨%id, %hp', Hb⟩
  have hi : id = aid := by
    dsimp [shift_loc] at hp'
    rw [hp] at hp'
    exact (Option.some.inj (prov.ProvAlloc.inj hp')).symm
  subst id
  iexact Hb

theorem heap_free_block_upd (σ1 : heap_state) (l : loc) (ly : layout) (kind : alloc_kind) :
    ⊢@{IProp GF} heap_mapsto_layout l 1 ly -∗ freeable l ly.ly_size kind -∗
      heap_state_ctx σ1 ==∗ ∃ σ2, ⌜free_block σ1 kind l ly σ2⌝ ∗ heap_state_ctx σ2 := by
  unfold heap_mapsto_layout freeable heap_state_ctx
  iintro ⟨%v, %hv, _, Hl⟩ ⟨%aid, %hp, #Hm, Ha⟩ ⟨%hinv, Hheap, Hmeta, Halive⟩
  ihave %hlive := alloc_alive_lookup $$ Halive Ha
  ihave %hmeta := alloc_meta_lookup $$ Hmeta Hm
  obtain ⟨al, hal, halive⟩ := hlive
  obtain ⟨al', hal', hrange, hkind⟩ := hmeta
  rw [hal] at hal'
  cases hal'
  have heq : al = Allocation l.2 ly.ly_size true kind := by
    cases al
    simp_all [alloc_same_range]
  subst al
  ihave %hh := heap_mapsto_lookup_1 (fun st => st = RSt 0) l σ1.hs_heap v rfl $$ Hheap Hl
  have hfree := FreeBlock σ1 l aid ly kind v hp hal hv hh
  imod heap_free_free l v σ1.hs_heap $$ Hheap Hl with Hheap
  imod alloc_alive_kill σ1.hs_allocs aid (Allocation l.2 ly.ly_size true kind) true $$ Halive Ha with ⟨Halive, _⟩
  have hm := alloc_meta_ctx_killed (GF := GF) σ1.hs_allocs aid (Allocation l.2 ly.ly_size true kind) hal
  rw [hm]
  imodintro
  iexists ⟨heap_free l.2 ly.ly_size σ1.hs_heap,
    <[aid := Allocation l.2 ly.ly_size false kind]> σ1.hs_allocs⟩
  iframe %hfree
  rw [hv]
  dsimp only [killed]
  iframe Hheap Hmeta Halive
  ipureintro
  exact free_block_invariant _ _ _ _ _ hfree hinv

theorem heap_free_blocks_upd (ls : List (loc × layout)) (σ1 : heap_state) (kind : alloc_kind) :
    ⊢@{IProp GF} ([∗list] p ∈ ls, heap_mapsto_layout p.1 1 p.2 ∗ freeable p.1 p.2.ly_size kind) -∗
      heap_state_ctx σ1 ==∗ ∃ σ2, ⌜free_blocks σ1 kind ls σ2⌝ ∗ heap_state_ctx σ2 := by
  induction ls generalizing σ1 with
  | nil =>
    iintro _ H
    imodintro; iexists σ1; iframe H
    ipureintro; exact FreeBlocks_nil σ1 kind
  | cons p ls ih =>
    rw [BigSepL.bigSepL_cons.to_eq]
    iintro ⟨⟨Hl, Hf⟩, Hls⟩ H
    imod heap_free_block_upd σ1 p.1 p.2 kind $$ Hl Hf H with ⟨%σ2, %hfree, H⟩
    imod ih σ2 $$ Hls H with ⟨%σ3, %hfrees, H⟩
    imodintro; iexists σ3; iframe H
    ipureintro
    exact FreeBlocks_cons σ1 σ2 σ3 p.1 p.2 kind ls hfree hfrees

end RefinedC.Iris
