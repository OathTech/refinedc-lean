import RefinedC.Iris.HeapFacts
import RefinedC.Iris.ByteUpdate

/-!
FOLLOWED: RefinedC 2e89846b, caesium/ghost_state.v:547–596, 646–657,
864–892 (BSD). Physical maps use the port's operations, with lookup bridges
where iris-lean's PartialMap uses alteration instead of insertion/erasure.
-/

namespace RefinedC.Iris
open scoped RefinedC.Iris
open RefinedC.Caesium _root_.Iris Iris.Algebra Iris.CMRA Iris.BI Iris.ProofMode Iris.Std

private theorem heap_alloc_cons (a : addr) (b : mbyte) (v : val) (aid : alloc_id) (h : heap) :
    RefinedC.Caesium.heap_alloc a (b :: v) aid h =
      PartialMap.insert (RefinedC.Caesium.heap_alloc (a + 1) v aid h) a (HeapCell aid (RSt 0) b) := rfl

theorem to_heapUR_delete (h : heap) (a : addr) :
    to_heapUR (RefinedC.Caesium.delete a h) = PartialMap.delete (to_heapUR h) a := by
  apply Std.ExtTreeMap.ext_getElem?
  intro k
  change PartialMap.get? (to_heapUR (RefinedC.Caesium.delete a h)) k =
    PartialMap.get? (PartialMap.delete (to_heapUR h) a) k
  rw [to_heapUR, LawfulPartialMap.get?_map, LawfulPartialMap.get?_delete]
  change Option.map to_heap_cellR ((h.erase a)[k]?) = _
  simp only [Std.ExtTreeMap.getElem?_erase, Std.LawfulEqCmp.compare_eq_iff_eq]
  by_cases ha : a = k
  · subst k; simp
  · simp only [ha, ↓reduceIte, to_heapUR, LawfulPartialMap.get?_map]
    rfl

variable {GF : BundledGFunctors} [HeapG GF]

private theorem heap_alloc_byte (h : heap) (l : loc) (aid : alloc_id) (b : mbyte)
    (hfresh : h !! l.2 = none) :
    ⊢@{IProp GF} heap_ctx h ==∗
      heap_ctx (PartialMap.insert h l.2 (HeapCell aid (RSt 0) b)) ∗
      heap_mapsto_mbyte_st (RSt 0) l aid 1 b := by
  have hn : PartialMap.get? (to_heapUR h) l.2 = none := by
    rw [to_heapUR, LawfulPartialMap.get?_map]
    change Option.map to_heap_cellR (h !! l.2) = none
    rw [hfresh]; rfl
  have hv : ✓ to_heap_cellR (HeapCell aid (RSt 0) b) :=
    ⟨⟨Qp.valid_one, trivial⟩, Agree.toAgree_valid⟩
  have hu := Auth.auth_update_alloc (Heap.alloc_singleton_local_update hn hv)
  dsimp only [to_heap_cellR] at hu
  unfold heap_ctx heap_mapsto_mbyte_st byte_ctx byte_mapsto_st
  rw [to_heapUR_insert]
  dsimp only [to_heap_cellR]
  iintro H
  imod iOwn_update (E := ByteHeapG.heapElem) hu $$ H with H
  imodintro
  iapply iOwn_op.mp $$ H

theorem heap_alloc_st (l : loc) (h : heap) (v : val) (aid : alloc_id)
    (hp : l.1 = ProvAlloc (some aid)) (hf : heap_range_free h l.2 v.length) :
    ⊢@{IProp GF} heap_ctx h ==∗ heap_ctx (RefinedC.Caesium.heap_alloc l.2 v aid h) ∗
      [∗list] i ↦ b ∈ v, heap_mapsto_mbyte_st (RSt 0) (l +ₗ (i : Int)) aid 1 b := by
  induction v generalizing l with
  | nil =>
    simp only [RefinedC.Caesium.heap_alloc, heap_update, BigSepL.bigSepL_nil.to_eq]
    iintro H; imodintro; iframe H
  | cons b v ih =>
    have ht : heap_range_free h (l +ₗ 1).2 v.length := by
      intro a ha
      apply hf a
      dsimp [shift_loc] at ha
      simp only [List.length_cons]
      constructor <;> omega_loc
    have hn : (RefinedC.Caesium.heap_alloc (l +ₗ 1).2 v aid h) !! l.2 = none := by
      unfold RefinedC.Caesium.heap_alloc
      rw [heap_update_lookup_not_in_range]
      · apply hf l.2; simp only [List.length_cons]; constructor <;> omega_loc
      · left; dsimp [shift_loc]; omega_loc
    iintro H
    imod ih (l +ₗ 1) hp ht $$ H with ⟨H, Hv⟩
    imod heap_alloc_byte _ l aid b hn $$ H with ⟨H, Hb⟩
    imodintro
    rw [heap_alloc_cons, BigSepL.bigSepL_cons.to_eq]
    simp only [Int.natCast_zero, shift_loc_0, Int.natCast_add, Int.natCast_one,
      shift_loc_assoc, Int.add_comm (1 : Int)]
    dsimp only [shift_loc]
    iframe H Hb Hv

theorem heap_alloc (l : loc) (h : heap) (v : val) (id : alloc_id) (al : allocation)
    (hp : l.1 = ProvAlloc (some id)) (hf : heap_range_free h l.2 v.length)
    (hs : al.al_start = l.2) (hn : al.al_len = v.length) (hr : allocation_in_range al) :
    ⊢@{IProp GF} alloc_meta id al -∗ alloc_alive id (.own 1) true -∗ heap_ctx h ==∗
      heap_ctx (RefinedC.Caesium.heap_alloc l.2 v id h) ∗ heap_mapsto l 1 v ∗ freeable l v.length al.al_kind := by
  iintro #Hmeta Halive Hctx
  imod heap_alloc_st l h v id hp hf $$ Hctx with ⟨Hctx, Hbytes⟩
  imodintro
  iframe Hctx
  isplitl [Hbytes]
  · unfold heap_mapsto
    isplit
    · iapply alloc_meta_to_loc_in_bounds l id v.length al hp ?_ hr $$ Hmeta
      dsimp only [al_end]
      rw [hs, hn]
      exact ⟨Int.le_refl _, Int.le_refl _⟩
    · iapply BigSepL.bigSepL_impl $$ Hbytes
      iintro !> %i %b %_ H
      unfold heap_mapsto_mbyte
      iexists id; iframe H
      ipureintro; exact hp
  · unfold freeable
    iexists id
    iframe Halive %hp
    iapply alloc_meta_mono id al ⟨l.2, v.length, true, al.al_kind⟩ ⟨hs, hn⟩ rfl $$ Hmeta

theorem heap_mapsto_lookup_1 (flk : lock_state → Prop) (l : loc) (h : heap) (v : val)
    (hlk : flk (RSt 0)) :
    ⊢@{IProp GF} heap_ctx h -∗ heap_mapsto l 1 v -∗ ⌜heap_lookup_loc l v flk h⌝ := by
  induction v generalizing l with
  | nil => iintro _ _; ipureintro; trivial
  | cons b v ih =>
    rw [(heap_mapsto_cons_mbyte l b v 1).to_eq]
    unfold heap_mapsto_mbyte
    iintro Hctx ⟨⟨%id, %hp, Hb⟩, _, Hv⟩
    ihave %hb := heap_mapsto_mbyte_lookup_1 $$ Hctx Hb
    ihave %ht := ih (l +ₗ 1) $$ Hctx Hv
    ipureintro
    exact ⟨⟨id, RSt 0, hb, hp, hlk⟩, ht⟩

theorem heap_alloc_new_block_upd (σ1 σ2 : heap_state) (l : loc) (v : val) (kind : alloc_kind)
    (ha : alloc_new_block σ1 kind l v σ2) :
    ⊢@{IProp GF} heap_state_ctx σ1 ==∗
      heap_state_ctx σ2 ∗ heap_mapsto l 1 v ∗ freeable l v.length kind := by
  cases ha with
  | AllocNewBlock l id kind v hp hn hr hf =>
    have hstep := AllocNewBlock σ1 l id kind v hp hn hr hf
    unfold heap_state_ctx
    iintro ⟨%hinv, Hheap, Hmeta, Halive⟩
    imod alloc_meta_alloc σ1.hs_allocs id ⟨l.2, v.length, true, kind⟩ hn $$ Hmeta with ⟨Hmeta, #Hm⟩
    imod alloc_alive_alloc σ1.hs_allocs id ⟨l.2, v.length, true, kind⟩ hn $$ Halive with ⟨Halive, Ha⟩
    imod heap_alloc l σ1.hs_heap v id ⟨l.2, v.length, true, kind⟩ hp hf rfl rfl hr $$ Hm Ha Hheap with ⟨Hheap, Hl, Hf⟩
    imodintro
    dsimp only
    iframe Hheap Hmeta Halive Hl Hf
    ipureintro
    exact alloc_new_block_invariant _ _ _ _ _ hstep hinv

theorem heap_alloc_new_blocks_upd (σ1 σ2 : heap_state) (ls : List loc) (vs : List val)
    (kind : alloc_kind) (ha : alloc_new_blocks σ1 kind ls vs σ2) :
    ⊢@{IProp GF} heap_state_ctx σ1 ==∗ heap_state_ctx σ2 ∗
      [∗list] l;v ∈ ls;vs, heap_mapsto l 1 v ∗ freeable l v.length kind := by
  induction ha with
  | AllocNewBlock_nil σ kind =>
    rw [BigSepL2.bigSepL2_nil.to_eq]
    iintro H; imodintro; iframe H
  | AllocNewBlock_cons σ σ' σ'' l v ls kind vs hstep hsteps ih =>
    rw [BigSepL2.bigSepL2_cons.to_eq]
    iintro H
    imod heap_alloc_new_block_upd _ _ _ _ _ hstep $$ H with ⟨H, Hl, Hf⟩
    imod ih $$ H with ⟨H, Hls⟩
    imodintro; iframe H Hl Hf Hls

end RefinedC.Iris
