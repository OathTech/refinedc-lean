import RefinedC.Iris.Type
import RefinedC.Caesium.LeanSupport.LithiumInstances

/-!
FOLLOWED: RefinedC 2e89846b, caesium/ghost_state.v:358–371,
typing/type.v:188–215 (BSD). Only the Own-to-Shr direction is needed to
construct the genuine integer type record. No shared physical readout is claimed.
-/

namespace RefinedC.Iris
open RefinedC.Caesium _root_.Iris Iris.BI Iris.ProofMode
variable {GF : BundledGFunctors} [TypeG GF]

@[li_instance] instance (priority := 1001 - 0) heap_mapsto_own_state_shr_persistent (l : loc) (v : val) :
    Persistent (heap_mapsto_own_state (GF := GF) l .Shr v) := by
  unfold heap_mapsto_own_state; infer_instance

theorem loc_in_bounds_byte (l : loc) (n i : Nat) (hi : i < n) :
    loc_in_bounds (GF := GF) l n ⊢ loc_in_bounds (l +ₗ (i : Int)) 1 := by
  unfold loc_in_bounds
  iintro ⟨%id, %al, %hp, %hs, %he, %hr, Hmeta⟩
  iexists id, al
  have hp' : (l +ₗ (i : Int)).1 = ProvAlloc (some id) := hp
  have hs' : al.al_start ≤ (l +ₗ (i : Int)).2 := by dsimp [shift_loc]; omega_loc
  have he' : (l +ₗ (i : Int)).2 + (1 : Nat) ≤ al_end al := by dsimp [shift_loc]; omega_loc
  iframe Hmeta %hp' %hs' %he' %hr

theorem heap_mapsto_own_state_share (l : loc) (v : val) (E : CoPset) :
    heap_mapsto_own_state (GF := GF) l .Own v ⊢ |={E}=> heap_mapsto_own_state l .Shr v := by
  dsimp only [heap_mapsto_own_state]
  rw [show heap_mapsto (GF := GF) l 1 v = iprop(loc_in_bounds l v.length ∗
      [∗list] i ↦ b ∈ v, heap_mapsto_mbyte (l +ₗ (i : Int)) 1 b) from rfl]
  iintro ⟨#Hbounds, Hbytes⟩
  ihave Hinv : (|={E}=> [∗list] i ↦ b ∈ v,
      inv mtN (iprop(∃ q, heap_mapsto (l +ₗ (i : Int)) q [b]))) $$ [Hbytes]
  · iapply BigSepL2.bigSepL_fupd
    iapply BigSepL.bigSepL_impl $$ Hbytes
    iintro !> %i %b %hi Hb
    iapply inv_alloc
    iintro !>
    iexists (1 : Qp)
    unfold heap_mapsto
    isplit
    · iapply loc_in_bounds_byte l v.length i (List.getElem?_eq_some_iff.mp hi).1 $$ Hbounds
    · rw [BigSepL.bigSepL_singleton.to_eq]
      simp only [Int.natCast_zero, shift_loc_0]
      iexact Hb
  imod Hinv with Hinv
  imodintro
  iframe Hinv Hbounds

end RefinedC.Iris
