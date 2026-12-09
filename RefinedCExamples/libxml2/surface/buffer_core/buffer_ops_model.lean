import RefinedCExamples.libxml2.surface.buffer_core.buffer_model

/- Pure lemmas of the shrink proof, c6abac5d.
Project application code, BSD-3-Clause. -/
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing Iris
open RefinedCExamples.libxml2.surface.buffer_core.buffer_storage
open RefinedCExamples.libxml2.surface.buffer_core.buffer_model
namespace RefinedCExamples.libxml2.surface.buffer_core.buffer_ops_model

theorem bcShift_zero (s : bcView) : bcShift s 0 = s := by
  cases s with
  | BCView bs cap address err stat =>
    cases address <;> simp [bcShift, offset_loc_0]

theorem bcShift_used (s : bcView) (n : Int) (hn : 0 ≤ n ∧ n ≤ bcUsed s) :
    bcUsed (bcShift s n) = bcUsed s - n := by
  dsimp only [bcUsed, bcShift] at *
  rw [List.length_drop]
  omega

theorem bcSlice_drop (raw : List (Option Int)) (start used n : Int)
    (hs : 0 ≤ start) (hn : 0 ≤ n ∧ n ≤ used) :
    storageSlice raw (start + n) (used - n + 1) =
      (storageSlice raw start (used + 1)).drop n.toNat := by
  unfold storageSlice
  have hadd : (start + n).toNat = start.toNat + n.toNat := by omega
  rw [hadd, List.drop_take, List.drop_drop]
  congr 1
  omega

theorem bcShift_invariant (s : bcView) (m : Option loc) (raw : List (Option Int))
    (start flags n : Int) (hi : bcInvariant s m raw start flags)
    (hn : 0 ≤ n ∧ n ≤ bcUsed s) :
    bcInvariant (bcShift s n) m raw (start + n) flags := by
  cases m with
  | none =>
    have hb := hi.2.2.2.2.2.2.2.1
    have hzero : n = 0 := by
      dsimp only [bcUsed] at hn
      rw [hb] at hn
      simp only [List.length_nil, Int.natCast_zero] at hn
      omega
    subst n
    simpa only [bcShift_zero, Int.add_zero] using hi
  | some base =>
    rcases hi with ⟨hs, hu, hc, he, ht, hl, ha, hslice⟩
    unfold bcInvariant
    rw [bcShift_used s n hn]
    dsimp only [bcShift]
    refine ⟨by omega, ⟨by omega, by omega⟩, by omega, he, ht, by omega, ?_, ?_⟩
    · rw [ha]
      simp only [Option.map_some, offset_loc_offset_loc]
    · rw [bcSlice_drop raw start (bcUsed s) n hs hn, hslice, ← List.map_drop]
      rw [List.drop_append_of_le_length (by dsimp only [bcUsed] at hn; omega)]

theorem bcInvariant_bounds (s : bcView) (m : Option loc) (raw : List (Option Int))
    (start flags : Int) (h : bcInvariant s m raw start flags) :
    0 ≤ bcUsed s ∧ bcUsed s ≤ bc_capacity s := h.2.1

theorem bcInvariant_failed (s : bcView) (m : Option loc) (raw : List (Option Int))
    (start flags : Int) (h : bcInvariant s m raw start flags) :
    bc_failed s = decide (Z.land flags 3 ≠ 0) := by
  unfold bc_failed
  rw [h.2.2.2.1]

end RefinedCExamples.libxml2.surface.buffer_core.buffer_ops_model
