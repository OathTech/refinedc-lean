import RefinedC.Iris.ByteHeap

/-! New interface helpers for the scalar initializer. The map counterparts remain
the port's. The extraction factors the candidate's big_sepM_impl_strong; it
does not assume the resources it extracts or discard the unselected remainder.
-/

namespace RefinedC.Iris
open RefinedC.Caesium _root_.Iris Iris.BI Iris.ProofMode Iris.Std

theorem map_seqZ_lookup_iff {V : Type} (start a : Int) (bs : List V) (b : V) :
    PartialMap.get? (FiniteMap.map_seqZ (M := gmap Int) start bs) a = some b ↔
      ∃ i : Nat, bs[i]? = some b ∧ a = start + (i : Int) := by
  rw [← LawfulFiniteMap.toList_get, LawfulFiniteMap.toList_map_seqZ.mem_iff, List.mem_mapIdx]
  constructor
  · rintro ⟨i, hi, heq⟩
    have hp := Prod.mk.inj heq
    exact ⟨i, List.getElem?_eq_some_iff.mpr ⟨hi, hp.2⟩, hp.1.symm⟩
  · rintro ⟨i, hb, ha⟩
    obtain ⟨hi, hb⟩ := List.getElem?_eq_some_iff.mp hb
    exact ⟨i, hi, Prod.ext ha.symm hb⟩

theorem extract_map {GF : BundledGFunctors} {K V W : Type}
    [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K] [DecidableEq K]
    (m : gmap K V) (s : gmap K W) (Φ : K → V → IProp GF) (Ψ : K → W → IProp GF)
    (h : ∀ k w, PartialMap.get? s k = some w →
      ∃ v, PartialMap.get? m k = some v ∧ (Φ k v ⊢ Ψ k w)) :
    ([∗map] k ↦ v ∈ m, Φ k v) ⊢
      ([∗map] k ↦ w ∈ s, Ψ k w) ∗
      [∗map] k ↦ v ∈ PartialMap.filter (fun k _ => (PartialMap.get? s k).isNone) m, Φ k v := by
  iintro H
  iapply BigSepM.bigSepM_impl_strong
  isplitl [H]
  · iexact H
  · iintro !> %k %w H %hs
    obtain ⟨v, hv, hent⟩ := h k w hs
    rw [hv]
    simp only [Option.elim_some]
    iapply hent $$ H

end RefinedC.Iris
