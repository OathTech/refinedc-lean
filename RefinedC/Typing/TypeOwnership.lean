import RefinedC.Typing.TypeBase
import RefinedC.Iris.AliveFacts

/-!
FOLLOWED: RefinedC 2e89846b, typing/type.v:162–241 (BSD).
Shared access opens and closes each byte invariant, then chooses a common positive fraction using the candidate rational arithmetic and fractional law. No dependency patch is used.
-/

namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode
variable {GF : BundledGFunctors} [TypeG GF]

theorem heap_mapsto_own_state_nil (l : loc) (β : OwnState) :
    heap_mapsto_own_state (GF := GF) l β [] ⊣⊢ loc_in_bounds l 0 := by
  cases β with
  | Own => exact heap_mapsto_nil l 1
  | Shr =>
    dsimp only [heap_mapsto_own_state]
    rw [BigSepL.bigSepL_nil.to_eq]
    exact sep_emp

theorem heap_mapsto_own_state_from_mt (l : loc) (v : val) (E : CoPset) (β : OwnState)
    (q : Qp) (hβ : β = .Own → q = 1) :
    heap_mapsto (GF := GF) l q v ⊢ |={E}=> heap_mapsto_own_state l β v := by
  cases β with
  | Own => rw [hβ rfl]; dsimp only [heap_mapsto_own_state]; iintro H; imodintro; iexact H
  | Shr =>
    dsimp only [heap_mapsto_own_state]
    rw [show heap_mapsto (GF := GF) l q v = iprop(loc_in_bounds l v.length ∗
      [∗list] i ↦ b ∈ v, heap_mapsto_mbyte (l +ₗ (i : Int)) q b) from rfl]
    iintro ⟨#Hbounds, Hbytes⟩
    ihave Hinv : (|={E}=> [∗list] i ↦ b ∈ v,
        inv mtN (iprop(∃ q, heap_mapsto (l +ₗ (i : Int)) q [b]))) $$ [Hbytes]
    · iapply BigSepL2.bigSepL_fupd
      iapply BigSepL.bigSepL_impl $$ Hbytes
      iintro !> %i %b %hi Hb
      iapply inv_alloc
      iintro !>
      iexists q
      unfold heap_mapsto
      isplit
      · iapply loc_in_bounds_byte l v.length i (List.getElem?_eq_some_iff.mp hi).1 $$ Hbounds
      · rw [BigSepL.bigSepL_singleton.to_eq]
        simp only [Int.natCast_zero, shift_loc_0]
        iexact Hb
    imod Hinv with Hinv
    imodintro
    iframe Hinv Hbounds

private theorem fraction_common (q1 q2 : Qp) : ∃ q r1 r2 : Qp, q1 = q + r1 ∧ q2 = q + r2 := by
  have hp1 := q1.property
  have hp2 := q2.property
  by_cases h : q1.val ≤ q2.val
  · have h1 : q1.half < q1 := by simp only [Qp.lt_iff, Qp.val_half]; grind
    have h2 : q1.half < q2 := by simp only [Qp.lt_iff, Qp.val_half]; grind
    obtain ⟨r1, hr1⟩ := Qp.lt_iff_exists_add.mp h1
    obtain ⟨r2, hr2⟩ := Qp.lt_iff_exists_add.mp h2
    exact ⟨q1.half, r1, r2, hr1.symm, hr2.symm⟩
  · have h1 : q2.half < q1 := by simp only [Qp.lt_iff, Qp.val_half]; grind
    have h2 : q2.half < q2 := by simp only [Qp.lt_iff, Qp.val_half]; grind
    obtain ⟨r1, hr1⟩ := Qp.lt_iff_exists_add.mp h1
    obtain ⟨r2, hr2⟩ := Qp.lt_iff_exists_add.mp h2
    exact ⟨q2.half, r1, r2, hr1.symm, hr2.symm⟩

private theorem shared_to_mt (v : val) (l : loc) (E : CoPset) (hE : ↑mtN ⊆ E) :
    heap_mapsto_own_state (GF := GF) l .Shr v ⊢ |={E}=> ∃ q, heap_mapsto l q v := by
  induction v generalizing l with
  | nil =>
    rw [(heap_mapsto_own_state_nil l .Shr).to_eq]
    iintro H
    imodintro; iexists (1 : Qp)
    rw [(heap_mapsto_nil l 1).to_eq]
    iexact H
  | cons b v ih =>
    dsimp only [heap_mapsto_own_state]
    rw [BigSepL.bigSepL_cons.to_eq]
    simp only [List.length_cons, Int.natCast_zero, shift_loc_0, Int.natCast_add,
      Int.natCast_one]
    iintro ⟨#Hb, #Hhead, #Htail⟩
    imod inv_acc_timeless hE $$ Hhead with ⟨⟨%q1, H1⟩, Hclose⟩
    have hspl := Qp.half_add_half q1 ▸
      Fractional.fractional (Φ := fun q => heap_mapsto (GF := GF) l q [b]) q1.half q1.half
    ihave ⟨H1, H2⟩ := hspl.mp $$ H1
    imod Hclose $$ [H1] with -
    · iexists q1.half; iexact H1
    imod ih (l +ₗ 1) $$ [Htail] with ⟨%q2, Hrest⟩
    · dsimp only [heap_mapsto_own_state]
      simp only [shift_loc_assoc, Int.add_comm (1 : Int)]
      iframe Htail
      have hs : v.length + 1 = 1 + v.length := Nat.add_comm _ _
      isimp only [hs, ← (loc_in_bounds_split l 1 v.length).to_eq] at Hb
      icases Hb with ⟨_, Hb⟩; iexact Hb
    obtain ⟨q, r1, r2, h1, h2⟩ := fraction_common q1.half q2
    isimp only [h1] at H2
    isimp only [h2] at Hrest
    ihave ⟨H2, _⟩ := (Fractional.fractional (Φ := fun q => heap_mapsto (GF := GF) l q [b]) q r1).mp $$ H2
    ihave ⟨Hrest, _⟩ := (Fractional.fractional (Φ := fun q => heap_mapsto (GF := GF) (l +ₗ 1) q v) q r2).mp $$ Hrest
    imodintro; iexists q
    rw [(heap_mapsto_cons l b v q).to_eq]
    iframe H2 Hrest

theorem heap_mapsto_own_state_to_mt (l : loc) (v : val) (E : CoPset) (β : OwnState)
    (hE : ↑mtN ⊆ E) :
    heap_mapsto_own_state (GF := GF) l β v ⊢ |={E}=>
      ∃ q, ⌜β = .Own → q = 1⌝ ∗ heap_mapsto l q v := by
  cases β with
  | Own => dsimp only [heap_mapsto_own_state]; iintro H; imodintro; iexists (1 : Qp); iframe H; exact pure_intro (fun _ => rfl)
  | Shr =>
    iintro H
    imod shared_to_mt v l E hE $$ H with ⟨%q, H⟩
    imodintro; iexists q; iframe H
    ipureintro; intro h; cases h

theorem heap_mapsto_own_state_alloc (l : loc) (β : OwnState) (v : val) (hv : v.length ≠ 0) :
    heap_mapsto_own_state (GF := GF) l β v ⊢ alloc_alive_loc l := by
  iintro H
  iapply heap_mapsto_alive_strong l
  imod heap_mapsto_own_state_to_mt l v ⊤ β CoPset.subseteq_top $$ H with ⟨%q, _, H⟩
  iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
  iintro _
  iexists q, v
  iframe H %hv

theorem heap_mapsto_own_state_exist_share (l : loc) (ly : layout) (E : CoPset) :
    heap_mapsto_own_state_layout (GF := GF) l .Own ly ⊢ |={E}=>
      heap_mapsto_own_state_layout l .Shr ly := by
  unfold heap_mapsto_own_state_layout
  iintro ⟨%v, Hv, Hly, H⟩
  imod heap_mapsto_own_state_share l v E $$ H with H
  imodintro; iexists v; iframe Hv Hly H

theorem heap_mapsto_own_state_app (l : loc) (v1 v2 : val) (β : OwnState) :
    heap_mapsto_own_state (GF := GF) l β (v1 ++ v2) ⊣⊢
      heap_mapsto_own_state l β v1 ∗ heap_mapsto_own_state (l +ₗ (v1.length : Int)) β v2 := by
  cases β with
  | Own => exact heap_mapsto_app l v1 v2 1
  | Shr =>
    dsimp only [heap_mapsto_own_state]
    rw [BigSepL.bigSepL_append.to_eq]
    simp only [List.length_append, Int.natCast_add, shift_loc_assoc, Int.add_comm (v1.length : Int)]
    rw [← (loc_in_bounds_split l v1.length v2.length).to_eq]
    constructor
    · iintro ⟨⟨#H1, #H2⟩, #Hv1, #Hv2⟩; iframe H1 H2 Hv1 Hv2
    · iintro ⟨⟨#H1, #Hv1⟩, #H2, #Hv2⟩; iframe H1 H2 Hv1 Hv2

theorem heap_mapsto_own_state_layout_alt (l : loc) (β : OwnState) (ly : layout) :
    heap_mapsto_own_state_layout (GF := GF) l β ly ⊣⊢
      ⌜has_layout_loc l ly⌝ ∗ ∃ v, ⌜has_layout_val v ly⌝ ∗ heap_mapsto_own_state l β v := by
  unfold heap_mapsto_own_state_layout
  constructor
  · iintro ⟨%v, Hv, Hl, H⟩; iframe Hl; iexists v; iframe Hv H
  · iintro ⟨Hl, %v, Hv, H⟩; iexists v; iframe Hv Hl H

end RefinedC.Typing
