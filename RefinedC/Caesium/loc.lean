/-
RefinedC/Caesium/loc.lean — the transcription of RefinedC `theories/caesium/loc.v` (upstream at 2e89846b, BSD:
docs/licenses/RefinedC-BSD.txt); each item's status is recorded in
RefinedC/Caesium/CORRESPONDENCE.md.
-/
import RefinedC.Caesium.base
import RefinedC.Caesium.layout
set_option autoImplicit false

namespace RefinedC.Caesium

/-! * Representation of locations. -/

/-! ** Definitions. -/

/-- Physical address. -/
abbrev addr := Int

/-- Allocation identifier (unique to an allocation), see [heap.v]. -/
abbrev alloc_id := Int
def dummy_alloc_id : alloc_id := 0

/-- Proof tooling (not an item): `omega` after unfolding this file's `Int` abbreviations in every hypothesis and the goal
(`omega` recognises the type `Int` syntactically, not through `addr`/`alloc_id`). -/
scoped macro "omega_loc" : tactic => `(tactic| ((try dsimp only [addr, alloc_id] at *); omega))

/-- Provenances -/
inductive prov
  | ProvNull
  | ProvAlloc (aid : Option alloc_id)
  | ProvFnPtr
export prov (ProvNull ProvAlloc ProvFnPtr)
instance prov_inhabited : Inhabited prov := ⟨ProvNull⟩
deriving instance DecidableEq for prov
abbrev prov_eq_dec : DecidableEq prov := inferInstance

/-- Coq: `inj_countable'` through `(unit + option alloc_id) + unit` (stdpp's sum, option and unit instances) — iris-lean's
`Pos.Countable` has none of them at the pin, so the tag and the identifier go through its `List Int` instance
(`ProvNull ↦ [0]`, `ProvAlloc aid ↦ 1 :: aid` as a list, `ProvFnPtr ↦ [2]`), in `inj_countable`'s shape. The code is
unobservable, as for `layout_countable`. -/
instance prov_countable : Pos.Countable prov where
  encode p := Pos.Countable.encode (match p with
    | ProvNull => ([0] : List Int)
    | ProvAlloc aid => 1 :: aid.toList
    | ProvFnPtr => [2])
  decode p := (Pos.Countable.decode p : Option (List Int)) >>= fun
    | [0] => some ProvNull
    | [1] => some (ProvAlloc none)
    | [1, aid] => some (ProvAlloc (some aid))
    | [2] => some ProvFnPtr
    | _ => none
  decode_encode p := by
    cases p with
    | ProvAlloc aid => cases aid <;> (rw [Pos.Countable.decode_encode]; rfl)
    | _ => rw [Pos.Countable.decode_encode]; rfl

def prov_alloc_id (p : prov) : Option alloc_id :=
  if let ProvAlloc aid := p then aid else none

/-- Memory location. -/
abbrev loc : Type := prov × addr

def fn_loc (a : addr) : loc := (ProvFnPtr, a)
def NULL_loc : loc := (ProvNull, 0)

/-- Shifts location [l] by offset [z]. -/
def shift_loc (l : loc) (z : Int) : loc := (l.1, l.2 + z)
scoped infixl:65 " +ₗ " => shift_loc

/-- Shift a location by [z] times the size of [ly]. -/
def offset_loc (l : loc) (ly : layout) (z : Int) : loc := (l +ₗ (ly.ly_size : Int) * z)
scoped notation:65 l:65 " offset{" ly "}ₗ " z:66 => offset_loc l ly z

/-- Proposition stating that location [l] is aligned to [n] -/
def aligned_to (l : loc) (n : Nat) : Prop := if caesium_config.enforce_alignment then (n : Int) ∣ l.2 else True

/-- Proposition stating that location [l] has the right alignment for layout [ly]. -/
def has_layout_loc (l : loc) (ly : layout) : Prop := aligned_to l (ly_align ly)

/-- Proof tooling (not an item): under the alignment-enforcing configuration, `aligned_to` is divisibility. The premise
is upstream's own class for proofs that need that configuration, `CaesiumConfigEnforceAlignment` (config.v:22), whose
instance exists exactly when the selected configuration enforces alignment (the guarded registration in
`config/config.lean`); the port's own alignment lemmas below are configuration-generic, as upstream's (`case_match`),
and do not use this lemma, which serves the consumers' concrete alignment goals. -/
theorem aligned_to_iff [CaesiumConfigEnforceAlignment] (l : loc) (n : Nat) : aligned_to l n ↔ (n : Int) ∣ l.2 := by
  unfold aligned_to
  rw [CaesiumConfigEnforceAlignment.caesium_config_enforce_alignment]
  exact Iff.rfl
/-- Proof tooling (not an item): `has_layout_loc` under the alignment-enforcing configuration. -/
theorem has_layout_loc_iff [CaesiumConfigEnforceAlignment] (l : loc) (ly : layout) :
    has_layout_loc l ly ↔ (ly_align ly : Int) ∣ l.2 :=
  aligned_to_iff l (ly_align ly)

/-! ** Properties of [shift_loc]. -/

theorem shift_loc_assoc (l : loc) (n1 n2 : Int) : l +ₗ n1 +ₗ n2 = l +ₗ (n1 + n2) := by
  simp [shift_loc, Int.add_assoc]

theorem shift_loc_0 (l : loc) : l +ₗ 0 = l := by
  simp [shift_loc]

theorem shift_loc_assoc_nat (l : loc) (n1 n2 : Nat) : l +ₗ n1 +ₗ n2 = l +ₗ ((n1 + n2 : Nat) : Int) := by
  simp [shift_loc, Int.add_assoc]

theorem shift_loc_0_nat (l : loc) : l +ₗ ((0 : Nat) : Int) = l := by
  simp [shift_loc]

theorem shift_loc_S (l : loc) (n : Nat) : l +ₗ ((n + 1 : Nat) : Int) = (l +ₗ ((1 : Nat) : Int) +ₗ (n : Int)) := by
  simp only [shift_loc, Prod.mk.injEq, true_and]
  omega_loc

theorem shift_loc_inj1 (l1 l2 : loc) (n : Int) : l1 +ₗ n = l2 +ₗ n → l1 = l2 := by
  intro h
  simp only [shift_loc, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  exact Prod.ext h1 (by omega_loc)

theorem shift_loc_inj2 (l : loc) : Function.Injective (shift_loc l) := by
  intro n n' h
  simp only [shift_loc, Prod.mk.injEq] at h
  omega_loc

theorem shift_loc_block (l : loc) (n : Int) : (l +ₗ n).1 = l.1 := rfl

/-! ** Properties of [offset_locs]. -/

theorem offset_loc_0 (l : loc) (ly : layout) : l offset{ly}ₗ 0 = l := by
  simp [offset_loc, shift_loc]

theorem offset_loc_S (l : loc) (ly : layout) (n : Nat) :
    l offset{ly}ₗ ((n + 1 : Nat) : Int) = (l offset{ly}ₗ 1) offset{ly}ₗ (n : Int) := by
  simp only [offset_loc, shift_loc, Prod.mk.injEq, true_and, Int.natCast_add, Int.natCast_one, Int.mul_add, Int.mul_one]
  omega_loc

theorem offset_loc_1 (l : loc) (ly : layout) : l offset{ly}ₗ ((1 : Nat) : Int) = (l +ₗ (ly.ly_size : Int)) := by
  simp [offset_loc, shift_loc]

theorem offset_loc_sz1 (ly : layout) (l : loc) (n : Int) :
    ly.ly_size = 1 → l offset{ly}ₗ n = l +ₗ n := by
  intro h; simp [offset_loc, shift_loc, h]

theorem offset_loc_offset_loc (l : loc) (ly : layout) (n1 n2 : Int) :
    l offset{ly}ₗ n1 offset{ly}ₗ n2 = l offset{ly}ₗ (n1 + n2) := by
  simp [offset_loc, shift_loc, Int.add_assoc, Int.mul_add]

/-! ** Properties about alignment. -/

/-- Proof tooling (not an item): `factor2' (2 ^ m) = some m` (behind lithium's `keep_factor2_is_power_of_two`). -/
private theorem factor2'_two_pow (m : Nat) : factor2' (2 ^ m) = some m := by
  obtain ⟨k, hk⟩ : ∃ k, 2 ^ m = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (Nat.two_pow_pos m)).symm⟩
  rw [hk]
  show some (Pos_factor2 (Pos.ofNat k)) = some m
  rw [Pos_factor2_of_toNat (Pos.ofNat k) m 0 (by rw [Pos.toNat_ofNat]; omega)]

theorem ly_with_align_aligned_to (l : loc) (m n : Nat) :
    aligned_to l n →
    is_power_of_two n →
    has_layout_loc l (ly_with_align m n) := by
  intro hl hp
  obtain ⟨k, hk⟩ := hp
  unfold has_layout_loc
  rw [ly_align_ly_with_align]
  have h : keep_factor2 n 1 = n := by
    subst hk
    simp [keep_factor2, factor2'_two_pow]
  rw [h]
  exact hl

theorem has_layout_loc_trans (l : loc) (ly1 ly2 : layout) :
    has_layout_loc l ly2 →
    ly1.ly_align_log ≤ ly2.ly_align_log →
    has_layout_loc l ly1 := by
  unfold has_layout_loc aligned_to
  cases caesium_config.enforce_alignment
  · exact fun _ _ => trivial
  · intro hl hle
    exact Int.dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 hle)) hl

theorem has_layout_loc_trans' (l : loc) (ly1 ly2 : layout) :
    has_layout_loc l ly2 →
    ly_align ly1 ≤ ly_align ly2 →
    has_layout_loc l ly1 := by
  intro hl hle
  exact has_layout_loc_trans l ly1 ly2 hl ((ly_align_log_ly_align_le_iff ly1 ly2).mpr hle)

theorem has_layout_loc_1 (l : loc) (ly : layout) :
    ly_align ly = 1 →
    has_layout_loc l ly := by
  intro h
  unfold has_layout_loc aligned_to
  rw [h]
  cases caesium_config.enforce_alignment
  · exact trivial
  · exact Int.one_dvd _

theorem has_layout_ly_offset (l : loc) (n : Nat) (ly : layout) :
    has_layout_loc l ly →
    has_layout_loc (l +ₗ (n : Int)) (ly_offset ly n) := by
  unfold has_layout_loc aligned_to
  cases caesium_config.enforce_alignment
  · exact fun _ => trivial
  · intro hl
    show ((2 ^ min ly.ly_align_log (factor2 n ly.ly_align_log) : Nat) : Int) ∣ l.2 + (n : Int)
    apply Int.dvd_add
    · exact Int.dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 (Nat.min_le_left _ _))) hl
    · cases n with
      | zero => exact Int.dvd_zero _
      | succ n =>
        have h1 : factor2 (n + 1) ly.ly_align_log = Pos_factor2 (Pos.ofNat n) := rfl
        have h2 : 2 ^ Pos_factor2 (Pos.ofNat n) ∣ n + 1 := by
          have := two_pow_Pos_factor2_dvd (Pos.ofNat n)
          rwa [Pos.toNat_ofNat] at this
        rw [h1]
        exact Int.natCast_dvd_natCast.mpr (Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.min_le_right _ _)) h2)

theorem has_layout_loc_ly_mult_offset (l : loc) (ly : layout) (n : Nat) :
    layout_wf ly →
    has_layout_loc l (ly_mult ly (n + 1)) →
    has_layout_loc (l +ₗ (ly_size ly : Int)) (ly_mult ly n) := by
  intro hwf
  unfold has_layout_loc aligned_to
  cases caesium_config.enforce_alignment
  · exact fun _ => trivial
  · intro hl
    exact Int.dvd_add hl hwf

theorem has_layout_loc_offset_loc (l : loc) (i : Int) (ly : layout) :
    layout_wf ly →
    has_layout_loc l ly →
    has_layout_loc (l offset{ly}ₗ i) ly := by
  intro hwf
  unfold has_layout_loc aligned_to
  cases caesium_config.enforce_alignment
  · exact fun _ => trivial
  · intro hl
    exact Int.dvd_add hl (Int.dvd_mul_of_dvd_left hwf)

theorem aligned_to_offset (l : loc) (n : Nat) (off : Int) :
    aligned_to l n → (n : Int) ∣ off → aligned_to (l +ₗ off) n := by
  unfold aligned_to
  cases caesium_config.enforce_alignment
  · exact fun _ _ => trivial
  · intro hl hoff
    exact Int.dvd_add hl hoff

theorem aligned_to_add (l : loc) (n : Nat) (x : Int) :
    aligned_to (l +ₗ x * (n : Int)) n ↔ aligned_to l n := by
  unfold aligned_to
  cases caesium_config.enforce_alignment
  · exact Iff.rfl
  · exact Int.dvd_add_left (Int.dvd_mul_left x (n : Int))

theorem aligned_to_mult_eq (l : loc) (n1 n2 : Nat) (off : Int) :
    caesium_config.enforce_alignment = true → aligned_to l n2 → aligned_to (l +ₗ off) (n1 * n2) → (n2 : Int) ∣ off := by
  unfold aligned_to
  intro h
  rw [h]
  intro hl hoff
  have h : (n2 : Int) ∣ l.2 + off :=
    Int.dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.dvd_mul_left n2 n1)) hoff
  exact (Int.dvd_add_right hl).mp h

instance aligned_to_dec (l : loc) (n : Nat) : Decidable (aligned_to l n) :=
  inferInstanceAs (Decidable (if caesium_config.enforce_alignment then (n : Int) ∣ l.2 else True))

end RefinedC.Caesium
