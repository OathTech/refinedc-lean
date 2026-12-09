/-
RefinedC/Caesium/int_type.lean — the transcription of RefinedC `theories/caesium/int_type.v` (upstream at 2e89846b, BSD:
docs/licenses/RefinedC-BSD.txt); each item's status is recorded in
RefinedC/Caesium/CORRESPONDENCE.md.
-/
import RefinedC.Caesium.base
import RefinedC.Caesium.byte
import RefinedC.Caesium.layout
set_option autoImplicit false

namespace RefinedC.Caesium

/-! Representation of an integer type (size and signedness). -/

abbrev signed := Bool

structure int_type where
  IntType ::
  it_byte_size_log : Nat
  it_signed : signed
export int_type (IntType it_byte_size_log it_signed)

deriving instance DecidableEq for int_type
abbrev int_type_dec : DecidableEq int_type := inferInstance

def bytes_per_int (it : int_type) : Nat :=
  2 ^ it.it_byte_size_log

def bits_per_int (it : int_type) : Int :=
  (bytes_per_int it : Int) * bits_per_byte

def int_modulus (it : int_type) : Int :=
  Z.pow 2 (bits_per_int it)

def int_half_modulus (it : int_type) : Int :=
  Z.pow 2 (bits_per_int it - 1)

/-- Minimal representable integer. -/
def min_int (it : int_type) : Int :=
  if it.it_signed then - int_half_modulus it else 0

/-- Maximal representable integer. -/
def max_int (it : int_type) : Int :=
  (if it.it_signed then int_half_modulus it else int_modulus it) - 1

instance int_elem_of_it : Membership Int int_type :=
  ⟨fun it z => min_int it ≤ z ∧ z ≤ max_int it⟩

instance int_elem_of_it_dec (z : Int) (it : int_type) : Decidable (z ∈ it) :=
  inferInstanceAs (Decidable (min_int it ≤ z ∧ z ≤ max_int it))

def it_layout (it : int_type) :=
  Layout (bytes_per_int it) it.it_byte_size_log

def i8  := IntType 0 true
def u8  := IntType 0 false
def i16 := IntType 1 true
def u16 := IntType 1 false
def i32 := IntType 2 true
def u32 := IntType 2 false
def i64 := IntType 3 true
def u64 := IntType 3 false

/-- hardcoding 64bit pointers for now -/
def bytes_per_addr_log : Nat := 3
def bytes_per_addr : Nat := 2 ^ bytes_per_addr_log

def void_ptr : layout := { ly_size := bytes_per_addr, ly_align_log := bytes_per_addr_log }
scoped notation "void*" => void_ptr

def size_t  := IntType bytes_per_addr_log false
def ssize_t := IntType bytes_per_addr_log true

/-- `Notation intptr_t := ssize_t (only parsing)` (and the two below): an `abbrev` (recorded). -/
abbrev intptr_t := ssize_t
abbrev ptrdiff_t := ssize_t
abbrev uintptr_t := size_t

def bool_layout : layout := { ly_size := 1, ly_align_log := 0 }

/-! Lemmas about [int_type] -/

/-- Proof tooling (not an item): the shape of every power of two in this file, as naturals:
`int_modulus it = 2 ^ (8 * bytes_per_int it)`. -/
private theorem int_modulus_eq (it : int_type) :
    int_modulus it = ((2 ^ (8 * bytes_per_int it) : Nat) : Int) := by
  unfold int_modulus bits_per_int bits_per_byte Z.pow
  have h : ¬ ((bytes_per_int it : Int) * 8 < 0) := by
    have := Int.natCast_nonneg (bytes_per_int it); omega
  rw [ite_eq_right h, Int.natCast_pow]
  congr 1
  have : ((bytes_per_int it : Int) * 8).toNat = bytes_per_int it * 8 := by
    rw [show ((bytes_per_int it : Int) * 8) = ((bytes_per_int it * 8 : Nat) : Int) by push_cast; rfl]
    exact Int.toNat_natCast _
  rw [this, Nat.mul_comm]

/-- Proof tooling (not an item): `int_half_modulus_eq`. -/
private theorem int_half_modulus_eq (it : int_type) :
    int_half_modulus it = ((2 ^ (8 * bytes_per_int it - 1) : Nat) : Int) := by
  unfold int_half_modulus bits_per_int bits_per_byte Z.pow
  have hb : 1 ≤ bytes_per_int it := Nat.one_le_two_pow
  have h : ¬ ((bytes_per_int it : Int) * 8 - 1 < 0) := by omega
  rw [ite_eq_right h, Int.natCast_pow]
  congr 1
  omega

/-- Proof tooling (not an item): `bytes_per_int_ge_1`. -/
private theorem bytes_per_int_ge_1 (it : int_type) : 1 ≤ bytes_per_int it := Nat.one_le_two_pow

/-- Proof tooling (not an item): `two_pow_8m_eq`. -/
private theorem two_pow_8m_eq (m : Nat) (hm : 1 ≤ m) : 2 ^ (8 * m) = 2 * 2 ^ (8 * m - 1) := by
  have : 8 * m = (8 * m - 1) + 1 := by omega
  conv => lhs; rw [this, Nat.pow_succ]
  omega

/-- Proof tooling (not an item): `two_pow_8m_sub_1_ge`. -/
private theorem two_pow_8m_sub_1_ge (m : Nat) (hm : 1 ≤ m) : 128 ≤ 2 ^ (8 * m - 1) := by
  have : 7 ≤ 8 * m - 1 := by omega
  calc 128 = 2 ^ 7 := by decide
    _ ≤ 2 ^ (8 * m - 1) := Nat.pow_le_pow_right (by decide) this

theorem bytes_per_int_gt_0 (it : int_type) : (bytes_per_int it : Int) > 0 := by
  have := bytes_per_int_ge_1 it; omega

theorem bits_per_int_gt_0 (it : int_type) : bits_per_int it > 0 := by
  unfold bits_per_int bits_per_byte
  have := bytes_per_int_gt_0 it; omega

theorem int_modulus_twice_half_modulus (it : int_type) :
    int_modulus it = 2 * int_half_modulus it := by
  rw [int_modulus_eq, int_half_modulus_eq, two_pow_8m_eq _ (bytes_per_int_ge_1 it)]
  push_cast; rfl

theorem it_in_range_mod (n : Int) (it : int_type) :
    n ∈ it → it_signed it = false →
    Z.modulo n (int_modulus it) = n := by
  intro hin hs
  obtain ⟨h1, h2⟩ := hin
  unfold min_int max_int at *
  rw [hs] at h1 h2; simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
  rw [Z.modulo, Int.fmod_eq_emod_of_nonneg _ (by rw [int_modulus_eq]; exact Int.natCast_nonneg _)]
  exact Int.emod_eq_of_lt h1 (by omega)

theorem min_int_le_0 (it : int_type) : min_int it ≤ 0 := by
  unfold min_int
  have := int_half_modulus_eq it
  have := Int.natCast_nonneg (2 ^ (8 * bytes_per_int it - 1))
  cases it.it_signed <;> simp
  omega

theorem max_int_ge_127 (it : int_type) : 127 ≤ max_int it := by
  unfold max_int
  have h1 := int_half_modulus_eq it
  have h2 := int_modulus_eq it
  have h3 := two_pow_8m_sub_1_ge _ (bytes_per_int_ge_1 it)
  have h4 := two_pow_8m_eq _ (bytes_per_int_ge_1 it)
  cases it.it_signed <;> simp <;> omega

theorem int_modulus_mod_in_range (n : Int) (it : int_type) :
    it_signed it = false →
    Z.modulo n (int_modulus it) ∈ it := by
  intro hs
  have hpos : 0 < int_modulus it := by
    rw [int_modulus_eq]; exact Int.natCast_pos.mpr (Nat.pow_pos (by decide))
  rw [Z.modulo, Int.fmod_eq_emod_of_nonneg _ (Int.le_of_lt hpos)]
  show min_int it ≤ n % int_modulus it ∧ n % int_modulus it ≤ max_int it
  unfold min_int max_int
  rw [hs]; simp only [Bool.false_eq_true, ↓reduceIte]
  exact ⟨Int.emod_nonneg _ (by omega), by have := Int.emod_lt_of_pos n hpos; omega⟩

theorem elem_of_int_type_0_to_127 (n : Int) (it : int_type) :
    0 ≤ n ∧ n ≤ 127 → n ∈ it := by
  intro ⟨h1, h2⟩
  show min_int it ≤ n ∧ n ≤ max_int it
  have := min_int_le_0 it
  have := max_int_ge_127 it
  omega

theorem bool_to_Z_elem_of_int_type (b : Bool) (it : int_type) :
    bool_to_Z b ∈ it := by
  apply elem_of_int_type_0_to_127
  cases b <;> simp [bool_to_Z]

end RefinedC.Caesium
