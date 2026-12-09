/-
RefinedC/Caesium/val.lean — the transcription of RefinedC `theories/caesium/val.v` (upstream at 2e89846b, BSD:
docs/licenses/RefinedC-BSD.txt); each item's status is recorded in
RefinedC/Caesium/CORRESPONDENCE.md.
-/
import RefinedC.Caesium.base
import RefinedC.Caesium.byte
import RefinedC.Caesium.layout
import RefinedC.Caesium.int_type
import RefinedC.Caesium.loc
import RefinedC.Caesium.struct
set_option autoImplicit false

namespace RefinedC.Caesium

/-! * Bytes and values stored in memory -/

/-- Representation of a byte stored in memory. -/
inductive mbyte : Type
  | MByte (b : byte) (p : Option alloc_id) -- [p] is Some if this integer contains provenance
  | MPtrFrag (l : loc) (n : Nat) -- Fragment [n] for location [l].
  | MPoison
export mbyte (MByte MPtrFrag MPoison)

deriving instance DecidableEq for mbyte
abbrev mbyte_dec_eq : DecidableEq mbyte := inferInstance

def mbyte_to_byte (mb : mbyte) : Option (byte × Option alloc_id) :=
  match mb with
  | MByte b p => some (b, p)
  | MPtrFrag l n => some (
     { byte_val := Z.modulo (Z.div l.2 (Z.pow 2 (8 * n))) byte_modulus,
       byte_constr := by
         have := Z.modulo_pos_bound (Z.div l.2 (Z.pow 2 (8 * n))) byte_modulus (by decide)
         constructor <;> omega },
     if let ProvAlloc a := l.1 then a else none)
  | MPoison => none

/-- Representation of a value (list of bytes). -/
abbrev val : Type := List mbyte

/-- void is the empty list -/
def VOID : val := []

/-- Predicate stating that value [v] has the right size according to layout [ly]. -/
def has_layout_val (v : val) (ly : layout) : Prop := v.length = ly.ly_size

/-! ** Conversion to and from locations. -/
/-- A pointer of `n` bytes is the fragments `MPtrFrag l (n-1), …, MPtrFrag l 0`. Fragment `i` stands for byte `i` of
the address counted from the least significant (`mbyte_to_byte`), so the list is most significant byte first, the
reverse of the order in which `val_of_Z_go` stores an integer. This is upstream's definition (`val.v`), kept as it is.
Upstream's comment there reads "rev because we do little endian", which is the opposite of what the `rev` does.
`RefinedCTest/Caesium/PointerBytes.lean` pins the order and what an integer read of these bytes gives. -/
def val_of_loc_n (n : Nat) (l : loc) : val :=
  List.map (MPtrFrag l) (rev (seq 0 n))

def val_of_loc : loc → val :=
  val_of_loc_n bytes_per_addr

/-- [NULL_bytes(_n)] is the alternative representation of NULL as integer 0 bytes. -/
def NULL_bytes_n (n : Nat) : val := replicate n (MByte byte0 none)
def NULL_bytes := NULL_bytes_n bytes_per_addr

def val_to_loc_n (n : Nat) (v : val) : Option loc :=
  if let MPtrFrag l _ :: _ := v then
    if (decide (v = val_of_loc_n n l)) then some l else none
  -- A list of 0s is interpreted as NULL. This is mainly useful when
  -- memcasting is turned off. Interpreting 0s as NULL does not cause the
  -- steps for pointers to overlap with the steps for integers since the
  -- steps are dispatched based on the op_type, not on val_to_loc.
  else if let MByte _ _ :: _ := v then
    if (decide (v = NULL_bytes_n n)) then some NULL_loc else none
  else none

def val_to_loc : val → Option loc :=
  val_to_loc_n bytes_per_addr

def NULL : val := val_of_loc NULL_loc

theorem val_of_loc_n_length (n : Nat) (l : loc) :
    (val_of_loc_n n l).length = n := by
  simp [val_of_loc_n, rev, seq]

theorem val_to_of_loc_n (n : Nat) (l : loc) :
    n ≠ 0 →
    val_to_loc_n n (val_of_loc_n n l) = some l := by
  intro hn
  cases n with
  | zero => exact absurd rfl hn
  | succ n =>
    have h : val_of_loc_n (n + 1) l = MPtrFrag l n :: List.map (MPtrFrag l) (rev (seq 0 n)) := by
      simp [val_of_loc_n, rev, seq, List.range'_concat]
    unfold val_to_loc_n
    rw [h]
    simp only
    rw [← h, decide_eq_true rfl]
    rfl

theorem val_to_of_loc (l : loc) :
    val_to_loc (val_of_loc l) = some l := by
  apply val_to_of_loc_n; decide

theorem val_of_to_loc_n (n : Nat) (v : val) (l : loc) :
    val_to_loc_n n v = some l → v = val_of_loc_n n l ∨ v = NULL_bytes_n n ∧ l = NULL_loc := by
  unfold val_to_loc_n
  intro h
  split at h
  · split at h
    · rename_i hd; simp at h; subst h; left; exact of_decide_eq_true hd
    · simp at h
  · split at h
    · split at h
      · rename_i hd; simp at h; subst h; right; exact ⟨of_decide_eq_true hd, rfl⟩
      · simp at h
    · simp at h

theorem val_of_to_loc (v : val) (l : loc) :
    val_to_loc v = some l → v = val_of_loc l ∨ v = NULL_bytes ∧ l = NULL_loc :=
  val_of_to_loc_n _ _ _

theorem val_to_loc_n_length (n : Nat) (v : val) :
    is_Some (val_to_loc_n n v) → v.length = n := by
  intro ⟨l, h⟩
  rcases val_of_to_loc_n n v l h with h | ⟨h, _⟩
  · rw [h]; exact val_of_loc_n_length _ _
  · rw [h]; simp [NULL_bytes_n, replicate]

theorem val_to_loc_length (v : val) :
    is_Some (val_to_loc v) → v.length = bytes_per_addr :=
  val_to_loc_n_length _ _

theorem val_of_loc_inj : Function.Injective val_of_loc := by
  intro x y heq
  have hx := val_to_of_loc x
  have hy := val_to_of_loc y
  rw [heq] at hx
  rw [hx] at hy
  exact Option.some.inj hy

/-! ** Conversion to and from mathematical integers. -/

-- TODO: we currently assume little-endian, make this more generic.

def val_to_Z_go : val → Option Int
  | []           => some 0
  | MByte b _ :: v => val_to_Z_go v >>= fun z => some (byte_modulus * z + b.byte_val)
  | _            => none

/-- val.v:137: `val_to_Z`. Decodes the value `v` as an integer of type `it`: `some n` when `v` has the type's size and
consists of integer bytes (little-endian; two's complement for a signed type), `none` otherwise, for instance on
poison or on the bytes of a pointer. The integer type's ownership is stated with it:
`v ◁ᵥ n @@ int it` is `val_to_Z v it = some n`. -/
def val_to_Z (v : val) (it : int_type) : Option Int :=
  if decide (v.length = bytes_per_int it) then
    val_to_Z_go v >>= fun z =>
    if it.it_signed && decide (int_half_modulus it ≤ z) then
      some (z - int_modulus it)
    else
      some z
  else none

def val_to_byte_prov (v : val) : Option alloc_id :=
  if let MByte _ (some p) :: _ := v then
    guard (Forall (fun e => (if let MByte _ (some p') := e then decide (p = p') else false) = true) v) *> some p
  else none

def provs_in_bytes (v : val) : List alloc_id :=
  omap (fun b => if let MByte _ (some p) := b then some p else none) v

def val_to_bytes (v : val) : Option val :=
  mapM (fun b => (fun (v, a) => MByte v a) <$> mbyte_to_byte b) v

def val_of_Z_go (n : Int) : Nat → Option alloc_id → val
  | 0, _    => []
  | sz+1, p => MByte { byte_val := Z.modulo n byte_modulus,
                       byte_constr := by
                         have := Z.modulo_pos_bound n byte_modulus (by decide)
                         constructor <;> omega } p
            :: val_of_Z_go (Z.div n byte_modulus) sz p

/-- val.v:165: `val_of_Z`. Encodes the integer `z` as a value of type `it`, every byte carrying the provenance `p`;
`none` when `z` is outside the type's range (`z ∈ it`). -/
def val_of_Z (z : Int) (it : int_type) (p : Option alloc_id) : Option val :=
  if decide (z ∈ it) then
    let n := if decide (z < 0) then z + int_modulus it else z
    some (val_of_Z_go n (bytes_per_int it) p)
  else
    none

/-- val.v:172: `i2v`. The value of the integer `n` at type `it` without provenance: `val_of_Z n it none`, and poison
bytes when `n` is out of range. Integer literals of generated code are `i2v n it`. -/
def i2v (n : Int) (it : int_type) : val :=
  (val_of_Z n it none).getD (replicate (bytes_per_int it) MPoison)

theorem val_of_Z_go_length (z : Int) (sz : Nat) (p : Option alloc_id) :
    (val_of_Z_go z sz p).length = sz := by
  induction sz generalizing z with
  | zero => rfl
  | succ sz ih => simp [val_of_Z_go, ih]

/-- Proof tooling (not an item): `Z.pow 2` at `n * bits_per_byte` for a natural `n` is the natural power `2 ^ (n * 8)`,
cast (`omega` then sees a non-negative atom). -/
private theorem Z_pow_2_mul_bits_per_byte (n : Nat) :
    Z.pow 2 ((n : Int) * bits_per_byte) = ((2 ^ (n * 8) : Nat) : Int) := by
  unfold Z.pow bits_per_byte
  have h : ((n : Int) * 8) = ((n * 8 : Nat) : Int) := by push_cast; rfl
  rw [h, ite_eq_right (by omega), Int.toNat_natCast, Int.natCast_pow]
  rfl

/-- Proof tooling (not an item): `2 ^ ((n + 1) * 8) = 2 ^ (n * 8) * 256` on naturals. -/
private theorem two_pow_succ_mul_8 (n : Nat) : 2 ^ ((n + 1) * 8) = 2 ^ (n * 8) * 256 := by
  rw [Nat.add_mul, Nat.pow_add]

/-- Proof tooling (not an item): `Z.pow 2 k` is positive for `0 ≤ k`. -/
private theorem Z_pow_2_pos (k : Int) (hk : 0 ≤ k) : 0 < Z.pow 2 k := by
  unfold Z.pow
  rw [ite_eq_right (by omega)]
  show (0 : Int) < ((2 : Nat) : Int) ^ k.toNat
  rw [← Int.natCast_pow]
  exact Int.natCast_pos.mpr (Nat.two_pow_pos _)

/-- Proof tooling (not an item): `int_half_modulus it` is positive. -/
private theorem int_half_modulus_pos (it : int_type) : 0 < int_half_modulus it := by
  unfold int_half_modulus
  have := bits_per_int_gt_0 it
  exact Z_pow_2_pos _ (by omega)

theorem val_to_of_Z_go (z : Int) (sz : Nat) (p : Option alloc_id) :
    0 ≤ z ∧ z < Z.pow 2 ((sz : Int) * bits_per_byte) →
    val_to_Z_go (val_of_Z_go z sz p) = some z := by
  induction sz generalizing z with
  | zero =>
    intro ⟨h0, h1⟩
    rw [Z_pow_2_mul_bits_per_byte] at h1
    rw [Nat.zero_mul, Nat.pow_zero] at h1
    have : z = 0 := by omega
    subst this; rfl
  | succ sz ih =>
    intro ⟨h0, h1⟩
    rw [Z_pow_2_mul_bits_per_byte, two_pow_succ_mul_8] at h1
    rw [Int.natCast_mul] at h1
    have hdiv : Z.div z byte_modulus = z / 256 := Int.fdiv_eq_ediv_of_nonneg _ (by decide)
    have hmod : Z.modulo z byte_modulus = z % 256 := Int.fmod_eq_emod_of_nonneg _ (by decide)
    simp only [val_of_Z_go, val_to_Z_go]
    rw [ih (Z.div z byte_modulus) (by rw [Z_pow_2_mul_bits_per_byte, hdiv]; omega)]
    simp only [Option.bind_eq_bind, Option.bind_some, Option.some.injEq]
    rw [hdiv, hmod]
    unfold byte_modulus
    omega

theorem val_of_Z_length (z : Int) (it : int_type) (v : val) (p : Option alloc_id) :
    val_of_Z z it p = some v → v.length = bytes_per_int it := by
  unfold val_of_Z
  intro h
  split at h
  · simp at h; subst h; exact val_of_Z_go_length _ _ _
  · simp at h

theorem i2v_length (n : Int) (it : int_type) : (i2v n it).length = bytes_per_int it := by
  unfold i2v
  cases h : val_of_Z n it none with
  | none => simp [replicate]
  | some v => simp; exact val_of_Z_length _ _ _ _ h

theorem val_to_Z_length (v : val) (it : int_type) (z : Int) :
    val_to_Z v it = some z → v.length = bytes_per_int it := by
  unfold val_to_Z
  intro h
  split at h
  · exact of_decide_eq_true ‹_›
  · simp at h

theorem val_of_Z_is_Some (p : Option alloc_id) (it : int_type) (z : Int) :
    z ∈ it → is_Some (val_of_Z z it p) := by
  intro h
  unfold val_of_Z
  rw [decide_eq_true h]
  exact ⟨_, rfl⟩

theorem val_of_Z_in_range (it : int_type) (z : Int) (v : val) (p : Option alloc_id) :
    val_of_Z z it p = some v → z ∈ it := by
  unfold val_of_Z
  intro h
  split at h
  · exact of_decide_eq_true ‹_›
  · simp at h

theorem val_to_Z_go_in_range (v : val) (n : Int) :
    val_to_Z_go v = some n → 0 ≤ n ∧ n < Z.pow 2 ((v.length : Int) * bits_per_byte) := by
  induction v generalizing n with
  | nil =>
    intro h
    simp only [val_to_Z_go, Option.some.injEq] at h
    subst h
    decide
  | cons mb v ih =>
    intro h
    cases mb with
    | MByte b p =>
      simp only [val_to_Z_go] at h
      cases hgo : val_to_Z_go v with
      | none => rw [hgo] at h; simp at h
      | some z =>
        rw [hgo] at h
        simp only [Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at h
        obtain ⟨h1, h2⟩ := ih z hgo
        have hb := b.byte_constr
        rw [Z_pow_2_mul_bits_per_byte] at h2 ⊢
        simp only [List.length_cons]
        rw [two_pow_succ_mul_8, Int.natCast_mul]
        unfold byte_modulus at h hb
        omega
    | MPtrFrag l k => simp [val_to_Z_go] at h
    | MPoison => simp [val_to_Z_go] at h

theorem val_to_Z_in_range (v : val) (it : int_type) (n : Int) :
    val_to_Z v it = some n → n ∈ it := by
  unfold val_to_Z
  intro h
  split at h
  · rename_i hlen
    have hlen := of_decide_eq_true hlen
    cases hgo : val_to_Z_go v with
    | none => rw [hgo] at h; simp at h
    | some z =>
      rw [hgo] at h
      simp only [Option.bind_eq_bind, Option.bind_some] at h
      obtain ⟨h1, h2⟩ := val_to_Z_go_in_range v z hgo
      rw [hlen] at h2
      have hm : Z.pow 2 ((bytes_per_int it : Int) * bits_per_byte) = int_modulus it := rfl
      rw [hm] at h2
      have htw := int_modulus_twice_half_modulus it
      show min_int it ≤ n ∧ n ≤ max_int it
      unfold min_int max_int
      cases hs : it.it_signed with
      | false =>
        rw [hs] at h
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h ⊢
        subst h
        omega
      | true =>
        rw [hs] at h
        simp only [↓reduceIte]
        split at h
        · rename_i hc
          simp only [Bool.true_and, decide_eq_true_eq] at hc
          simp only [Option.some.injEq] at h
          omega
        · rename_i hc
          simp only [Bool.true_and, decide_eq_true_eq] at hc
          simp only [Option.some.injEq] at h
          omega
  · simp at h

theorem val_to_of_Z (z : Int) (it : int_type) (v : val) (p : Option alloc_id) :
    val_of_Z z it p = some v → val_to_Z v it = some z := by
  unfold val_of_Z val_to_Z
  intro h
  split at h
  · rename_i hin
    have hin := of_decide_eq_true hin
    simp only [Option.some.injEq] at h
    subst h
    rw [ite_eq_left (decide_eq_true (val_of_Z_go_length _ _ _))]
    have hbz := bytes_per_int_gt_0 it
    have htw := int_modulus_twice_half_modulus it
    have hhp := int_half_modulus_pos it
    obtain ⟨hmin, hmax⟩ := hin
    unfold min_int at hmin
    unfold max_int at hmax
    have hm : Z.pow 2 ((bytes_per_int it : Int) * bits_per_byte) = int_modulus it := rfl
    cases hs : it.it_signed with
    | false =>
      rw [hs] at hmin hmax
      simp only [Bool.false_eq_true, ↓reduceIte] at hmin hmax
      rw [ite_eq_right (by simp only [decide_eq_true_eq]; omega)]
      rw [val_to_of_Z_go _ _ _ (by rw [hm]; omega)]
      simp
    | true =>
      rw [hs] at hmin hmax
      simp only [↓reduceIte] at hmin hmax
      split
      · rename_i hneg
        simp only [decide_eq_true_eq] at hneg
        rw [val_to_of_Z_go _ _ _ (by rw [hm]; omega)]
        simp only [Option.bind_eq_bind, Option.bind_some, Bool.true_and]
        rw [ite_eq_left (decide_eq_true (by omega))]
        simp only [Option.some.injEq]
        omega
      · rename_i hneg
        simp only [decide_eq_true_eq] at hneg
        rw [val_to_of_Z_go _ _ _ (by rw [hm]; omega)]
        simp only [Option.bind_eq_bind, Option.bind_some, Bool.true_and]
        rw [ite_eq_right (by simp only [decide_eq_true_eq]; omega)]
  · simp at h

theorem val_of_Z_go_to_prov (z : Int) (n : Nat) (p : Option alloc_id) :
    n ≠ 0 →
    val_to_byte_prov (val_of_Z_go z n p) = p := by
  intro hn
  cases n with
  | zero => exact absurd rfl hn
  | succ n =>
    cases p with
    | none => rfl
    | some a =>
      have hF : ∀ (m : Nat) (z : Int),
          Forall (fun e => (if let MByte _ (some p') := e then decide (a = p') else false) = true)
            (val_of_Z_go z m (some a)) := by
        intro m
        induction m with
        | zero => intro z; exact List.forall_mem_nil _
        | succ m ih => intro z; exact List.forall_mem_cons.mpr ⟨by simp, ih _⟩
      have hF' := hF (n + 1) z
      simp only [val_of_Z_go] at hF' ⊢
      unfold val_to_byte_prov
      simp only []
      unfold guard
      split
      · rfl
      · rename_i hnot; exact absurd hF' hnot

theorem val_of_Z_to_prov (z : Int) (it : int_type) (p : Option alloc_id) (v : val) :
    val_of_Z z it p = some v →
    val_to_byte_prov v = p := by
  unfold val_of_Z
  intro h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    apply val_of_Z_go_to_prov
    have := bytes_per_int_gt_0 it
    omega
  · simp at h

theorem val_to_Z_val_of_loc_n_None (n : Nat) (l : loc) (it : int_type) :
    val_to_Z (val_of_loc_n n l) it = none := by
  cases n with
  | zero =>
    unfold val_to_Z
    rw [ite_eq_right]
    intro hd
    have hd := of_decide_eq_true hd
    have := bytes_per_int_gt_0 it
    simp [val_of_loc_n, rev, seq] at hd
    omega
  | succ n =>
    have h : val_of_loc_n (n + 1) l = MPtrFrag l n :: List.map (MPtrFrag l) (rev (seq 0 n)) := by
      simp [val_of_loc_n, rev, seq, List.range'_concat]
    unfold val_to_Z
    rw [h]
    split
    · rfl
    · rfl

theorem val_to_Z_val_of_loc_None (l : loc) (it : int_type) :
    val_to_Z (val_of_loc l) it = none :=
  val_to_Z_val_of_loc_n_None _ _ _

theorem val_to_loc_to_Z_overlap (v : val) (l : loc) (it : int_type) (z : Int) :
    val_to_loc v = some l →
    val_to_Z v it = some z →
    v = NULL_bytes := by
  intro hl hz
  rcases val_of_to_loc v l hl with h | ⟨h, _⟩
  · rw [h, val_to_Z_val_of_loc_None] at hz
    exact absurd hz (by simp)
  · exact h

theorem val_of_Z_bool_is_Some (p : Option alloc_id) (it : int_type) (b : Bool) :
    is_Some (val_of_Z (bool_to_Z b) it p) := by
  apply val_of_Z_is_Some
  apply bool_to_Z_elem_of_int_type

theorem val_of_Z_bool (b : Bool) (it : int_type) :
    val_of_Z (bool_to_Z b) it none = some (i2v (bool_to_Z b) it) := by
  unfold i2v
  obtain ⟨v, hv⟩ := val_of_Z_bool_is_Some none it b
  rw [hv]; rfl

def val_of_bool (b : Bool) : val :=
  [MByte (Byte (bool_to_Z b) (by cases b <;> decide)) none]

def val_to_bool (v : val) : Option Bool :=
  match v with
  | [MByte (Byte 0 _) _] => some false
  | [MByte (Byte 1 _) _] => some true
  | _                    => none

theorem val_to_of_bool (b : Bool) :
    val_to_bool (val_of_bool b) = some b := by
  cases b <;> rfl

theorem val_to_bool_length (v : val) (b : Bool) :
    val_to_bool v = some b → v.length = 1 := by
  unfold val_to_bool
  intro h
  split at h <;> simp_all

theorem val_to_bool_iff_val_to_Z (v : val) (b : Bool) :
    val_to_bool v = some b ↔ val_to_Z v u8 = some (bool_to_Z b) := by
  have hsing : ∀ (b : byte) (p : Option alloc_id), val_to_Z [MByte b p] u8 = some b.byte_val := by
    intro b p
    unfold val_to_Z
    rw [ite_eq_left (decide_eq_true (show [MByte b p].length = bytes_per_int u8 from rfl))]
    simp only [val_to_Z_go, Option.bind_eq_bind, Option.bind_some, u8, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, byte_modulus, Int.mul_zero, Int.zero_add]
  constructor
  · intro h
    unfold val_to_bool at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; rw [hsing]; rfl
    · simp only [Option.some.injEq] at h; subst h; rw [hsing]; rfl
    · simp at h
  · intro h
    have hlen : v.length = 1 := val_to_Z_length _ _ _ h
    cases v with
    | nil => exact absurd hlen (by decide)
    | cons mb rest =>
      cases rest with
      | cons _ _ => simp only [List.length_cons] at hlen; omega
      | nil =>
        cases mb with
        | MByte byte p =>
          rw [hsing] at h
          obtain ⟨bv, hc⟩ := byte
          cases b <;> simp only [bool_to_Z, Option.some.injEq] at h <;> subst h <;> rfl
        | MPtrFrag l k => simp [val_to_Z, val_to_Z_go] at h
        | MPoison => simp [val_to_Z, val_to_Z_go] at h

theorem val_of_bool_iff_val_of_Z (v : val) (b : Bool) :
    val_of_bool b = v ↔ val_of_Z (bool_to_Z b) u8 none = some v := by
  have h : val_of_Z (bool_to_Z b) u8 none = some (val_of_bool b) := by cases b <;> rfl
  rw [h]
  constructor
  · intro e; rw [e]
  · intro e; exact Option.some.inj e

theorem i2v_bool_Some (b : Bool) (it : int_type) :
    val_to_Z (i2v (bool_to_Z b) it) it = some (bool_to_Z b) :=
  val_to_of_Z _ _ _ _ (val_of_Z_bool b it)

def val_to_Z_ot (v : val) (ot : op_type) : Option Int :=
  match ot with
  | IntOp it => val_to_Z v it
  | BoolOp => bool_to_Z <$> val_to_bool v
  | _ => none

theorem val_to_Z_ot_length (v : val) (ot : op_type) (z : Int) :
    val_to_Z_ot v ot = some z → v.length = (ot_layout ot).ly_size := by
  cases ot with
  | BoolOp =>
    intro h
    simp only [val_to_Z_ot] at h
    cases hb : val_to_bool v with
    | none => rw [hb] at h; simp at h
    | some b => exact val_to_bool_length v b hb
  | IntOp it => intro h; exact val_to_Z_length _ _ _ h
  | PtrOp => intro h; simp [val_to_Z_ot] at h
  | StructOp _ _ => intro h; simp [val_to_Z_ot] at h
  | UntypedOp _ => intro h; simp [val_to_Z_ot] at h

theorem val_to_Z_ot_to_Z (z : val) (it : int_type) (ot : op_type) (v : Int) :
    val_to_Z z it = some v →
    (match ot with | BoolOp => ∃ b, it = u8 ∧ v = bool_to_Z b | IntOp it' => it = it' | _ => False) →
    val_to_Z_ot z ot = some v := by
  intro h hot
  cases ot with
  | BoolOp =>
    obtain ⟨b, hit, hv⟩ := hot
    subst hit; subst hv
    simp only [val_to_Z_ot]
    rw [(val_to_bool_iff_val_to_Z z b).mpr h]
    rfl
  | IntOp it' => subst hot; exact h
  | PtrOp => exact False.elim hot
  | StructOp _ _ => exact False.elim hot
  | UntypedOp _ => exact False.elim hot

theorem val_to_bytes_id (v : val) (it : int_type) (n : Int) :
    val_to_Z v it = some n →
    val_to_bytes v = some v := by
  unfold val_to_Z
  intro h
  split at h
  · cases hgo : val_to_Z_go v with
    | none => rw [hgo] at h; simp at h
    | some z =>
      clear h; rename_i hlen; clear hlen
      induction v generalizing z with
      | nil => rfl
      | cons mb v ih =>
        cases mb with
        | MByte b p =>
          simp only [val_to_Z_go] at hgo
          cases hgo' : val_to_Z_go v with
          | none => rw [hgo'] at hgo; simp at hgo
          | some z' =>
            have hv := ih z' hgo'
            unfold val_to_bytes mapM at hv ⊢
            rw [List.mapM_cons, hv]
            rfl
        | MPtrFrag l k => simp [val_to_Z_go] at hgo
        | MPoison => simp [val_to_Z_go] at hgo
  · simp at h

theorem val_to_bytes_id_bool (v : val) (b : Bool) :
    val_to_bool v = some b →
    val_to_bytes v = some v := by
  unfold val_to_bool
  intro h
  split at h <;> simp_all [val_to_bytes, mapM, mbyte_to_byte]

end RefinedC.Caesium
