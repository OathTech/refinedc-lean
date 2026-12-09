import RefinedC.Caesium.heap

/-!
# The bytes of a stored pointer

`val_of_loc` stores a pointer as fragments `MPtrFrag l 7, …, MPtrFrag l 0`: fragment `n` stands for byte `n` of the
address counted from the least significant (`mbyte_to_byte`), so the most significant byte comes first. Integers are
stored least significant byte first (`val_of_Z_go`, `val_to_Z_go`). This is upstream's `val.v`, kept as it is.

What follows from it, pinned here:

* the fragments are not integer bytes: `val_to_Z` of a pointer's bytes is `none` (`pointer_bytes_no_integer`), and no
  pointer value is unchanged by an integer memcast (`pointer_bytes_not_int_memcast_id`). Every RefinedC type that can
  be read at an integer type owns a value with `val_to_Z v it = some _` or `mem_cast_id v (IntOp it)`, so no typing
  rule gives an integer for the bytes of a stored pointer (the trace is in `RefinedC/Caesium/CORRESPONDENCE.md` under
  val.v);
* in the operational semantics a load at an integer type with memcast turns the fragments into bytes
  (`val_to_bytes`), and those read as the address with its bytes reversed (`pointer_bytes_read_swapped`), not the
  address that the cast `CastOpPI` gives.
-/

namespace RefinedCTest.Caesium.PointerBytes
open RefinedC.Caesium

/-- The fragments of a pointer, most significant first. -/
theorem pointer_bytes (l : loc) :
    val_of_loc l = [MPtrFrag l 7, MPtrFrag l 6, MPtrFrag l 5, MPtrFrag l 4,
                    MPtrFrag l 3, MPtrFrag l 2, MPtrFrag l 1, MPtrFrag l 0] := rfl

/-- An integer of the same width, least significant first. -/
example : (val_of_Z 0x0102030405060708 u64 none).map (List.map fun b => (mbyte_to_byte b).map (·.1.byte_val)) =
    some [some 8, some 7, some 6, some 5, some 4, some 3, some 2, some 1] := by decide

/-- The fragments are not integer bytes. -/
theorem pointer_bytes_no_integer (l : loc) (it : int_type) : val_to_Z (val_of_loc l) it = none :=
  val_to_Z_val_of_loc_n_None _ l it

/-- A pointer value is changed by a memcast at an integer type: it is not a value of any type whose ownership gives
`mem_cast_id v (IntOp it)`. -/
theorem pointer_bytes_not_int_memcast_id (l : loc) (it : int_type) : ¬ mem_cast_id (val_of_loc l) (IntOp it) := by
  intro h
  have h := h (∅, { hs_heap := ∅, hs_allocs := ∅ })
  rw [pointer_bytes] at h
  simp [mem_cast, val_to_bytes, mbyte_to_byte] at h

/-- A memcast at an integer type is `val_to_bytes`. -/
theorem int_memcast (v : val) (it : int_type) (st : gset addr × heap_state) :
    mem_cast v (IntOp it) st = (val_to_bytes v).getD (replicate v.length MPoison) := by
  simp only [mem_cast]

/-- The address `0x0102030405060708`, stored as a pointer and loaded at `u64` with memcast, reads as
`0x0807060504030201`. -/
theorem pointer_bytes_read_swapped :
    (val_to_bytes (val_of_loc (ProvNull, 0x0102030405060708))).bind (val_to_Z · u64) = some 0x0807060504030201 := by
  decide

end RefinedCTest.Caesium.PointerBytes
