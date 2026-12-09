/-!
# RefinedCFrontend.OCaml.Hashtbl — OCaml 4.14.2's `Hashtbl` (non-randomised), transcribed for its ITERATION ORDER

RefinedC's frontend keeps its local-variable table and its location pools in OCaml `Hashtbl`s and prints them in
`Hashtbl.fold`/`Hashtbl.iter` order (`ail_to_coq.ml` `collect_bindings` → `f_local_vars`; `location.ml` `Pool.iter` →
the `file_N` numbering of `coq_pp.ml`), so byte identity needs the same order: OCaml's generic hash on the key
(`runtime/hash.c`: MurmurHash3's mixing, `caml_hash_mix_intnat` / `caml_hash_mix_string`, `FINAL_MIX`, masked to 30
bits) and the bucket layout (`stdlib/hashtbl.ml` 4.14.2: `create` rounds to a power of two ≥ 16, `add` conses on the
bucket head, `resize` doubles when `size > 2 * buckets` and re-inserts bucket by bucket preserving chain order,
`iter`/`fold` walk buckets 0..n-1 head first, `reset` returns to the initial size). Source: `lib/ocaml/hashtbl.ml`
of the opam switch upstream's output was generated with and OCaml's `runtime/hash.c`.

SPDX-License-Identifier: LGPL-2.1-only WITH OCaml-LGPL-linking-exception
Transcribed from `stdlib/hashtbl.ml` and `runtime/hash.c` of OCaml 4.14.2 (both by Xavier Leroy, projet Cristal, INRIA Rocquencourt), Copyright 1996 Institut National de Recherche en Informatique et en
Automatique; this Lean text Copyright 2026 Oath Technologies. Licence text: `docs/licenses/OCaml-LICENSE.txt`.
-/

namespace RefinedCFrontend.OCaml

/-- `ROTL32(x, n)`. -/
@[inline] def rotl32 (x : UInt32) (n : UInt32) : UInt32 := (x <<< n) ||| (x >>> (32 - n))

/-- `MIX(h, d)` — hash.c. -/
@[inline] def mix (h d : UInt32) : UInt32 :=
  let d := d * 0xcc9e2d51
  let d := rotl32 d 15
  let d := d * 0x1b873593
  let h := h ^^^ d
  let h := rotl32 h 13
  h * 5 + 0xe6546b64

/-- `FINAL_MIX(h)` — hash.c. -/
@[inline] def finalMix (h : UInt32) : UInt32 :=
  let h := h ^^^ (h >>> 16)
  let h := h * 0x85ebca6b
  let h := h ^^^ (h >>> 13)
  let h := h * 0xc2b2ae35
  h ^^^ (h >>> 16)

/-- `caml_hash_mix_intnat(h, d)` on a 64-bit platform: `n = (d >> 32) ^ (d >> 63) ^ d` (arithmetic shifts), then
`MIX(h, n)`. -/
def mixIntnat (h : UInt32) (d : Int) : UInt32 :=
  -- the 64-bit two's-complement image of `d`, and its ARITHMETIC right shifts by 32 and 63
  let u : UInt64 := UInt64.ofNat (((d % 18446744073709551616) + 18446744073709551616) % 18446744073709551616).toNat
  let neg : Bool := (u >>> 63) == 1
  let ashr32 : UInt64 := if neg then (u >>> 32) ||| 0xFFFFFFFF00000000 else u >>> 32
  let ashr63 : UInt64 := if neg then 0xFFFFFFFFFFFFFFFF else 0
  let n : UInt32 := (ashr32 ^^^ ashr63 ^^^ u).toUInt32
  mix h n

/-- `caml_hash_mix_string(h, s)`: 32-bit little-endian blocks, then the 1–3 byte tail, then `h ^= len`. -/
def mixString (h : UInt32) (s : String) : UInt32 := Id.run do
  let b := s.toUTF8
  let len := b.size
  let mut h := h
  let mut i := 0
  while i + 4 ≤ len do
    let w : UInt32 := b[i]!.toUInt32 ||| (b[i+1]!.toUInt32 <<< 8) ||| (b[i+2]!.toUInt32 <<< 16) ||| (b[i+3]!.toUInt32 <<< 24)
    h := mix h w
    i := i + 4
  let rest := len % 4
  if rest ≠ 0 then
    let mut w : UInt32 := 0
    if rest = 3 then w := b[i+2]!.toUInt32 <<< 16
    if rest ≥ 2 then w := w ||| (b[i+1]!.toUInt32 <<< 8)
    w := w ||| b[i]!.toUInt32
    h := mix h w
  return h ^^^ len.toUInt32

/-- `Hashtbl.hash (x : int)` = `caml_hash 10 100 0 x` on an immediate integer: hash.c mixes the TAGGED word `v`
(`caml_hash_mix_intnat(h, v)` with `v = 2x + 1`), not `Long_val(v)`. -/
def hashInt (d : Int) : Nat := (finalMix (mixIntnat 0 (2 * d + 1)) &&& 0x3FFFFFFF).toNat

/-- `Hashtbl.hash (s : string)`. -/
def hashString (s : String) : Nat := (finalMix (mixString 0 s) &&& 0x3FFFFFFF).toNat

/-- The key's generic hash (`seeded_hash_param 10 100 0 key`): the two key types the frontend uses. -/
class CamlHash (α : Type) where
  camlHash : α → Nat
  /-- OCaml's polymorphic structural equality on the key (`compare k key = 0`). -/
  keyEq : α → α → Bool

instance : CamlHash Nat where
  camlHash n := hashInt n
  keyEq a b := a == b

instance : CamlHash String where
  camlHash := hashString
  keyEq a b := a == b

/-- `('a, 'b) Hashtbl.t`: the bucket array (each chain newest first), the entry count, the initial size. -/
structure Hashtbl (α β : Type) where
  data : Array (List (α × β))
  size : Nat
  initialSize : Nat

namespace Hashtbl

variable {α β γ : Type}

/-- `power_2_above 16 n`. -/
partial def power2Above (x n : Nat) : Nat := if x ≥ n then x else power2Above (x * 2) n

/-- `Hashtbl.create n` (non-randomised). -/
def create (n : Nat) : Hashtbl α β :=
  let s := power2Above 16 n
  { data := Array.replicate s [], size := 0, initialSize := s }

/-- `key_index h key` = `hash key land (Array.length h.data - 1)`. -/
def keyIndex [CamlHash α] (h : Hashtbl α β) (key : α) : Nat :=
  CamlHash.camlHash key &&& (h.data.size - 1)

/-- `insert_all_buckets` + `resize`: the new array is twice the old; old buckets are walked in order, each chain head
to tail, and every cell is APPENDED to its new bucket — chain order is preserved (the in-place variant). -/
def resize [CamlHash α] (h : Hashtbl α β) : Hashtbl α β := Id.run do
  let osize := h.data.size
  let nsize := osize * 2
  let mut ndata : Array (List (α × β)) := Array.replicate nsize []
  let h' : Hashtbl α β := { h with data := Array.replicate nsize [] }
  for i in [0:osize] do
    for cell in h.data[i]! do
      let nidx := h'.keyIndex cell.1
      ndata := ndata.modify nidx (fun l => cell :: l)   -- appended in reverse; reversed below
  ndata := ndata.map List.reverse
  return { h with data := ndata }

/-- `Hashtbl.add h key data`: cons on the bucket head; resize when `size > 2 * buckets`. -/
def add [CamlHash α] (h : Hashtbl α β) (key : α) (v : β) : Hashtbl α β :=
  let i := h.keyIndex key
  let h := { h with data := h.data.modify i (fun l => (key, v) :: l), size := h.size + 1 }
  if h.size > h.data.size * 2 then h.resize else h

/-- `Hashtbl.find_opt`: the newest binding of the key. -/
def findOpt [CamlHash α] (h : Hashtbl α β) (key : α) : Option β :=
  (h.data[h.keyIndex key]!.find? (fun c => CamlHash.keyEq c.1 key)).map (·.2)

/-- `Hashtbl.mem`. -/
def mem [CamlHash α] (h : Hashtbl α β) (key : α) : Bool := (h.findOpt key).isSome

/-- `Hashtbl.reset`: back to the initial size (a `clear` when the array already has it). -/
def reset (h : Hashtbl α β) : Hashtbl α β :=
  { data := Array.replicate h.initialSize [], size := 0, initialSize := h.initialSize }

/-- `Hashtbl.fold f h init`: buckets 0..n-1, each chain head first, `accu := f key data accu`. -/
def fold (h : Hashtbl α β) (f : α → β → γ → γ) (init : γ) : γ := Id.run do
  let mut acc := init
  for bucket in h.data do
    for (k, v) in bucket do
      acc := f k v acc
  return acc

/-- The bindings in `Hashtbl.iter` order (buckets 0..n-1, each chain head first). -/
def toListIterOrder (h : Hashtbl α β) : List (α × β) := Id.run do
  let mut acc : Array (α × β) := #[]
  for bucket in h.data do
    for c in bucket do
      acc := acc.push c
  return acc.toList

end Hashtbl

end RefinedCFrontend.OCaml
