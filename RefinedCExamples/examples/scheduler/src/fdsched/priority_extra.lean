import RefinedC.Typing
import RefinedC.Caesium.builtins_specs

/-! RefinedC 2e89846b, scheduler/priority_extra.v. A 256-bit priority
bitmap is stored least-significant bit first in four consecutive words. -/
namespace RefinedCExamples.examples.scheduler.src.fdsched.priority_extra
open RefinedC.Caesium

abbrev num_priorities := max_int u8 + 1
abbrev num_msg_types := max_int u8 + 1

/-- The initializer's logical result. Keep the 256-element list folded while typing the loop. -/
@[irreducible] def empty_prio_bitmap : List Bool := List.replicate num_priorities.toNat false

/-- The words already cleared at a given iteration of the initialization loop. -/
@[irreducible] def cleared_words (n : Nat) : List Int := List.replicate n 0

def encode_prio_bitmap (bm : List Bool) : List Int :=
  let bits := bm.foldr (fun bit rest => bool_to_Z bit + 2 * rest) (0 : Int)
  [0, 1, 2, 3].map fun word => Z.land (Z.ones 64) (Z.shiftr bits (64 * word))

theorem encode_prio_bitmap_length (bm : List Bool) : (encode_prio_bitmap bm).length = 4 := rfl

open RefinedC.Lithium
hint_rewrite encode_prio_bitmap_length : lithium_rewrite

-- Upstream seals the encoding for clients after proving its equations.
attribute [irreducible] encode_prio_bitmap

def find_highest_prio (bm : List Bool) : Int :=
  (bm.findIdx? id).elim (-1) Int.ofNat

end RefinedCExamples.examples.scheduler.src.fdsched.priority_extra
