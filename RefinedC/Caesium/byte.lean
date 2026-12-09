/-
RefinedC/Caesium/byte.lean — the transcription of RefinedC `theories/caesium/byte.v` (upstream at 2e89846b, BSD:
docs/licenses/RefinedC-BSD.txt); each item's status is recorded in
RefinedC/Caesium/CORRESPONDENCE.md.
-/
import RefinedC.Caesium.base
set_option autoImplicit false

namespace RefinedC.Caesium

/-! Representation of a standard (8-bit) byte. -/

def bits_per_byte : Int := 8

/-- `Eval cbv in 2 ^ bits_per_byte` (the definition's body is the reduct). -/
def byte_modulus : Int := 256

structure byte where
  Byte ::
  byte_val : Int
  byte_constr : -1 < byte_val ∧ byte_val < byte_modulus
export byte (Byte byte_val byte_constr)

def byte0 : byte := { byte_val := 0, byte_constr := by decide }

instance byte_eq_dec : DecidableEq byte := fun b1 b2 =>
  if h : b1.byte_val = b2.byte_val then
    isTrue (by cases b1; cases b2; cases h; rfl)
  else
    isFalse (fun e => h (congrArg byte_val e))

theorem byte_eq (b1 b2 : byte) :
    b1 = b2 ↔ b1.byte_val = b2.byte_val := by
  constructor
  · intro h; cases h; rfl
  · intro h; cases b1; cases b2; cases h; rfl

end RefinedC.Caesium
