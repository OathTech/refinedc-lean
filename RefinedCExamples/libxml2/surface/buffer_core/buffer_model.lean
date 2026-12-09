import RefinedC.Typing
import RefinedCExamples.libxml2.surface.buffer_core.generated_code
import RefinedCExamples.libxml2.surface.buffer_core.buffer_storage

/-!
The buffer boundary model, from c6abac5d: buf/proofs/api/api_extra.v.
The view of a buffer, its invariant, the shrink result and the ownership type
`bcBuffer`. The rules and the proof tail are in buffer_ops_{rules,tactics}.lean.
Project application code, BSD-3-Clause.
-/
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing Iris Iris.BI Iris.ProofMode
open RefinedCExamples.libxml2.surface.buffer_core.generated_code
open RefinedCExamples.libxml2.surface.buffer_core.buffer_storage
namespace RefinedCExamples.libxml2.surface.buffer_core.buffer_model

structure bcView where
  BCView ::
  bc_bytes : List Int
  bc_capacity : Int
  bc_address : Option loc
  bc_error : Int
  bc_static : Bool
export bcView (BCView bc_bytes bc_capacity bc_address bc_error bc_static)
def bc_failed (s : bcView) := decide (bc_error s ≠ 0)
def bcUsed (s : bcView) : Int := (bc_bytes s).length

-- Results of the query functions. No function here returns them; the shared pure tail `bc_pure_impl`
-- (buffer_ops_tactics.lean) names them in its unfolding list.
def bcUseResult (p : Option loc) (s : bcView) : Int :=
  match p with
  | none => 0
  | some _ => if bc_failed s then 0 else bcUsed s
def bcAvailResult (p : Option loc) (s : bcView) : Int :=
  match p with
  | none => 0
  | some _ => if bc_failed s then 0 else bc_capacity s - bcUsed s
def bcEmptyResult (p : Option loc) (s : bcView) : Int :=
  match p with
  | none => -1
  | some _ => if bc_failed s then -1 else if decide (bc_bytes s = []) then 1 else 0
def bcContentResult (p : Option loc) (s : bcView) : val :=
  match p with
  | none => NULL
  | some _ => if bc_failed s then NULL else
      match bc_address s with
      | none => NULL
      | some l => val_of_loc l
def bcEndResult (p : Option loc) (s : bcView) : val :=
  match p with
  | none => NULL
  | some _ => if bc_failed s then NULL else
      match bc_address s with
      | none => NULL
      | some l => val_of_loc (l offset{u8}ₗ bcUsed s)
def bcInvariant (s : bcView) (m : Option loc) (raw : List (Option Int)) (start flags : Int) : Prop :=
  0 ≤ start ∧ (0 ≤ bcUsed s ∧ bcUsed s ≤ bc_capacity s) ∧
  start + bc_capacity s < max_int size_t ∧
  bc_error s = Z.land flags 3 ∧ bc_static s = decide (Z.land flags 4 ≠ 0) ∧
  match m with
  | none => raw = [] ∧ start = 0 ∧ bc_bytes s = [] ∧ bc_address s = none
  | some base => start + bc_capacity s + 1 ≤ (raw.length : Int) ∧
      bc_address s = some (base offset{u8}ₗ start) ∧
      storageSlice raw start (bcUsed s + 1) = (bc_bytes s ++ [0]).map some
def bcShift (s : bcView) (n : Int) :=
  BCView ((bc_bytes s).drop n.toNat) (bc_capacity s - n)
    ((bc_address s).map (fun l => l offset{u8}ₗ n)) (bc_error s) (bc_static s)
def bcShrinkCount (p : Option loc) (s : bcView) (n : Int) : Int :=
  match p with
  | none => 0
  | some _ =>
    if bc_failed s then 0 else if decide (0 < n ∧ n ≤ bcUsed s) then n else 0
def bcShrinkView (p : Option loc) (s : bcView) (n : Int) := bcShift s (bcShrinkCount p s n)

section modern_buffer
variable {GF : BundledGFunctors} [TypeG GF] [MallocG GF]
def bcHeader (s : bcView) (m : Option loc) (raw : List (Option Int)) (start flags : Int) : RefinedType GF :=
  constrained (struct struct__xmlBuf [
    m @@ optionalO (fun base => ty_of_rty (&own (array_ptr u8 base start raw.length))) null,
    m @@ optionalO (fun base => ty_of_rty (&own (array_ptr u8 base 0 raw.length))) null,
    (match m with | none => 0 | some _ => bcUsed s) @@ int size_t,
    bc_capacity s @@ int size_t, (max_int size_t - 1) @@ int size_t, flags @@ int u32])
    iprop(⌜match m with | none => raw = [] ∧ start = 0 ∧ bcUsed s = 0 | some _ => True⌝ ∗
      ⌜bcInvariant s m raw start flags⌝)
def bcBuffer (s : bcView) : RefinedType GF :=
  ∃ₜ (m : Option loc), ∃ₜ (raw : List (Option Int)), ∃ₜ (start : Int), ∃ₜ (flags : Int),
    malloced (layout_of struct__xmlBuf).ly_size (bufOwned m flags raw (bcHeader s m raw start flags))
end modern_buffer
hint_opaque bcBuffer : typeclass_instances

end RefinedCExamples.libxml2.surface.buffer_core.buffer_model
