/-
RefinedC/Caesium/layout.lean — the transcription of RefinedC `theories/caesium/layout.v` (upstream at 2e89846b, BSD:
docs/licenses/RefinedC-BSD.txt); each item's status is recorded in
RefinedC/Caesium/CORRESPONDENCE.md.
-/
import RefinedC.Caesium.base
set_option autoImplicit false

namespace RefinedC.Caesium

/-! Representation of a type layout (byte size and alignment constraint). -/

structure layout where
  Layout ::
  ly_size : Nat
  ly_align_log : Nat
export layout (Layout ly_size ly_align_log)

def sizeof (ly : layout) : Nat := ly.ly_size
def ly_align (ly : layout) : Nat := 2 ^ ly.ly_align_log

deriving instance DecidableEq for layout
abbrev layout_dec_eq : DecidableEq layout := inferInstance

instance layout_inhabited : Inhabited layout :=
  ⟨Layout 0 0⟩

/-- Coq: `inj_countable'` through `(ly_size, ly_align_log) : nat * nat` (stdpp's `prod_countable`) — iris-lean's
`Pos.Countable` has no product instance at the pin, so the pair goes through its `List Nat` instance, in
`inj_countable`'s shape (`encode ∘ f`, `decode` then `g`). The code is unobservable: no theorem, computation or check
reads it (`RefinedC/Caesium/COUNTERPART-DICTIONARY.md`, `Countable`). -/
instance layout_countable : Pos.Countable layout where
  encode ly := Pos.Countable.encode [ly.ly_size, ly.ly_align_log]
  decode p := (Pos.Countable.decode p : Option (List Nat)) >>= fun
    | [sz, a] => some (Layout sz a)
    | _ => none
  decode_encode ly := by rw [Pos.Countable.decode_encode]; rfl

instance layout_le : SqSubsetEq layout := ⟨fun ly1 ly2 =>
  ly1.ly_size ≤ ly2.ly_size ∧
  ly1.ly_align_log ≤ ly2.ly_align_log⟩

instance layout_le_po : PreOrder (fun ly1 ly2 : layout => ly1 ⊑ ly2) :=
  @Std.IsPreorder.mk layout ⟨fun ly1 ly2 => ly1 ⊑ ly2⟩
    (fun _ => ⟨Nat.le_refl _, Nat.le_refl _⟩)
    (fun _ _ _ h1 h2 => ⟨Nat.le_trans h1.1 h2.1, Nat.le_trans h1.2 h2.2⟩)

def ly_offset (ly : layout) (n : Nat) : layout := {
  ly_size := ly.ly_size - n,
  -- Sadly we need to have the second argument to factor2 as we want
  -- that if l is aligned to x, then l + n * x is aligned to x for all n
  -- including 0.
  ly_align_log := min ly.ly_align_log (factor2 n ly.ly_align_log)
}

def ly_set_size (ly : layout) (n : Nat) : layout := {
  ly_size := n,
  ly_align_log := ly.ly_align_log
}

def ly_mult (ly : layout) (n : Nat) : layout := {
  ly_size := ly.ly_size * n,
  ly_align_log := ly.ly_align_log
}

def ly_with_align (sz : Nat) (align : Nat) : layout := {
  ly_size := sz,
  ly_align_log := factor2 align 0
}

/-- alignment of [max_align_t]
See https://en.cppreference.com/w/c/language/object#Alignment
This should be consistent with the implementation in Cerberus here:
https://github.com/rems-project/cerberus/blob/master/ocaml_frontend/ocaml_implementation.ml#L385 -/
def max_align_log : Nat := 3

def ly_max_align (sz : Nat) : layout := {
  ly_size := sz,
  ly_align_log := max_align_log
}

def layout_wf (ly : layout) : Prop := (ly_align ly : Int) ∣ (ly.ly_size : Int)

theorem layout_wf_mod (ly : layout) :
    Z.modulo (ly.ly_size : Int) (ly_align ly : Int) = 0 → layout_wf ly := by
  intro h
  unfold layout_wf
  rw [Z.modulo, Int.fmod_eq_emod_of_nonneg _ (Int.natCast_nonneg _)] at h
  exact Int.dvd_of_emod_eq_zero h

class LayoutWf (ly : layout) : Prop where
  layout_wf_wf : layout_wf ly
-- `Global Hint Extern 0 (LayoutWf _) => refine (layout_wf_mod _ _); done` and `=> unfold LayoutWf; done`
-- (layout.v:92–93): instance-search automation running tactics — no Lean counterpart; recorded under P-4.

/-- Class required because the combinators of layout are made typeclass opaque
   later, so TCEq does not work. -/
class LayoutEq (ly1 ly2 : layout) : Prop where
  layout_eq : ly1 = ly2

/-- `Global Hint Extern 0 (LayoutEq _ _) => exact: eq_refl`: the reflexive instance. Instance search resolves it up to
instance transparency where Coq's `exact`-guarded hint resolves up to conversion (`LayoutEq (ly_mult ⟨1,0⟩ 1) ⟨1,0⟩` is not
synthesised, though `⟨rfl⟩` proves it) — recorded in the ledger's P-4; the typing port decides whether it needs more. -/
instance (ly : layout) : LayoutEq ly ly := ⟨rfl⟩

/-! Notations for specific layouts -/
def void_layout : layout := { ly_size := 0, ly_align_log := 0 }

def mk_array_layout := ly_mult

/-! Lemmas about [layout] -/

theorem ly_align_log_ly_align_eq_iff (ly1 ly2 : layout) :
    ly_align_log ly1 = ly_align_log ly2 ↔ ly_align ly1 = ly_align ly2 := by
  unfold ly_align
  constructor
  · intro h; rw [h]
  · intro h
    exact Nat.le_antisymm ((Nat.pow_le_pow_iff_right (by decide)).mp (Nat.le_of_eq h))
      ((Nat.pow_le_pow_iff_right (by decide)).mp (Nat.le_of_eq h.symm))

theorem ly_align_log_ly_align_le_iff (ly1 ly2 : layout) :
    (ly_align_log ly1 ≤ ly_align_log ly2 ↔ ly_align ly1 ≤ ly_align ly2) := by
  unfold ly_align
  exact (Nat.pow_le_pow_iff_right (by decide)).symm

theorem ly_size_ly_with_align (m n : Nat) :
    ly_size (ly_with_align m n) = m := rfl

theorem ly_align_ly_with_align (m n : Nat) :
    ly_align (ly_with_align m n) = keep_factor2 n 1 := by
  unfold ly_with_align keep_factor2 factor2 ly_align
  cases factor2' n <;> simp

theorem ly_align_ly_offset (ly : layout) (n : Nat) :
    ly_align (ly_offset ly n) = min (ly_align ly) (keep_factor2 n (ly_align ly)) := by
  unfold ly_offset keep_factor2 factor2 ly_align
  cases h : factor2' n with
  | none => simp
  | some n' =>
    simp only [Option.map_some, Option.getD_some]
    by_cases hle : ly.ly_align_log ≤ n'
    · rw [Nat.min_eq_left hle, Nat.min_eq_left (Nat.pow_le_pow_right (n := 2) (by decide) hle)]
    · have hlt : n' ≤ ly.ly_align_log := Nat.le_of_not_le hle
      rw [Nat.min_eq_right hlt, Nat.min_eq_right (Nat.pow_le_pow_right (n := 2) (by decide) hlt)]

theorem ly_size_ly_set_size (ly : layout) (n : Nat) :
    ly_size (ly_set_size ly n) = n := rfl

theorem ly_align_ly_set_size (ly : layout) (n : Nat) :
    ly_align (ly_set_size ly n) = ly_align ly := rfl

end RefinedC.Caesium
