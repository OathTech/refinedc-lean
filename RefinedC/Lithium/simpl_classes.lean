import RefinedC.Lithium.base
import Iris.ProofMode
import Iris.Instances.IProp.Instance

/-!
FOLLOWED: RefinedC 2e89846b, lithium/simpl_classes.v (BSD, docs/licenses/RefinedC-BSD.txt): the one Lean module for the one Coq
file, item by item in the file's order. Upstream's `iris.base_logic.lib.iprop` is iris-lean's `Iris.Instances.IProp.Instance` (the BI instance of
`IProp`). The dictionary: `iProp Σ` ↦ `IProp GF`, a hint mode `-` ↦
`outParam`, a `!` mode an ordinary input, Coq's `if b then … else …` on a `bool` ↦ `bif … then … else …` (`Bool.cond`,
the same `match`), stdpp's `Symmetric R` ↦ Lean core's `Std.Symm R`; upstream's `Notation`s for the partial
applications of `SimplAndImpl` are `abbrev`s (the port's practice for a notation with arguments: `uninit`, `wand`);
every instance's priority is upstream's own hint cost as `(priority := 1001 - cost)` (`definitions.lean`). The
file's Ltac (`generate_simpl_and_impl_sym` with its `[simplsym R | x]` notation) is not ported (no use upstream;
its rows in `CORRESPONDENCE.md`).
-/

universe u

namespace RefinedC.Lithium
open _root_.Iris Iris.BI

variable {GF : BundledGFunctors}

/-! ## `[SimplExist]` and `[SimplForall]` (simpl_classes.v:7–13) -/

/-- simpl_classes.v:8; hint mode `+ ! -` (line 10): `Q` an output, `A` an ordinary input (no `!` mode in Lean).
Universe note: `A : Sort u` carries a universe parameter where upstream's `A : Type` floats under cumulativity
(`simpl_instances.v` states the class at `A := Type`, a `Type 1`, in `simpl_exist_type`, and at propositions, `x = x` and
`TCForall2 P l1 l2`, in `simpl_exist_eq` and `simpl_exist_TCForall2`). -/
class SimplExist (A : Sort u) (Q : outParam ((A → IProp GF) → IProp GF)) : Prop where
  simpl_exist (P : A → IProp GF) : Q P ⊢ iprop(∃ x : A, P x)

/-- simpl_classes.v:13 (no hint mode: every argument an input). -/
class SimplForall (T : Type) (n : Nat) (e : T → Prop) (Q : Prop) : Prop where
  simpl_forall_proof : Q → ∀ x, e x

/-! ## `[SimplImpl]` and `[SimplAnd]` (simpl_classes.v:15–66) -/

/-- simpl_classes.v:20: `changed = false` indicates that `P` should be introduced into the context in addition to `Ps`,
`safe = true` that the simplification preserves provability; hint mode `+ - - ! -` (line 26): `safe`, `changed` and
`Ps` outputs, `impl` and `P` inputs. -/
class SimplAndImpl (impl : Bool) (safe changed : outParam Bool) (P : Prop) (Ps : outParam Prop) : Prop where
  simpl_and_impl : bif safe then (P ↔ Ps) else bif impl then (P → Ps) else (Ps → P)

/-- simpl_classes.v:28: `Notation SimplImplUnsafe := (SimplAndImpl true false)`. -/
abbrev SimplImplUnsafe (changed : outParam Bool) (P : Prop) (Ps : outParam Prop) : Prop :=
  SimplAndImpl true false changed P Ps
/-- simpl_classes.v:29: `Notation SimplAndUnsafe := (SimplAndImpl false false true)`. -/
abbrev SimplAndUnsafe (P : Prop) (Ps : outParam Prop) : Prop := SimplAndImpl false false true P Ps
/-- simpl_classes.v:30: `Notation SimplImpl := (SimplAndImpl true true true)`. -/
abbrev SimplImpl (P : Prop) (Ps : outParam Prop) : Prop := SimplAndImpl true true true P Ps
/-- simpl_classes.v:31: `Notation SimplAnd := (SimplAndImpl false true true)`. -/
abbrev SimplAnd (P : Prop) (Ps : outParam Prop) : Prop := SimplAndImpl false true true P Ps
/-- simpl_classes.v:32: `Notation SimplBoth P Ps := (∀ b, SimplAndImpl b true true P Ps)`. -/
abbrev SimplBoth (P : Prop) (Ps : outParam Prop) : Prop := ∀ b, SimplAndImpl b true true P Ps

/-- simpl_classes.v:34. -/
theorem simpl_impl_unsafe_impl (changed safe : Bool) (P1 P2 T : Prop) [h : SimplAndImpl true safe changed P1 P2] :
    (bif changed then (P2 → T) else (P1 → P2 → T)) → (P1 → T) := by
  have hi := h.simpl_and_impl
  revert hi
  cases safe <;> cases changed <;> intro hi hT hp
  · exact hT hp (hi hp)
  · exact hT (hi hp)
  · exact hT hp (hi.1 hp)
  · exact hT (hi.1 hp)

/-- simpl_classes.v:38. -/
theorem simpl_and_unsafe (safe : Bool) (P1 P2 : Prop) [h : SimplAndImpl false safe true P1 P2] : P2 → P1 := by
  have hi := h.simpl_and_impl
  revert hi
  cases safe <;> intro hi hp
  · exact hi hp
  · exact hi.2 hp

/-- simpl_classes.v:42. -/
theorem simpl_and_unsafe_and (safe : Bool) (P1 P2 T : Prop) [SimplAndImpl false safe true P1 P2] :
    P2 ∧ T → P1 ∧ T :=
  fun ⟨hp, ht⟩ => ⟨simpl_and_unsafe safe P1 P2 hp, ht⟩

/-- simpl_classes.v:47; priority `| 1000`. -/
@[li_instance] instance (priority := 1001 - 1000) simpland_unsafe_not_neq {A : Sort u} (x y : A) : SimplAndUnsafe (¬ (x ≠ y)) (x = y) :=
  ⟨fun h hne => hne h⟩

/-- simpl_classes.v:53: to build the symmetric version of a lemma (`simpl_instances.v`'s `_sym` definitions). -/
theorem simpl_and_impl_sym {A : Sort u} (R : A → A → Prop) {a1 a2 : A} {Ps : Prop} {impl safe changed : Bool}
    [Std.Symm R] : SimplAndImpl impl safe changed (R a1 a2) Ps → SimplAndImpl impl safe changed (R a2 a1) Ps := by
  intro h
  have hi := h.simpl_and_impl
  refine ⟨?_⟩
  revert hi
  cases safe <;> cases impl <;> intro hi
  · exact fun hp => Std.Symm.symm _ _ (hi hp)
  · exact fun hr => hi (Std.Symm.symm _ _ hr)
  · exact ⟨fun hr => hi.1 (Std.Symm.symm _ _ hr), fun hp => Std.Symm.symm _ _ (hi.2 hp)⟩
  · exact ⟨fun hr => hi.1 (Std.Symm.symm _ _ hr), fun hp => Std.Symm.symm _ _ (hi.2 hp)⟩

/-- simpl_classes.v:59. -/
theorem simpl_both_sym {A : Sort u} (R : A → A → Prop) {a1 a2 : A} {Ps : Prop} [Std.Symm R] :
    SimplBoth (R a1 a2) Ps → SimplBoth (R a2 a1) Ps :=
  fun h b => simpl_and_impl_sym R (h b)

/-! ## The hint registrations of the file: the `Hint Mode`s of lines 10 and 26 -/

attribute [li_hint_mode + ! -] SimplExist
attribute [li_hint_mode + - - ! -] SimplAndImpl

end RefinedC.Lithium
