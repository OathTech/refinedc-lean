import RefinedC.Caesium.Context

/-! Port-only activation boundaries.

COPY: cerberus-caesium@b7c5a1fe3ae148e4f90c036a72b6045a85fde4bf,
CoreCaesium/CoreCaesium/Consumer.lean, the configuration through the safety predicate.
The proofs are unchanged. The declarations lost their prefix and moved to this
namespace, and the activation lost its unused occurrence tag [USER 2026-11-26].
Driver execution, failure reflection and transport interfaces stay downstream.
Copyright 2026 Oath Technologies. SPDX-License-Identifier: BSD-3-Clause
-/

namespace RefinedC.Adequacy
open RefinedC.Caesium

/-- A machine configuration: a runtime expression and a state. -/
structure Cfg where
  expr : runtime_expr
  store : state

/-- The caller context and installed frame identify a selected activation on a
path from its entry.
Authentication against an entry history is a separate interface obligation. -/
structure Activation where
  caller : List lang_ectx
  frame : runtime_function

/-- The step from `c` to `c'` is the matching return of the activation `μ` with the value `v`: under the caller's
context the frame's `Return (Val v)` becomes `v`, and the frame's stack slots are freed. -/
def Return (μ : Activation) (c c' : Cfg) (v : val) : Prop :=
  c.expr = fill μ.caller (to_rtstmt μ.frame (stmt.Return (Val v))) ∧
  c'.expr = fill μ.caller (of_val v) ∧
  free_blocks c.store.st_heap StackAlloc μ.frame.rf_locs c'.store.st_heap ∧
  c'.store.st_fntbl = c.store.st_fntbl

theorem return_is_step (μ : Activation) (c c' : Cfg) (v : val)
    (h : Return μ c c' v) : CStep c.expr c.store c'.expr c'.store := by
  obtain ⟨he, he', hf, ht⟩ := h
  have hs := (CStep.head (StmtStep _ _ _ _ _ _ _
    (ReturnS μ.frame c.store c'.store.st_heap v hf))).context μ.caller
  have hstore : { st_fntbl := c.store.st_fntbl, st_heap := c'.store.st_heap } = c'.store := by
    cases c' with
    | mk e s => cases s; simp_all
  simpa [he, he', hstore, of_val, to_rtexpr, coerce_rtexpr] using hs

/-- There is no exit constructor in the unchanged port. An approved relational
exit treatment must supply this relation; the consumer does not invent one. -/
abbrev Exit := Activation → Cfg → Cfg → Prop

/-- The step from `c` to `c'` ends the activation `μ`: its matching return, or an exit. -/
def Boundary (exits : Exit) (μ : Activation) (c c' : Cfg) : Prop :=
  (∃ v, Return μ c c' v) ∨ exits μ c c'

/-- The configurations reached from `c0` by steps none of which is a boundary of `μ`. -/
inductive Prefix (exits : Exit) (μ : Activation) (c0 : Cfg) : Cfg → Prop
  | refl : Prefix exits μ c0 c0
  | step {c c' : Cfg} : Prefix exits μ c0 c →
      CStep c.expr c.store c'.expr c'.store → ¬ Boundary exits μ c c' →
      Prefix exits μ c0 c'

/-- Safety of one activation: no configuration reached from `c0` before the activation `μ` crosses its boundary is
stuck. What happens after the boundary is not constrained. The conclusion of `function_adequacy` is this, at the
entry of an installed frame, with what holds at every matching return. -/
def SafeUntilBoundary (exits : Exit) (μ : Activation) (c0 : Cfg) : Prop :=
  ∀ c, Prefix exits μ c0 c → ¬ Stuck c.expr c.store

end RefinedC.Adequacy
