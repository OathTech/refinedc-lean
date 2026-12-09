import RefinedC.Lithium.definitions
import RefinedC.Lithium.simpl_classes
import RefinedC.Lithium.solvers
import RefinedC.Caesium.bitfield

/-!
FOLLOWED: RefinedC 2e89846b, caesium/bitfield.v:260–371 (BSD, docs/licenses/RefinedC-BSD.txt): the Lithium-dependent tail of
the port's `bitfield.v`, the recorded split (`RefinedC/Caesium/CORRESPONDENCE.md`'s rows, "the Lithium package's": the Iris-free
port omits it), item by item in the file's order over the port's `bf_*`, `normalize_bitfield_eq` and
`NormalizeBitfield`. The rewrite set `bitfield_rewrite` (`Create HintDb bitfield_rewrite discriminated`, line 260, and
its eighteen `#[export] Hint Rewrite … [using can_solve | lia] : bitfield_rewrite` entries, lines 262–282) as the
`autorewrite` counterpart reads a set — `register_simp_attr` and `hint_rewrite … : bitfield_rewrite` with each entry's
`using` tactic, as `normalize.lean` registers `lithium_rewrite`; the Iris-free port's `bitfield_rewrite` tactic macro
(`RefinedC/Caesium/bitfield.lean`) stays its own stand-in. The Ltac `normalize_bitfield` (line 285: `autorewrite with
bitfield_rewrite; exact: eq_refl`) with its front; the `iProp` definition `normalize_bitfield` (line 289), through
which `typing/bitfield.v`'s arithmetic rules state their continuation; `li_normalize_bitfield_tac` with its
`Hint Extern 10 … : li_entails` (lines 292–301); `simpl_and_normalize_bitfield`; the `Hint Extern 10 (NormalizeBitfield
_ _) => normalize_bitfield : typeclass_instances` (line 316); the `SimplAnd`/`SimplBoth`/`SimplAndUnsafe` instances
`bf_range_empty_nil_inst` … `bf_cons_eq` (lines 321–371) at upstream's costs. With the
tactic and its two hints, `NormalizeBitfield 0 0` closes here as under upstream's `typeclasses eauto`.
-/

namespace RefinedC.Lithium
open RefinedC.Caesium _root_.Iris Iris.BI

variable {GF : BundledGFunctors}

/-! caesium/bitfield.v:260: `Create HintDb bitfield_rewrite discriminated` — the set is registered in `base.lean` beside
`lithium_rewrite` (Lean-forced placement: a simp attribute is usable only from the module after its registration) and
populated here by the file's `Hint Rewrite` lines as `hint_rewrite` entries with their `using` tactics (the
`autorewrite` counterpart's table, `liRewriteEntries`). -/

-- bitfield.v:262–264: `bf_land_nil`; `bf_land_mask_cons using can_solve`; `bf_land_mask_flip using can_solve`.
hint_rewrite bf_land_nil : bitfield_rewrite
hint_rewrite using can_solve bf_land_mask_cons bf_land_mask_flip : bitfield_rewrite
-- bitfield.v:266–274: `bf_lor_nil_l`; `bf_lor_nil_r`; the seven `bf_lor_*` entries `using lia`.
hint_rewrite bf_lor_nil_l bf_lor_nil_r : bitfield_rewrite
hint_rewrite using lia bf_lor_update bf_lor_update_ne bf_lor_mask_cons_l bf_lor_mask_cons_ne_l bf_lor_mask_cons_r
  bf_lor_mask_cons_ne_r bf_lor_mask_cons : bitfield_rewrite
-- bitfield.v:276–278: `bf_slice_nil`; `bf_slice_cons using can_solve`; `bf_slice_cons_ne using lia`.
hint_rewrite bf_slice_nil : bitfield_rewrite
hint_rewrite using can_solve bf_slice_cons : bitfield_rewrite
hint_rewrite using lia bf_slice_cons_ne : bitfield_rewrite
-- bitfield.v:280–282: `bf_update_nil`; `bf_update_cons using can_solve`; `bf_update_cons_ne using lia`.
hint_rewrite bf_update_nil : bitfield_rewrite
hint_rewrite using can_solve bf_update_cons : bitfield_rewrite
hint_rewrite using lia bf_update_cons_ne : bitfield_rewrite

open Lean Elab Meta Tactic in
/-- caesium/bitfield.v:285: `Ltac normalize_bitfield := autorewrite with bitfield_rewrite; exact: eq_refl` — the
`autorewrite` counterpart over the set above (each conditional entry's side condition by its `using` tactic), then the
port's `exact: eq_refl` (`liExactEqRefl`: the goal `bv = ?norm`, its right side assigned the rewritten left). Named
`normalize_bitfield_ltac` here: Coq keeps its Ltac and its Gallina in separate namespaces, where the definition
`normalize_bitfield` below holds the name (an elaboration artefact, not mirrored); the tactic front is
`normalize_bitfield`. -/
def normalize_bitfield_ltac : TacticM Unit := focus <| withMainContext do
  liAutorewrite `bitfield_rewrite
  liExactEqRefl

open Lean Elab Tactic in
scoped elab (name := normalize_bitfield_tactic) "normalize_bitfield" : tactic => withoutRecover normalize_bitfield_ltac

/-- caesium/bitfield.v:289: `Definition normalize_bitfield {Σ} (bv : Z) (T : Z → iProp Σ) : iProp Σ := T bv`;
`Typeclasses Opaque` (line 290): a `def`. -/
def normalize_bitfield (bv : Int) (T : Int → IProp GF) : IProp GF := T bv

/-- caesium/bitfield.v:292: `li_normalize_bitfield_tac`. -/
theorem li_normalize_bitfield_tac (Δ : IProp GF) (M : LiModal GF) (bv norm : Int) (T : Int → IProp GF)
    (h : bv = norm) (hs : LiEntailsShelved Δ M (T norm)) : LiEntails Δ M (li_tactic (normalize_bitfield bv) T) := by
  subst h
  exact ⟨hs⟩

open Lean Elab Meta Tactic in
/-- caesium/bitfield.v:300: `Global Hint Extern 10 (LiEntails _ _ (li_tactic (normalize_bitfield _) _)) => eapply
li_normalize_bitfield_tac; [normalize_bitfield|shelve] : li_entails` — `eapply` ↦ `apply` with the lemma's `norm`
and its premises left as metavariables, the equation `bv = ?norm` closed by `normalize_bitfield`, the premise
`LiEntailsShelved Δ M (T ?norm)` shelved (out of the list, natural, for `unshelve_li_entails`), as `li_vm_compute_hint`
(`solvers.lean`) does for its `li_tactic`; single-success (`normalize_bitfield` is deterministic). -/
@[li_hint_extern 10 (LiEntails _ _ (li_tactic (normalize_bitfield _) _)) : li_entails, li_extern_single_success]
def li_normalize_bitfield_hint : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let gs ← liHost .apply (g.apply (← mkConstWithFreshMVarLevels ``li_normalize_bitfield_tac))
  let mut eq? : Option MVarId := none
  let mut sh? : Option MVarId := none
  for g' in gs do
    let ty := (← instantiateMVars (← g'.getType)).consumeMData
    if ty.isAppOfArity ``Eq 3 then eq? := some g'
    else if ty.isAppOf ``LiEntailsShelved then sh? := some g'
  let some geq := eq? | throwError "li_normalize_bitfield_hint: the equation expected"
  let some gsh := sh? | throwError "li_normalize_bitfield_hint: the shelved premise expected"
  setGoals [geq]
  normalize_bitfield_ltac  -- the equation closed, the list empty
  gsh.setKind .natural
  setGoals []

/-- caesium/bitfield.v:312: `SimplAnd (normalize_bitfield_eq bv norm) (norm' = norm)` under `NormalizeBitfield bv norm'`
and `IsEx norm`; cost 2. The `norm'` the premise determines is not fixed by the head (Coq's `!`-free mode admits the
evar): `NormalizeBitfield`'s second argument is a `semiOutParam`. -/
@[li_instance] instance (priority := 1001 - 2) simpl_and_normalize_bitfield (bv norm norm' : Int) [h : NormalizeBitfield bv norm']
    [IsEx norm] : SimplAnd (normalize_bitfield_eq bv norm) (norm' = norm) :=
  ⟨by
    have hn : bv = norm' := h.normalize_bitfield_proof
    show (bv = norm) ↔ (norm' = norm)
    rw [hn]⟩

open Lean Elab Meta Tactic in
/-- caesium/bitfield.v:316: `Global Hint Extern 10 (NormalizeBitfield _ _) => normalize_bitfield : typeclass_instances`.
Lean-forced: Coq's `exact: eq_refl` closes the definitional class `NormalizeBitfield bv norm := bv = norm` (one field,
a definition); the port's class is a structure, so its constructor is applied first — the goal `bv = ?norm`
underneath, the same term `normalize_bitfield` then rewrites and closes — as `can_solve_hint` refines `CanSolve`
(`solvers.lean`) and `li_entails_shelve_hint` applies `LiEntailsShelve.mk` (`definitions.lean`); single-success. The
test (`NormalizeBitfield 0 0` by `typeclasses eauto`) is
`RefinedCTest/Search/UpstreamReplays.lean`'s (the engine and the counterparts registered there). -/
@[li_hint_extern 10 (NormalizeBitfield _ _) : typeclass_instances, li_extern_single_success]
def normalize_bitfield_hint : TacticM Unit := withMainContext do
  let ty := (← instantiateMVars (← getMainTarget)).consumeMData
  unless ty.isAppOfArity ``NormalizeBitfield 2 do liNoMatch m!"normalize_bitfield_hint: {ty} is not a `NormalizeBitfield` goal"
  discard <| liNotypeclassesRefine (← liConstApp ``NormalizeBitfield.mk #[])
  normalize_bitfield_ltac

/-- caesium/bitfield.v:324: side condition `∀ i ∈ I, Z.testbit bv i = false`; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) bf_range_empty_nil_inst (a k : Int) : SimplAnd (bf_range_empty a k bf_nil) True :=
  ⟨⟨fun _ => trivial, fun _ => bf_range_empty_nil a k⟩⟩

/-- caesium/bitfield.v:331 (`0 ≤ x < 2^k` ↦ `0 ≤ x ∧ x < Z.pow 2 k`, the dictionary); cost 3 (its three `CanSolve`
premises). -/
@[li_instance] instance (priority := 1001 - 3) bf_range_empty_cons_inst (a k x l a' k' : Int)
    [h1 : CanSolve (0 ≤ a ∧ 0 ≤ k ∧ 0 ≤ a' ∧ 0 ≤ k')] [h2 : CanSolve (0 ≤ x ∧ x < Z.pow 2 k)]
    [h3 : CanSolve (a + k ≤ a' ∨ a' + k' ≤ a)] :
    SimplAnd (bf_range_empty a' k' (bf_cons a k x l)) (bf_range_empty a' k' l) :=
  ⟨have ⟨ha, hk, ha', hk'⟩ := h1.can_solve_proof
   bf_range_empty_cons a k x l a' k' ha hk ha' hk' h2.can_solve_proof h3.can_solve_proof⟩

/-- caesium/bitfield.v:345: simplify singleton data list `=`/`≠` 0; cost 1. -/
@[li_instance] instance (priority := 1001 - 1) bf_cons_singleton_z (a k x : Int) [h : CanSolve (0 ≤ a)] :
    SimplBoth (0 = bf_cons a k x bf_nil) (x = 0) :=
  fun _ => ⟨(eq_comm.trans (bf_cons_singleton_z_iff a k x h.can_solve_proof))⟩

/-- caesium/bitfield.v:351: `simpl_both_sym (=) (bf_cons_singleton_z a k x)`, an `Existing Instance` at `| 5`. -/
@[li_instance] instance (priority := 1001 - 5) bf_cons_singleton_z_sym (a k x : Int) [CanSolve (0 ≤ a)] :
    SimplBoth (bf_cons a k x bf_nil = 0) (x = 0) :=
  simpl_both_sym Eq (bf_cons_singleton_z a k x)

/-- caesium/bitfield.v:355; cost 1. -/
@[li_instance] instance (priority := 1001 - 1) bf_cons_singleton_nz_1 (a k x : Int) [h : CanSolve (0 ≤ a)] :
    SimplBoth (bf_cons a k x bf_nil ≠ 0) (x ≠ 0) :=
  fun _ => ⟨bf_cons_singleton_nz_iff a k x h.can_solve_proof⟩

/-- caesium/bitfield.v:361; cost 1. -/
@[li_instance] instance (priority := 1001 - 1) bf_cons_singleton_nz_2 (a k x : Int) [h : CanSolve (0 ≤ a)] :
    SimplBoth (0 ≠ bf_cons a k x bf_nil) (x ≠ 0) :=
  fun _ => ⟨(ne_comm.trans (bf_cons_singleton_nz_iff a k x h.can_solve_proof))⟩

/-- caesium/bitfield.v:369: simplify data list equality; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) bf_cons_eq (a k x1 l1 x2 l2 : Int) :
    SimplAndUnsafe (bf_cons a k x1 l1 = bf_cons a k x2 l2) (x1 = x2 ∧ l1 = l2) :=
  ⟨fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩

end RefinedC.Lithium
