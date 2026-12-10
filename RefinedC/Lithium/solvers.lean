import RefinedC.Lithium.hooks
import RefinedC.Lithium.simpl_classes
import RefinedC.Lithium.pure_definitions
import RefinedC.Lithium.normalize
import RefinedC.Lithium.proof_state
import Lean

/-!
# `lithium/solvers.v` — the pure solvers

One Lean metaprogram per `Ltac` definition and `Tactic Notation` of the upstream
(`theories/lithium/solvers.v`), of the same name and role with upstream's signature under the Ltac
dictionary (`proof_state.lean`), in the file's order under upstream's headings, with the file's lemma and definition
and the solver counterparts (`lia`, `naive_solver`, `eauto`, `fast_done`, stdpp's `learn_hyp` and
`no_new_unsolved_evars`); `naive_solver` and `eauto` are counterpart refs with fronts here.
-/

namespace RefinedC.Lithium
open scoped RefinedC.Caesium
open Lean Elab Meta Tactic
universe u

/-! ## stdpp's `fast_done` and `done` as counterparts (stdpp `tactics.v:68–104`)

stdpp is a dependency, not ported: each arm of its tactic gets the host's procedure, the control flow transcribed, the
arms on their ledger rows (`RefinedC/Lithium/CORRESPONDENCE.md`, the `primitive` rows `fast_done`, `done`). The arms:
`eassumption` ↦ `assumption` (Lean's unifies with the goal's metavariables as `eassumption` does); `symmetry` ↦ `symm`;
`apply not_symmetry` ↦ `apply Ne.symm` (the shim: stdpp's lemma is over any `Symmetric` relation, the host's over `≠`,
the negated relation of the fragment); `reflexivity` ↦ `liReflexivity` (`rfl`, then `Std.Refl.refl` where the host finds `Std.Refl R`, Coq's `Reflexive` resolution); `trivial` ↦ `liTrivial` (the shim: the host's `trivial`
without its `decide` arm, which Coq's `trivial` — the cost-0 hints — has no counterpart of); `intros` ↦ `liIntros`;
`discriminate` ↦ `liDiscriminate` (Coq's: `repeat intro`, then each hypothesis `a = b` with `a`, `b` reducing to
distinct constructors); `contradiction` ↦ `liContradiction` (the host's `contradiction`; both read their extension
points); `split` ↦ `liSplit`; `destruct_clear H as [? [=]]` on
`H : is_Some None` ↦ `cases` on the existential and `liDiscriminate` on its equation (the `[=]` pattern's discrimination); `case H; clear H; fast_done` on
`H : ¬_` ↦ `exfalso; apply H; clear H; fast_done` (`case` on a negation leaves its premise), over each such
hypothesis as upstream's `match goal` does, `≠` counted as a negation (Coq's `a ≠ b` is the notation `¬ a = b`). An
observable difference found on a goal of the fragment is a finding for the row. -/

/-! The ref-reading definitions `liReflexivity`, `liSymmetry`, `liEassumption`, `liAssumption` are
`tactics.lean`'s, beside their refs (`lvar.lean`'s hint reads `liEassumption`
and imports no solver). -/

/-- stdpp `tactics.v:68`: `fast_done := solve [ eassumption | symmetry; eassumption | apply not_symmetry; eassumption |
reflexivity ]`: the extension point `li_fast_done_ref` (the realisation
`RefinedC/Tactics/Closing.lean`'s `fastDoneTactic`, the four arms over the port's `liEassumption`, `liSymmetry`
and `liReflexivity` with `apply not_symmetry` ↦ `apply Ne.symm`; the default unsupported capability, class 2), one
`fast_done` record per call, the arms' records inside it. -/
def fast_done : TacticM Unit := liTacticCall `fast_done do (← li_fast_done_ref.get)

scoped elab (name := fast_done_tactic) "fast_done" : tactic => withoutRecover fast_done

/-! ## Coq's `trivial` and the `core` hint database it consults

Coq's `trivial` (`tactics/auto.ml`, `trivial_fail_db`) is `first [assumption | intro; trivial | h₁ | … | hₙ]` with every
hint `hᵢ` complete (it closes the goal or fails): the local hints — each hypothesis whose type is a product with every
binder in its conclusion, a hint of cost 0 (`make_resolve_hyp`: no premise, no missing argument) applied by
`simple apply` — then the `core` databases' hints of cost 0 for the goal's head constant, in the databases' order
(a goal with a bound head consults none). The `core` database is the dependencies' (Coq's `Init`, stdpp, Iris):
each cost-0 hint RefinedC's context holds (`Print HintDb core` under the switch: 66 of 143) is a row of the ledger's
`core` table (`CORRESPONDENCE.md`) — carried here in upstream's two kinds: `Hint Resolve c` ↦ `@[li_hint_resolve 0
(pattern) : core] theorem c' : … := …`, the registration carrying the term `c'` (the counterpart of `c`, its statement the
upstream lemma's), which `trivial`'s counterpart applies through its conclusion's unification with the goal (Coq's `Res_pf`;
an extern with `exact c'` as its body would read an ill-typed `c'`'s "type mismatch" as the ordinary failure); `Hint Extern 0 (p) => t`
↦ `@[li_hint_extern 0 (p) : core] def … : TacticM Unit` with `t`'s counterpart as its body — in the order `Print HintDb
core` lists them, which is the search order; or parked, with the reason, where the fragment never meets the relation or
the host has no counterpart. The proof-mode hints (Iris's, on `envs_entails`) follow `done`, which one of them calls. -/

create_hint_db core

/-! The realisation of `trivial` — `liHintHead`, `liCoreHints`, `liHintPatternMatches`, `liRunHint`,
`liSimpleApplyComplete`, `liTrivialLocalHints`, `liTrivialCore` — is `RefinedC/Tactics/Closing.lean`'s
(`trivialTactic`, registered into `li_trivial_ref`); `liTrivial` (`tactics.lean`) reads the
ref under the counterpart wrapper. The `core` hint registrations below stay here: upstream facts, read by the counterpart
through `base.lean`'s accessors. -/

/-! ### The `core` hints of cost 0 on pure goals (Coq's `Init`, stdpp), in `Print HintDb core`'s order per head -/

/-- stdpp `base.v:277`: `Hint Extern 0 (_ = _) => reflexivity : core` — Coq's `reflexivity`, `liReflexivity`. -/
@[li_hint_extern 0 (_ = _) : core]
def eq_reflexivity_hint : TacticM Unit := liReflexivity

/-- stdpp `base.v:1499`: `Hint Extern 0 (_ ⊑ _) => reflexivity : core` — Coq's `reflexivity` resolves `Reflexive (⊑)`
through the type's `PreOrder` instance (`layout_le_po`, `RefinedC/Caesium/layout.lean`: the counterpart of `PreOrder R` is core's
`Std.IsPreorder` at the `LE` instance `⟨R⟩`), not `eq`'s reflexivity: here the `PreOrder (fun x y : A => x ⊑ y)`
instance found by the host's synthesis (a dependency class outside the engine's tables, the dictionary's modes entry)
and its `le_refl` at the goal's left side given to `exact`, so a goal `a ⊑ a` with the sides convertible is closed,
any other `⊑` goal fails ordinarily as upstream's `reflexivity` does (`exact`'s unification), and a type without a
`PreOrder` instance fails ordinarily too (upstream's `reflexivity` finds no `Reflexive`). -/
@[li_hint_extern 0 (_ ⊑ _) : core]
def sqsubseteq_reflexivity_hint : TacticM Unit := liTacticCall `reflexivity <| withMainContext do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData
  unless t.isAppOfArity ``RefinedC.Caesium.SqSubsetEq.sqsubseteq 4 do liNoMatch m!"the hint's pattern: not `_ ⊑ _`"
  let A := t.getArg! 0
  let inst := t.getArg! 1
  -- `Reflexive (⊑)` through `PreOrder (⊑)`, the relation as the instance's `fun x y => x ⊑ y`
  let rel := Expr.lam `x A (Expr.lam `y A (mkAppN (mkConst ``RefinedC.Caesium.SqSubsetEq.sqsubseteq) #[A, inst, .bvar 1, .bvar 0]) .default) .default
  let po ← liHost .synth (synthInstance (← mkAppM ``RefinedC.Caesium.PreOrder #[rel]))
  let pf ← mkAppOptM ``Std.IsPreorder.le_refl #[some A, some (← mkAppM ``LE.mk #[rel]), some po, some (t.getArg! 2)]
  liExact pf

/-- Coq `Init/Peano.v:138`: `Hint Resolve mult_n_Sm : core` (`n * m + n = n * S m` ↦ `Nat.mul_succ`, reversed). -/
@[li_hint_resolve 0 ((_ : Nat) * _ + _ = _ * Nat.succ _) : core]
theorem mult_n_Sm_hint (n m : Nat) : n * m + n = n * Nat.succ m := (Nat.mul_succ n m).symm

/-- Coq `Init/Peano.v:131`: `Hint Resolve mult_n_O : core` (`0 = n * 0` ↦ `Nat.mul_zero`, reversed). -/
@[li_hint_resolve 0 ((0 : Nat) = _ * 0) : core]
theorem mult_n_O_hint (n : Nat) : 0 = n * 0 := (Nat.mul_zero n).symm

/-- Coq `Init/Peano.v:119`: `Hint Resolve plus_n_Sm : core` (`S (n + m) = n + S m` ↦ `Nat.add_succ`, reversed). -/
@[li_hint_resolve 0 (Nat.succ ((_ : Nat) + _) = _ + Nat.succ _) : core]
theorem plus_n_Sm_hint (n m : Nat) : Nat.succ (n + m) = n + Nat.succ m := (Nat.add_succ n m).symm

/-- Coq `Init/Logic.v:397`: `Hint Resolve eq_refl : core` (`Eq.refl`). -/
@[li_hint_resolve 0 (_ = _) : core]
theorem eq_refl_hint {α : Sort u} (a : α) : a = a := Eq.refl a

/-- Coq `Init/Peano.v:107`: `Hint Resolve plus_n_O : core` (`n = n + 0` ↦ `Nat.add_zero`, reversed). -/
@[li_hint_resolve 0 ((_ : Nat) = _ + 0) : core]
theorem plus_n_O_hint (n : Nat) : n = n + 0 := (Nat.add_zero n).symm

/-- Coq `Init/Logic.v:395`: `Hint Resolve I : core` (`True.intro`). -/
@[li_hint_resolve 0 (True) : core]
theorem I_hint : True := True.intro

/-- Coq `Init/Peano.v:172`: `Hint Resolve le_n : core` (`n <= n` on `nat` ↦ `Nat.le.refl`). -/
@[li_hint_resolve 0 ((_ : Nat) ≤ _) : core]
theorem le_n_hint (n : Nat) : n ≤ n := Nat.le.refl

/-- stdpp `numbers.v`: `Hint Extern 0 (_ ≤ _)%N => reflexivity : core` (`N` ↦ `Nat`, the dictionary) — Coq's
`reflexivity`, `liReflexivity` (its `Std.Refl` row for `Nat`'s order). -/
@[li_hint_extern 0 ((_ : Nat) ≤ _) : core]
def N_le_reflexivity_hint : TacticM Unit := liReflexivity

/-- stdpp `option.v`: `Hint Resolve is_Some_None : core` (`¬ is_Some None` ↦ `RefinedC.Lithium.is_Some_None`, `base.lean`'s
counterpart). -/
@[li_hint_resolve 0 (¬ RefinedC.Caesium.is_Some none) : core]
theorem is_Some_None_hint {A : Type} : ¬ RefinedC.Caesium.is_Some (none : Option A) := is_Some_None

/-- Coq `Init/Peano.v:87`: `Hint Resolve n_Sn : core` (`n ≠ S n` ↦ `Nat.succ_ne_self`, reversed). -/
@[li_hint_resolve 0 (¬ (_ : Nat) = _ + 1) : core]
theorem n_Sn_hint (n : Nat) : ¬ n = n + 1 := (Nat.succ_ne_self n).symm

/-- Coq `Init/Peano.v:80`: `Hint Resolve O_S : core` (`0 ≠ S n` ↦ `Nat.succ_ne_zero`, reversed). -/
@[li_hint_resolve 0 (¬ (0 : Nat) = _ + 1) : core]
theorem O_S_hint (n : Nat) : ¬ 0 = n + 1 := (Nat.succ_ne_zero n).symm

/-- stdpp `tactics.v:81`: `Hint Extern 0 (is_Some _) => eexists; fast_done : core` (`eexists` ↦ `liEexists`, the witness
a metavariable `fast_done`'s `reflexivity` assigns). -/
@[li_hint_extern 0 (RefinedC.Caesium.is_Some _) : core]
def is_Some_hint : TacticM Unit := do
  liEexists
  fast_done

/-- Coq `Lists/ListDef.v`: `Hint Resolve Forall_nil : core` (`Forall P []` ↦ `List.forall_mem_nil`, the dictionary's
constructor). -/
@[li_hint_resolve 0 (RefinedC.Caesium.Forall _ []) : core]
theorem Forall_nil_hint {A : Type} (P : A → Prop) : RefinedC.Caesium.Forall P [] := List.forall_mem_nil P

/-- Coq `Lists/List.v`: `Hint Resolve Forall2_nil : core` (`Forall2 R [] []` ↦ `List.Forall₂.nil`). -/
@[li_hint_resolve 0 (RefinedC.Caesium.Forall2 _ [] []) : core]
theorem Forall2_nil_hint {A B : Type} (R : A → B → Prop) : RefinedC.Caesium.Forall2 R [] [] := List.Forall₂.nil

/-- Coq `Sorting/Permutation.v`: `Hint Resolve perm_nil : core` (`[] ≡ₚ []` ↦ `List.Perm.nil`). -/
@[li_hint_resolve 0 (List.Perm [] []) : core]
theorem perm_nil_hint {A : Type} : List.Perm ([] : List A) [] := List.Perm.nil

/-- Coq `Sorting/Permutation.v`: `Hint Resolve Permutation_refl : core` (`l ≡ₚ l` ↦ `List.Perm.refl`). -/
@[li_hint_resolve 0 (List.Perm _ _) : core]
theorem Permutation_refl_hint {A : Type} (l : List A) : List.Perm l l := List.Perm.refl l

/-- stdpp `base.v:562`: `Hint Extern 0 (_ ↔ _) => symmetry; assumption : core`. -/
@[li_hint_extern 0 (_ ↔ _) : core]
def iff_symmetry_hint : TacticM Unit := do
  liSymmetry; liEassumption

/-- stdpp `base.v:561`: `Hint Extern 0 (_ ↔ _) => reflexivity : core` (`liReflexivity`). -/
@[li_hint_extern 0 (_ ↔ _) : core]
def iff_reflexivity_hint : TacticM Unit := liReflexivity

/-- stdpp `base.v`: `Hint Extern 0 (_ ## _) => symmetry; eassumption : core` (`eassumption` ↦ `assumption`, which
unifies; iris-lean's `##` with its `@[symm]` lemmas). -/
@[li_hint_extern 0 (Iris.Std.Disjoint.disjoint _ _) : core]
def disjoint_symmetry_hint : TacticM Unit := do
  liSymmetry; liEassumption

/-- stdpp `coPset.v`: `Hint Resolve coPset_top_subseteq : core` (`X ⊆ ⊤` ↦ iris-lean's `CoPset.subseteq_top`). -/
@[li_hint_resolve 0 (_ ⊆ (⊤ : CoPset)) : core]
theorem coPset_top_subseteq_hint (X : CoPset) : X ⊆ ⊤ := CoPset.subseteq_top

/-- stdpp `base.v:1115`: `Hint Extern 0 (_ ⊆ _) => reflexivity : core` — Coq's `reflexivity`, `liReflexivity` (the
host's `@[refl]` lemmas of `⊆`: iris-lean's sets, maps and `CoPset`; on lists the counterpart's recorded refusal, class 2,
where Coq's `trivial` closes `l ⊆ l`). -/
@[li_hint_extern 0 (_ ⊆ _) : core]
def subseteq_reflexivity_hint : TacticM Unit := liReflexivity

/-- Iris `proofmode/ltac_tactics.v:2245`: `Hint Extern 0 (_ ⊢ _) => iStartProof : core` (`istart`; complete under
`trivial` only when nothing is left, which `iStartProof` never achieves — the hint is `auto`'s, carried as it is). -/
@[li_hint_extern 0 (Iris.BI.BIBase.Entails _ _) : core]
def bi_entails_iStartProof_hint : TacticM Unit := do liHost (.iris "istart") (evalTactic (← `(tactic| istart)))

/-- Iris `bi/interface.v:326`: `Hint Extern 0 (bi_entails _ _) => reflexivity : core` (`liReflexivity`; `Entails.refl`
is `@[refl]`). -/
@[li_hint_extern 0 (Iris.BI.BIBase.Entails _ _) : core]
def bi_entails_reflexivity_hint : TacticM Unit := liReflexivity

/-- Iris `proofmode/ltac_tactics.v:2246`: `Hint Extern 0 (⊢ _) => iStartProof : core` (as the `_ ⊢ _` one). -/
@[li_hint_extern 0 (Iris.BI.BIBase.EmpValid _) : core]
def bi_emp_valid_iStartProof_hint : TacticM Unit := do liHost (.iris "istart") (evalTactic (← `(tactic| istart)))

/-! The realisations of `discriminate` and `contradiction` — `discriminateTactic`, `contradictionTactic` — are
`RefinedC/Tactics/Closing.lean`'s, registered into `li_discriminate_ref` and
`li_contradiction_ref`; `liDiscriminate` and `liContradiction` (`tactics.lean`) read the refs under the counterpart wrapper. -/

/-! `done`'s realisation — `doneTactic` with its `liHypsWhere` — is `RefinedC/Tactics/Closing.lean`'s,
registered into `li_done_ref`; `done` (`tactics.lean`) reads the ref under the counterpart
wrapper. The `done` tactic syntax stays here. -/

scoped elab (name := done_tactic) "done" : tactic => withoutRecover done

/-! ### The `core` hints of cost 0 on proof-mode goals (Iris `proofmode/ltac_tactics.v:2251–2278`, on
`envs_entails Δ Q` ↦ iris-lean's `Entails' Δ Q`), in `Print HintDb core`'s order -/

/-- Iris `ltac_tactics.v:2276`: `Hint Extern 0 (envs_entails _ (_ -∗ _)) => iIntros : core` (`iIntros` is `iIntros "**"`
↦ `iintro **`). -/
@[li_hint_extern 0 (Iris.ProofMode.Entails' _ (Iris.BI.BIBase.wand _ _)) : core]
def envs_entails_wand_iIntros_hint : TacticM Unit := withMainContext do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData
  unless t.isAppOfArity ``Iris.ProofMode.Entails' 4 && (t.getArg! 3).consumeMData.isAppOfArity ``Iris.BI.BIBase.wand 4 do
    liNoMatch m!"envs_entails_wand_iIntros_hint: not a proof-mode goal `_ -∗ _`"
  liHost (.iris "iintro") (evalTactic (← `(tactic| iintro **)))

/-- Iris `ltac_tactics.v:2275`: `Hint Extern 0 (envs_entails _ (_ → _)) => iIntros : core`. -/
@[li_hint_extern 0 (Iris.ProofMode.Entails' _ (Iris.BI.BIBase.imp _ _)) : core]
def envs_entails_imp_iIntros_hint : TacticM Unit := withMainContext do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData
  unless t.isAppOfArity ``Iris.ProofMode.Entails' 4 && (t.getArg! 3).consumeMData.isAppOfArity ``Iris.BI.BIBase.imp 4 do
    liNoMatch m!"envs_entails_imp_iIntros_hint: not a proof-mode goal `_ → _`"
  liHost (.iris "iintro") (evalTactic (← `(tactic| iintro **)))

/-- Iris `ltac_tactics.v:2274`: `Hint Extern 0 (envs_entails _ (∀ _, _)) => iIntros : core`. -/
@[li_hint_extern 0 (Iris.ProofMode.Entails' _ (Iris.BI.BIBase.forall _)) : core]
def envs_entails_forall_iIntros_hint : TacticM Unit := withMainContext do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData
  unless t.isAppOfArity ``Iris.ProofMode.Entails' 4 && (t.getArg! 3).consumeMData.isAppOfArity ``Iris.BI.BIBase.forall 4 do
    liNoMatch m!"envs_entails_forall_iIntros_hint: not a proof-mode goal `∀ _, _`"
  liHost (.iris "iintro") (evalTactic (← `(tactic| iintro **)))

/-- Iris `ltac_tactics.v:2270–2271`: `Hint Extern 0 (envs_entails _ ([^_ mset] x ∈ _, _ x)) => rewrite envs_entails_unseal;
apply (big_sepMS_empty' _) : core` (`bigSepMS_empty_intro`, on the `∗` operator as the lemma is). -/
@[li_hint_extern 0 (Iris.ProofMode.Entails' _ (Iris.BI.bigSepMS _ _)) : core]
def envs_entails_big_sepMS_empty_hint : TacticM Unit := do
  liHost .exact (evalTactic (← `(tactic| exact Iris.BI.BigSepMS.bigSepMS_empty_intro)))

/-- Iris `ltac_tactics.v:2268–2269`: … `apply (big_sepS_empty' _) : core` (`bigSepS_empty_intro`). -/
@[li_hint_extern 0 (Iris.ProofMode.Entails' _ (Iris.BI.bigSepS _ _)) : core]
def envs_entails_big_sepS_empty_hint : TacticM Unit := do
  liHost .exact (evalTactic (← `(tactic| exact Iris.BI.BigSepS.bigSepS_empty_intro)))

/-- Iris `ltac_tactics.v:2266–2267`: … `apply (big_sepM2_empty' _) : core` (`bigSepM2_empty_intro`). -/
@[li_hint_extern 0 (Iris.ProofMode.Entails' _ (Iris.BI.bigSepM2 _ _ _)) : core]
def envs_entails_big_sepM2_empty_hint : TacticM Unit := do
  liHost .exact (evalTactic (← `(tactic| exact Iris.BI.BigSepM2.bigSepM2_empty_intro _ _)))

/-- Iris `ltac_tactics.v:2264–2265`: … `apply (big_sepM_empty' _) : core` (`bigSepM_empty_intro`). -/
@[li_hint_extern 0 (Iris.ProofMode.Entails' _ (Iris.BI.bigSepM _ _)) : core]
def envs_entails_big_sepM_empty_hint : TacticM Unit := do
  liHost .exact (evalTactic (← `(tactic| exact Iris.BI.BigSepM.bigSepM_empty_intro)))

/-- Iris `ltac_tactics.v:2262–2263`: … `apply (big_sepL2_nil' _) : core` (`bigSepL2_nil_affine`). -/
@[li_hint_extern 0 (Iris.ProofMode.Entails' _ (Iris.BI.bigSepL2 _ _ _)) : core]
def envs_entails_big_sepL2_nil_hint : TacticM Unit := do
  liHost .exact (evalTactic (← `(tactic| exact Iris.BI.BigSepL2.bigSepL2_nil_affine)))

/-- Iris `ltac_tactics.v:2260–2261`: … `apply (big_sepL_nil' _) : core` (`bigSepL_nil_intro`). -/
@[li_hint_extern 0 (Iris.ProofMode.Entails' _ (Iris.BI.bigSepL _ _)) : core]
def envs_entails_big_sepL_nil_hint : TacticM Unit := do
  liHost .exact (evalTactic (← `(tactic| exact Iris.BI.BigSepL.bigSepL_nil_intro)))

/-- Iris `ltac_tactics.v:2258–2259`: `Hint Extern 0 (envs_entails _ (_ ≡ _)) => rewrite envs_entails_unseal; apply
internal_eq_refl : core` (`internalEq.refl`). -/
@[li_hint_extern 0 (Iris.ProofMode.Entails' _ (Iris.internalEq _ _)) : core]
def envs_entails_internal_eq_refl_hint : TacticM Unit := do
  liHost .exact (evalTactic (← `(tactic| exact Iris.BI.internalEq.refl)))

/-- Iris `ltac_tactics.v:2254`: `Hint Extern 0 (envs_entails _ emp) => iEmpIntro : core` (`iempintro`). -/
@[li_hint_extern 0 (Iris.ProofMode.Entails' _ Iris.BI.BIBase.emp) : core]
def envs_entails_emp_iEmpIntro_hint : TacticM Unit := do liHost (.iris "iempintro") (evalTactic (← `(tactic| iempintro)))

/-- Iris `ltac_tactics.v:2252–2253`: `Hint Extern 0 (envs_entails _ ?Q) => first [is_evar Q; fail 1 | iAssumption] :
core` (`is_evar` ↦ the goal's right side a metavariable; `iassumption`; the inner `first` as upstream's, so that
`fail 1` leaves the hint as a level-0 failure). -/
@[li_hint_extern 0 (Iris.ProofMode.Entails' _ _) : core]
def envs_entails_iAssumption_hint : TacticM Unit := withMainContext do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData
  unless t.isAppOfArity ``Iris.ProofMode.Entails' 4 do liNoMatch m!"envs_entails_iAssumption_hint: not a proof-mode goal"
  -- upstream's inner `first`: `is_evar Q; fail 1` escapes it as a level-0 failure of the hint; else `iAssumption`
  liFirst #[
    do
      unless (t.getArg! 3).consumeMData.isMVar do liNoMatch m!"is_evar: not an evar"
      liFail 1 "is_evar",
    liHost (.iris "iassumption") (evalTactic (← `(tactic| iassumption)))]

/-- Iris `ltac_tactics.v:2251`: `Hint Extern 0 (envs_entails _ _) => iPureIntro; try done : core` (`ipureintro`, then
stdpp's `done` as carried above, under `try`). -/
@[li_hint_extern 0 (Iris.ProofMode.Entails' _ _) : core]
def envs_entails_iPureIntro_hint : TacticM Unit := do
  liHost (.iris "ipureintro") (evalTactic (← `(tactic| ipureintro)))
  liTry done

/-- base.v:245: `Hint Extern 1 (TCDone ?P) => (change P; done) : typeclass_instances` — the class goal refined to `P`
through the constructor (`change P` on a singleton class), then `done`; single-success by its body (`solve`). -/
@[li_hint_extern 1 (TCDone _) : typeclass_instances, li_extern_single_success]
def tc_done_hint : TacticM Unit := withMainContext do
  let ty := (← instantiateMVars (← getMainTarget)).consumeMData
  unless ty.isAppOfArity ``TCDone 1 do liNoMatch m!"tc_done_hint: {ty} is not a `TCDone` goal"
  discard <| liNotypeclassesRefine (← liConstApp ``TCDone.mk #[])
  done

/-- pure_definitions.v:65: `Hint Extern 10 (CanSolve ?P) => (change P; can_solve) : typeclass_instances` — the class goal
refined to `P` through the constructor, then `can_solve` (`can_solve_hook`, the solver hook: `fail` by default, the
automation's `solve_goal` once registered); single-success by the hook's contract (a `solve`). -/
@[li_hint_extern 10 (CanSolve _) : typeclass_instances, li_extern_single_success]
def can_solve_hint : TacticM Unit := withMainContext do
  let ty := (← instantiateMVars (← getMainTarget)).consumeMData
  unless ty.isAppOfArity ``CanSolve 1 do liNoMatch m!"can_solve_hint: {ty} is not a `CanSolve` goal"
  discard <| liNotypeclassesRefine (← liConstApp ``CanSolve.mk #[])
  can_solve_hook

/-! ## `splitting_fast_done`, `assert_is_trivial`, `assert_is_not_trivial` (lithium `base.v:118–131`), here where the
counterparts they need are -/

/-- base.v:118: `splitting_fast_done := solve [repeat first [fast_done | progress intros | split]]`. -/
def splitting_fast_done : TacticM Unit := focus <| withMainContext do
  liSolve (liRepeat (liFirst #[fast_done, liProgress liIntros, liSplit]))

scoped elab (name := splitting_fast_done_tactic) "splitting_fast_done" : tactic => withoutRecover splitting_fast_done

/-- `assert (P) as _; [splitting_fast_done |]` as a probe: `P` as a fresh goal in the main goal's context, closed by
`splitting_fast_done` or not; the state restored either way (`assert_succeeds`/`assert_fails` keep nothing). -/
private def liTrivialProbe (P : Expr) : TacticM Bool := withMainContext do
  let s ← saveState
  try
    let g ← mkFreshExprSyntheticOpaqueMVar P
    setGoals [g.mvarId!]
    tryCatch (do splitting_fast_done; pure true) fun e => do
      if liUncatchable e then throw e
      pure false
  finally s.restore

/-- base.v:128: `assert_is_trivial P := assert_succeeds (assert (P) as _; [splitting_fast_done|])`. -/
def assert_is_trivial (P : Expr) : TacticM Unit := do
  unless ← liTrivialProbe P do liNoMatch m!"assert_is_trivial: {P} is not trivial"

/-- base.v:130: `assert_is_not_trivial P := assert_fails (assert (P) as _; [splitting_fast_done|])`. -/
def assert_is_not_trivial (P : Expr) : TacticM Unit := do
  if ← liTrivialProbe P then liNoMatch m!"assert_is_not_trivial: {P} is trivial"

/-- stdpp `tactics.v:78`: `Hint Extern 1 (TCFastDone ?P) => (change P; fast_done) : typeclass_instances` — the class
goal refined to `P` through the class's constructor (`change` on a singleton class in Coq), then `fast_done`;
single-success by its body (`solve`). -/
@[li_hint_extern 1 (TCFastDone _) : typeclass_instances, li_extern_single_success]
def tc_fast_done_hint : TacticM Unit := withMainContext do
  let ty := (← instantiateMVars (← getMainTarget)).consumeMData
  unless ty.isAppOfArity ``TCFastDone 1 do liNoMatch m!"tc_fast_done_hint: {ty} is not a `TCFastDone` goal"
  discard <| liNotypeclassesRefine (← liConstApp ``TCFastDone.mk #[])
  fast_done

/-- stdpp `base.v:108`: `Hint Extern 0 (TCIf _ _ _) => first [notypeclasses refine (TCIf_true _ _ _ _ _); [tc_solve|]
| notypeclasses refine (TCIf_false _ _ _ _)] : typeclass_instances` — the conditional at the class level: `P` solved by
`tc_solve` (stdpp `base.v:78`: `solve [once (typeclasses eauto)]`, here `liSolve liTypeclassesEauto`) and committed
to, `Q` left as the goal; `P` not solved, `R` left. `first` keeps the branch it took (upstream's note, `base.v:98`:
not `TCOr (TCAnd P Q) R`, which would backtrack into `R` when `Q` fails), so `TCUnless P` (`TCIf P TCFalse TCTrue`)
holds exactly when the search for `P` fails. Single-success by its body (each branch one success). -/
@[li_hint_extern 0 (TCIf _ _ _) : typeclass_instances, li_extern_single_success]
def tc_if_hint : TacticM Unit := withMainContext do
  let ty := (← instantiateMVars (← getMainTarget)).consumeMData
  unless ty.isAppOfArity ``TCIf 3 do liNoMatch m!"tc_if_hint: {ty} is not a `TCIf` goal"
  liFirst #[
    do
      let [gP, gQ] ← liNotypeclassesRefine (← liConstApp ``TCIf.TCIf_true #[])
        | throwError "tc_if_hint: two goals expected after `TCIf_true`"
      setGoals [gP]; liSolve liTypeclassesEauto
      setGoals [gQ],
    do
      let [gR] ← liNotypeclassesRefine (← liConstApp ``TCIf.TCIf_false #[])
        | throwError "tc_if_hint: one goal expected after `TCIf_false`"
      setGoals [gR]]

/-! ## `refined_solver` (solvers.v:6–62) -/

/-- The hypotheses of the main goal's context (no implementation details), oldest first; Coq's `match goal` takes the
most recent first. -/
def liHypDecls : TacticM (Array LocalDecl) := withMainContext do
  return (← getLCtx).foldl (fun acc d => if d.isImplementationDetail then acc else acc.push d) #[]

/-- `simp` with the theorems given on the goal and every hypothesis, each replaced by its result, never closed (Coq's
`unfold … in *` and `setoid_rewrite … in H`, which change statements and close nothing). -/
def liSimpAll (thms : SimpTheorems) (hyps : Bool := true) : TacticM Unit := withMainContext do
  let ctx ← Simp.mkContext {} (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let mut g ← getMainGoal
  let (r, _) ← g.withContext do Meta.simp (← instantiateMVars (← g.getType)) ctx
  g ← applySimpResultToTarget g (← g.getType) r
  if hyps then
    -- each hypothesis by its proof (`applySimpResultToLocalDecl`), the context re-read after each (`liEachHyp`)
    g ← liEachHyp g fun g d ty => do
      let (r, _) ← Meta.simp ty ctx
      if r.expr == ty then return none
      return (← applySimpResultToLocalDecl g d.fvarId r (mayCloseGoal := false)).map (·.2)
  replaceMainGoal [g]

/-- Coq's `unfold c₁, …, cₙ in *` (`in *` by default, the goal alone with `hyps := false`): the `unfold` counterpart
(`liUnfoldExpr`) on the goal and on every hypothesis's type, each replaced by conversion (the context discipline); the body,
without the record's wrapper. Not a `dsimp` under the unfold set, which would run the
host's simprocs (closed arithmetic computed) and reduce the matchers the unfolding exposed (`let '() := x in …` on a
variable, by structure η) where Coq's `unfold` leaves both. -/
def liUnfoldInAllCore (cs : Array Name) (hyps : Bool := true) : TacticM Unit := withMainContext do
  let mut g ← getMainGoal
  g ← liChangeTarget g (← g.withContext do liUnfoldExpr cs (← instantiateMVars (← g.getType)))
  if hyps then
    -- the hypotheses' types; a let-bound hypothesis's value is left as it is where Coq's `in *` reduces it too
    -- (`pf_reduce_decl`'s `InHyp` on a `LocalDef`)
    g ← liChangeHypsWhere g fun _ ty => do return some (← liUnfoldExpr cs ty)
  replaceMainGoal [g]

/-- `liUnfoldInAllCore` under the `unfold` record (the callers' wrapper; `refined_solver` wraps its own). -/
def liUnfoldInAll (cs : Array Name) (hyps : Bool := true) : TacticM Unit := liTacticCall `unfold (liUnfoldInAllCore cs hyps)

/-- Coq's `simpl in *` (and stdpp's `csimpl in *`, `simpl` with `fold_classes`, which refolds class projections the
port's `simpl` never unfolds — nothing to refold): the `simpl` counterpart on the goal and on every hypothesis's type. -/
def liSimplAll : TacticM Unit := liTacticCall `simpl <| withMainContext do
  liSimplTac
  let g ← getMainGoal
  let g ← g.withContext do
    liChangeHypsWhere g fun d ty => do
      if d.isLet then return none
      return some (← liSimplExpr ty)
  replaceMainGoal [g]

/-- stdpp `tactics.v`: `no_new_unsolved_evars tac := solve [unshelve tac]`: `tac` must close the goal and leave no
evar of its own unassigned (the goal's own evars, there before, may stay). -/
def no_new_unsolved_evars (tac : TacticM Unit) : TacticM Unit := focus do
  let g ← getMainGoal
  let before ← getMVars (mkMVar g)
  tac
  unless (← getUnsolvedGoals).isEmpty do liNoMatch m!"no_new_unsolved_evars: goals remain"
  let after ← getMVars (← instantiateMVars (mkMVar g))
  if after.any (fun m => !before.contains m) then liNoMatch m!"no_new_unsolved_evars: new unsolved evars"

/-- Message text only, no upstream counterpart: the sentence a failed arithmetic goal's message gains when the
extension module `RefinedC.LeanSupport.GroundBounds` is not imported (a compat project, or a Lean file over
`RefinedC.Compat`; `import RefinedC` brings the module in, so the sentence cannot appear there) and the first goal or one of its hypotheses contains a
closed `Z.pow _ _`, `min_int _` or `max_int _` (the terms that module turns into numerals before the `lia`
counterpart, which reads them as opaque otherwise); empty in every other case. It reads the goal and the environment
and changes neither. Used where such a failure reaches the user: the `lia` counterpart's own failure
(`RefinedC/Tactics/Solvers.lean`), `refined_solver`'s closing failure below, and the stuck side condition's printout
(`RefinedC/Typing/AutomationProofState.lean`). -/
def liGroundBoundsHint : TacticM MessageData := do
  if ((← getEnv).getModuleIdx? `RefinedC.LeanSupport.GroundBounds).isSome then return .nil
  let g :: _ ← getGoals | return .nil
  g.withContext do
    let closedBound (e : Expr) : Bool :=
      (e.isAppOfArity `RefinedC.Caesium.Z.pow 2 || e.isAppOfArity `RefinedC.Caesium.min_int 1
        || e.isAppOfArity `RefinedC.Caesium.max_int 1) && !(e.hasFVar || e.hasMVar || e.hasLooseBVars)
    let mut ts := #[← instantiateMVars (← g.getType)]
    for d in ← getLCtx do
      unless d.isImplementationDetail do ts := ts.push (← instantiateMVars d.type)
    unless ts.any (fun t => (t.find? closedBound).isSome) do return .nil
    return m!"\nBounds such as `max_int i32` are opaque to this solver in a compat project (`compat = true`) unless the source asks for the extension: add `//@rc::import GroundBounds from RefinedC.LeanSupport (for proofs only)` (in a hand-written Lean file over `RefinedC.Compat`, `import RefinedC.LeanSupport.GroundBounds`)."

/-- solvers.v:8: `refined_solver tac` (a `Tactic Notation` with `tactic(tac)`): "a version of `naive_solver` which
fails faster": `iff` and `not` unfolded (lines 9: `Iff` has no unfolding in the host, so its definition is rewritten
in, `iff_iff_implies_and_implies`; `Not` unfolded, and `Ne`, the dictionary's spelling of Coq's `≠` notation), the `∀ _, _ ∧ _` hypotheses rewritten by `forall_and_distr`
(core's `forall_and`) and reverted (lines 10–12; the `Is_true` arms, lines 13–15, match nothing: the port's `bool`
coercion is `= true` already), then the loop `go` (lines 17–61): `repeat match goal with` over `fast_done`, `intro`,
the destructions of `False`, `∧`, `∃` (`cases`, which clears as upstream's `try clear`), the specialisation of
`H : P → Q` by `H2 : P` (the same `P` syntactically; `H` replaced), `progress subst; csimpl in *` (`subst_vars` with
progress, the `simpl` counterpart everywhere), `split`, the destruction of `∨`, `solve [tac]` — the arms in order, the
hypotheses most recent first; then, on the goal left open, the backtracking clauses: `∃` by `eexists; go` under
`no_new_unsolved_evars`, `∨` by `first [left; go | right; go]`, an implication hypothesis `H : P → Q` instantiated by
`assert P as H'; [clear H; go|]; specialize (H H'); clear H'; go` (lines 44–61). `go` closes the goal or fails. -/
partial def refined_solver (tac : TacticM Unit) : TacticM Unit := focus do
  -- unfold iff, not in *: `Iff` has no unfolding in the host (a structure where Coq's `iff` is a definition) — the
  -- dictionary's step rewrites it by `iff_iff_implies_and_implies` (recorded on the row); `Not` through the `unfold`
  -- counterpart on the goal and every hypothesis
  liTacticCall `unfold do
    let mut thms : SimpTheorems := {}
    thms ← thms.addConst ``iff_iff_implies_and_implies
    liSimpAll thms
    -- `Ne` with `Not`: Coq's `a ≠ b` is the notation `not (a = b)`, which `unfold not` opens; the dictionary's `≠` is
    -- Lean's `Ne`, a definition over `Not`, so the same unfolding has to open it too
    -- (`examples/quick_sort.c`'s `qsort` side condition `es ≠ []` under `hi < es.length`, `lo < hi`,
    -- `lo ≥ 0`, which upstream's `solve_goal` closes; the witness
    -- `RefinedCTest/Regressions/AutomationTests.lean` §`quick_sort_normalisation`)
    liUnfoldInAllCore #[``Not, ``Ne]
  -- repeat match goal with | H : context [∀ _, _ ∧ _ ] |- _ => repeat setoid_rewrite forall_and_distr in H; revert H | … end
  liRepeat <| withMainContext do
    let decls ← liHypDecls
    let arms ← decls.reverse.filterMapM fun d => do
      let ty ← instantiateMVars d.type
      let hit := ty.find? fun e => e.isForall && !e.isArrow && e.bindingBody!.consumeMData.isAppOfArity ``And 2
      unless hit.isSome do return none
      return some (do
        let fv ← liTacticCall `setoid_rewrite do
          -- the `rewrite` counterpart's `setoidInHyp` form (`RefinedC/Tactics/Rewriting.lean`); the rewritten hypothesis
          -- is the one declaration the counterpart re-creates (the context discipline: `H` replaced in place, the old cleared)
          let before ← withMainContext do pure ((← getLCtx).foldl (fun s d' => s.insert d'.fvarId) ({} : Std.HashSet FVarId))
          liRewrite (.setoidInHyp (mkConst ``forall_and) d.fvarId true)
          let news ← withMainContext do pure ((← getLCtx).foldl (init := #[]) fun acc d' =>
            if before.contains d'.fvarId || d'.isImplementationDetail then acc else acc.push d'.fvarId)
          let #[fv] := news | liImplError m!"refined_solver: the rewrite should re-create one hypothesis, found {news.size}"
          pure fv
        liTacticCall `revert do
          let (_, g) ← (← getMainGoal).revert #[fv]
          replaceMainGoal [g])
    liMatch arms "refined_solver"
  go tac
where
  /-- The arms of `go`'s `repeat match goal with`, on the current goal. -/
  goArms (tac : TacticM Unit) : TacticM (Array (TacticM Unit)) := withMainContext do
    let t := (← instantiateMVars (← getMainTarget)).consumeMData
    let recent := (← liHypDecls).reverse
    let typeOf (d : LocalDecl) : TacticM Expr := do return (← instantiateMVars d.type).consumeMData
    let mut arms : Array (TacticM Unit) := #[fast_done]
    -- |- ∀ _, _ => intro
    if t.isForall then arms := arms.push (discard <| liIntroFresh `H)
    -- H : False |- _ => destruct H
    for d in recent do
      if (← typeOf d).isConstOf ``False then
        arms := arms.push (discard <| liDestruct d.fvarId .none)
    -- H : _ ∧ _ |- _ => destruct H as [H1 H2]; try clear H
    for d in recent do
      if (← typeOf d).isAppOfArity ``And 2 then
        arms := arms.push (discard <| liDestruct d.fvarId .pair)
    -- H : ∃ _, _ |- _ => destruct H as [x Hx]; try clear H
    for d in recent do
      if (← typeOf d).isAppOfArity ``Exists 2 then
        arms := arms.push (discard <| liDestruct d.fvarId .pair)
    -- H : ?P → ?Q, H2 : ?P |- _ => specialize (H H2)
    for d in recent do
      let ty ← typeOf d
      unless ty.isArrow do continue
      for d2 in recent do
        unless (← typeOf d2) == ty.bindingDomain!.consumeMData do continue
        arms := arms.push (discard <| liSpecialize d.fvarId d2.toExpr)
    -- |- _ => progress subst; csimpl in *
    arms := arms.push (do liProgress liSubst; liSimplAll)
    -- |- _ ∧ _ => split
    if t.isAppOfArity ``And 2 then arms := arms.push liSplit
    -- H : _ ∨ _ |- _ => destruct H as [H1|H1]; try clear H
    for d in recent do
      if (← typeOf d).isAppOfArity ``Or 2 then
        arms := arms.push (discard <| liDestruct d.fvarId .disj)
    -- |- _ => solve [tac]
    arms := arms.push (liSolve tac)
    return arms
  go (tac : TacticM Unit) : TacticM Unit := do
    liRepeat <| withMainContext do liMatch (← goArms tac) "refined_solver"
    -- `; match goal with …`: the backtracking clauses on every goal the `repeat` left (Ltac's `;`)
    liAllGoals (goTail tac)
  /-- The backtracking clauses on one goal (lines 44–61). -/
  goTail (tac : TacticM Unit) : TacticM Unit := focus <| withMainContext do
    let t := (← instantiateMVars (← getMainTarget)).consumeMData
    -- one `match goal`: its `∃` and `∨` arms, then `_` with the implication clauses — a level-0 failure of an arm (the
    -- `∃` arm's `no_new_unsolved_evars`, the `∨` arm's `first`) falls through to the next (for example
    -- `H : 0 = 0 → ∃ x, True ⊢ ∃ x, True`, closed by the upstream through the implication clause once `eexists; go`
    -- leaves the witness unsolved)
    let mut arms : Array (TacticM Unit) := #[]
    if t.isAppOfArity ``Exists 2 then arms := arms.push (no_new_unsolved_evars (do liEexists; go tac))
    if t.isAppOfArity ``Or 2 then
      arms := arms.push (liFirst #[do liConstructorNth "left" 1; go tac, do liConstructorNth "right" 2; go tac])
    let recent := (← liHypDecls).reverse
    let implArms ← recent.filterMapM fun d => do
        let ty := (← instantiateMVars d.type).consumeMData
        unless ty.isArrow do return none
        return some (do
          -- assert P as H'; [clear H; go|]; specialize (H H'); clear H'; go — the asserted goal focused, the siblings kept
          let g ← getMainGoal
          let P := ty.bindingDomain!
          let gP ← g.withContext do mkFreshExprSyntheticOpaqueMVar P
          setGoals [gP.mvarId!]
          liClear d.fvarId  -- `clear H` on the asserted goal: upstream's `clear H` through the clear counterpart (`liClear`, Coq's evar restriction)
          go tac
          unless (← getUnsolvedGoals).isEmpty do liNoMatch m!"refined_solver: the asserted goal is not closed"
          let hName ← g.withContext do pure ((← getLCtx).getUnusedName `H')
          let (h', g) ← (← g.assert hName P gP).intro1P
          setGoals [g]
          discard <| liSpecialize d.fvarId (mkFVar h')
          liClear h'  -- `clear H'`: upstream's `clear H` through the clear counterpart (`liClear`, Coq's evar restriction)
          go tac)
    -- with no clause to try, `liMatch`'s own failure (Coq's `No matching clauses for match.`, the same class), its
    -- message carrying the ground-bounds sentence where that applies (`liGroundBoundsHint`: text only)
    if arms.isEmpty && implArms.isEmpty then
      liNoMatch m!"refined_solver: No matching clauses for match.{← liGroundBoundsHint}"
    liMatch (arms ++ implArms) "refined_solver"

scoped elab (name := refined_solver_tac_tactic) "refined_solver " t:(colGt tactic) : tactic => withoutRecover (refined_solver (evalTactic t))

/-- solvers.v:62: `Tactic Notation "refined_solver" := refined_solver eauto`: the bare front is not wired to the `eauto`
counterpart (Coq's `eauto` over the `core` database with evars, depth 5) — no use in the corpus reaches it (the
typing's `solve_goal` calls `refined_solver lia`) — so it fails closed naming it. -/
scoped elab (name := refined_solver_tactic) "refined_solver" : tactic => withoutRecover do
  liNotPorted "refined_solver (solvers.v:62): bare `refined_solver` (= `refined_solver eauto`) is not wired to the `eauto` counterpart"

/-- `eauto` through its extension point `li_eauto_ref` (Coq's `eauto`, `auto.ml`: depth 5 over the `core` database
with evars): the realisation `RefinedC/Tactics/NaiveSolver.lean`'s `eautoTactic` within its stated domain;
unsupported where nothing is registered. -/
def liEauto : TacticM Unit := liTacticCall `eauto do (← li_eauto_ref.get)

/-- Upstream's bare `eauto` as a printed proof calls it (`Next Obligation. by case; eauto. Qed.`, the generated `tunion_info`'s
`ti_tags_valid`): the front over `li_eauto_ref`, unsupported where nothing is registered. -/
scoped elab (name := eauto_tactic) "eauto" : tactic => withoutRecover liEauto

/-- stdpp `tactics.v:879`: `Tactic Notation "naive_solver" tactic(tac)` — a counterpart (stdpp's tactic,
not Lithium's, called by upstream's generated tagged-union proofs `split; destruct c; naive_solver`): the extension
point `li_naive_solver_ref`, the realisation `RefinedC/Tactics/NaiveSolver.lean`'s `naiveSolverTactic`
(stdpp's control flow transcribed at the level those proofs exercise); unsupported
where nothing is registered. -/
def naive_solver (tac : TacticM Unit) : TacticM Unit := liTacticCall `naive_solver do (← li_naive_solver_ref.get) tac

scoped elab (name := naive_solver_tac_tactic) "naive_solver " t:(colGt tactic) : tactic => withoutRecover (naive_solver (evalTactic t))

/-- tactics.v:932: `Tactic Notation "naive_solver" := naive_solver eauto` (the `eauto` counterpart). -/
scoped elab (name := naive_solver_tactic) "naive_solver" : tactic => withoutRecover (naive_solver liEauto)

/-! ## `normalize_and_simpl_goal` (solvers.v:64–137) -/

/-! `injection H`'s descent — `liInjectionRec` — and `injectionTactic` are `RefinedC/Tactics/Structural.lean`'s,
registered into `li_injection_ref`; `liInjection` (`tactics.lean`) reads it. -/

/-- solvers.v:65: `normalize_and_simpl_impl handle_exist`: on a goal `P → Q` with `P : Prop` (lines 86–103): a trivial
`P` dropped (`assert_is_trivial P; intros _`), else `progress normalize_goal_impl`, else `simpl_impl_unsafe_impl` with
its `SimplAndImpl` by `typeclasses eauto`, `simpl`, and `do_intro` when `changed` is `false`, else `do_intro`; with
`P` not a `Prop`, the binder dropped (`move => _`, line 105). `do_intro` (lines 66–81, a `match goal`): `(∃ _, _) → _`
by `case` when `handle_exist` (else `fail 1 "exist not handled"`), `(_ ∧ _) → _` by `case`, `(_ = _) → _` by
`check_injection_hook` and `injection`, `False → _` by `case`, a non-trivial `P → _` introduced and `subst`,
anything else dropped. -/
def normalize_and_simpl_impl (handle_exist : Bool) : TacticM Unit := focus <| withMainContext do
  -- the arrow goal `P → Q` (`|- ?P -> ?Q`, syntactic as the pattern rule says: a `¬ _` goal is no arrow)
  let arrow? : TacticM (Option (Expr × Expr)) := do
    let t ← instantiateMVars (← getMainTarget)
    let t := t.consumeMData
    if t.isArrow then return some (t.bindingDomain!, t.bindingBody!) else return none
  let do_intro : TacticM Unit := withMainContext do
    let some (P, _) ← arrow? | liMatch #[] "do_intro"
    let P := P.consumeMData
    liMatch #[
      do -- |- (∃ _, _) → _
        unless P.isAppOfArity ``Exists 2 do liNoMatch m!"not an existential premise"
        if handle_exist then liCaseGoal else liFail 1 "exist not handled",
      do -- |- (_ ∧ _) → _
        unless P.isAppOfArity ``And 2 do liNoMatch m!"not a conjunction premise"
        liCaseGoal,
      do -- |- (_ = _) → _
        unless P.isAppOfArity ``Eq 3 do liNoMatch m!"not an equation premise"
        check_injection_hook
        let hi ← liIntroFresh `Hi
        -- Coq's `injection Hi`: the equalities of the constructors' fields derived, descending while both sides of a
        -- derived equality are the same constructor (`liInjectionRec` over the host's `Meta.injection`, which also
        -- turns the host's `HEq`s into `Eq`s), left as premises of the goal in Coq's order — the last-derived first,
        -- each reverted in turn (`(x, 1) = (y, 2)` gives `0 = 1 → x = y
        -- → …`); a discriminable equality refused (`Not a projectable equality but a discriminable one`). `clear Hi`:
        -- the host's `injection` clears the hypothesis itself when nothing depends on it (as Coq's `clear` requires);
        -- if it is still there, cleared here, failing as Coq's does
        discard <| liInjection hi
        if (← getLCtx).contains hi then liClear hi,  -- `clear Hi`: upstream's `clear H` through the clear counterpart (`liClear`, Coq's evar restriction)
      do -- |- False → _
        unless P.isConstOf ``False do liNoMatch m!"not a False premise"
        liCaseGoal,
      do -- |- ?P → _
        assert_is_not_trivial P
        discard <| liIntroFresh `H
        liSubst,
      liIntroDrop] "do_intro"
  let some (P, _) ← arrow? | liNoMatch m!"normalize_and_simpl_impl: No matching clauses for match."
  -- lazymatch type of P with Prop => first [...] | _ => move => _
  if (← whnf (← inferType P)).isProp then
    liFirst #[
      do assert_is_trivial P; liIntroDrop,
      liProgress normalize_goal_impl,
      do
        -- let changed := open_constr:(_) in notypeclasses refine (simpl_impl_unsafe_impl changed _ P _ Q _);
        -- [solve [typeclasses eauto] |]; simpl; lazymatch changed with true => idtac | false => do_intro end
        let changed ← mkFreshExprMVar (mkConst ``Bool)
        let safe ← mkFreshExprMVar (mkConst ``Bool)
        let P2 ← mkFreshExprMVar (mkSort .zero)
        let Q := (← arrow?).get!.2
        let [gi, gh] ← liNotypeclassesRefine (← liConstApp ``simpl_impl_unsafe_impl #[changed, safe, P, P2, Q]) (holes := some 2) | throwError "normalize_and_simpl_impl: two goals expected after simpl_impl_unsafe_impl"
        setGoals [gi]; liSolve liTypeclassesEauto
        setGoals [gh]; liSimplTac
        match (← instantiateMVars changed).consumeMData with
        | .const ``Bool.true _ => pure ()
        | .const ``Bool.false _ => do_intro
        | c => throwError "normalize_and_simpl_impl: `changed` is {c}, neither true nor false",
      do_intro]
  else liIntroDrop

scoped elab (name := normalize_and_simpl_impl_tactic) "normalize_and_simpl_impl " c:(colGt term) : tactic => withoutRecover do
  match c with
  | `(true) => normalize_and_simpl_impl true
  | `(false) => normalize_and_simpl_impl false
  | _ => throwError "normalize_and_simpl_impl: the flag must be true or false, not {c}"

/-- solvers.v:109: `intro_and_True`. -/
theorem intro_and_True (P : Prop) : (P ∧ True) → P := fun h => h.1

/-- solvers.v:113: `normalize_and_simpl_goal_step := first [ splitting_fast_done | progress normalize_goal; simpl |
lazymatch goal with |- ∃ _, _ => fail 1 "normalize_and_simpl_goal stop in exist" end | lazymatch goal with |- _ ∧ _ =>
split end | notypeclasses refine (simpl_and_unsafe _ _ _ _); [solve [typeclasses eauto] |]; simpl | lazymatch goal with
|- ?P -> ?Q => normalize_and_simpl_impl true | |- forall _ : ?P, _ => lazymatch P with (prod _ _) => case | unit => case |
_ => intro end end ]` — the arms in order under `first`; the `∃` arm's `fail 1` passed on by the `lazymatch` (a level-1
failure the `first` lets out as level 0, so `normalize_and_simpl_goal`'s `repeat` stops there: upstream's "stop in
exist"); the `simpl_and_unsafe` refinement with its five holes (`safe`, `P1`, `P2`, the instance, the `P2` premise),
the instance's goal through the search hook, the premise's goal simplified; a non-dependent product to
`normalize_and_simpl_impl true` ("relying on the fact that unification variables cannot contain dependent variables"
— here the binder not occurring in the body), a dependent one on a pair or `unit` to `case`, else `intro`. -/
def normalize_and_simpl_goal_step : TacticM Unit := focus <| withMainContext do
  let target : TacticM Expr := do return (← instantiateMVars (← getMainTarget)).consumeMData
  liFirst #[
    splitting_fast_done,
    do liProgress normalize_goal; liAllGoals liSimplTac,
    do
      -- lazymatch goal with | |- ∃ _, _ => fail 1 "…" end: the one arm, its failure passed on unchanged
      if (← target).isAppOf ``Exists then liFail 1 "normalize_and_simpl_goal stop in exist"
      else liNoMatch m!"normalize_and_simpl_goal_step: No matching clauses for match.",
    do
      if (← target).isAppOfArity ``And 2 then liSplit
      else liNoMatch m!"normalize_and_simpl_goal_step: No matching clauses for match.",
    do
      let [gi, gh] ← liNotypeclassesRefine (← mkConstWithFreshMVarLevels ``simpl_and_unsafe) (holes := some 5)
        | throwError "normalize_and_simpl_goal_step: two goals expected after simpl_and_unsafe"
      setGoals [gi]; liSolve liTypeclassesEauto
      setGoals [gh]; liSimplTac,
    do
      let .forallE _ P body _ := (← target) | liNoMatch m!"normalize_and_simpl_goal_step: No matching clauses for match."
      if !body.hasLooseBVars then normalize_and_simpl_impl true
      else
        let P := P.consumeMData
        if P.isAppOfArity ``Prod 2 || P.isConstOf ``Unit || P.isConstOf ``PUnit then liCaseGoal
        else discard <| liIntroFresh `H]

scoped elab (name := normalize_and_simpl_goal_step_tactic) "normalize_and_simpl_goal_step" : tactic => withoutRecover do
  normalize_and_simpl_goal_step

/-- solvers.v:137: `normalize_and_simpl_goal := repeat normalize_and_simpl_goal_step`. -/
def normalize_and_simpl_goal : TacticM Unit := liRepeat normalize_and_simpl_goal_step

scoped elab (name := normalize_and_simpl_goal_tactic) "normalize_and_simpl_goal" : tactic => withoutRecover normalize_and_simpl_goal

/-! ## `compute_map_lookup` (solvers.v:139–151) -/

/-- solvers.v:140: `compute_map_lookup`: on a goal `Q !! _ = Some _`, `Q` unfolded when a variable (line 142); then
`solve [repeat …]` over `<[x:=s]> Q !! y = Some res`: `x = y` syntactically ↦ `change_no_check (Some s = Some res);
reflexivity`, else `change_no_check (Q !! y = Some res)` (lines 145–151) — the insert's host spellings `<[x := s]> Q`
(`MapInsert.insert`), `insert (x, s) Q` and `Q.insert x s` (`Std.ExtTreeMap.insert`, the shape `liRIntroduceTypedStmt`'s
`fmap_insert` leaves). The walk is upstream's: a `simp` in its place leaves `looping_add`'s loop-head lookup stuck
under `subst_stmt`, and every `liRStep` cycles on it. -/
def compute_map_lookup : TacticM Unit := liTacticCall `compute_map_lookup <| focus <| withMainContext do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData
  -- lazymatch goal with | |- ?Q !! _ = Some _ => try (is_var Q; unfold Q) | _ => fail "unknown goal for compute_map_lookup"
  let some (_, lhs, rhs) := t.eq? | liNoMatch m!"unknown goal for compute_map_lookup"
  let lhs := lhs.consumeMData
  let some Q := (if lhs.isAppOfArity ``RefinedC.Caesium.Lookup.lookup 7 then some (lhs.getArg! 6)
      else if lhs.isAppOfArity ``GetElem?.getElem? 7 then some (lhs.getArg! 5) else none)
    | liNoMatch m!"unknown goal for compute_map_lookup"
  unless rhs.consumeMData.isAppOfArity ``Option.some 2 do liNoMatch m!"unknown goal for compute_map_lookup"
  let Q := Q.consumeMData
  if Q.isFVar then
    if (← Q.fvarId!.getDecl).isLet then
      liTacticCall `unfold do replaceMainGoal [← liZetaDeltaTarget (← getMainGoal) Q.fvarId!]
  -- Lean-forced: a code map in the quotation's literal spelling, `Std.ExtTreeMap.ofList [(k, s),
  -- …]`, is first its fold of inserts (`ofList_eq_foldl`, the fold computed on the literal list), the chain the walk expects
  withMainContext do
    let g ← getMainGoal
    let t ← instantiateMVars (← g.getType)
    if (t.find? (·.isAppOf ``Std.ExtTreeMap.ofList)).isSome then liTacticCall `map_literal do
      -- `li_map_literal_ref` (`mapLiteralTactic`: the fold with its proof)
      if let some (e', pf) ← liMapLiteral t then
        replaceMainGoal [← applySimpResultToTarget g t { expr := e', proof? := some pf }]
  -- the insert `<[x:=s]> Q` at its host spellings: the key, the value, the rest
  let insert? (m : Expr) : Option (Expr × Expr × Expr) :=
    let m := m.consumeMData
    if m.isAppOfArity ``RefinedC.Caesium.MapInsert.insert 7 then some (m.getArg! 4, m.getArg! 5, m.getArg! 6)
    else if m.isAppOfArity ``Insert.insert 4 && (m.getArg! 2).consumeMData.isAppOfArity ``Prod.mk 4 then
      let p := (m.getArg! 2).consumeMData
      some (p.getArg! 2, p.getArg! 3, m.getArg! 3)
    else if m.isAppOfArity ``Std.ExtTreeMap.insert 7 then some (m.getArg! 5, m.getArg! 6, m.getArg! 4)
    else none
  -- solve [repeat lazymatch goal with | |- <[?x:=?s]> ?Q !! ?y = Some ?res => … end]
  liSolve <| liRepeat <| withMainContext do
    let t := (← instantiateMVars (← getMainTarget)).consumeMData
    let some (_, lhs, rhs) := t.eq? | liNoMatch m!"compute_map_lookup: No matching clauses for match."
    let lhs := lhs.consumeMData
    let (y, m) ← (if lhs.isAppOfArity ``RefinedC.Caesium.Lookup.lookup 7 then pure (lhs.getArg! 5, lhs.getArg! 6)
      else if lhs.isAppOfArity ``GetElem?.getElem? 7 then pure (lhs.getArg! 6, lhs.getArg! 5)
      else liNoMatch m!"compute_map_lookup: No matching clauses for match.")
    let some (x, s, Q) := insert? m | liNoMatch m!"compute_map_lookup: No matching clauses for match."
    let rhs := rhs.consumeMData
    unless rhs.isAppOfArity ``Option.some 2 do liNoMatch m!"compute_map_lookup: No matching clauses for match."
    if x.consumeMData == y.consumeMData then
      -- change_no_check (Some s = Some res); reflexivity
      liChangeNoCheck (mkAppN t.getAppFn #[t.getArg! 0, mkApp2 rhs.appFn!.appFn! (rhs.getArg! 0) s, rhs])
      liExactEqRefl
    else
      -- change_no_check (Q !! y = Some res)
      let lhs' := if lhs.isAppOfArity ``RefinedC.Caesium.Lookup.lookup 7 then mkAppN lhs.getAppFn (lhs.getAppArgs.set! 6 Q)
        else mkAppN lhs.getAppFn (lhs.getAppArgs.set! 5 Q)
      liChangeNoCheck (mkAppN t.getAppFn #[t.getArg! 0, lhs', rhs])

scoped elab (name := compute_map_lookup_tactic) "compute_map_lookup" : tactic => withoutRecover compute_map_lookup

/-! ## Enriching the context for `lia` (solvers.v:153–186) -/

/-- solvers.v:154. -/
def enrich_marker {A : Sort u} (f : A) : A := f

/-! The stdlib lemmas `enrich_context_base` adds, at the dictionary's counterparts (`Z.quot`/`Z.rem` ↦ `Int.tdiv`/`Int.tmod`,
`Z.modulo` ↦ `Int.fmod`, stdpp's `filter` ↦ `List.filter`): dependency counterparts as `is_Some_None` is. -/
/-- Coq `Z.quot_lt : 0 < a → 1 < b → a ÷ b < a`. -/
theorem Z.quot_lt (a b : Int) : 0 < a → 1 < b → RefinedC.Caesium.Z.quot a b < a := fun h1 h2 => by
  show a.tdiv b < a
  rw [Int.tdiv_eq_ediv_of_nonneg (Int.le_of_lt h1)]
  exact Int.ediv_lt_self_of_pos_of_ne_one h1 (by omega)
/-- Coq `Z.quot_pos : 0 ≤ a → 0 < b → 0 ≤ a ÷ b`. -/
theorem Z.quot_pos (a b : Int) : 0 ≤ a → 0 < b → 0 ≤ RefinedC.Caesium.Z.quot a b := fun h1 h2 => Int.tdiv_nonneg h1 (Int.le_of_lt h2)
/-- Coq `Z.rem_bound_pos : 0 ≤ a → 0 < b → 0 ≤ Z.rem a b < b`. -/
theorem Z.rem_bound_pos (a b : Int) : 0 ≤ a → 0 < b → 0 ≤ RefinedC.Caesium.Z.rem a b ∧ RefinedC.Caesium.Z.rem a b < b :=
  fun h1 h2 => ⟨Int.tmod_nonneg _ h1, Int.tmod_lt_of_pos _ h2⟩
/-- Coq `Z.mod_bound_pos : 0 ≤ a → 0 < b → 0 ≤ a mod b < b`. -/
theorem Z.mod_bound_pos (a b : Int) : 0 ≤ a → 0 < b → 0 ≤ RefinedC.Caesium.Z.modulo a b ∧ RefinedC.Caesium.Z.modulo a b < b :=
  fun _ h2 => ⟨Int.fmod_nonneg_of_pos _ h2, Int.fmod_lt_of_pos _ h2⟩
/-- stdpp `length_filter : length (filter P l) ≤ length l`. -/
theorem length_filter {A : Type u} (P : A → Bool) (l : List A) : (List.filter P l).length ≤ l.length :=
  List.length_filter_le P l

/-- The subterms of `e` satisfying `p`, in pre-order (the function before the arguments; `context C [pat]` finds the
first of them). -/
partial def liSubterms (e : Expr) (p : Expr → Bool) : Array Expr :=
  let here := if p e then #[e] else #[]
  match e with
  | .app f a => here ++ liSubterms f p ++ liSubterms a p
  | .lam _ t b _ | .forallE _ t b _ => here ++ liSubterms t p ++ liSubterms b p
  | .letE _ t v b _ => here ++ liSubterms t p ++ liSubterms v p ++ liSubterms b p
  | .mdata _ b | .proj _ _ b => here ++ liSubterms b p
  | _ => here

/-- stdpp `tactics.v`: `learn_hyp p`: `pose proof p as H` unless a hypothesis of `p`'s type is in the context (then
`fail 1` inside its own `match goal`, a level-0 failure to the caller). -/
def learn_hyp (p : Expr) : TacticM Unit := withMainContext do
  let P := (← instantiateMVars (← inferType p)).headBeta
  if ← (← getLCtx).anyM fun d => do return !d.isImplementationDetail && (← instantiateMVars d.type) == P then
    -- stdpp's `fail 1` sits inside `learn_hyp`'s own `match goal`, which lets it out at level 0: the caller's `match`
    -- takes the next pair and its `repeat` goes on
    liFail 0 "learn_hyp: the hypothesis is already in the context"
  let g ← getMainGoal
  let (_, g) ← (← g.assert ((← getLCtx).getUnusedName `H) P p).intro1P
  replaceMainGoal [g]

/-! The euclidean-division equations of upstream's `lia` (lithium `base.v:48`: `Ltac Zify.zify_post_hook ::=
Z.to_euclidean_division_equations`), at the port's counterparts (`Z.quot`/`Z.rem` ↦ `Int.tdiv`/`Int.tmod` behind
`RefinedC.Caesium.Z.quot`/`rem`, `Z.div`/`Z.modulo` ↦ `Int.fdiv`/`Int.fmod` behind `RefinedC.Caesium.Z.div`/`modulo`): the facts
`Z.to_euclidean_division_equations` poses (`Stdlib/omega/PreOmega.v:55–78`: `div_mod_to_equations_generalize` —
`Z.div_mod`, `Z.mod_pos_bound`, `Z.mod_neg_bound`, `div_0_r_ext`, `mod_0_r_ext`; `quot_rem_to_equations_generalize` —
`Z.quot_rem'`, `rem_bound_pos_pos`, `rem_bound_pos_neg`, `rem_bound_neg_pos`, `rem_bound_neg_neg`, `quot_0_r_ext`,
`rem_0_r_ext`), one lemma each under upstream's name, from core's `Int.tmod`/`tdiv`/`fmod`/`fdiv` facts. -/
/-- Coq `Z.quot_rem' a b : a = b * (a ÷ b) + Z.rem a b`, at the host's orientation. -/
theorem Z.quot_rem' (a b : Int) : RefinedC.Caesium.Z.rem a b + RefinedC.Caesium.Z.quot a b * b = a := Int.tmod_add_tdiv_mul a b
/-- PreOmega `rem_bound_pos_pos x y : 0 < y → 0 ≤ x → 0 ≤ Z.rem x y < y`. -/
theorem Z.rem_bound_pos_pos (x y : Int) : 0 < y → 0 ≤ x → 0 ≤ RefinedC.Caesium.Z.rem x y ∧ RefinedC.Caesium.Z.rem x y < y :=
  fun hy hx => ⟨Int.tmod_nonneg y hx, Int.tmod_lt_of_pos x hy⟩
/-- PreOmega `rem_bound_neg_pos x y : y < 0 → 0 ≤ x → 0 ≤ Z.rem x y < -y`. -/
theorem Z.rem_bound_neg_pos (x y : Int) : y < 0 → 0 ≤ x → 0 ≤ RefinedC.Caesium.Z.rem x y ∧ RefinedC.Caesium.Z.rem x y < -y := fun hy hx => by
  show 0 ≤ x.tmod y ∧ x.tmod y < -y
  rw [← Int.tmod_neg]
  exact ⟨Int.tmod_nonneg _ hx, Int.tmod_lt_of_pos x (Int.neg_pos_of_neg hy)⟩
/-- PreOmega `rem_bound_pos_neg x y : 0 < y → x ≤ 0 → -y < Z.rem x y ≤ 0`. -/
theorem Z.rem_bound_pos_neg (x y : Int) : 0 < y → x ≤ 0 → -y < RefinedC.Caesium.Z.rem x y ∧ RefinedC.Caesium.Z.rem x y ≤ 0 := fun hy hx => by
  show -y < x.tmod y ∧ x.tmod y ≤ 0
  have h1 : 0 ≤ (-x).tmod y := Int.tmod_nonneg y (Int.neg_nonneg_of_nonpos hx)
  have h2 : (-x).tmod y < y := Int.tmod_lt_of_pos (-x) hy
  rw [Int.neg_tmod] at h1 h2
  omega
/-- PreOmega `rem_bound_neg_neg x y : y < 0 → x ≤ 0 → y < Z.rem x y ≤ 0`. -/
theorem Z.rem_bound_neg_neg (x y : Int) : y < 0 → x ≤ 0 → y < RefinedC.Caesium.Z.rem x y ∧ RefinedC.Caesium.Z.rem x y ≤ 0 := fun hy hx => by
  have h : -(-y) < x.tmod (-y) ∧ x.tmod (-y) ≤ 0 := Z.rem_bound_pos_neg x (-y) (Int.neg_pos_of_neg hy) hx
  show y < x.tmod y ∧ x.tmod y ≤ 0
  rw [Int.tmod_neg] at h
  omega
/-- PreOmega `quot_0_r_ext x y : y = 0 → Z.quot x y = 0`. -/
theorem Z.quot_0_r_ext (x y : Int) : y = 0 → RefinedC.Caesium.Z.quot x y = 0 := fun h => by subst h; exact Int.tdiv_zero x
/-- PreOmega `rem_0_r_ext x y : y = 0 → Z.rem x y = x`. -/
theorem Z.rem_0_r_ext (x y : Int) : y = 0 → RefinedC.Caesium.Z.rem x y = x := fun h => by subst h; exact Int.tmod_zero x
/-- Coq `Z.div_mod a b : b ≠ 0 → a = b * (a / b) + a mod b`, at the host's orientation and without the premise (core's
`fmod_add_fdiv_mul` holds at `b = 0` too). -/
theorem Z.div_mod' (a b : Int) : RefinedC.Caesium.Z.modulo a b + RefinedC.Caesium.Z.div a b * b = a := Int.fmod_add_fdiv_mul a b
/-- Coq `Z.mod_pos_bound a b : 0 < b → 0 ≤ a mod b < b`. -/
theorem Z.mod_pos_bound (a b : Int) : 0 < b → 0 ≤ RefinedC.Caesium.Z.modulo a b ∧ RefinedC.Caesium.Z.modulo a b < b :=
  fun h => ⟨Int.fmod_nonneg_of_pos a h, Int.fmod_lt_of_pos a h⟩
/-- Coq `Z.mod_neg_bound a b : b < 0 → b < a mod b ≤ 0`. -/
theorem Z.mod_neg_bound (a b : Int) : b < 0 → b < RefinedC.Caesium.Z.modulo a b ∧ RefinedC.Caesium.Z.modulo a b ≤ 0 := fun h => by
  show b < a.fmod b ∧ a.fmod b ≤ 0
  have h1 : 0 ≤ (-a).fmod (-b) := Int.fmod_nonneg_of_pos (-a) (Int.neg_pos_of_neg h)
  have h2 : (-a).fmod (-b) < -b := Int.fmod_lt_of_pos (-a) (Int.neg_pos_of_neg h)
  rw [Int.neg_fmod_neg] at h1 h2
  omega
/-- PreOmega `div_0_r_ext x y : y = 0 → x / y = 0`. -/
theorem Z.div_0_r_ext (x y : Int) : y = 0 → RefinedC.Caesium.Z.div x y = 0 := fun h => by subst h; exact Int.fdiv_zero x
/-- PreOmega `mod_0_r_ext x y : y = 0 → x mod y = x`. -/
theorem Z.mod_0_r_ext (x y : Int) : y = 0 → RefinedC.Caesium.Z.modulo x y = x := fun h => by subst h; exact Int.fmod_zero x

/-- The `lia` front: `li_lia_ref` — `RefinedC/Tactics/Solvers.lean`'s `liaTactic`
(its body: a hypothesis `P → False` — the unfolded `¬ P` that `refined_solver`'s
`unfold not in *` leaves, which Coq's `lia` reads as a negation and `omega` does not — folded back to `¬ P`, a conversion;
upstream's euclidean-division equations posed (`liZEuclid`, the twelve facts above); then core's `lia`
— `grind only [lia]`, a thin wrapper around `grind` (`Init/Grind/Tactics.lean`) — then
`omega`, under `first`). The fragment, both ways (the `lia` row): what Coq's `lia` proves and this does not, and the
converse. -/
def liLia : TacticM Unit := liTacticCall `lia do (← li_lia_ref.get)

scoped elab (name := liLia_tactic) "liLia" : tactic => withoutRecover liLia

/-- Coq's `have ?:= c a b ltac:(lia) ltac:(lia)` (and `pose proof (c a b)` with no premise): the lemma `c` at the
arguments given, each remaining premise a goal the `lia` counterpart must close, the conclusion asserted under a fresh
name (`H`); a premise `lia` cannot close fails the whole, which upstream's `try` absorbs. -/
def liHaveLia (c : Name) (args : Array Expr) : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let e := mkAppN (← mkConstWithFreshMVarLevels c) args
  let (ms, _, concl) ← forallMetaTelescope (← inferType e)
  for m in ms do
    m.mvarId!.setKind .syntheticOpaque
    setGoals [m.mvarId!]
    liSolve liLia
  setGoals [g]
  let (_, g') ← (← g.assert ((← getLCtx).getUnusedName `H) (← instantiateMVars concl)
    (← instantiateMVars (mkAppN e ms))).intro1P
  replaceMainGoal [g']

/-- The first subterm of `e` (pre-order, the function before the arguments) satisfying `p`, replaced by `r` of it —
Coq's `context C [pat]` selecting one occurrence — with the occurrence; `none` when there is none. -/
partial def liReplaceFirst (e : Expr) (p : Expr → Bool) (r : Expr → Expr) : Option (Expr × Expr) :=
  if p e then some (r e, e) else
  let under (k : Expr → Expr) (sub : Expr) : Option (Expr × Expr) := (liReplaceFirst sub p r).map fun (s, o) => (k s, o)
  -- boundary: `Option` alternation over the subterms, no exception caught
  match e with
  | .app f a => under (.app · a) f <|> under (.app f ·) a
  | .lam n t b bi => under (.lam n · b bi) t <|> under (.lam n t · bi) b
  | .forallE n t b bi => under (.forallE n · b bi) t <|> under (.forallE n t · bi) b
  | .letE n t v b nd => under (.letE n · v b nd) t <|> under (.letE n t · b nd) v <|> under (.letE n t v · nd) b
  | .mdata d b => under (.mdata d ·) b
  | .proj n i b => under (.proj n i ·) b
  | _ => none

/-- solvers.v:155: `enrich_context_base := repeat match goal with | |- context C [Z.quot ?a ?b] => let G := context
C[enrich_marker Z.quot a b] in change_no_check G; try have ?:= Z.quot_lt a b ltac:(lia) ltac:(lia); try have ?:=
Z.quot_pos a b ltac:(lia) ltac:(lia) | |- context C [Z.rem ?a ?b] => … try have ?:= Z.rem_bound_pos a b ltac:(lia)
ltac:(lia) | |- context C [Z.modulo ?a ?b] => … try have ?:= Z.mod_bound_pos a b ltac:(lia) ltac:(lia) | |- context C
[length (filter ?P ?l)] => … pose proof (length_filter P l) end`: each arm on the first occurrence of its pattern in
the goal, the occurrence marked (`enrich_marker`, so that it is not matched again), the facts added under `try` (an
occurrence under a binder gets its marker and no fact, as upstream's `have` fails on the bound variables). -/
def enrich_context_base : TacticM Unit := focus <| withMainContext do
  let mark (f : Expr) (args : Array Expr) : MetaM Expr := do
    return mkAppN (← mkAppM ``enrich_marker #[f]) args
  let arm (pat : Expr → Bool) (marked : Expr → MetaM Expr) (facts : Expr → TacticM Unit) : TacticM Unit := do
    let t ← instantiateMVars (← getMainTarget)
    -- `context C [pat]`: the first occurrence, found and then replaced by its marked form (the same traversal twice)
    let some (_, occ) := liReplaceFirst t pat id | liNoMatch m!"enrich_context_base: No matching clauses for match."
    let m ← marked occ
    let some (t', _) := liReplaceFirst t pat (fun _ => m) | liNoMatch m!"enrich_context_base: No matching clauses for match."
    liChangeNoCheck t'
    unless occ.hasLooseBVars do facts occ
  let quot := fun (e : Expr) => e.isAppOfArity ``RefinedC.Caesium.Z.quot 2
  let rem := fun (e : Expr) => e.isAppOfArity ``RefinedC.Caesium.Z.rem 2
  let modulo := fun (e : Expr) => e.isAppOfArity ``RefinedC.Caesium.Z.modulo 2
  let lenFilter := fun (e : Expr) => e.isAppOfArity ``List.length 2 && (e.getArg! 1).consumeMData.isAppOfArity ``List.filter 3
  liRepeat <| liMatch #[
    arm quot (fun e => mark e.getAppFn e.getAppArgs) fun e => do
      liTry (liHaveLia ``Z.quot_lt #[e.getArg! 0, e.getArg! 1])
      liTry (liHaveLia ``Z.quot_pos #[e.getArg! 0, e.getArg! 1]),
    arm rem (fun e => mark e.getAppFn e.getAppArgs) fun e => do
      liTry (liHaveLia ``Z.rem_bound_pos #[e.getArg! 0, e.getArg! 1]),
    arm modulo (fun e => mark e.getAppFn e.getAppArgs) fun e => do
      liTry (liHaveLia ``Z.mod_bound_pos #[e.getArg! 0, e.getArg! 1]),
    arm lenFilter (fun e => mark (e.appFn!) #[e.appArg!]) fun e => do
      let fl := (e.getArg! 1).consumeMData
      liHaveLia ``length_filter #[fl.getArg! 0, fl.getArg! 1, fl.getArg! 2]] "enrich_context_base"

scoped elab (name := enrich_context_base_tactic) "enrich_context_base" : tactic => withoutRecover enrich_context_base

/-- solvers.v:176: `enrich_context := enrich_context_base; enrich_context_hook; unfold enrich_marker`. -/
def enrich_context : TacticM Unit := focus <| withMainContext do
  enrich_context_base
  liAllGoals enrich_context_hook
  liAllGoals do
    let g ← getMainGoal
    replaceMainGoal [← liChangeTarget g (← liUnfoldExpr #[``enrich_marker] (← g.getType))]

scoped elab (name := enrich_context_tactic) "enrich_context" : tactic => withoutRecover enrich_context

/-! ## Instantiate foralls using ideas from SMT triggers (solvers.v:188–219) -/

/-- solvers.v:192: `hide_set_Forall`: every hypothesis `set_Forall P s` changed to `tc_opaque set_Forall P s`. stdpp's
`set_Forall` has no counterpart in the port (RefinedC's theories state none, so no goal of the corpus carries one):
the `repeat lazymatch` finds no hypothesis and does nothing, as upstream's on a context without one — not-mirrored
by use. -/
def hide_set_Forall : TacticM Unit := pure ()

scoped elab (name := hide_set_Forall_tactic) "hide_set_Forall" : tactic => withoutRecover hide_set_Forall

/-- solvers.v:199: `set_unfold_trigger := hide_set_Forall; set_unfold`: stdpp's `set_unfold` through its extension
point `li_set_unfold_ref` (the realisation `RefinedC/Tactics/SetSolver.lean`'s `setUnfoldTactic`; unregistered, the
ref's default fails closed naming it). -/
def set_unfold_trigger : TacticM Unit := do
  hide_set_Forall
  (← li_set_unfold_ref.get)

scoped elab (name := set_unfold_trigger_tactic) "set_unfold_trigger" : tactic => withoutRecover set_unfold_trigger

/-- solvers.v:204: `trigger_foralls`: the `set_Forall _ (_ ∪ _)` hypotheses split (lines 206–210), the singleton ones
turned by `set_Forall_singleton` (line 212), each `set_Forall _ s` instantiated at every `_ ∈ s` (line 214) — three
`repeat match goal` loops over a term without a counterpart (`hide_set_Forall`), each matching nothing —; each
`list_Forall _ l` instantiated at every `l !! _ = Some _` (`learn_hyp (H1 _ _ H2)`, line 217: the `match goal` over
the pairs, the most recent hypotheses first; `learn_hyp`'s `fail 1` on an instance already known ends the `repeat`,
as upstream's does); then `lazy beta in *|-` (every hypothesis β-reduced). -/
def trigger_foralls : TacticM Unit := focus do
  liRepeat <| withMainContext do
    let recent := (← liHypDecls).reverse
    let lookupOf? (ty : Expr) : Option (Expr × Expr × Expr) :=
      let ty := ty.consumeMData
      match ty.eq? with
      | some (_, lhs, rhs) =>
        let lhs := lhs.consumeMData
        let rhs := rhs.consumeMData
        if !rhs.isAppOfArity ``Option.some 2 then none
        else if lhs.isAppOfArity ``RefinedC.Caesium.Lookup.lookup 7 then some (lhs.getArg! 6, lhs.getArg! 5, rhs.getArg! 1)
        else if lhs.isAppOfArity ``GetElem?.getElem? 7 then some (lhs.getArg! 5, lhs.getArg! 6, rhs.getArg! 1)
        else none
      | none => none
    let mut arms : Array (TacticM Unit) := #[]
    for h1 in recent do
      let t1 := (← instantiateMVars h1.type).consumeMData
      unless t1.isAppOfArity ``list_Forall 3 do continue
      let l1 := (t1.getArg! 2).consumeMData
      for h2 in recent do
        let some (l2, i, x) := lookupOf? (← instantiateMVars h2.type) | continue
        unless l2.consumeMData == l1 do continue
        arms := arms.push (learn_hyp (mkApp3 h1.toExpr i x h2.toExpr))
    liMatch arms "trigger_foralls"
  -- lazy beta in *|-
  withMainContext do
    let g ← getMainGoal
    let g ← liChangeHypsWhere g fun _ ty => do return some (← Core.betaReduce ty)
    replaceMainGoal [g]

scoped elab (name := trigger_foralls_tactic) "trigger_foralls" : tactic => withoutRecover trigger_foralls

/-! ## `solve_goal` (solvers.v:221–242), with the stdpp counterparts it needs -/

/-- lithium `base.v:133`: `reduce_closed x := is_closed_term x; let r := eval vm_compute in x in change_no_check x with
r in *` (stdpp's `is_closed_term`: `x` mentions no hypothesis): the evaluation the host's `Meta.reduce` (full reduction
at the default transparency, the counterpart of `vm_compute` on a closed term, by the kernel's reduction alone — neither
compiled evaluation nor an `ofReduce*` axiom; its raw
numerals re-expressed as the elaborated `OfNat.ofNat` literals the host's tactics read), the occurrences of `x` replaced
by the result in the goal and every hypothesis. -/
def reduce_closed (x : Expr) : TacticM Unit := liTacticCall `reduce_closed <| withMainContext do
  let x ← instantiateMVars x
  liTacticCall `is_closed_term do
    unless ← liIsClosedTerm x do liNoMatch m!"reduce_closed: {x} is not a closed term"
  -- `eval vm_compute in x`: `li_reduce_closed_ref` (`reduceClosedTactic`, the evaluation and its literal
  -- re-expression; the replacement in the goal and the hypotheses is the context discipline, here)
  let r ← liReduceClosedExpr x
  let g ← getMainGoal
  let g ← liChangeTarget g ((← instantiateMVars (← g.getType)).replace fun e => if e == x then some r else none)
  let g ← liChangeHypsWhere g fun _ ty => do return some (ty.replace fun e => if e == x then some r else none)
  replaceMainGoal [g]

/-- lithium `base.v:150`: `tac_evar_safe_vm_compute`. -/
theorem tac_evar_safe_vm_compute {A : Sort u} (x y : A) : (∀ z, y = z → x = z) → x = y := fun h => h y rfl

/-- lithium `base.v:156`: `evar_safe_vm_compute := apply tac_evar_safe_vm_compute; intros ? H; vm_compute; apply H` —
"vm_compute likes to mess with evars that it finds in the goal, so evar_safe_vm_compute hides them": on `x = y` (the
evars in `y`), the goal becomes `∀ z, y = z → x = z`, `z` and `H : y = z` are introduced, the goal `x = z` evaluated —
`vm_compute` on a goal whose one closed computation is `x`: `reduce_closed x`, the `vm_compute` counterpart the port has
(no second realisation) — then `H` applied: the evaluated `x` unified with `y`'s evars (here beside
`reduce_closed`). -/
def evar_safe_vm_compute : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let [g] ← g.apply (← mkConstWithFreshMVarLevels ``tac_evar_safe_vm_compute)
    | throwError "evar_safe_vm_compute: one goal expected after tac_evar_safe_vm_compute"
  let (#[_, h], g) ← liTacticCall `intro (g.introN 2) | throwError "evar_safe_vm_compute: two introductions expected"
  replaceMainGoal [g]
  withMainContext do
    let some (_, x, _) := (← instantiateMVars (← getMainTarget)).consumeMData.eq? | throwError "evar_safe_vm_compute: an equation expected"
    -- upstream's `vm_compute` reduces an open goal as far as it can; the counterpart evaluates closed terms only
    -- (`reduce_closed`), so an open `x` is refused, Lean-forced (the one corpus
    -- use, `examples/tests.c:199`'s `ReduceAnnot` on a closed term, is unaffected)
    if x.hasFVar || x.hasMVar || x.hasLooseBVars then
      liUnsupported m!"evar_safe_vm_compute: `vm_compute` on the open term {x} — the counterpart evaluates closed terms only (`reduce_closed`), where Coq's reduces as far as it can"
    reduce_closed x
  replaceMainGoal (← liHost .apply ((← getMainGoal).apply (mkFVar h)))

scoped elab (name := evar_safe_vm_compute_tactic) "evar_safe_vm_compute" : tactic => withoutRecover evar_safe_vm_compute

/-- lithium `definitions.v:324`: `Hint Extern 10 (LiEntails _ _ (li_tactic (li_vm_compute _ _) _)) => eapply
li_vm_compute_tac; [evar_safe_vm_compute | shelve] : li_entails` (here, beside `evar_safe_vm_compute`, above
`definitions.lean` in the import order): `eapply` ↦ `apply` with the lemma's `x` and its premises left as
metavariables, the equation `f a = Some ?x` solved by `evar_safe_vm_compute`, the premise `LiEntailsShelved Δ M (T ?x)`
shelved — out of the list, natural, for `unshelve_li_entails`, as the shelving hint's. -/
@[li_hint_extern 10 (LiEntails _ _ (li_tactic (li_vm_compute _ _) _)) : li_entails]
def li_vm_compute_hint : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let gs ← liHost .apply (g.apply (← mkConstWithFreshMVarLevels ``li_vm_compute_tac))
  let mut eq? : Option MVarId := none
  let mut sh? : Option MVarId := none
  for g' in gs do
    let ty := (← instantiateMVars (← g'.getType)).consumeMData
    if ty.isAppOfArity ``Eq 3 then eq? := some g'
    else if ty.isAppOf ``LiEntailsShelved then sh? := some g'
  let some geq := eq? | throwError "li_vm_compute_hint: the equation expected"
  let some gsh := sh? | throwError "li_vm_compute_hint: the shelved premise expected"
  setGoals [geq]
  liSolve evar_safe_vm_compute  -- the equation closed, the list empty
  gsh.setKind .natural
  setGoals []

/-- solvers.v:222: `reduce_closed_Z`: `reduce_closed_Z_hook`, then `repeat match goal with` over the closed `(a * b)%nat`,
`a ≪ b`, `a ≫ b` subterms — of the goal, then of a hypothesis (the most recent first), per shape in upstream's
order — each `progress reduce_closed`. -/
def reduce_closed_Z : TacticM Unit := focus do
  reduce_closed_Z_hook
  liRepeat <| withMainContext do
    let closed (e : Expr) : Bool := !e.hasFVar && !e.hasMVar && !e.hasLooseBVars
    let shapes : Array (Expr → Bool) := #[
      fun e => e.isAppOfArity ``HMul.hMul 6 && (e.getArg! 0).consumeMData.isConstOf ``Nat,
      fun e => e.isAppOfArity ``RefinedC.Caesium.Z.shiftl 2,
      fun e => e.isAppOfArity ``RefinedC.Caesium.Z.shiftr 2]
    let goal ← instantiateMVars (← getMainTarget)
    let hyps ← (← liHypDecls).reverse.mapM fun d => instantiateMVars d.type
    let mut arms : Array (TacticM Unit) := #[]
    for p in shapes do
      for t in #[goal] ++ hyps do
        for c in liSubterms t (fun e => p e && closed e) do
          arms := arms.push (liProgress (reduce_closed c))
    liMatch arms "reduce_closed_Z"

scoped elab (name := reduce_closed_Z_tactic) "reduce_closed_Z" : tactic => withoutRecover reduce_closed_Z

/-! The occurrence search of `case_bool_decide`, `case_decide` and `case_match` — `liFirstOccurrence` (the first subterm
of the kind in a hypothesis, the most recent first, else in the goal: Coq's `match goal` with the hypothesis arm before
the goal's) with `case_match`'s scrutinee selection — is `RefinedC/Tactics/CaseSplits.lean`'s
`caseSplitFindTactic`, registered into `li_case_split_find_ref`;
the fronts below read it through `liCaseSplitFind` (`tactics.lean`). -/

/-- Coq's `rewrite ->heq in *` (`leibnizInAll`): the goal and each hypothesis where the equation's left side
occurs, every occurrence — the `rewrite` counterpart (`liRewrite`, `rewriteTactic` of `RefinedC/Tactics/Rewriting.lean`;
the left side is read from the lemma's type). -/
def liRewriteWhere (heq : Expr) : TacticM Unit := liTacticCall `rewrite (liRewrite (.leibnizInAll heq))

/-- stdpp `decidable.v:188`: `case_bool_decide`: the first `bool_decide P` in a hypothesis or the goal (the port's
`decide P : Bool`) — the extension point `liCaseSplitFind .boolDecide` (`caseSplitFindTactic`)
—, `destruct_decide (bool_decide_reflect P dec)` — the extension point `liDestructDecide` (its
realisation `CaseSplits.lean`'s `destructDecideTactic`: the host's `by_cases` and
the occurrences rewritten by `decide_eq_true`/`decide_eq_false` where they are). -/
def case_bool_decide : TacticM Unit := liTacticCall `case_bool_decide <| focus <| withMainContext do
  match ← liCaseSplitFind .boolDecide with
  | none => liNoMatch m!"case_bool_decide: No matching clauses for match."
  | some (.scrutinee x) => liImplError m!"case_bool_decide: the search returned a scrutinee for `bool_decide P`:{indentExpr x}"
  | some (.decideNode e) => discard <| liDestructDecide e

scoped elab (name := case_bool_decide_tactic) "case_bool_decide" : tactic => withoutRecover case_bool_decide

/-- stdpp `decidable.v:45`: `case_decide`: the first `decide P` (a `sumbool`) in a hypothesis or the goal — the port's
`if P then … else …` (`ite`/`dite`, the spelling of `if decide P then …`), the extension point `liCaseSplitFind .decide`
—, `destruct_decide (decide P)` through the extension point `liDestructDecide`. -/
def case_decide : TacticM Unit := liTacticCall `case_decide <| focus <| withMainContext do
  match ← liCaseSplitFind .decide with
  | none => liNoMatch m!"case_decide: No matching clauses for match."
  | some (.scrutinee x) => liImplError m!"case_decide: the search returned a scrutinee for `decide P`:{indentExpr x}"
  | some (.decideNode e) => discard <| liDestructDecide e

scoped elab (name := case_decide_tactic) "case_decide" : tactic => withoutRecover case_decide

/-- stdpp `tactics.v`: `case_match`: the first `match x with …` in a hypothesis or the goal whose scrutinee `x` is not
a constructor — the extension point `liCaseSplitFind .anyMatch` (the search with the scrutinee selection: the host's
`match`es include its `cond` (`if b then …` on a `bool`, destructed as Coq's) and its `ite`/`dite`, Coq's `match decide
P with` or, on `b = true`/`b = false`, Coq's `match b`)
—, then `destruct x eqn:H` on Coq's `?x` — the extension point `liDestructEqn` (the host's `cases H : x`)
whatever the scrutinee's own shape (`match (if decide (a = 1) then Some 1 else None) with …` cases on the option);
on the port's spelling of `decide P` found as the match itself (the `ite`/`dite` node the search returns as a
`decideNode`, Coq's scrutinee having no term of its own) `destruct (decide P) eqn:H` is `destruct_decide`'s split, the
extension point `liDestructDecide` — the route carried by the search's result. -/
def case_match : TacticM Unit := liTacticCall `case_match <| focus <| withMainContext do
  match ← liCaseSplitFind .anyMatch with
  | none => liNoMatch m!"case_match: No matching clauses for match."
  | some (.decideNode e) => discard <| liDestructDecide e
  | some (.scrutinee x) => discard <| liDestructEqn x

scoped elab (name := case_match_tactic) "case_match" : tactic => withoutRecover case_match

/-- pure_definitions.v:63: `Tactic Notation "can_solve" := can_solve_hook` (the front of the solver hook; the hint of
line 65 is `can_solve_hint` above). -/
scoped elab (name := can_solve_tactic) "can_solve" : tactic => withoutRecover can_solve_hook

/-- solvers.v:235: `solve_goal := simpl; try fast_done; solve_goal_prepare_hook; normalize_and_simpl_goal;
solve_goal_normalized_prepare_hook; reduce_closed_Z; enrich_context; repeat case_bool_decide => //; repeat case_decide
=> //; repeat case_match => //; refined_solver lia` — each step on every goal the previous left (Ltac's `;`), ssreflect's
`=> //` as `try done` on each; the `lia` counterpart `liLia`. On every goal of the
invocation, not the main goal alone: an Ltac chain invoked on several goals — upstream's
`rc::lemmas` sugar `apply: L; solve_goal`, where `apply:` leaves the lemma's premises — runs each of its steps over the
whole goal list before the next (Coq's `tclTHEN`), so `fast_done` on a later premise instantiates the evar an earlier
premise's `lia` needs (`min_array`'s `index_of_min_list_Z_take_last`: `?m < i` closes only once `elts !! ?m = Some
?xm` has set `?m := res`); a `focus` would run the whole chain on one goal at a time;
on a single goal there is no difference. -/
def solve_goal : TacticM Unit := do
  liAllGoals liSimplTac
  liAllGoals (liTry fast_done)
  liAllGoals solve_goal_prepare_hook
  liAllGoals normalize_and_simpl_goal
  liAllGoals solve_goal_normalized_prepare_hook
  liAllGoals reduce_closed_Z
  liAllGoals enrich_context
  liAllGoals (liRepeat do case_bool_decide; liAllGoals (liTry done))
  liAllGoals (liRepeat do case_decide; liAllGoals (liTry done))
  liAllGoals (liRepeat do case_match; liAllGoals (liTry done))
  liAllGoals (refined_solver liLia)

scoped elab (name := solve_goal_tactic) "solve_goal" : tactic => withoutRecover solve_goal

/-! ## lithium `base.v:101–105` and stdpp's `solve_proper` family (`tactics.v:365–576`), Iris's `f_contractive`
(`algebra/ofe.v:446`): the counterparts `typing/type.v`'s `solve_type_proper` composes -/

/-- lithium `base.v:101`: `rel_to_eq`. -/
theorem rel_to_eq {A : Sort u} (R : A → A → Prop) [Std.Refl R] (x y : A) : x = y → R x y := fun h => h ▸ Std.Refl.refl x

/-- lithium `base.v:105`: `fast_reflexivity := notypeclasses refine (rel_to_eq _ _ _ _); [solve [typeclasses eauto]|];
lazymatch goal with |- ?x = ?y => lazymatch x with | y => exact: (eq_refl x) end end`: the goal `R x y` refined by
`rel_to_eq`, its `Reflexive R` hole by the host's synthesis of `Std.Refl R` (a dependency class outside the engine's
tables, as the `⊑` hint's `PreOrder`; its failure ordinary, as upstream's `solve [typeclasses eauto]`), then the
equation closed by `eq_refl` only when its sides are syntactically equal (the `lazymatch` on `x` with the bound `y`
is syntactic; `exact: eq_refl` is never reached otherwise). -/
def fast_reflexivity : TacticM Unit := focus <| withMainContext do
  let [gR, gEq] ← liNotypeclassesRefine (← mkConstWithFreshMVarLevels ``rel_to_eq)
    | throwError "fast_reflexivity: two goals expected after rel_to_eq"
  setGoals [gR]
  withMainContext do liExact (← liHost .synth (synthInstance (← instantiateMVars (← getMainTarget))))
  setGoals [gEq]
  withMainContext do
    let some (_, x, y) := (← instantiateMVars (← getMainTarget)).consumeMData.eq?
      | liNoMatch m!"fast_reflexivity: No matching clauses for match."
    unless x == y do liNoMatch m!"fast_reflexivity: {x} is not {y}"
    liExactEqRefl

scoped elab (name := fast_reflexivity_tactic) "fast_reflexivity" : tactic => withoutRecover fast_reflexivity

/-- stdpp `tactics.v:365`: `simplify_eq := repeat match goal with | H : _ ≠ _ |- _ => by case H; try clear H | H : _ = _ →
False |- _ => by case H; try clear H | H : ?x = _ |- _ => subst x | H : _ = ?x |- _ => subst x | H : _ = _ |- _ =>
discriminate H | H : ?f _ = ?f _ |- _ => apply (inj f) in H | H : ?f _ _ = ?f _ _ |- _ => apply (inj2 f) in H; destruct H
| … end`, the arms over the hypotheses (the most recent first): a negation hypothesis closes the goal (`case H` then
ssreflect's `by`: `exfalso; apply H; done`), an equation with a variable side is substituted (`subst_vars`, the host's,
every such hypothesis at once — Coq's one at a time, the same fixpoint), a constructor-discriminable one closes the goal
(`discriminate H` through `liDiscriminate`, the extension point: the bare `discriminate`'s search over every equation
hypothesis, the goal closed either way), and `H : f a = f b` becomes `a = b` through the `Inj` counterpart's
instance found by the host (none registered here: the arm fails ordinarily, as Coq's `apply (inj f)` without an
instance); `H : ?x = ?x` is cleared (tactics.v:383); `inj2` and the
partially-applied `inj` arms have no counterpart (`Inj2` is not ported) and are absent, as are the two `Some` arms
(tactics.v:385–387, `congruence`'s). -/
def simplify_eq : TacticM Unit := focus <| liRepeat <| withMainContext do
  let recent := (← liHypDecls).reverse
  let mut arms : Array (TacticM Unit) := #[]
  for d in recent do
    let ty := (← instantiateMVars d.type).consumeMData
    if ty.isAppOfArity ``Ne 3 || (ty.isArrow && ty.bindingBody!.consumeMData.isConstOf ``False) then
      arms := arms.push (liSolve do
        liTacticCall `case do
          liExfalso
          replaceMainGoal (← liHost .apply ((← getMainGoal).apply d.toExpr))
        liAllGoals done)
  if ← recent.anyM fun d => do
      let ty := (← instantiateMVars d.type).consumeMData
      return ty.eq?.any fun (_, a, b) => a.consumeMData.isFVar || b.consumeMData.isFVar then
    arms := arms.push (liProgress liSubst)
  for d in recent do
    let ty := (← instantiateMVars d.type).consumeMData
    if ty.eq?.isSome then
      -- Coq's `discriminate H` through the `discriminate` extension point;
      -- the counterpart is the bare `discriminate`, every equation hypothesis tried (`discrEverywhere`) where Coq's reads
      -- `H` alone — the goal closed either way, the arm per hypothesis as Coq's `match goal`
      arms := arms.push liDiscriminate
  for d in recent do
    let ty := (← instantiateMVars d.type).consumeMData
    if let some (B, a, b) := ty.eq? then
      let a := a.consumeMData; let b := b.consumeMData
      if a.isApp && b.isApp && a.appFn! == b.appFn! then
        arms := arms.push (do
          let f := a.appFn!
          let A ← inferType a.appArg!
          -- `apply (inj f) in H` fails ordinarily if f cannot have Inj's
          -- nondependent arrow type (e.g. @List.nil). Check by conversion:
          -- a syntactically dependent but constant family can still apply.
          unless ← isDefEq (← inferType f) (← mkArrow A B) do
            liNoMatch m!"simplify_eq: inj requires a nondependent function"
          let eqRel (X : Expr) : MetaM Expr := do
            let u ← getLevel X
            return Expr.lam `x X (Expr.lam `y X (mkApp3 (mkConst ``Eq [u]) X (.bvar 1) (.bvar 0)) .default) .default
          let inst ← liHost .synth (synthInstance (← mkAppM ``Inj #[← eqRel A, ← eqRel B, f]))
          let h' ← mkAppOptM ``Inj.inj #[none, none, none, none, some f, some inst, some a.appArg!, some b.appArg!, some d.toExpr]
          let g ← getMainGoal
          let (_, g) ← (← g.assert d.userName (← inferType h') h').intro1P
          replaceMainGoal [g]
          -- `apply (inj f) in H` (tactics.v:373), Coq's replacing site (`internal_cut replace`, `clear_for_replacing`):
          -- the old `H` cleared through the clear counterpart — its restriction then the host's clear, class 1 where the
          -- clear fails (a `tryClear` would keep it silently)
          liClear d.fvarId)
  -- | H : ?x = ?x |- _ => clear H (tactics.v:383): the pattern's two
  -- `?x` are one — the sides syntactically the same term, Ltac's pattern unification being syntactic up to the
  -- metas; the hypothesis cleared through the `clear` counterpart
  for d in recent do
    let ty := (← instantiateMVars d.type).consumeMData
    if let some (_, a, b) := ty.eq? then
      if a.consumeMData == b.consumeMData then
        arms := arms.push (liClear d.fvarId)  -- upstream's `clear H` through the clear counterpart (`liClear`, Coq's evar restriction)
  liMatch arms "simplify_eq"

scoped elab (name := simplify_eq_tactic) "simplify_eq" : tactic => withoutRecover simplify_eq

/-- stdpp `tactics.v:519`: `solve_proper_unfold := try lazymatch goal with | |- ?R ?t1 ?t2 => let h1 := get_head t1 in
let h2 := get_head t2 in unify h1 h2; unfold h1 end`: the two sides' heads unified, the head unfolded — a constant by
the host's `unfold` (δ, then β), a let-bound variable by `liZetaDeltaTarget`; any other head is Coq's `unfold`'s
ordinary failure. -/
def solve_proper_unfold : TacticM Unit := liTry <| withMainContext do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData
  unless t.getAppNumArgs ≥ 2 do liNoMatch m!"solve_proper_unfold: No matching clauses for match."
  let h1 := get_head t.appFn!.appArg!.consumeMData
  let h2 := get_head t.appArg!.consumeMData
  unless ← withAssignableSyntheticOpaque (isDefEq h1 h2) do liNoMatch m!"unify: {h1} and {h2} do not unify"
  let g ← getMainGoal
  if let some c := h1.constName? then
    replaceMainGoal [← liChangeTarget g (← liUnfoldExpr #[c] (← instantiateMVars (← g.getType)))]
  else if h1.isFVar && (← h1.fvarId!.getDecl).isLet then
    replaceMainGoal [← liZetaDeltaTarget g h1.fvarId!]
  else liNoMatch m!"unfold {h1}: not unfoldable"

/-- stdpp `tactics.v:531`: `solve_proper_prepare := intros; repeat lazymatch goal with | |- Proper _ _ => intros ??? |
|- (_ ==> _)%signature _ _ => intros ??? | |- pointwise_relation _ _ _ _ => intros ? | |- ?R ?f _ => let f' :=
constr:(λ x, f x) in intros ?; intros end; simplify_eq; (solve_proper_unfold + idtac); simpl`, up to `simplify_eq`:
a `Proper (…) T` goal is one of the port's classes standing for a `Proper` statement (`TypeMono T`, the dictionary:
a one-field class in `Prop` whose field is the relation's statement), its constructor applied and the three binders
introduced; `(_ ==> _)%signature` has no counterpart (`respectful`), its arm absent; a `pointwise_relation` goal is a `∀`
whose body relates two applications; `?R ?f _` with `f` a function — the eta-expansion `λ x, f x` succeeds iff `f`'s
type is a product — introduces one binder and then every binder. The tail `(solve_proper_unfold + idtac); simpl` is
Coq's backtracking choice `+`, which backtracks into the continuation: `solve_proper_core` runs it over the two
continuations (`liFirst`), so it is not here. -/
def solve_proper_prepare : TacticM Unit := focus <| withMainContext do
  liIntros
  liRepeat <| withMainContext do
    let t := (← instantiateMVars (← getMainTarget)).consumeMData
    liMatch #[
      do
        let some cls := (← isClass? t) | liNoMatch m!"not a Proper goal"
        let some (.inductInfo info) := (← getEnv).find? cls | liNoMatch m!"not a Proper goal"
        unless info.ctors.length == 1 && info.numIndices == 0 do liNoMatch m!"not a Proper goal"
        let some (.ctorInfo ctor) := (← getEnv).find? info.ctors[0]! | liNoMatch m!"not a Proper goal"
        unless ctor.numFields == 1 do liNoMatch m!"not a Proper goal"
        liConstructor
        for _ in [0:3] do discard <| liIntroFresh `H,
      do
        let .forallE _ _ body _ := t | liNoMatch m!"not a pointwise relation"
        unless body.getAppNumArgs ≥ 2 && (body.appFn!.appArg!).consumeMData.isApp && body.appArg!.consumeMData.isApp do
          liNoMatch m!"not a pointwise relation"
        discard <| liIntroFresh `x,
      do
        unless t.getAppNumArgs ≥ 2 do liNoMatch m!"solve_proper_prepare: No matching clauses for match."
        let f := t.appFn!.appArg!
        unless (← whnf (← inferType f)).isForall do liNoMatch m!"{f} is not a function"
        discard <| liIntroFresh `x
        liIntros] "solve_proper_prepare"
  simplify_eq

/-- stdpp `tactics.v:415`: `clean_flip := repeat match goal with | |- (flip ?R) ?x ?y => change (R y x) | H : (flip ?R)
?x ?y |- _ => change (R y x) in H end` — no `flip` in the port's relations, so the arms match nothing. -/
def clean_flip : TacticM Unit := liRepeat (liMatch #[] "clean_flip")

/-- stdpp `tactics.v:558`: `solve_proper_finish := eassumption || match goal with | H : ?R1 ?x ?y |- ?R2 ?x ?y =>
no_new_unsolved_evars ltac:(eapply (is_solve_proper_subrelation H)) end`: `assumption` (the host's unifies with the
goal's metavariables as `eassumption` does), else the arm — whose `SolveProperSubrelation R1 R2` instance search has
no counterpart (stdpp's class over `subrelation`, the setoid machinery): refused where its pattern matches (a hypothesis
relating the goal's two sides by another relation), Lean-forced; the closure condition: the setoid counterparts. -/
def solve_proper_finish : TacticM Unit := focus <| withMainContext do
  liOrElse liEassumption do
    let t := (← instantiateMVars (← getMainTarget)).consumeMData
    unless t.getAppNumArgs ≥ 2 do liNoMatch m!"solve_proper_finish: No matching clauses for match."
    let x := t.appFn!.appArg!
    let y := t.appArg!
    let arms ← (← liHypDecls).reverse.filterMapM fun d => do
      let ty := (← instantiateMVars d.type).consumeMData
      unless ty.getAppNumArgs ≥ 2 && ty.appFn!.appArg! == x && ty.appArg! == y do return none
      return some (liUnsupported m!"solve_proper_finish: `eapply (is_solve_proper_subrelation {d.userName})` — stdpp's `SolveProperSubrelation` has no counterpart (the setoid machinery); the closure condition: the setoid counterparts")
    liMatch arms "solve_proper_finish"

/-- stdpp `tactics.v:570`: `solve_proper_core tac := solve_proper_prepare; solve [repeat (clean_flip; first
[solve_proper_finish | tac ()])]` — with the preparation's tail `(solve_proper_unfold + idtac); simpl` here, the
backtracking choice as `first` over the two continuations (unfolding the head, or not). -/
def solve_proper_core (tac : TacticM Unit) : TacticM Unit := focus do
  solve_proper_prepare
  let rest : TacticM Unit := do
    liAllGoals liSimplTac
    liSolve (liRepeat (do clean_flip; liFirst #[solve_proper_finish, tac]))
  liFirst #[do solve_proper_unfold; rest, rest]

/-- Iris `algebra/ofe.v:446`: `f_contractive` (`f_contractive_prepare`: `match goal with | |- ?f _ ≡{_}≡ ?f _ => simple
apply (_ : Proper (dist_later _ ==> dist _) f) | … end`, then `dist_later_intro`): the port's types carry no `dist`
(iris-lean's OFE is not the relation of the typing's `type`), so the `match goal` has no matching arm — Coq's `No
matching clauses for match.` -/
def f_contractive : TacticM Unit := liMatch #[] "f_contractive"

end RefinedC.Lithium
