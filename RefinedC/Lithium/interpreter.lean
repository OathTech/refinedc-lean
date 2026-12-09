import RefinedC.Lithium.definitions
import RefinedC.Lithium.simpl_classes
import RefinedC.Lithium.hooks
import RefinedC.Lithium.proof_state
import RefinedC.Lithium.solvers
import RefinedC.Lithium.syntax
import RefinedC.Lithium.simpl_instances -- required for tests (upstream's line 4)
import Lean

/-!
# `lithium/interpreter.v` — the Lithium interpreter

One Lean metaprogram per `Ltac` definition and `Tactic Notation` of the upstream
(`theories/lithium/interpreter.v`), of the same name and role, with upstream's signature under the Ltac
dictionary (`proof_state.lean`'s head), in the file's order with upstream's section headings.
`liStep` is upstream's dispatch (its `first [ … ]` over the branches in upstream's order), the two `liExist`
notations pass their flag, and the compositional one-liners (`liShow`, `liSimpl`, `liEnsureInvariant`, `liImpl`,
`liFindHypOrTrue` with its lemma `tac_sep_true`) are upstream's compositions over their callees; each other body's
docstring lists the goal shapes (the arms of upstream's
`lazymatch goal`) and the lemma each arm refines. The `tac_*` lemmas are stated on `Entails'` and on
iris-lean's hypotheses. Goal shapes are matched
syntactically on the instantiated `Expr` (the dictionary's pattern table), upstream's `envs_entails Δ P` being
iris-lean's `Entails' Δ P`.
-/

namespace RefinedC.Lithium
open scoped RefinedC.Caesium
open Lean Elab Meta Tactic Qq
open _root_.Iris Iris.BI Iris.ProofMode

variable {GF : BundledGFunctors}
universe u v

/-- Proof tooling (not an item): `‖M‖ ‖M‖ P ⊢ ‖M‖ P` (upstream's `iIntros ">HP"` through `elim_modal_li_modal`). -/
private theorem li_modal_join (M : LiModal GF) (P : IProp GF) : (‖M‖ ‖M‖ P) ⊢ ‖M‖ P :=
  sep_emp.2.trans ((sep_mono_right (wand_intro emp_sep.1)).trans (M.li_modal_bind _ _))

/-! ## The goal shapes the arms match (the dictionary's pattern table; syntactic, on the instantiated goal) -/

/-- `envs_entails Δ P` ↦ the `Entails' Δ P` of the main goal: `(Δ, P)`; fails on any other goal (a `lazymatch goal`
with no `envs_entails` arm matching). -/
def liEntailsGoal? (what : String) : TacticM (Expr × Expr) := do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData
  unless t.isAppOfArity ``Entails' 4 do liNoMatch m!"{what}: the goal is not a proof-mode entailment"
  let args := t.getAppArgs
  return (args[2]!, args[3]!)

/-- `‖M‖ P` ↦ `(M, P)`. -/
def liModal? (e : Expr) : Option (Expr × Expr) :=
  let e := e.consumeMData
  if e.isAppOfArity ``LiModal.li_modal 3 then some (e.getArg! 1, e.getArg! 2) else none

/-- `bi_sep P Q` ↦ `(P, Q)`. -/
private def liSep? (e : Expr) : Option (Expr × Expr) :=
  let e := e.consumeMData
  if e.isAppOfArity ``BIBase.sep 4 then some (e.getArg! 2, e.getArg! 3) else none

/-- `∃ₗ x, body` (an existential over a `li_prod`) ↦ the binder's type and the body (with the bound variable loose). -/
private def liExL? (e : Expr) : Option (Expr × Expr) := do
  let e := e.consumeMData
  guard (e.isAppOfArity ``BIBase.exists 4)
  let .lam _ ty body _ := e.getArg! 3 | none
  guard (ty.consumeMData.isAppOfArity ``li_prod 2)
  return (ty, body)

/-- `?P _ … _` (`n` arguments): the head applied to all but the last `n` arguments, which must contain no
pattern-bound variable (an applied pattern variable is closed under the pattern's binders). -/
private def liAppPrefix? (e : Expr) (n : Nat) : Option Expr := do
  let args := e.getAppArgs
  guard (n ≤ args.size)
  let P := mkAppN e.getAppFn (args.extract 0 (args.size - n))
  guard !P.hasLooseBVars
  return P

/-! ## General proof state management tactics (interpreter.v:9–69) -/

open Lean Elab Meta Tactic in
/-- A `change pat with repl` step of `liToSyntax`: the pair's elaboration (shared named holes) and whether the upstream
wraps it in `repeat (progress …)`. -/
structure LiChangeStep where
  rep : Bool
  pairM : TermElabM (Expr × Expr)

open Lean Elab Meta Tactic in
/-- The pattern/replacement pairs of `liToSyntax` (syntax.v:236–262), elaborated with shared named holes, in the
upstream's order; the `repeat progress` ones flagged. -/
private def liToSyntaxPatterns : List LiChangeStep :=
  let pair (stx : TermElabM (TSyntax `term)) : TermElabM (Expr × Expr) := do
    let e ← Term.elabTerm (← stx) none
    -- the instances of a pattern's unknown types (`and_map`'s key order) are holes the match fills, not synthesized
    Term.synthesizeSyntheticMVars (postpone := .yes)
    let e ← instantiateMVars e
    for m in ← getMVars e do m.setKind .natural
    let args := e.getAppArgs
    unless e.isAppOfArity ``Prod.mk 4 do liNoMatch m!"liToSyntax: a pair expected"
    pure (args[2]!, args[3]!)
  [   ⟨false, pair `((@BIBase.sep (IProp ?GF) ?i ?a, @li.bind0 ?GF (@li.exhale ?GF (liToSyntax_UNFOLD_MARKER ?a))))⟩,
   ⟨false, pair `((@BIBase.wand (IProp ?GF) ?i ?a, @li.bind0 ?GF (@li.inhale ?GF (liToSyntax_UNFOLD_MARKER ?a))))⟩,
   ⟨false, pair `((@BIBase.«forall» (IProp ?GF) ?i ?A, @li.all ?GF ?A))⟩,
   ⟨false, pair `((@BIBase.«exists» (IProp ?GF) ?i ?A, @li.exist ?GF ?A))⟩,
   ⟨false, pair `((@BIBase.pure (IProp ?GF) ?i True, @li.done ?GF))⟩,
   ⟨false, pair `((@BIBase.pure (IProp ?GF) ?i False, @li.false ?GF))⟩,
   ⟨true, pair `((@bigAndM (IProp ?GF) ?bi ?K ?A (Std.ExtTreeMap ?K · compare) ?lfm ?f ?m,
      @li.bind2 ?GF ?K ?A (@li.and_map ?GF ?K ?A ?o ?t ?l ?m) ?f))⟩,
   ⟨false, pair `((@BIBase.and (IProp ?GF) ?i, @li.and ?GF))⟩,
   ⟨false, pair `((find_in_context ?a, li.bind1 (li.find_in_context ?a)))⟩,
   ⟨false, pair `((@RefinedC.Lithium.case_if ?GF ?P, @li.case_if ?GF ?P))⟩,
   ⟨false, pair `((case_destruct ?a, li.bind2 (li.case_destruct ?a)))⟩,
   ⟨false, pair `((@BIBase.intuitionistically (IProp ?GF) ?i, @li.bind0 ?GF (@li.drop_spatial ?GF)))⟩,
   ⟨false, pair `((li_tactic ?t, li.bind1 (li.tactic ?t)))⟩,
   ⟨false, pair `((@RefinedC.Lithium.accu ?GF, @li.bind1 ?GF (IProp ?GF) (@li.accu ?GF)))⟩,
   ⟨false, pair `((@li_trace ?GF ?A ?t, li.bind0 (@li.trace ?GF ?A ?t)))⟩,
   ⟨false, pair `((@LiModal.li_modal ?GF ?M, @li.modal ?GF ?M))⟩,
   ⟨false, pair `((RefinedC.Lithium.subsume ?a ?M ?b, li.bind1 (li.subsume (liToSyntax_UNFOLD_MARKER ?a) ?M (liToSyntax_UNFOLD_MARKER ?b))))⟩,
   ⟨true, pair `((liToSyntax_UNFOLD_MARKER (li.bind0 (@li.exhale ?GF ?a) ?b), (iprop(?a ∗ liToSyntax_UNFOLD_MARKER ?b) : IProp ?GF)))⟩,
   ⟨true, pair `((liToSyntax_UNFOLD_MARKER (li.bind0 (@li.drop_spatial ?GF) ?b), (iprop(□ liToSyntax_UNFOLD_MARKER ?b) : IProp ?GF)))⟩,
   ⟨false, pair `((liToSyntax_UNFOLD_MARKER (@li.done ?GF), (iprop(True) : IProp ?GF)))⟩,
   ⟨false, pair `((liToSyntax_UNFOLD_MARKER (@li.false ?GF), (iprop(False) : IProp ?GF)))⟩]

open Lean Elab Meta Tactic in
/-- The redexes the repeated steps of `liToSyntaxPatterns` consume: the occurrences of `bigAndM` and `li.bind0` in a
term, counted as a tree (a shared subterm counted at each occurrence). The bound this count gives `liToSyntaxTerm` rests
on one assumption about the registered `change` matcher (`li_change_pattern_ref`): it
matches a pattern's `.const` heads by name with no δ-unfolding, so a rewrite never finds a `bigAndM` or a `li.bind0` under
another constant's definition, and the three steps' replacements introduce neither constant — each round therefore
strictly lowers this count. -/
private partial def liToSyntaxRedexes : Expr → Nat
  | .const n _ => if n == ``bigAndM || n == ``li.bind0 then 1 else 0
  | .app f a => liToSyntaxRedexes f + liToSyntaxRedexes a
  | .lam _ d b _ | .forallE _ d b _ => liToSyntaxRedexes d + liToSyntaxRedexes b
  | .letE _ d v b _ => liToSyntaxRedexes d + liToSyntaxRedexes v + liToSyntaxRedexes b
  | .mdata _ e | .proj _ _ e => liToSyntaxRedexes e
  | _ => 0

open Lean Elab Meta Tactic in
/-- syntax.v:233's chain on a term: `liFromSyntax`'s unfolding first ("make sure that we are not adding things
twice"), the hook's result given, then each `change pat with repl` over the whole term (a `repeat (progress change …)`
until no occurrence), then `unfold liToSyntax_UNFOLD_MARKER`. The repeated steps have a structural bound: each round rewrites one redex of the term and makes none of its own kind —
the `bigAndM` step's replacement `li.bind2 (li.and_map …) f` holds no `bigAndM`, the two marker steps' replacements
`a ∗ liToSyntax_UNFOLD_MARKER b` and `□ liToSyntax_UNFOLD_MARKER b` consume the `li.bind0` under the marker — so the
rounds of a step number at most the term's `bigAndM`/`li.bind0` occurrences (`liToSyntaxRedexes`); the loop runs to
convergence (a round that changes nothing) under that bound, and a bound met without convergence is an implementation
error (class 3), never a partial normal form. -/
def liToSyntaxTerm (t : Expr) : TacticM Expr := do
  let mut t := t
  for step in liToSyntaxPatterns do
    if step.rep then
      let bound := liToSyntaxRedexes t + 1
      let mut converged := false
      for _ in [0:bound] do
        let t' ← liChangePatternTerm t step.pairM
        if t' == t then converged := true; break
        t := t'
      unless converged do
        liImplError m!"liToSyntax: a repeated `change` step did not converge within its structural bound of {bound} rounds (the term's `bigAndM`/`li.bind0` occurrences plus one)"
    else
      t ← liChangePatternTerm t step.pairM
  return (← liUnfoldExpr #[``liToSyntax_UNFOLD_MARKER] t)

open Lean Elab Meta Tactic in
/-- The chain over the hypotheses of a proof-mode goal. Upstream's `change pat with repl` on `envs_entails Δ G` sees
`G` and, where `Δ` is an inline `Envs` (after `liShow`'s `li_unfold_lets_in_context`), each hypothesis's type — never
the `Envs`/`Esnoc` spine, a constructor tree. The port's `Δ` is iris-lean's hypothesis tree (`Expr.lean`'s
`parseHyps?`): `∗` over `emp`, `□` and the name-annotated `IrisHyp` leaves — so the chain reaches each leaf's type, and
the spine, the `□` and the annotations stay (run over the whole goal, the chain
would turn the spine's `∗` into `li.bind0 (li.exhale …)` and drop the names after a manual proof's `liInst`, and no
later step could read the context — `liFindHyp`'s "No matching clauses for match."). -/
private partial def liToSyntaxHyps (f : Expr → TacticM Expr) : Expr → TacticM Expr
  | .mdata m (.app (.app c α) ty) => do
    if c.isConstOf ``Iris.ProofMode.IrisHyp then return .mdata m (.app (.app c α) (← f ty))
    return .mdata m (← liToSyntaxHyps f (.app (.app c α) ty))
  | .mdata m e => return .mdata m (← liToSyntaxHyps f e)
  | e => do
    if e.isAppOfArity ``BIBase.sep 4 then
      return mkApp4 e.getAppFn (e.getArg! 0) (e.getArg! 1) (← liToSyntaxHyps f (e.getArg! 2)) (← liToSyntaxHyps f (e.getArg! 3))
    if e.isAppOfArity ``BIBase.intuitionistically 3 then
      return mkApp3 e.getAppFn (e.getArg! 0) (e.getArg! 1) (← liToSyntaxHyps f (e.getArg! 2))
    if e.isAppOfArity ``BIBase.emp 2 then return e
    liImplError m!"liToSyntax: {e} is no node of the hypothesis tree `parseHyps?` accepted"

open Lean Elab Meta Tactic in
/-- syntax.v:233: `liToSyntax`: `liFromSyntax`, `liToSyntax_hook`, then the chain of `change pat with repl` steps that
heuristically rewrites the goal into the syntax ("only used for debugging and pretty printing"), each a conversion
(`liChangeTarget`). On a proof-mode goal `Entails' Δ G` whose `Δ` is a hypothesis tree the chain runs on `G` and
on each hypothesis's type (`liToSyntaxHyps`); on any other goal — `Δ` the let-bound environment (a variable, which the
upstream's `change` sees as one) or no proof-mode goal at all — on the whole target. -/
def liToSyntax : TacticM Unit := focus <| withMainContext do
  liFromSyntax
  liToSyntax_hook
  let g ← getMainGoal
  let t ← g.withContext do
    let t ← instantiateMVars (← g.getType)
    if (parseIrisGoal? t).isSome then
      let .app (.app (.app (.app (.const ``Iris.ProofMode.Entails' us) prop) bi) Δ) P := t.consumeMData
        | liImplError m!"liToSyntax: a parsed proof-mode goal is not an `Entails'`: {t}"
      let Δ ← liToSyntaxHyps liToSyntaxTerm Δ
      let P ← liToSyntaxTerm P
      pure (.app (.app (.app (.app (.const ``Iris.ProofMode.Entails' us) prop) bi) Δ) P)
    else liToSyntaxTerm t
  replaceMainGoal [← liChangeTarget g t]

open Lean Elab Tactic in
scoped elab (name := liToSyntax_tactic) "liToSyntax" : tactic => withoutRecover liToSyntax

open Lean Elab Meta Tactic in
/-- syntax.v:264: `liToSyntaxGoal := iEval (liToSyntax)`: the chain on the right-hand side of the proof-mode goal
`Entails' Δ P` (`liFromSyntaxGoal`'s shape), the hook on the goal first. -/
def liToSyntaxGoal : TacticM Unit := focus <| withMainContext do
  liFromSyntaxGoal
  liToSyntax_hook
  let g ← getMainGoal
  g.withContext do
    let t ← instantiateMVars (← g.getType)
    let .app (.app (.app (.app (.const ``Iris.ProofMode.Entails' us) prop) bi) Δ) P := t.consumeMData
      | liNoMatch m!"liToSyntaxGoal: the goal is not a proof-mode entailment"
    let Q ← liToSyntaxTerm P
    replaceMainGoal [← liChangeTarget g (.app (.app (.app (.app (.const ``Iris.ProofMode.Entails' us) prop) bi) Δ) Q)]

open Lean Elab Tactic in
scoped elab (name := liToSyntaxGoal_tactic) "liToSyntaxGoal" : tactic => withoutRecover liToSyntaxGoal

/-- interpreter.v:11: `liShow := li_unfold_lets_in_context; simpl; try liToSyntaxGoal` ("the simpl is necessary since
li_unfold_lets_in_context might provide new opportunities for simpl"). -/
def liShow : TacticM Unit := focus <| withMainContext do
  li_unfold_lets_in_context
  liSimplTac
  liTry liToSyntaxGoal

scoped elab (name := liShow_tactic) "liShow" : tactic => withoutRecover liShow

/-- interpreter.v:13: `liSimpl := try progress simpl` (the `progress` because `simpl` inserts a cast even when it does
nothing). -/
def liSimpl : TacticM Unit := focus <| withMainContext <| liTry (liProgress liSimplTac)

scoped elab (name := liSimpl_tactic) "liSimpl" : tactic => withoutRecover liSimpl

/-- interpreter.v:18: `liUnfoldLetGoal`: the head `P` of the goal's main term, when it is a let-bound variable `H`
(`get_head`, `is_var`), has `LET_ID` unfolded in `H`, `liUnfoldLetGoal_hook H` run, `H` unfolded in the goal and
cleared when possible (lines 19–27). The eight goal shapes, in order (lines 30–37): `‖_‖ ∃ₗ _, ?P _ _ _ ∗ _`,
`‖_‖ ∃ₗ _, ?P _ _ ∗ _`, `‖_‖ ∃ₗ _, ?P _ ∗ _`, `‖_‖ ?P ∗ _`, `‖_‖ ∃ₗ _, ?P _ _ _`, `‖_‖ ∃ₗ _, ?P _ _`, `‖_‖ ∃ₗ _, ?P _`,
`‖_‖ ?P`. -/
def liUnfoldLetGoal : TacticM Unit := focus <| withMainContext do
  let do_unfold (P : Expr) : TacticM Unit := do
    let H := get_head P
    unless H.isFVar do liNoMatch m!"liUnfoldLetGoal: {H} is not a variable"
    let H ← liUnfoldInLet H.fvarId! ``LET_ID
    let H ← liUnfoldLetGoal_hook H  -- the binding handed back (the hook may re-introduce it)
    liTacticCall `unfold do replaceMainGoal [← liZetaDeltaTarget (← getMainGoal) H]
    liTry (liClear H)  -- `try clear H` (line 27): upstream's `clear H` through the clear counterpart (`liClear`, Coq's evar restriction)
  let (_, rhs) ← liEntailsGoal? "liUnfoldLetGoal"
  let some (_, body) := liModal? rhs | liNoMatch m!"liUnfoldLetGoal: no modality"
  let exSep (n : Nat) : Option Expr := do let (_, b) ← liExL? body; let (l, _) ← liSep? b; liAppPrefix? l n
  let ex (n : Nat) : Option Expr := do let (_, b) ← liExL? body; liAppPrefix? b n
  -- boundary: `Option` alternation over the shapes, no exception caught
  let P ← match exSep 3 <|> exSep 2 <|> exSep 1 <|> (liSep? body).map (·.1) <|> ex 3 <|> ex 2 <|> ex 1 with
    | some P => pure P
    | none => pure body
  do_unfold P

scoped elab (name := liUnfoldLetGoal_tactic) "liUnfoldLetGoal" : tactic => withoutRecover liUnfoldLetGoal

/-- interpreter.v:40: `liUnfoldSyntax`: `liFromSyntax` on a goal whose main term is one of the `li.*` forms (lines
42–56, in order): `li.all _`, `li.exist _`, `li.done`, `li.false`, `li.and _ _`, `li.and_map _ _`, `li.case_if _ _ _`,
`li.ret`, `li.modal _ _`, `li.bind0 _ _` … `li.bind5 _ _`; any other goal fails. -/
def liUnfoldSyntax : TacticM Unit := focus <| withMainContext do
  let (_, rhs) ← liEntailsGoal? "liUnfoldSyntax"
  let rhs := rhs.consumeMData
  let forms : List (Name × Nat) := [(``li.all, 3), (``li.exist, 3), (``li.done, 1), (``li.false, 1), (``li.and, 3),
    (``li.and_map, 8), (``li.case_if, 4), (``li.ret, 1), (``li.modal, 3), (``li.bind0, 3), (``li.bind1, 4),
    (``li.bind2, 5), (``li.bind3, 6), (``li.bind4, 7), (``li.bind5, 8)]
  unless forms.any (fun (n, k) => rhs.isAppOfArity n k) do
    liNoMatch m!"liUnfoldSyntax: the goal is not one of the li.* forms"
  liFromSyntax

scoped elab (name := liUnfoldSyntax_tactic) "liUnfoldSyntax" : tactic => withoutRecover liUnfoldSyntax

/-- interpreter.v:59: `liEnforceMod` (a `match goal`, so a failing arm falls through): a goal `‖_‖ _` is left alone
(line 61); a goal whose main term's head is a variable is left alone (line 62); any other `envs_entails Δ P` is changed
(`change_no_check`) to `envs_entails Δ (‖-‖ P)` (line 63). -/
def liEnforceMod : TacticM Unit := focus <| withMainContext do
  let (Δ, P) ← liEntailsGoal? "liEnforceMod"
  liMatch #[
    do unless (liModal? P).isSome do liNoMatch m!"liEnforceMod: no modality",
    do unless (get_head P).isFVar do liNoMatch m!"liEnforceMod: the head is not a variable",
    do
      let GF := (← instantiateMVars (← inferType P)).appArg!
      liChangeNoCheck (← mkAppM ``Entails' #[Δ, ← mkAppM ``LiModal.li_modal #[← mkAppOptM ``lm_id #[some GF], P]])]
    "liEnforceMod"

scoped elab (name := liEnforceMod_tactic) "liEnforceMod" : tactic => withoutRecover liEnforceMod

/-- interpreter.v:66: `liEnsureInvariant := try let_bind_envs; try liUnfoldSyntax; try liEnforceMod`. -/
def liEnsureInvariant : TacticM Unit := focus <| withMainContext do
  liTry let_bind_envs
  liTry liUnfoldSyntax
  liTry liEnforceMod

scoped elab (name := liEnsureInvariant_tactic) "liEnsureInvariant" : tactic => withoutRecover liEnsureInvariant

/-! ## The proof-mode lemmas (interpreter.v:71–81) -/

/-- interpreter.v:74 (stated on `Entails'`, the literal counterpart of `envs_entails`, as every `tac_*` lemma below). -/
theorem tac_fast_apply {Δ P1 P2 : IProp GF} (h : P1 ⊢ P2) (hΔ : Entails' Δ (P1)) : Entails' Δ (P2) := hΔ.trans h

/-- interpreter.v:78. -/
theorem tac_li_apply {Δ : IProp GF} {M : LiModal GF} {P1 P2 : IProp GF} (h : P1 ⊢ P2) (hΔ : Entails' Δ (‖M‖ P1)) :
    Entails' Δ (‖M‖ P2) := hΔ.trans (li_modal_mono M _ _ h)

/-! ## `liInst` (interpreter.v:83–104) -/

/-- interpreter.v:86. -/
theorem tac_li_inst {A B : Type} (P : li_prod A B → Prop) (Δ : IProp GF) (M : LiModal GF) (G : li_prod A B → IProp GF)
    (h : Entails' Δ (‖M‖ iprop(∃ₗ x, ⌜P x⌝ ∗ G x))) : Entails' Δ (‖M‖ iprop(∃ₗ x, G x)) :=
  tac_li_apply (by iintro ⟨%x, _, HG⟩; iexists x; iexact HG) h

/-- interpreter.v:90. -/
theorem tac_li_inst_subsume {A B : Type} (P : li_prod A B → Prop) (Δ : IProp GF) (M : LiModal GF) (P1 : IProp GF)
    (P2 G : li_prod A B → IProp GF)
    (h : Entails' Δ (‖-‖ iprop(P1 -∗ ‖M‖ ∃ₗ x, ⌜P x⌝ ∗ P2 x ∗ G x))) : Entails' Δ (subsume P1 M P2 G) := by
  unfold subsume
  refine h.trans (wand_mono .rfl (li_modal_mono M _ _ (exists_mono fun x => ?_)))
  iintro ⟨_, H⟩; iexact H

/-- interpreter.v:99: `liInst P` (a `Tactic Notation` with `open_constr(P)`): `liFromSyntax`, then on a goal
`‖_‖ ∃ₗ _, _` the refinement `tac_li_inst P _ _ _ _` (line 102), on a goal `subsume _ _ _ _` the refinement
`tac_li_inst_subsume P _ _ _ _ _ _` (line 103); then `try liToSyntax`. -/
def liInst (P : Expr) : TacticM Unit := focus <| withMainContext do
  let P ← instantiateMVars P
  liFromSyntax
  let (_, rhs) ← liEntailsGoal? "liInst"
  if let some (_, body) := liModal? rhs then
    if (liExL? body).isSome then
      discard <| liNotypeclassesRefine (← liConstApp ``tac_li_inst #[P])
    else liNoMatch m!"liInst: the goal is neither `‖_‖ ∃ₗ _, _` nor `subsume _ _ _ _`"
  else if rhs.consumeMData.isAppOfArity ``subsume 6 then
    discard <| liNotypeclassesRefine (← liConstApp ``tac_li_inst_subsume #[P])
  else liNoMatch m!"liInst: the goal is neither `‖_‖ ∃ₗ _, _` nor `subsume _ _ _ _`"
  liTry liToSyntax

-- the `open_constr` elaborated in the goal's context, as Coq's is (a manual
-- proof's `liInst (fun x => x.1ₗ = γ)` names the lock id the proof introduced; elaborated outside the goal's context the
-- front would read `Unknown identifier γ`); the same for every front below that takes a `constr`
scoped elab (name := liInst_tactic) "liInst " P:(colGt term) : tactic => withoutRecover do
  liInst (← withMainContext (Tactic.elabTerm P none))

/-! ## `liExInst` (interpreter.v:106–158) -/

/-- interpreter.v:109. -/
theorem tac_li_ex_inst {A : Sort u} {B : Sort v} (Δ : IProp GF) (M : LiModal GF) (P : A → Prop) (Q : A → IProp GF) (f : B → A)
    (hP : ∀ y, P (f y)) (h : Entails' Δ (‖M‖ iprop(∃ y, Q (f y)))) : Entails' Δ (‖M‖ iprop(∃ x, ⌜P x⌝ ∗ Q x)) :=
  tac_li_apply (exists_elim fun y => by
    iintro HQ; iexists (f y); isplitr [HQ]
    · ipureintro; exact hP y
    · iexact HQ) h

/-- interpreter.v:127: `liExInst`'s `go1 t x`: the tuple `(_, …, _, tt)ₗ` from the shape of the existential's type, each
`_` a fresh metavariable (the components, in order, with their types). -/
private partial def liExInstGo1 (x : Expr) : MetaM (Expr × Array (MVarId × Expr)) := do
  match_expr x with
  | li_prod A B => do
    let c ← mkFreshExprMVar A
    let (r, cs) ← liExInstGo1 B
    return (← mkAppM ``li_pair #[c, r], #[(c.mvarId!, A)] ++ cs)
  | Unit => return (mkConst ``Unit.unit, #[])
  | _ => liNoMatch m!"liExInst: the existential's type {x} is not a `li_prod` chain ending in unit"

/-! interpreter.v:117–118: `Create HintDb solve_protected_eq_db discriminated`, `Global Hint Constants Opaque :
solve_protected_eq_db` — the unification database of `liExInst`'s evar instantiation (the registration counterparts of
`base.lean`; `typing/automation.v:24` adds `Hint Transparent ly_size` to it). -/
create_hint_db solve_protected_eq_db discriminated
hint_constants_opaque solve_protected_eq_db

/-- interpreter.v:120: `liExInst`: `simple refine (tac_li_ex_inst _ _ _ _ _ _ _)` (no goal shelved), then its goals
in order: the function `f` built as `λ EX, (_, …, _, tt)ₗ` from the shape of `EX`'s type (`go1`, lines 125–135); the
side condition `P (f y)` by `intro EX; red_li_prod; intros; solve_protected_eq_hook`, the equation unified `with
solve_protected_eq_db` and closed by `eq_refl` (lines 137–143); the existentials re-created for the evars left
uninstantiated (`go2` over `EX`'s type, `refine (t.1ₗ)`, lines 145–154); `unit` at the end (line 156); then
`red_li_prod` on the goal (line 158). Lean-forced in one respect: a hole under `λ EX` is Lean's abstraction of a
natural metavariable over the binder, a function-typed metavariable applied to `EX` (a delayed assignment, Lean's
other mechanism, is never resolved while a hole remains), so the components are those metavariables — instantiated by
the side condition's unification (a pattern, `?c y =?= v`) or by the projection step (`?c := λ EX, (EX.nextₗ…).1ₗ`)
exactly as upstream's evars are, and never goals of the list. -/
def liExInst : TacticM Unit := focus <| withMainContext do
  -- simple refine (tac_li_ex_inst _ _ _ _ _ _ _): the goals `B`, `f`, the side condition and the continuation
  let [gB, gf, ghP, gh] ← liSimpleRefine (← mkConstWithFreshMVarLevels ``tac_li_ex_inst) | throwError "liExInst: four goals expected after tac_li_ex_inst"
  -- [| refine (λ EX, _); … refine t | |]: the function of the form (λ EX, (_, …, _, tt)ₗ)
  let comps ← gf.withContext do
    let .forallE _ Bty A _ ← whnf (← instantiateMVars (← gf.getType))
      | throwError "liExInst: the function's goal is not an arrow"
    let (f, cs) ← withLocalDecl `EX .default Bty fun ex => do
      let (t, cs) ← liExInstGo1 (← instantiateMVars A)
      return (← mkLambdaFVars #[ex] t, cs)
    gf.assign f
    -- each component is now `?n EX`: the function-typed metavariable behind it
    cs.mapM fun (c, ty) => do
      let v ← instantiateMVars (mkMVar c)
      unless v.getAppFn.isMVar do throwError "liExInst: a component was not abstracted as expected"
      return (v.getAppFn.mvarId!, ty)
  -- [..| intro EX; red_li_prod; intros; solve_protected_eq_hook; unify … with solve_protected_eq_db; exact: eq_refl |]
  setGoals [ghP]
  discard <| liIntro `EX
  red_li_prod
  liIntros
  solve_protected_eq_hook
  let t ← getMainTarget
  let some (_, a, b) := t.eq? | liNoMatch m!"liExInst: the side condition {t} is not an equation"
  liUnify a b `solve_protected_eq_db
  liExactEqRefl
  unless (← getUnsolvedGoals).isEmpty do throwError "liExInst: the side condition is not closed"
  -- [| refine (t.1ₗ).. |]: a new existential quantifier for every evar that was not instantiated
  let mut tail := gB
  let mut depth := 0
  for (n, ty) in comps do
    unless ← n.isAssigned do
      let X ← mkFreshExprMVar (mkSort .one)  -- `li_prod`'s parameters are `Type`
      let Y ← mkFreshExprMVar (mkSort .one)
      unless ← withAssignableSyntheticOpaque (isDefEq (mkMVar tail) (← mkAppM ``li_prod #[X, Y])) do
        throwError "liExInst: the existential's type does not extend"
      unless ← isDefEq X ty do throwError "liExInst: the component's type does not match"
      let .forallE _ dom _ _ ← instantiateMVars (← n.getType)
        | throwError "liExInst: a component's metavariable is not a function"
      let proj ← withLocalDecl `EX .default dom fun ex => do
        let mut r := ex
        for _ in [:depth] do r ← mkAppM ``li_snd #[r]
        mkLambdaFVars #[ex] (← mkAppM ``li_fst #[r])
      n.assign proj
      tail := Y.mvarId!
      depth := depth + 1
  -- [exact unit|]: the first goal is the type's tail
  unless ← tail.isAssigned do tail.assign (mkConst ``Unit)
  setGoals [gh]
  red_li_prod

scoped elab (name := liExInst_tactic) "liExInst" : tactic => withoutRecover liExInst

/-! ## `liEnsureSepHead` (interpreter.v:160–173) -/

/-- interpreter.v:163. -/
theorem tac_ensure_sep_head {A B : Type} (Δ : IProp GF) (M : LiModal GF) (P : IProp GF) (Q : li_prod A B → IProp GF)
    (h : Entails' Δ (‖M‖ iprop(P ∗ ∃ₗ x, Q x))) : Entails' Δ (‖M‖ iprop(∃ₗ x, P ∗ Q x)) :=
  tac_li_apply (by
    iintro ⟨HP, %x, HQ⟩; iexists x; isplitl [HP]
    · iexact HP
    · iexact HQ) h

/-- interpreter.v:168: `liEnsureSepHead`: a goal `‖_‖ bi_sep _ _` is left alone (line 170); a goal
`‖_‖ ∃ₗ _, bi_sep ?P _` is refined by `tac_ensure_sep_head _ _ _ _ _` (line 171); any other goal fails. The arm's `?P`
is a pattern variable under the existential's anonymous binder (`∃ₗ _,`): Ltac binds a pattern variable under an
anonymous `_` binder only to a term independent of the bound variable (a named pattern binder captures — `(forall a1,
?G)` matches `a1 = a1`), so the arm does not
match a dependent head — upstream's `try liEnsureSepHead`, called from `liSep` (line 717) and `liSideCond` (line 459),
then leaves the goal to the caller's `∃ₗ` arm — transcribed as the head's
having no loose bound variable; the head the match
bound is passed to the refine as the lemma's `P`, with the goal's `Δ` and `M`, so every hole the refine assigns is
first-order or a Miller pattern (`Q x`) — nothing is left to the unifier's choice (refining on every `∃ₗ _, _ ∗ _`, on a head
mentioning the binder only where reduction erases it, the refine's unifier would choose the reduct). -/
def liEnsureSepHead : TacticM Unit := focus <| withMainContext do
  let (Δ, rhs) ← liEntailsGoal? "liEnsureSepHead"
  let some (M, body) := liModal? rhs | liNoMatch m!"liEnsureSepHead: no modality"
  if (liSep? body).isSome then pure ()
  else if let some (P, _) := (do let (_, b) ← liExL? body; liSep? b) then
    if P.hasLooseBVars then
      liNoMatch m!"liEnsureSepHead: the separation's head depends on the existential's binder (the arm's `?P` binds a closed term)"
    discard <| liNotypeclassesRefine (← liConstApp ``tac_ensure_sep_head #[Δ, M, P])
  else liNoMatch m!"liEnsureSepHead: the goal is neither `‖_‖ _ ∗ _` nor `‖_‖ ∃ₗ _, _ ∗ _"

scoped elab (name := liEnsureSepHead_tactic) "liEnsureSepHead" : tactic => withoutRecover liEnsureSepHead

/-! ## Main lithium tactics -/

/-! ### `liExtensible` (interpreter.v:178–211) -/

/-- interpreter.v:187 ("replacing tac_fast_apply with more specialized versions gives a 1-2% performance boost"). -/
theorem tac_apply_i2p {Δ : IProp GF} {M : LiModal GF} {P : IProp GF} (P' : IPropToProp P)
    (h : Entails' Δ (‖M‖ P'.i2p_P)) : Entails' Δ (‖M‖ P) := h.trans (li_modal_mono M _ _ P'.i2p_proof)

/-- interpreter.v:195: `liExtensible_to_i2p P bind cont`: for `P` of the form `subsume P1 M P2 T`, `bind T (λ H,
subsume P1 M P2 H)` then `cont ((_ : Subsume _ _ _) _)` (lines 197–199); otherwise `liExtensible_to_i2p_hook P bind
cont` (line 200). `bind T tac` let-binds the continuation `T` and rewrites the goal through `tac` (an Ltac closure from
the binding to the new judgement, a `uconstr` that only embeds constrs: an `Expr`), `cont converted` applies the
converted judgement (a `uconstr` with holes: a `Term`, elaborated by the `refine` that consumes it). -/
def liExtensible_to_i2p (P : Expr) (bind : Expr → (Expr → TacticM Expr) → TacticM Unit)
    (cont : Lean.Term → TacticM Unit) : TacticM Unit := withMainContext do
  match_expr (← instantiateMVars P).consumeMData with
  | subsume _ _ P1 M P2 T =>
    bind T fun H => mkAppM ``subsume #[P1, M, P2, H]
    cont (← `((Subsume.subsume_proof (self := _) _)))
  | _ => liExtensible_to_i2p_hook P bind cont

/-- interpreter.v:202: `liExtensible`: on a goal `envs_entails Δ (‖M‖ P)`, `liExtensible_to_i2p P` with `bind := λ T
tac, li_let_bind T (λ H, envs_entails Δ (‖M‖ tac H))` (line 207) and `cont := λ converted, simple notypeclasses
refine (tac_apply_i2p converted _); [solve [typeclasses eauto] |]; liExtensible_hook` (lines 208–210). -/
def liExtensible : TacticM Unit := focus <| withMainContext do
  let (_, rhs) ← liEntailsGoal? "liExtensible"
  let some (_, P) := liModal? rhs | liNoMatch m!"liExtensible: no modality"
  liExtensible_to_i2p P
    (fun T tac => li_let_bind T fun H => do
      -- constr:(envs_entails Δ (‖M‖ X)): the goal with its right-hand side's body replaced
      let X ← tac H
      let t := (← instantiateMVars (← getMainTarget)).consumeMData
      let rhs := (t.getArg! 3).consumeMData
      let rhs' := mkAppN rhs.getAppFn (rhs.getAppArgs.set! (rhs.getAppNumArgs - 1) X)
      return mkAppN t.getAppFn (t.getAppArgs.set! 3 rhs'))
    (fun converted => withMainContext do
      -- simple notypeclasses refine (tac_apply_i2p converted _): `converted`, a `uconstr`, elaborated against the
      -- goal's `iProp_to_Prop P` (as the refine's type-checking does), its holes goals as every unresolved evar of a
      -- `simple refine` is; the first the class hole `(_ : Subsume _ _ _)`
      let (_, rhs) ← liEntailsGoal? "liExtensible"
      let some (_, P) := liModal? rhs | liNoMatch m!"liExtensible: no modality"
      let (e, holes) ← Term.withoutErrToSorry <| Tactic.elabTermWithHoles converted
        (some (← mkAppM ``IPropToProp #[P])) `liExtensible (allowNaturalHoles := true)
      let [gh] ← liSimpleNotypeclassesRefine (← liConstApp ``tac_apply_i2p #[e])
        | throwError "liExtensible: one goal expected after tac_apply_i2p"
      let holes ← holes.filterM fun m => return !(← m.isAssigned)
      let [gi] := holes | throwError "liExtensible: one class hole expected in the converted judgement"
      -- [solve [typeclasses eauto] |]
      setGoals [gi, gh]
      liSolve liTypeclassesEauto
      setGoals [gh]
      liExtensible_hook)

scoped elab (name := liExtensible_tactic) "liExtensible" : tactic => withoutRecover liExtensible

/-! ### `liTrue` (interpreter.v:213–225) -/

/-- interpreter.v:217. -/
theorem tac_true (Δ : IProp GF) (M : LiModal GF) : Entails' Δ (‖M‖ iprop(True)) :=
  (pure_intro trivial).trans (M.li_modal_intro _)

/-- interpreter.v:222: `liTrue`: a goal `‖_‖ True` is closed by `tac_true _ _` (line 224); any other goal fails. -/
def liTrue : TacticM Unit := focus <| withMainContext do
  let (_, rhs) ← liEntailsGoal? "liTrue"
  let some (_, body) := liModal? rhs | liNoMatch m!"liTrue: no modality"
  let body := body.consumeMData
  unless body.isAppOfArity ``BIBase.pure 3 && (body.getArg! 2).isConstOf ``True do
    liNoMatch m!"liTrue: the goal is not `‖_‖ True`"
  discard <| liNotypeclassesRefine (← mkConstWithFreshMVarLevels ``tac_true)

scoped elab (name := liTrue_tactic) "liTrue" : tactic => withoutRecover liTrue

/-! ### `liFalse` (interpreter.v:227–232) -/

/-- interpreter.v:228: `liFalse`: a goal `‖_‖ False` is turned into `False` (`exfalso`) and `shelve_sidecond`'d (line
230); a goal `False` is `shelve_sidecond`'d (line 231); any other goal fails. -/
def liFalse : TacticM Unit := focus <| withMainContext do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData
  if t.isConstOf ``False then shelve_sidecond
  else
    let (_, rhs) ← liEntailsGoal? "liFalse"
    let some (_, body) := liModal? rhs | liNoMatch m!"liFalse: no modality"
    let body := body.consumeMData
    unless body.isAppOfArity ``BIBase.pure 3 && (body.getArg! 2).isConstOf ``False do
      liNoMatch m!"liFalse: the goal is neither `‖_‖ False` nor `False`"
    liExfalso
    shelve_sidecond

scoped elab (name := liFalse_tactic) "liFalse" : tactic => withoutRecover liFalse

/-! ### `liForall` (interpreter.v:234–301) -/

/-- interpreter.v:238. -/
theorem tac_do_forall (A : Sort u) (Δ : IProp GF) (M : LiModal GF) (P : A → IProp GF)
    (h : ∀ x, Entails' Δ (‖-‖ P x)) : Entails' Δ (‖M‖ iprop(∀ x : A, P x)) :=
  (forall_intro h).trans (M.li_modal_intro _)

/-- interpreter.v:245. -/
theorem tac_do_exist_wand (A : Sort u) (Δ : IProp GF) (M : LiModal GF) (P : A → IProp GF) (Q : IProp GF)
    (h : ∀ x, Entails' Δ (‖-‖ iprop(P x -∗ Q))) : Entails' Δ (‖M‖ iprop((∃ x : A, P x) -∗ Q)) :=
  (wand_intro (sep_exists_left.1.trans (exists_elim fun x => wand_elim (h x)))).trans (M.li_modal_intro _)

/-- interpreter.v:256: `liForall`'s `do_intro n name`: `n` binders introduced under `name` — a non-dependent `P → Q`
with `P : Prop` fails ("implication, not forall") and otherwise is dropped (`move => _`); a `∀ _ : A, _` with `A` a
product is `case`d and counted twice, with `A = unit` is `case`d, and otherwise first simplified through
`SimplForall A sn P _` (`refine (@simpl_forall_proof _ _ _ _ p _)`, recursing with the instance's count `sn`) and else
introduced under `name`. -/
partial def liForallDoIntro : Nat → Name → TacticM Unit
  | 0, _ => pure ()
  | n' + 1, name => withMainContext do
    let t := (← instantiateMVars (← getMainTarget)).consumeMData
    let .forallE bn A body _ := t | liNoMatch m!"liForall: {t} is not a product"
    if !body.hasLooseBVar 0 then
      -- ?P -> ?Q: an implication when `P : Prop`, else just some unused variable
      if ← withMainContext (isProp A) then liNoMatch m!"implication, not forall"
      liIntroDrop
    else if A.consumeMData.isAppOfArity ``Prod 2 then
      liCaseGoal
      liForallDoIntro 2 name
    else if A.consumeMData.isConstOf ``Unit then
      liCaseGoal
    else
      liFirst #[
        do
          -- the goal `forall e : ?A, @?P e` again, since having `e` in the context when calling `fresh` can mess up names
          let P := Expr.lam bn A body .default
          let sn ← mkFreshExprMVar (mkConst ``Nat)
          let Q ← mkFreshExprMVar (mkSort .zero)
          let some p ← liSynthInstance (← mkAppM ``SimplForall #[A, sn, P, Q]) | liNoMatch m!"no SimplForall"
          discard <| liNotypeclassesRefine (← mkAppOptM ``SimplForall.simpl_forall_proof #[some A, some sn, some P, some Q, some p])
          let some k := (← instantiateMVars sn).nat? | throwError "liForall: the SimplForall count is not a numeral"
          liForallDoIntro k name,
        do discard <| liIntroFresh name]
    liForallDoIntro n' name

/-- interpreter.v:254: `liForall`: the goal shapes, in order (lines 292–300): `‖_‖ bi_forall (λ name, _)` refined by
`tac_do_forall _ _ _ _ _`, `‖_‖ bi_wand (bi_exist (λ name, _)) _` by `tac_do_exist_wand _ _ _ _ _ _`, `(∃ name, _) → _`
by `case`, `forall name, _` as it is, each followed by `do_intro 1 name`; any other goal fails ("liForall: unknown
goal"). `do_intro n name` (lines 256–289) introduces `n` binders: a non-dependent `P → Q` with `P : Prop` fails
("implication, not forall") and otherwise is dropped (`move => _`); a `forall _ : A, _` with `A` a product is `case`d
and counted twice, with `A = unit` is `case`d, and otherwise is first simplified through `SimplForall A sn P _`
(`refine (@simpl_forall_proof _ _ _ _ p _)`, recursing with the instance's count `sn`) and else introduced under
`name`. -/
def liForall : TacticM Unit := focus <| withMainContext do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData
  -- the four goal shapes, in order
  if t.isAppOfArity ``Entails' 4 then
    let rhs := t.getArg! 3
    let some (_, body) := liModal? rhs | liNoMatch m!"liForall: unknown goal"
    let body := body.consumeMData
    if body.isAppOfArity ``BIBase.forall 4 then
      let .lam name _ _ _ := (body.getArg! 3).consumeMData | liNoMatch m!"liForall: unknown goal"
      discard <| liNotypeclassesRefine (← mkConstWithFreshMVarLevels ``tac_do_forall)
      liForallDoIntro 1 name
    else if body.isAppOfArity ``BIBase.wand 4 && (body.getArg! 2).consumeMData.isAppOfArity ``BIBase.exists 4 then
      let .lam name _ _ _ := ((body.getArg! 2).consumeMData.getArg! 3).consumeMData | liNoMatch m!"liForall: unknown goal"
      discard <| liNotypeclassesRefine (← mkConstWithFreshMVarLevels ``tac_do_exist_wand)
      liForallDoIntro 1 name
    else liNoMatch m!"liForall: unknown goal"
  else if let .forallE name dom _ _ := t then
    if dom.consumeMData.isAppOfArity ``Exists 2 then
      let .lam name' _ _ _ := (dom.consumeMData.getArg! 1).consumeMData | liNoMatch m!"liForall: unknown goal"
      liCaseGoal
      liForallDoIntro 1 name'
    else liForallDoIntro 1 name
  else liNoMatch m!"liForall: unknown goal"

scoped elab (name := liForall_tactic) "liForall" : tactic => withoutRecover liForall

/-! ### `liExist` (interpreter.v:303–422) -/

/-- interpreter.v:307. -/
theorem tac_ex {A : Type} (Δ : IProp GF) (M : LiModal GF) (P : A → IProp GF)
    (h : Entails' Δ (‖M‖ iprop(∃ x : li_prod A Unit, P x.1ₗ))) : Entails' Δ (‖M‖ iprop(∃ x, P x)) :=
  tac_li_apply (by iintro ⟨%a, HP⟩; iexists a.1ₗ; iexact HP) h

/-- interpreter.v:312. -/
theorem tac_ex_evar {A : Sort u} (Δ : IProp GF) (M : LiModal GF) (x : A) (P : A → IProp GF)
    (h : Entails' Δ (‖M‖ P x)) : Entails' Δ (‖M‖ iprop(∃ x, P x)) := h.trans (li_modal_mono M _ _ (exists_intro x))

/-- interpreter.v:317. -/
theorem tac_li_ex_ex {A B C : Type} (Δ : IProp GF) (M : LiModal GF) (P : li_prod A B → C → IProp GF)
    (h : Entails' Δ (‖M‖ iprop(∃ x : li_prod C (li_prod A B), P (x).nextₗ x.1ₗ))) :
    Entails' Δ (‖M‖ iprop(∃ x : li_prod A B, ∃ y : C, P x y)) :=
  tac_li_apply (by iintro ⟨%a, HP⟩; iexists (a).nextₗ, a.1ₗ; iexact HP) h

/-- interpreter.v:322. -/
theorem tac_li_ex_ex_evar {A B : Type} {C : Sort u} (Δ : IProp GF) (M : LiModal GF) (y : C) (P : li_prod A B → C → IProp GF)
    (h : Entails' Δ (‖M‖ iprop(∃ x : li_prod A B, P x y))) : Entails' Δ (‖M‖ iprop(∃ x : li_prod A B, ∃ y : C, P x y)) :=
  tac_li_apply (exists_mono fun _ => exists_intro y) h

/-- interpreter.v:327. -/
theorem tac_li_ex_li_ex {A B C D : Type} (Δ : IProp GF) (M : LiModal GF) (P : li_prod A B → li_prod C D → IProp GF)
    (h : Entails' Δ (‖M‖ iprop(∃ x : li_prod C (li_prod A B), ∃ y : D, P (x).nextₗ (x.1ₗ, y)ₗ))) :
    Entails' Δ (‖M‖ iprop(∃ x : li_prod A B, ∃ y : li_prod C D, P x y)) :=
  tac_li_apply (by iintro ⟨%a, %b, HP⟩; iexists (a).nextₗ, (a.1ₗ, b)ₗ; iexact HP) h

/-- interpreter.v:332. -/
theorem tac_li_ex_ex_unused {A B : Type} {C : Sort u} (Δ : IProp GF) (M : LiModal GF) (P : li_prod A B → IProp GF)
    (x : C) (h : Entails' Δ (‖M‖ iprop(∃ₗ x, P x))) : Entails' Δ (‖M‖ iprop(∃ₗ x, ∃ _y : C, P x)) :=
  tac_li_apply (exists_mono fun _ => exists_intro x) h

/-- interpreter.v:341. -/
theorem tac_ex_unused {C : Sort u} (Δ : IProp GF) (M : LiModal GF) (P : IProp GF)
    (x : C) (h : Entails' Δ (‖M‖ P)) : Entails' Δ (‖M‖ iprop(∃ _y : C, P)) :=
  h.trans (li_modal_mono M _ _ (exists_intro (Ψ := fun _ : C => P) x))

/-- interpreter.v:350 (`SimplExist C Q` an explicit hypothesis, as upstream's). -/
theorem tac_li_ex_simpl {A B : Type} {C : Sort u} (Δ : IProp GF) (M : LiModal GF) (P : li_prod A B → C → IProp GF)
    (Q : (C → IProp GF) → IProp GF) (hQ : SimplExist C Q)
    (h : Entails' Δ (‖M‖ iprop(∃ₗ x, Q (P x)))) : Entails' Δ (‖M‖ iprop(∃ₗ x, ∃ y, P x y)) :=
  tac_li_apply (exists_mono fun x => hQ.simpl_exist (P x)) h

/-- interpreter.v:360. -/
theorem tac_ex_simpl {A : Sort u} (Δ : IProp GF) (M : LiModal GF) (P : A → IProp GF)
    (Q : (A → IProp GF) → IProp GF) (hQ : SimplExist A Q) (h : Entails' Δ (‖M‖ Q P)) : Entails' Δ (‖M‖ iprop(∃ y, P y)) :=
  h.trans (li_modal_mono M _ _ (hQ.simpl_exist P))

/-- interpreter.v:367: `liExist protect`: the goal shapes, in order (lines 369–397): `‖_‖ ∃ₗ _, ∃ₗ _, _` merged by
`repeat (refine (tac_li_ex_li_ex _ _ _ _)); red_li_prod`; `‖_‖ ∃ₗ _, ∃ _, ?P` with `P` independent of the bound
variable by `tac_li_ex_ex_unused`, its witness `exact inhabitant`, else `assumption`, else `shelve`; `‖_‖ ∃ₗ _, ∃ _, _`
by `tac_li_ex_simpl` with `SimplExist` solved by `typeclasses eauto` and `cbv beta`, else by `protect`: `true` ↦
`tac_li_ex_ex` (the evar protected in the `li_prod`), `false` ↦ `tac_li_ex_ex_evar`; `‖_‖ ∃ₗ _, ?P` by
`tac_ex_unused` (the witness as above); `‖_‖ ∃ₗ _, _` fails ("not handled by liExist"); `‖_‖ ∃ _, ?P` by
`tac_ex_unused`; `‖_‖ ∃ _, _` by `tac_ex_simpl` with `SimplExist`, else by `protect`: `tac_ex` / `tac_ex_evar`. The
`protect` flag is upstream's `constr` `true`/`false`. -/
def liExist (protect : Bool) : TacticM Unit := focus <| withMainContext do
  -- The unused-binder
  -- tests below are upstream's criterion and nothing else — `hasLooseBVar` for its `?P`. A body independent of the
  -- binder takes the `Inhabited` witness route (`tac_ex_unused`: the typing rules' `∃ _ : (), typed_val_expr …`,
  -- resolved `Inhabited ()` on both sides); a dependent one the `SimplExist` route (the spec notation's unit pattern
  -- `∃ () : (), …`, whose `match` on the binder Coq keeps and the host's elaborator erases (`isMatchUnit?`): the typing
  -- package's `fn` notation restores it as `PUnit.casesOn` on the binder, so the goal here depends on it as upstream's
  -- does and `simpl_exist_unit` resolves `SimplExist ()` on both sides; probed: `∃ '(), P` leaves `‖-‖ nosimpl P`,
  -- `∃ _ : unit, P` leaves `‖-‖ P`). No rule here looks at the binder's type or name:
  -- the name never reaches this site, the `∃ x` it meets being `fn_ret_prop`'s own.
  let (_, rhs) ← liEntailsGoal? "liExist"
  let some (_, body) := liModal? rhs | liNoMatch m!"liExist: no modality"
  let body := body.consumeMData
  -- `first [exact inhabitant | assumption | shelve]` on the witness goal
  let witness : TacticM Unit := liFirst #[
    do
      let C ← getMainTarget
      let some inst ← liSynthInstance (← mkAppM ``Inhabited #[C]) | liNoMatch m!"no inhabitant"
      liExact (← mkAppOptM ``Inhabited.default #[some C, some inst]),
    liAssumption,
    liShelve]
  let exL? (e : Expr) : Option (Expr × Expr) := liExL? e
  let ex? (e : Expr) : Option Expr := do
    let e := e.consumeMData
    guard (e.isAppOfArity ``BIBase.exists 4)
    let .lam _ _ b _ := (e.getArg! 3).consumeMData | none
    return b
  if let some (_, b) := exL? body then
    if (exL? b).isSome then
      -- ‖_‖ ∃ₗ _, ∃ₗ _, _
      liRepeat (do discard <| liRefine (← mkConstWithFreshMVarLevels ``tac_li_ex_li_ex))
      red_li_prod
    else if let some b' := ex? b then
      if !b'.hasLooseBVar 0 && !b'.hasLooseBVar 1 then
        -- ‖_‖ ∃ₗ _, ∃ _, ?P
        let [gx, gh] ← liNotypeclassesRefine (← mkConstWithFreshMVarLevels ``tac_li_ex_ex_unused) | throwError "liExist: two goals expected"
        setGoals [gx]; witness
        setGoals ((← getUnsolvedGoals) ++ [gh])
      else
        -- ‖_‖ ∃ₗ _, ∃ _, _
        liFirst #[
          do
            let [gq, gh] ← liNotypeclassesRefine (← mkConstWithFreshMVarLevels ``tac_li_ex_simpl) | throwError "liExist: two goals expected"
            setGoals [gq]; liSolve liTypeclassesEauto
            setGoals [gh]; liCbvBeta,
          do if protect then discard <| liRefine (← mkConstWithFreshMVarLevels ``tac_li_ex_ex)
             else discard <| liRefine (← mkConstWithFreshMVarLevels ``tac_li_ex_ex_evar)]
    else if !b.hasLooseBVar 0 then
      -- ‖_‖ ∃ₗ _, ?P
      let [gx, gh] ← liNotypeclassesRefine (← mkConstWithFreshMVarLevels ``tac_ex_unused) | throwError "liExist: two goals expected"
      setGoals [gx]; witness
      setGoals ((← getUnsolvedGoals) ++ [gh])
    else liNoMatch m!"not handled by liExist"
  else if let some b := ex? body then
    if !b.hasLooseBVar 0 then
      -- ‖_‖ ∃ _, ?P
      let [gx, gh] ← liNotypeclassesRefine (← mkConstWithFreshMVarLevels ``tac_ex_unused) | throwError "liExist: two goals expected"
      setGoals [gx]; witness
      setGoals ((← getUnsolvedGoals) ++ [gh])
    else
      -- ‖_‖ ∃ _, _
      liFirst #[
        do
          let [gq, gh] ← liNotypeclassesRefine (← mkConstWithFreshMVarLevels ``tac_ex_simpl) | throwError "liExist: two goals expected"
          setGoals [gq]; liSolve liTypeclassesEauto
          setGoals [gh]; liCbvBeta,
        do if protect then discard <| liRefine (← mkConstWithFreshMVarLevels ``tac_ex)
           else discard <| liRefine (← mkConstWithFreshMVarLevels ``tac_ex_evar)]
  else liNoMatch m!"liExist: the goal is not an existential"

/-- interpreter.v:400: `Tactic Notation "liExist" constr(c) := liExist c`; `c` is `true` or `false` (anything else has
no matching clause in upstream's `lazymatch protect`). -/
scoped elab (name := liExist_c_tactic) "liExist " c:(colGt term) : tactic => withoutRecover do
  match c with
  | `(true) => liExist true
  | `(false) => liExist false
  | _ => throwError "liExist: the flag must be true or false, not {c}"

/-- interpreter.v:401: `Tactic Notation "liExist" := liExist true`. -/
scoped elab (name := liExist_tactic) "liExist" : tactic => withoutRecover (liExist true)

/-! ### `liImpl` (interpreter.v:424–427) -/

/-- interpreter.v:425: `liImpl := normalize_and_simpl_impl false` (`solvers.v`; `false` since `(∃ name, _) → _` is
`liForall`'s). -/
def liImpl : TacticM Unit := focus <| normalize_and_simpl_impl false

scoped elab (name := liImpl_tactic) "liImpl" : tactic => withoutRecover liImpl

/-! ### `liSideCond` (interpreter.v:429–499) -/

/-- interpreter.v:432. -/
theorem tac_sep_pure (Δ : IProp GF) (P : Prop) (M : LiModal GF) (Q : IProp GF) (hP : P) (h : Entails' Δ (‖M‖ Q)) :
    Entails' Δ (‖M‖ iprop(⌜P⌝ ∗ Q)) :=
  tac_li_apply (by
    iintro HQ; isplitr [HQ]
    · ipureintro; exact hP
    · iexact HQ) h

/-- interpreter.v:436. -/
theorem tac_sep_pure_and {A B : Type} (Δ : IProp GF) (M : LiModal GF) (P1 P2 : li_prod A B → Prop)
    (Q : li_prod A B → IProp GF) (h : Entails' Δ (‖M‖ iprop(∃ₗ x, ⌜P1 x⌝ ∗ ⌜P2 x⌝ ∗ Q x))) :
    Entails' Δ (‖M‖ iprop(∃ₗ x, ⌜P1 x ∧ P2 x⌝ ∗ Q x)) :=
  tac_li_apply (exists_mono fun x => by
    iintro ⟨%h1, %h2, HQ⟩; isplitr [HQ]
    · ipureintro; exact ⟨h1, h2⟩
    · iexact HQ) h

/-- interpreter.v:439. -/
theorem tac_sep_pure_exist {A B : Type} {C : Sort u} (Δ : IProp GF) (M : LiModal GF) (P : li_prod A B → C → Prop)
    (Q : li_prod A B → IProp GF) (h : Entails' Δ (‖M‖ iprop(∃ₗ x, ∃ y, ⌜P x y⌝ ∗ Q x))) :
    Entails' Δ (‖M‖ iprop(∃ₗ x, ⌜∃ y, P x y⌝ ∗ Q x)) :=
  tac_li_apply (exists_mono fun x => by
    iintro ⟨%y, %hy, HQ⟩; isplitr [HQ]
    · ipureintro; exact ⟨y, hy⟩
    · iexact HQ) h

/-- interpreter.v:443. -/
theorem tac_normalize_goal_and_liex {A B : Type} (Δ : IProp GF) (M : LiModal GF) (P1 P2 : li_prod A B → Prop)
    (Q : li_prod A B → IProp GF) (hP : ∀ x, P1 x = P2 x) (h : Entails' Δ (‖M‖ iprop(∃ₗ x, ⌜P2 x⌝ ∗ Q x))) :
    Entails' Δ (‖M‖ iprop(∃ₗ x, ⌜P1 x⌝ ∗ Q x)) :=
  tac_li_apply (exists_mono fun x => by rw [hP x]) h

/-- interpreter.v:447 (upstream's `∀ x, SimplAndImpl false safe changed (P1 x) (P2 x)` premise instance-implicit, as its `` `{!…} `` makes it). -/
theorem tac_simpl_and_unsafe_envs {A B : Type} (safe changed : Bool) (Δ : IProp GF) (M : LiModal GF)
    (P1 P2 : li_prod A B → Prop) (Q : li_prod A B → IProp GF) [hS : ∀ x, SimplAndImpl false safe changed (P1 x) (P2 x)]
    (h : Entails' Δ (‖M‖ iprop(∃ₗ x, ⌜P2 x⌝ ∗ Q x))) : Entails' Δ (‖M‖ iprop(∃ₗ x, ⌜P1 x⌝ ∗ Q x)) :=
  tac_li_apply (exists_mono fun x => sep_mono_left (pure_mono fun hp => by
    have hi := (hS x).simpl_and_impl
    cases safe
    · exact hi hp
    · exact hi.2 hp)) h

/-- interpreter.v:458: `liSideCond`: `try liEnsureSepHead`, then the goal shapes (lines 461–477): `‖_‖ bi_sep ⌜?P⌝ ?Q`
refined by `tac_sep_pure`, the side condition by `done`, else `shelve_sidecond`; `‖_‖ ∃ₗ x, bi_sep ⌜@?P x⌝ _` by a
`match` on `P` whose failing arms fall through (lines 469–476): `progress` of `tac_normalize_goal_and_liex` with
`intros ?; normalize_hook` and `cbv beta`; `liExInst`; `(λ _, _ ∧ _)` by `tac_sep_pure_and`; `(λ _, ∃ _, _)` by
`tac_sep_pure_exist`; last `tac_simpl_and_unsafe_envs` with its `SimplAndImpl` solved by `typeclasses eauto`. Any other
goal fails. -/
def liSideCond : TacticM Unit := focus <| withMainContext do
  liTry liEnsureSepHead
  let (_, rhs) ← liEntailsGoal? "liSideCond"
  let some (_, body) := liModal? rhs | liNoMatch m!"liSideCond: no modality"
  let pure? (e : Expr) : Option Expr :=
    let e := e.consumeMData
    if e.isAppOfArity ``BIBase.pure 3 then some (e.getArg! 2) else none
  if let some (l, _) := liSep? body then
    unless (pure? l).isSome do liNoMatch m!"liSideCond: the head is not pure"
    -- ‖_‖ bi_sep ⌜?P⌝ ?Q: the side condition by `done`, else shelved
    let [gp, gh] ← liNotypeclassesRefine (← mkConstWithFreshMVarLevels ``tac_sep_pure) | throwError "liSideCond: two goals expected"
    setGoals [gp]; liFirst #[done, shelve_sidecond]
    setGoals ((← getUnsolvedGoals) ++ [gh])
  else if let some (_, b) := liExL? body then
    let some (l, _) := liSep? b | liNoMatch m!"liSideCond: not a separation under the existential"
    let some P := pure? l | liNoMatch m!"liSideCond: the head is not pure"
    -- ‖_‖ ∃ₗ x, bi_sep ⌜@?P x⌝ _: a `match` on `P`, its failing arms falling through
    liMatch #[
      liProgress (do
        let [gP, gh] ← liNotypeclassesRefine (← mkConstWithFreshMVarLevels ``tac_normalize_goal_and_liex) | throwError "liSideCond: two goals expected"
        setGoals [gP]; discard <| liIntroFresh `x; normalize_hook
        let rest ← getUnsolvedGoals
        setGoals [gh]; liCbvBeta
        setGoals (rest ++ (← getUnsolvedGoals))),
      liExInst,
      do unless P.consumeMData.isAppOfArity ``And 2 do liNoMatch m!"not a conjunction"
         discard <| liNotypeclassesRefine (← mkConstWithFreshMVarLevels ``tac_sep_pure_and),
      do unless P.consumeMData.isAppOfArity ``Exists 2 do liNoMatch m!"not an existential"
         discard <| liNotypeclassesRefine (← mkConstWithFreshMVarLevels ``tac_sep_pure_exist),
      do
        let [gS, gh] ← liNotypeclassesRefine (← mkConstWithFreshMVarLevels ``tac_simpl_and_unsafe_envs) | throwError "liSideCond: two goals expected"
        setGoals [gS]; liSolve liTypeclassesEauto
        setGoals [gh]] "liSideCond"
  else liNoMatch m!"liSideCond: the goal is neither `‖_‖ ⌜_⌝ ∗ _` nor `‖_‖ ∃ₗ x, ⌜_⌝ ∗ _"

scoped elab (name := liSideCond_tactic) "liSideCond" : tactic => withoutRecover liSideCond

/-! ### `liFindInContext` (interpreter.v:501–592) -/

/-- interpreter.v:505. -/
theorem tac_sep_true (Δ : IProp GF) (M : LiModal GF) (P : IProp GF) (h : Entails' Δ (‖M‖ P)) : Entails' Δ (‖M‖ iprop(True ∗ P)) :=
  h.trans (li_modal_mono M _ _ (by
    iintro HP
    isplitr [HP]
    · ipureintro
      trivial
    · iexact HP))

/-- interpreter.v:509. -/
theorem tac_find_hyp_equal (key : Type) (Q P P' R : IProp GF) (Δ : IProp GF) (M : LiModal GF) [FindHypEqual key Q P P']
    (h : Entails' Δ (‖M‖ iprop(P' ∗ R))) : Entails' Δ (‖M‖ iprop(P ∗ R)) := by
  have e : P = P' := FindHypEqual.find_hyp_equal_equal (key := key) (Q := Q)
  rw [e]; exact h

/-- interpreter.v:514. Lean-forced: upstream states it on `envs_lookup i Δ = Some (p, P)` and `envs_delete false i p Δ`; iris-lean has no `Envs`, so it is stated on the equivalence its `Hyps.remove` returns, `Δ ⊣⊢ Δ' ∗ □?p P` (with `rp := false`, an intuitionistic hypothesis is kept, as `envs_delete false` keeps it). -/
theorem tac_find_hyp (Δ Δ' : IProp GF) (M : LiModal GF) (p : Bool) (R P : IProp GF)
    (hΔ : Δ ⊣⊢ iprop(Δ' ∗ □?p P)) (h : Entails' Δ' (‖M‖ R)) : Entails' Δ (‖M‖ iprop(P ∗ R)) :=
  hΔ.1.trans ((sep_mono h intuitionisticallyIf_elim).trans
    ((sep_mono_right (wand_intro (M.li_modal_intro _))).trans (M.li_modal_bind _ _)))

/-- interpreter.v:523. -/
theorem tac_find_in_context {Δ : IProp GF} {M : LiModal GF} {fic : FindInContextInfo GF} {T : fic.fic_A → IProp GF}
    (key : Type) (F : FindInContext fic key) (h : Entails' Δ (‖M‖ (F.find_in_context_proof T).i2p_P)) :
    Entails' Δ (‖M‖ find_in_context fic T) := h.trans (li_modal_mono M _ _ (F.find_in_context_proof T).i2p_proof)

/-- interpreter.v:527. -/
theorem tac_ex_find_in_context {Δ : IProp GF} {M : LiModal GF} {A B : Type} (fic : FindInContextInfo GF)
    (T : li_prod A B → fic.fic_A → IProp GF)
    (h : Entails' Δ (‖M‖ find_in_context fic (fun y => iprop(∃ₗ x, T x y)))) :
    Entails' Δ (‖M‖ iprop(∃ₗ x, find_in_context fic (T x))) :=
  tac_li_apply (by
    unfold find_in_context
    iintro ⟨%y, Hy, %x, HT⟩; iexists x, y; isplitl [Hy]
    · iexact Hy
    · iexact HT) h

/-- `liFindHyp`'s `go P Hs` (interpreter.v:538–560) over the spatial (`spatial`) or the intuitionistic hypotheses, most
recent first: `first [ <the arm for Esnoc Hs2 id Q> | go P Hs2 ]`. -/
private def liFindHypGo (key P Δ M : Expr) {u : Level} {prop : Q(Type u)} {bi : Q(BI $prop)} {e : Q($prop)}
    (hyps : Hyps bi e) (spatial : Bool) : TacticM Unit := do
  let hs := (liHypsOf hyps).filter fun (_, _, p, _) => ProofMode.isTrue p != spatial
  -- `go P Enil`: the `lazymatch` has no clause
  if hs.isEmpty then liMatch #[] "liFindHyp"
  liFirst (hs.toArray.map fun (_, ivar, _, Q) => do
    if key.isConstOf ``FICSyntactic then
      -- "we try to unify using the opaqueness hints of typeclass_instances"
      liUnify Q P `typeclass_instances
    else
      let [gi, gh] ← liNotypeclassesRefine (← liConstApp ``tac_find_hyp_equal #[key, Q]) | throwError "liFindHyp: two goals expected after tac_find_hyp_equal"
      setGoals [gi, gh]
      liSolve liTypeclassesEauto
      setGoals [gh]
      let (_, rhs) ← liEntailsGoal? "liFindHyp"
      let some (_, body) := liModal? rhs | liNoMatch m!"liFindHyp: no modality"
      let some (P', _) := liSep? body | liNoMatch m!"liFindHyp: the goal is not `‖_‖ _ ∗ _`"
      liUnify Q P' `typeclass_instances
    -- notypeclasses refine (tac_find_hyp _ _ id _ _ _ _ _); [li_pm_reflexivity | li_pm_reduce]: the lookup and the
    -- deletion are `Hyps.remove`'s (the known parts `Δ'` and `p`, and its equivalence proof in place of
    -- `li_pm_reflexivity`), the continuation `li_pm_reduce`d
    let r := hyps.remove false ivar
    let R ← mkFreshExprMVar (← inferType Δ)
    discard <| liNotypeclassesRefine (← liConstApp ``tac_find_hyp #[Δ, r.hyps'.tm, M, r.p, R, r.out', r.pf])
    li_pm_reduce)

/-- `liFindHyp`'s `run_go P Hs Hi := first [go P Hs | go P Hi]` (interpreter.v:564). -/
private def liFindHypRunGo (key P Δ M : Expr) {u : Level} {prop : Q(Type u)} {bi : Q(BI $prop)} {e : Q($prop)}
    (hyps : Hyps bi e) :
    TacticM Unit :=
  liFirst #[liFindHypGo key P Δ M hyps true, liFindHypGo key P Δ M hyps false]

/-- interpreter.v:537: `liFindHyp key`: on a goal `‖_‖ ?P ∗ _`, `P` is `li_pm_reduce_val`'d and the hypotheses `Esnoc
Hs id Q` searched (`go`, lines 538–560), the spatial ones first, then the intuitionistic (`run_go`, lines 564–568, over
the goal's `Envs Hi Hs _` or the let-bound one): for `key = FICSyntactic`, `unify Q P with typeclass_instances` (lines
542–550); for any other key, `tac_find_hyp_equal key Q _ _ _ _ _ _` with its `FindHypEqual` instance by `typeclasses
eauto` and the new `P'` unified with `Q` (lines 552–556); then `tac_find_hyp _ _ id _ _ _ _ _` with
`li_pm_reflexivity` on the lookup and `li_pm_reduce` on the rest (line 558). -/
def liFindHyp (key : Expr) : TacticM Unit := focus <| withMainContext do
  let key ← instantiateMVars key  -- the key arrives as an assigned metavariable from a search (the pattern rule)
  let (Δ, rhs) ← liEntailsGoal? "liFindHyp"
  let some (M, body) := liModal? rhs | liNoMatch m!"liFindHyp: no modality"
  let some (P, _) := liSep? body | liNoMatch m!"liFindHyp: the goal is not `‖_‖ _ ∗ _`"
  let P ← withMainContext (li_pm_reduce_val P)
  -- lazymatch goal: `envs_entails (Envs ?Hi ?Hs _) _` (the goal's own environment), else `H := Envs ?Hi ?Hs _ |- _`
  -- (the most recent let-bound environment, the one `let_bind_envs` posed; a lazymatch commits to it)
  match parseIrisGoal? (← instantiateMVars (← getMainTarget)) with
  | some ig => liFindHypRunGo key P Δ M ig.hyps
  | none =>
    let some b := (← withMainContext liEnvsBindings).reverse.head? | liNoMatch m!"liFindHyp: No matching clauses for match."
    liFindHypRunGo key P Δ M b.hyps

scoped elab (name := liFindHyp_tactic) "liFindHyp " key:(colGt term) : tactic => withoutRecover do
  liFindHyp (← withMainContext (Tactic.elabTerm key none))

/-- interpreter.v:571: `liFindHypOrTrue key := first [notypeclasses refine (tac_sep_true _ _ _ _) | progress liFindHyp
key]`. -/
def liFindHypOrTrue (key : Expr) : TacticM Unit := focus <| withMainContext <|
  liFirst #[do discard <| liNotypeclassesRefine (← mkConstWithFreshMVarLevels ``tac_sep_true), liProgress (liFindHyp key)]

scoped elab (name := liFindHypOrTrue_tactic) "liFindHypOrTrue " key:(colGt term) : tactic => withoutRecover do
  liFindHypOrTrue (← withMainContext (Tactic.elabTerm key none))

/-- interpreter.v:577: `liFindInContext`: a goal `‖_‖ ∃ₗ _, find_in_context ?fic _` is first refined by
`tac_ex_find_in_context _ _ _` (line 580), any other left alone (581) — `?fic` a pattern variable under the anonymous
binder (`∃ₗ _,`), so the arm matches only a key independent of the bound variable (checked as no loose bound variable, the key then passed
to the refine as the lemma's `fic`: the same pattern as
`liEnsureSepHead`'s; a dependent key is upstream's "any other", left alone); then on `‖_‖ find_in_context ?fic ?T` (583), with
`key := open_constr:(_)`, `once (simple notypeclasses refine (tac_find_in_context key _ _); [shelve | typeclasses eauto
| simpl; repeat liExist false; liFindHypOrTrue key])` (588–589): "we exploit that `typeclasses eauto` is multi-success
to enable multiple implementations of `FindInContext`, tried in the order of their priorities" — the search engine's
enumerator hook (`li_search_enum`, `hooks.lean`), the continuation run on each solution until one succeeds (the
binding `let_bind_envs` posed is in every goal's context). `key` is a metavariable of the refine's argument, shelved as created (upstream's first arm). -/
def liFindInContext : TacticM Unit := focus <| withMainContext do
  let (_, rhs) ← liEntailsGoal? "liFindInContext"
  if let some (_, body) := liModal? rhs then
    if let some (_, b) := liExL? body then
      let b := b.consumeMData
      if b.isAppOfArity ``find_in_context 3 then
        let fic := b.getArg! 1
        unless fic.hasLooseBVars do
          discard <| liNotypeclassesRefine (← liConstApp ``tac_ex_find_in_context #[fic])
  let (_, rhs) ← liEntailsGoal? "liFindInContext"
  let some (_, body) := liModal? rhs | liNoMatch m!"liFindInContext: no modality"
  unless body.consumeMData.isAppOfArity ``find_in_context 3 do
    liNoMatch m!"liFindInContext: the goal is not `‖_‖ find_in_context _ _`"
  let key ← mkFreshExprMVar (mkSort .one)
  let [gF, gh] ← liSimpleNotypeclassesRefine (← liConstApp ``tac_find_in_context #[key]) | throwError "liFindInContext: two goals expected after tac_find_in_context"
  setGoals [gh]
  withMainContext <| li_search_enum `typeclass_instances (← instantiateMVars (← gF.getType)) fun F => do
    gF.assign F
    setGoals [gh]
    liSimplTac; liRepeat (liExist false); liFindHypOrTrue key

scoped elab (name := liFindInContext_tactic) "liFindInContext" : tactic => withoutRecover liFindInContext

/-! ### `liDoneEvar` (interpreter.v:595–627) -/

/-- interpreter.v:603 (`#[projections(primitive)]` mirrored by the tag `li_primitive_projections`, `base.lean`;
`Arguments li_done_evar_val {_} _` (line 604) is an elaboration artefact, not mirrored). -/
@[li_primitive_projections]
structure li_done_evar_type (A : Type) where
  li_done_evar_val : A

/-- interpreter.v:606. -/
def li_done_evar {A X : Type} (x : A) (y : li_done_evar_type X) (f : X → A) : IProp GF :=
  iprop(⌜x = f y.li_done_evar_val⌝)

/-- interpreter.v:610. -/
theorem tac_li_done_evar_ex {A X : Type} (f : X → A) (y : li_done_evar_type X) (Δ : IProp GF) (M : LiModal GF) :
    Entails' Δ (‖M‖ iprop(∃ x', li_done_evar (f x') y f)) :=
  ((pure_intro rfl : Δ ⊢ li_done_evar (f y.li_done_evar_val) y f).trans
    (exists_intro (Ψ := fun x' => li_done_evar (f x') y f) y.li_done_evar_val)).trans (M.li_modal_intro _)

/-- interpreter.v:616. -/
theorem tac_li_done_evar {A : Type} (x : A) (y : li_done_evar_type Unit) (Δ : IProp GF) (M : LiModal GF) :
    Entails' Δ (‖M‖ li_done_evar x y (fun _ : Unit => x)) :=
  (pure_intro rfl : Δ ⊢ li_done_evar x y (fun _ : Unit => x)).trans (M.li_modal_intro _)

/-- interpreter.v:621: `liDoneEvar`: a goal `‖M‖ ∃ₗ x', li_done_evar (@?x x') ?y _` is closed by `tac_li_done_evar_ex
x y Δ M` (line 624); a goal `‖M‖ li_done_evar ?x ?y _` by `tac_li_done_evar x y Δ M` (line 626); any other goal fails. -/
def liDoneEvar : TacticM Unit := focus <| withMainContext do
  let (Δ, rhs) ← liEntailsGoal? "liDoneEvar"
  let some (M, body) := liModal? rhs | liNoMatch m!"liDoneEvar: no modality"
  if let some (ty, b) := liExL? body then
    -- ‖M‖ ∃ₗ x', li_done_evar (@?x x') ?y _: `x` the first argument as a function of the binder
    let b := b.consumeMData
    unless b.isAppOfArity ``li_done_evar 6 do liNoMatch m!"liDoneEvar: the body is not `li_done_evar _ _ _`"
    let y := b.getArg! 4
    if y.hasLooseBVars then liNoMatch m!"liDoneEvar: the shared evar depends on the bound variable"
    let x := Expr.lam `x' ty (b.getArg! 3) .default
    discard <| liNotypeclassesRefine (← liConstApp ``tac_li_done_evar_ex #[x, y, Δ, M])
  else
    -- ‖M‖ li_done_evar ?x ?y _
    let b := body.consumeMData
    unless b.isAppOfArity ``li_done_evar 6 do liNoMatch m!"liDoneEvar: the goal is not `‖_‖ li_done_evar _ _ _`"
    discard <| liNotypeclassesRefine (← liConstApp ``tac_li_done_evar #[b.getArg! 3, b.getArg! 4, Δ, M])

scoped elab (name := liDoneEvar_tactic) "liDoneEvar" : tactic => withoutRecover liDoneEvar

/-! ### `liSep` (interpreter.v:629–767) -/

/-- interpreter.v:633. -/
theorem tac_sep_sep_assoc (Δ : IProp GF) (M : LiModal GF) (P Q R : IProp GF)
    (h : Entails' Δ (‖M‖ iprop(P ∗ Q ∗ R))) : Entails' Δ (‖M‖ iprop((P ∗ Q) ∗ R)) := tac_li_apply sep_assoc.2 h

/-- interpreter.v:637. -/
theorem tac_sep_sep_assoc_ex {A B : Type} (Δ : IProp GF) (M : LiModal GF) (P Q R : li_prod A B → IProp GF)
    (h : Entails' Δ (‖M‖ iprop(∃ₗ x, P x ∗ Q x ∗ R x))) : Entails' Δ (‖M‖ iprop(∃ₗ x, (P x ∗ Q x) ∗ R x)) :=
  tac_li_apply (exists_mono fun _ => sep_assoc.2) h

/-- interpreter.v:641. -/
theorem tac_sep_emp (Δ : IProp GF) (M : LiModal GF) (P : IProp GF) (h : Entails' Δ (‖M‖ P)) : Entails' Δ (‖M‖ iprop(emp ∗ P)) :=
  tac_li_apply emp_sep.2 h

/-- interpreter.v:645. -/
theorem tac_sep_exist_assoc {A : Sort u} (Δ : IProp GF) (M : LiModal GF) (Φ : A → IProp GF) (Q : IProp GF)
    (h : Entails' Δ (‖M‖ iprop(∃ a : A, Φ a ∗ Q))) : Entails' Δ (‖M‖ iprop((∃ a : A, Φ a) ∗ Q)) := tac_li_apply sep_exists_right.2 h

/-- interpreter.v:649. -/
theorem tac_sep_exist_assoc_ex {A : Sort u} {B C : Type} (Δ : IProp GF) (M : LiModal GF) (Φ : li_prod B C → A → IProp GF)
    (Q : li_prod B C → IProp GF) (h : Entails' Δ (‖M‖ iprop(∃ₗ x, ∃ a : A, Φ x a ∗ Q x))) :
    Entails' Δ (‖M‖ iprop(∃ₗ x, (∃ a : A, Φ x a) ∗ Q x)) := tac_li_apply (exists_mono fun _ => sep_exists_right.2) h

/-- interpreter.v:654. -/
theorem tac_do_intro_intuit_sep_pers (Δ : IProp GF) (M : LiModal GF) (P Q : IProp GF) [Persistent P]
    (h : Entails' Δ (‖M‖ iprop(P ∗ Q))) : Entails' Δ (‖M‖ iprop(□ P ∗ Q)) :=
  tac_li_apply (by
    iintro ⟨#HP, HQ⟩; isplitr [HQ]
    · iexact HP
    · iexact HQ) h

/-- interpreter.v:658. -/
theorem tac_do_intro_intuit_sep (Δ : IProp GF) (M : LiModal GF) (P Q : IProp GF)
    (h : Entails' Δ (‖M‖ iprop(□ (P ∗ True) ∧ Q))) : Entails' Δ (‖M‖ iprop(□ P ∗ Q)) :=
  tac_li_apply (by
    iintro ⟨#⟨HP, _⟩, HQ⟩; isplitr [HQ]
    · iexact HP
    · iexact HQ) h

/-- interpreter.v:663. -/
theorem tac_do_intro_intuit_sep_ex_pers {A B : Type} (Δ : IProp GF) (M : LiModal GF) (P Q : li_prod A B → IProp GF)
    [∀ x, Persistent (P x)] (h : Entails' Δ (‖M‖ iprop(∃ₗ x, P x ∗ Q x))) : Entails' Δ (‖M‖ iprop(∃ₗ x, □ P x ∗ Q x)) :=
  tac_li_apply (exists_mono fun _ => by
    iintro ⟨#HP, HQ⟩; isplitr [HQ]
    · iexact HP
    · iexact HQ) h

/-- interpreter.v:667. -/
theorem tac_do_intro_intuit_sep_ex {A B X : Type} (Δ : IProp GF) (M : LiModal GF) (P Q : li_prod A B → IProp GF)
    (f : X → li_prod A B) (hP : ∀ y, Entails' Δ (‖-‖ iprop(□ (∃ₗ x, P x ∗ li_done_evar x y f))))
    (hQ : Entails' Δ (‖M‖ iprop(∃ y, Q (f y)))) : Entails' Δ (‖M‖ iprop(∃ₗ x, □ (P x) ∗ Q x)) := by
  have hP' : ∀ y, Δ ⊢ iprop(□ (∃ₗ x, P x ∗ li_done_evar x y f)) := hP
  refine (and_intro (forall_intro hP') hQ).trans ?_
  refine persistent_and_sep_mp.trans ?_
  refine sep_comm.1.trans ((sep_mono_right (wand_intro (M.li_modal_intro _))).trans
    ((M.li_modal_bind _ _).trans (li_modal_mono M _ _ ?_)))
  refine sep_exists_left.1.trans (exists_elim fun y => ?_)
  refine (sep_mono_left (forall_elim ⟨y⟩)).trans ?_
  unfold li_done_evar
  iintro ⟨#H, HQ⟩
  icases H with ⟨%x, HP, %hx⟩
  iexists x; isplitr [HQ]
  · iexact HP
  · subst hx; iexact HQ

/-- interpreter.v:680 (the class's field applied where upstream applies the definitional class). -/
theorem tac_do_simplify_goal (Δ : IProp GF) (M : LiModal GF) (n : Nat) (P : IProp GF) (T : IProp GF)
    [SG : SimplifyGoal M P (some n)] (h : Entails' Δ (‖M‖ (SG.simplify_goal_proof T).i2p_P)) : Entails' Δ (‖M‖ iprop(P ∗ T)) :=
  (h.trans (li_modal_mono M _ _ (SG.simplify_goal_proof T).i2p_proof)).trans (li_modal_join M _)

/-- interpreter.v:684. -/
theorem tac_do_simplify_goal_ex {A B : Type} (Δ : IProp GF) (M : LiModal GF) (n : Nat) (P : li_prod A B → IProp GF)
    (T : li_prod A B → IProp GF) [SG : ∀ x, SimplifyGoal M (P x) (some n)]
    (h : Entails' Δ (‖M‖ iprop(∃ₗ x, ((SG x).simplify_goal_proof (T x)).i2p_P))) : Entails' Δ (‖M‖ iprop(∃ₗ x, P x ∗ T x)) :=
  (h.trans (li_modal_mono M _ _ ((exists_mono fun x => ((SG x).simplify_goal_proof (T x)).i2p_proof).trans
    (exists_elim fun x => li_modal_mono M _ _ (exists_intro (Ψ := fun x => iprop(P x ∗ T x)) x))))).trans
    (li_modal_join M _)

/-- interpreter.v:693. -/
theorem tac_intro_subsume_related (Δ : IProp GF) (M : LiModal GF) (P T : IProp GF) [Hrel : RelatedTo (fun _ : Unit => P)]
    (h : Entails' Δ (‖M‖ find_in_context Hrel.rt_fic (fun x =>
      subsume (A := Unit) (Hrel.rt_fic.fic_Prop x) M (fun _ => P) (fun _ => T)))) : Entails' Δ (‖M‖ iprop(P ∗ T)) :=
  (h.trans (li_modal_mono M _ _ (exists_elim fun _ =>
    wand_elim_right.trans (li_modal_mono M _ _ (exists_elim fun _ => .rfl))))).trans (li_modal_join M _)

/-- interpreter.v:704. -/
theorem tac_intro_subsume_related_ex (Δ : IProp GF) (M : LiModal GF) {A B : Type} (P T : li_prod A B → IProp GF)
    [Hrel : RelatedTo P]
    (h : Entails' Δ (‖M‖ find_in_context Hrel.rt_fic (fun x => subsume (Hrel.rt_fic.fic_Prop x) M P T))) :
    Entails' Δ (‖M‖ iprop(∃ₗ x, P x ∗ T x)) :=
  (h.trans (li_modal_mono M _ _ (exists_elim fun _ => wand_elim_right))).trans (li_modal_join M _)

/-- interpreter.v:716: `liSep`: `try liEnsureSepHead`, then two goal shapes. On `‖_‖ bi_sep ?P ?Q`, by `P` (lines
720–739): `bi_sep _ _` ↦ `tac_sep_sep_assoc`; `bi_exist _` ↦ `tac_sep_exist_assoc`; `bi_emp` ↦ `tac_sep_emp`; `⌜_⌝`
fails ("handled by liSideCond"); `□ ?P` ↦ `tac_do_intro_intuit_sep_pers` with a `Persistent P` instance, else
`tac_do_intro_intuit_sep`; a `match` fails ("should not have match in sep"); any other `P` ↦ `first [progress liFindHyp
FICSyntactic | tac_do_simplify_goal … 0 with its SimplifyGoal by typeclasses eauto | tac_intro_subsume_related with its
RelatedTo, then simpl; liFindInContext | tac_do_simplify_goal with any SimplifyGoal level | fail "liSep: unknown
sidecondition"]`. On `‖_‖ ∃ₗ x, bi_sep (@?P x) _`, by `P` (lines 741–765): `(λ _, bi_sep _ _)` ↦
`tac_sep_sep_assoc_ex`; `(λ _, bi_exist _)` ↦ `tac_sep_exist_assoc_ex`; `(λ _, ⌜_⌝)` fails; `(λ y, □ (@?P y))` ↦
`tac_do_intro_intuit_sep_ex_pers` with `∀ x, Persistent (P x)`, else `tac_do_intro_intuit_sep_ex`; any other `P` ↦
`first [tac_do_simplify_goal_ex … 0 with intro; cbv beta; typeclasses eauto | tac_intro_subsume_related_ex, then simpl;
liFindInContext | tac_do_simplify_goal_ex with any level | fail]` (no `liFindHyp`: no cancelling against an evar). -/
def liSep : TacticM Unit := focus <| withMainContext do
  liTry liEnsureSepHead
  let (_, rhs) ← liEntailsGoal? "liSep"
  let some (_, body) := liModal? rhs | liNoMatch m!"liSep: no modality"
  let refine (n : Name) : TacticM Unit := do discard <| liNotypeclassesRefine (← mkConstWithFreshMVarLevels n)
  -- `t; [solve [typeclasses eauto] |]` on the goals `[inst, h]` a `simple refine` left (the instance's search sees
  -- the continuation's context), the continuation then the main goal
  let solveInst (gi gh : MVarId) : TacticM Unit := do
    setGoals [gi, gh]; liSolve liTypeclassesEauto; setGoals [gh]
  if let some (P, _) := liSep? body then
    -- ‖_‖ bi_sep ?P ?Q, by P (lines 720–739)
    let P := P.consumeMData
    if P.isAppOfArity ``BIBase.sep 4 then refine ``tac_sep_sep_assoc
    else if P.isAppOfArity ``BIBase.exists 4 then refine ``tac_sep_exist_assoc
    else if P.isAppOf ``BIBase.emp then refine ``tac_sep_emp
    else if P.isAppOfArity ``BIBase.pure 3 then liNoMatch m!"handled by liSideCond"
    else if P.isAppOf ``BIBase.intuitionistically then
      let P' := P.appArg!
      liFirst #[
        do
          -- let HP := constr:(_ : Persistent P) in simple notypeclasses refine (@tac_do_intro_intuit_sep_pers _ _ _ _ _ HP _)
          let some HP ← liSynthInstance (← withMainContext (mkAppM ``Persistent #[P'])) | liNoMatch m!"no Persistent instance"
          let [gi, gh] ← liSimpleNotypeclassesRefine (← mkConstWithFreshMVarLevels ``tac_do_intro_intuit_sep_pers) | throwError "liSep: two goals expected after tac_do_intro_intuit_sep_pers"
          setGoals [gi]; liExact HP; setGoals [gh],
        refine ``tac_do_intro_intuit_sep]
    else if ← withMainContext (Meta.isMatcherApp P) then liNoMatch m!"should not have match in sep"
    else
      liFirst #[
        liProgress (liFindHyp (mkConst ``FICSyntactic)),
        do
          let [gi, gh] ← liSimpleNotypeclassesRefine (← liConstApp ``tac_do_simplify_goal
            #[← mkFreshExprMVar none, ← mkFreshExprMVar none, mkNatLit 0]) | throwError "liSep: two goals expected after tac_do_simplify_goal"
          solveInst gi gh,
        do
          let [gi, gh] ← liSimpleNotypeclassesRefine (← mkConstWithFreshMVarLevels ``tac_intro_subsume_related) | throwError "liSep: two goals expected after tac_intro_subsume_related"
          solveInst gi gh
          liSimplTac; liFindInContext,
        do
          -- the level `n` a goal evar the search instantiates (`[| solve [typeclasses eauto] |]`): kept in the list,
          -- assignable by unification as Coq's goal evars are
          let [gn, gi, gh] ← liSimpleNotypeclassesRefine (← mkConstWithFreshMVarLevels ``tac_do_simplify_goal) | throwError "liSep: three goals expected after tac_do_simplify_goal"
          gn.setKind .natural
          solveInst gi gh
          setGoals [gn, gh],
        liNoMatch m!"liSep: unknown sidecondition {P}"]
  else if let some (ty, b) := liExL? body then
    -- ‖_‖ ∃ₗ x, bi_sep (@?P x) _, by P (lines 741–765)
    let some (Px, _) := liSep? b | liNoMatch m!"liSep: the goal is not `‖_‖ ∃ₗ x, _ ∗ _`"
    let Px := Px.consumeMData
    if Px.isAppOfArity ``BIBase.sep 4 then refine ``tac_sep_sep_assoc_ex
    else if Px.isAppOfArity ``BIBase.exists 4 then refine ``tac_sep_exist_assoc_ex
    else if Px.isAppOfArity ``BIBase.pure 3 then liNoMatch m!"handled by liSideCond"
    else if Px.isAppOf ``BIBase.intuitionistically then
      let P' := Px.appArg!
      liFirst #[
        do
          -- let HP := constr:(_ : ∀ x, Persistent (P x)) in simple notypeclasses refine (@tac_do_intro_intuit_sep_ex_pers _ _ _ _ _ _ _ HP _)
          let cls ← withMainContext <| withLocalDecl `x .default ty fun x => do
            mkForallFVars #[x] (← mkAppM ``Persistent #[P'.instantiate1 x])
          let some HP ← liSynthInstance cls | liNoMatch m!"no Persistent instance"
          let [gi, gh] ← liSimpleNotypeclassesRefine (← mkConstWithFreshMVarLevels ``tac_do_intro_intuit_sep_ex_pers) | throwError "liSep: two goals expected after tac_do_intro_intuit_sep_ex_pers"
          setGoals [gi]; liExact HP; setGoals [gh],
        refine ``tac_do_intro_intuit_sep_ex]
    else
      -- "we can't (and don't want to) cancel if there is an evar in the goal": no liFindHyp; "we use cbv beta to
      -- reduce the beta expansion in SimplifyGoal such that we can match on proposition in the pattern of Hint Extern"
      let solveInstEx (gi gh : MVarId) : TacticM Unit := do
        setGoals [gi, gh]
        discard <| liIntro `x
        liCbvBeta
        liSolve liTypeclassesEauto
        setGoals [gh]
      liFirst #[
        do
          let [gi, gh] ← liSimpleNotypeclassesRefine (← liConstApp ``tac_do_simplify_goal_ex
            #[← mkFreshExprMVar none, ← mkFreshExprMVar none, mkNatLit 0]) | throwError "liSep: two goals expected after tac_do_simplify_goal_ex"
          solveInstEx gi gh,
        do
          let [gi, gh] ← liSimpleNotypeclassesRefine (← mkConstWithFreshMVarLevels ``tac_intro_subsume_related_ex) | throwError "liSep: two goals expected after tac_intro_subsume_related_ex"
          solveInst gi gh
          liSimplTac; liFindInContext,
        do
          let [gn, gi, gh] ← liSimpleNotypeclassesRefine (← mkConstWithFreshMVarLevels ``tac_do_simplify_goal_ex) | throwError "liSep: three goals expected after tac_do_simplify_goal_ex"
          gn.setKind .natural
          solveInstEx gi gh
          setGoals [gn, gh],
        liNoMatch m!"liSep: unknown sidecondition {Px}"]
  else liNoMatch m!"liSep: the goal is neither `‖_‖ _ ∗ _` nor `‖_‖ ∃ₗ x, _ ∗ _`"

scoped elab (name := liSep_tactic) "liSep" : tactic => withoutRecover liSep

/-! ### `liWand` (interpreter.v:902–1000) -/

/-- interpreter.v:906. -/
theorem tac_do_intro_pure (Δ : IProp GF) (M : LiModal GF) (P : Prop) (Q : IProp GF)
    (h : P → Entails' Δ (‖-‖ Q)) : Entails' Δ (‖M‖ iprop(⌜P⌝ -∗ Q)) :=
  (wand_intro (pure_elim P sep_elim_right fun hp => sep_elim_left.trans (h hp))).trans (M.li_modal_intro _)

/-- interpreter.v:913 (`(-)` is `lm_id`). -/
theorem tac_do_simplify_hyp (P : IProp GF) (SH : SimplifyHyp P lm_id (some 0)) (Δ : IProp GF) (M : LiModal GF)
    (T : IProp GF) (h : Entails' Δ (‖M‖ (SH.simplify_hyp_proof T).i2p_P)) : Entails' Δ (‖M‖ iprop(P -∗ T)) :=
  h.trans (li_modal_mono M _ _ (SH.simplify_hyp_proof T).i2p_proof)

/-- interpreter.v:922. Lean-forced: upstream states it on `Envs Γp (Esnoc Γs i P) n'` with the freshness premises `env_lookup i Γs = None`, `env_lookup i Γp = None`; here on the equivalence iris-lean's `Hyps.add` returns, `Δ ∗ P ⊣⊢ Δ'`, the fresh name being the meta level's (`mkFreshIVarId`), with no proposition to state. -/
theorem tac_do_intro (Δ Δ' : IProp GF) (P T : IProp GF) (M : LiModal GF)
    (hΔ : iprop(Δ ∗ P) ⊣⊢ Δ') (h : Entails' Δ' (‖-‖ T)) : Entails' Δ (‖M‖ iprop(P -∗ T)) :=
  (wand_intro (hΔ.1.trans h)).trans (M.li_modal_intro _)

/-- interpreter.v:934. Lean-forced: as `tac_do_intro`, the hypothesis added intuitionistic (`Δ ∗ □ P' ⊣⊢ Δ'`). -/
theorem tac_do_intro_intuit (Δ Δ' : IProp GF) (P P' T : IProp GF) [Hpers : IntroPersistent P P'] (M : LiModal GF)
    (hΔ : iprop(Δ ∗ □ P') ⊣⊢ Δ') (h : Entails' Δ' (‖-‖ T)) : Entails' Δ (‖M‖ iprop(P -∗ T)) :=
  (wand_intro ((sep_mono_right Hpers.ip_persistent).trans (hΔ.1.trans h))).trans (M.li_modal_intro _)

/-- interpreter.v:948. -/
theorem tac_wand_sep_assoc (Δ : IProp GF) (M : LiModal GF) (P Q R : IProp GF)
    (h : Entails' Δ (‖M‖ iprop(P -∗ Q -∗ R))) : Entails' Δ (‖M‖ iprop((P ∗ Q) -∗ R)) := tac_li_apply wand_curry.1 h

/-- interpreter.v:952. -/
theorem tac_wand_emp (Δ : IProp GF) (M : LiModal GF) (P : IProp GF) (h : Entails' Δ (‖M‖ P)) : Entails' Δ (‖M‖ iprop(emp -∗ P)) :=
  tac_li_apply (wand_intro sep_emp.1) h

/-- interpreter.v:956. -/
theorem tac_wand_pers_sep (Δ : IProp GF) (M : LiModal GF) (P Q1 Q2 : IProp GF)
    (h : Entails' Δ (‖M‖ iprop((□ Q1 ∗ □ Q2) -∗ P))) : Entails' Δ (‖M‖ iprop(□ (Q1 ∗ Q2) -∗ P)) :=
  tac_li_apply (wand_mono intuitionistically_sep.1 .rfl) h

/-- interpreter.v:960. -/
theorem tac_wand_pers_exist (A : Sort u) (Δ : IProp GF) (M : LiModal GF) (P : IProp GF) (Q : A → IProp GF)
    (h : Entails' Δ (‖M‖ iprop((∃ x, □ Q x) -∗ P))) : Entails' Δ (‖M‖ iprop(□ (∃ x, Q x) -∗ P)) :=
  tac_li_apply (wand_mono intuitionistically_exists.1 .rfl) h

/-- interpreter.v:964. -/
theorem tac_wand_pers_pure (Δ : IProp GF) (M : LiModal GF) (P : IProp GF) (Φ : Prop)
    (h : Entails' Δ (‖M‖ iprop(⌜Φ⌝ -∗ P))) : Entails' Δ (‖M‖ iprop(□ ⌜Φ⌝ -∗ P)) :=
  tac_li_apply (wand_mono intuitionistically_elim .rfl) h

/-- interpreter.v:969: `liWand`: on a goal `envs_entails Δ (‖M‖ bi_wand ?P ?T)`, by `P` (lines 987–999): `bi_sep _ _`
↦ `li_let_bind T (λ H, envs_entails Δ (‖M‖ bi_wand P H))` then `tac_wand_sep_assoc`; `bi_exist _` fails ("handled by
liForall"); `bi_emp` ↦ `tac_wand_emp`; `bi_pure _` ↦ `tac_do_intro_pure`; `□ (bi_sep _ _)` ↦ `tac_wand_pers_sep`;
`□ (bi_exist _)` ↦ `tac_wand_pers_exist`; `□ (bi_pure _)` ↦ `tac_wand_pers_pure`; a `match` fails; any other `P` ↦
`wand_intro P` (lines 970–984): `tac_do_simplify_hyp` with a `SimplifyHyp P (-) (Some 0)` instance, else
`tac_do_intro_intuit` with an `IntroPersistent P P'` instance under the anonymous name `IAnon n` (the counter `n` of
the let-bound `Envs _ _ n`, its successor by `vm_compute`), else `tac_do_intro` likewise, each with
`li_pm_reflexivity` on the lookup side conditions. -/
def liWand : TacticM Unit := focus <| withMainContext do
  let (_, rhs) ← liEntailsGoal? "liWand"
  let some (_, body) := liModal? rhs | liNoMatch m!"liWand: no modality"
  let body := body.consumeMData
  unless body.isAppOfArity ``BIBase.wand 4 do liNoMatch m!"liWand: the goal is not `‖_‖ _ -∗ _`"
  let P := (body.getArg! 2).consumeMData
  let T := body.getArg! 3
  let refine (n : Name) : TacticM Unit := do discard <| liNotypeclassesRefine (← mkConstWithFreshMVarLevels n)
  -- wand_intro P (lines 970–984). Arms 2 and 3 read the counter of the let-bound environment `H := Envs _ _ ?n` —
  -- here the environment itself (`let_bind_envs`'s binding; the goal's own environment is not read, as upstream does
  -- not) — and name the new hypothesis anonymously (iris-lean's `.anonymous` with a fresh `IVarId`, the counterpart of the
  -- upstream's `IAnon n`); without an environment the arm fails and `first` reports `No applicable tactic.`
  let envHyps : TacticM LiEnvsBinding := do
    let some b := (← liEnvsBindings).reverse.head? | liNoMatch m!"liWand: No matching clauses for match."
    pure b
  let wandIntro : TacticM Unit :=
    liFirst #[
      do
        -- let SH := constr:(_ : SimplifyHyp P (-) (Some 0%N)) in simple notypeclasses refine (tac_do_simplify_hyp P SH _ _ _ _)
        let lm ← mkAppOptM ``lm_id #[some ((← inferType P).appArg!)]
        let some SH ← liSynthInstance (← mkAppM ``SimplifyHyp #[P, lm, ← mkAppM ``Option.some #[mkNatLit 0]])
          | liNoMatch m!"no SimplifyHyp instance"
        discard <| liSimpleNotypeclassesRefine (← liConstApp ``tac_do_simplify_hyp #[P, SH]),
      do
        -- let P' := open_constr:(_) in let ip := constr:(_ : IntroPersistent P P') in
        -- simple notypeclasses refine (tac_do_intro_intuit H n' P P' _ _ _ _ ip _ _ _ _); [li_pm_reflexivity..|]:
        -- the lemma's telescope with the known parts given to its holes (as liSep's `□` arm gives `HP`)
        let P' ← mkFreshExprMVar (← inferType P)
        let some ip ← liSynthInstance (← mkAppM ``IntroPersistent #[P, P']) | liNoMatch m!"no IntroPersistent instance"
        let P' ← instantiateMVars P'
        let b ← envHyps
        let ivar ← mkFreshIVarId true
        let ⟨_, hyps', pf⟩ := Hyps.add b.bi (← liAnonHypName) ivar q(true) P' b.hyps
        let [gΔ', gP', gHpers, ghΔ, gh] ← liSimpleNotypeclassesRefine (← mkConstWithFreshMVarLevels ``tac_do_intro_intuit)
          | throwError "liWand: five goals expected after tac_do_intro_intuit"
        setGoals [gΔ']; liExact hyps'.tm
        setGoals [gP']; liExact P'
        setGoals [gHpers]; liExact ip
        setGoals [ghΔ]; liExact pf
        setGoals [gh],
      do
        -- simple notypeclasses refine (tac_do_intro H n' P _ _ _ _ _ _ _ _); [li_pm_reflexivity..|]
        let b ← envHyps
        let ivar ← mkFreshIVarId false
        let ⟨_, hyps', pf⟩ := Hyps.add b.bi (← liAnonHypName) ivar q(false) P b.hyps
        let [gΔ', ghΔ, gh] ← liSimpleNotypeclassesRefine (← mkConstWithFreshMVarLevels ``tac_do_intro) | throwError "liWand: three goals expected after tac_do_intro"
        setGoals [gΔ']; liExact hyps'.tm
        setGoals [ghΔ]; liExact pf
        setGoals [gh]]
  -- lazymatch P with (lines 987–999)
  if P.isAppOfArity ``BIBase.sep 4 then
    -- li_let_bind T (fun H => constr:(envs_entails Δ (‖M‖ bi_wand P H))); notypeclasses refine (tac_wand_sep_assoc …)
    li_let_bind T fun H => do
      let t := (← instantiateMVars (← getMainTarget)).consumeMData
      let rhs := (t.getArg! 3).consumeMData
      let body := (rhs.getArg! 2).consumeMData
      let body' := mkAppN body.getAppFn (body.getAppArgs.set! 3 H)
      let rhs' := mkAppN rhs.getAppFn (rhs.getAppArgs.set! 2 body')
      return mkAppN t.getAppFn (t.getAppArgs.set! 3 rhs')
    refine ``tac_wand_sep_assoc
  else if P.isAppOfArity ``BIBase.exists 4 then liNoMatch m!"handled by liForall"
  else if P.isAppOf ``BIBase.emp then refine ``tac_wand_emp
  else if P.isAppOfArity ``BIBase.pure 3 then refine ``tac_do_intro_pure
  else if P.isAppOf ``BIBase.intuitionistically then
    let Q := P.appArg!.consumeMData
    if Q.isAppOfArity ``BIBase.sep 4 then refine ``tac_wand_pers_sep
    else if Q.isAppOfArity ``BIBase.exists 4 then refine ``tac_wand_pers_exist
    else if Q.isAppOfArity ``BIBase.pure 3 then refine ``tac_wand_pers_pure
    else wandIntro
  else if ← withMainContext (Meta.isMatcherApp P) then liNoMatch m!"should not have match in wand"
  else wandIntro

scoped elab (name := liWand_tactic) "liWand" : tactic => withoutRecover liWand

/-! ### `liAnd` (interpreter.v:1002–1035) -/

/-- interpreter.v:1006. -/
theorem tac_do_split (Δ : IProp GF) (M : LiModal GF) (P1 P2 : IProp GF)
    (h1 : Entails' Δ (‖-‖ P1)) (h2 : Entails' Δ (‖-‖ P2)) : Entails' Δ (‖M‖ iprop(P1 ∧ P2)) := (and_intro h1 h2).trans (M.li_modal_intro _)

/-- interpreter.v:1014 (`gmap A B` ↦ `Std.ExtTreeMap A B compare`; `<[i:=n]>m` and `m !! i` ↦ iris-lean's finite-map interface `insert m i n` and `get? m i`, which `ExtTreeMap` instantiates — the counterpart of `big_andM_insert`; the typing port spells its maps through the same interface). -/
theorem tac_big_andM_insert (Δ : IProp GF) (M : LiModal GF) {A B : Type} [Ord A] [Std.TransOrd A] [Std.LawfulEqOrd A]
    (m : Std.ExtTreeMap A B compare) (i : A) (n : B) (Φ : A → B → IProp GF)
    (h : Entails' Δ (‖M‖ iprop(⌜Iris.Std.get? (M := (Std.ExtTreeMap A · compare)) m i = none⌝ ∗ (Φ i n ∧ bigAndM (M := (Std.ExtTreeMap A · compare)) Φ m)))) :
    Entails' Δ (‖M‖ bigAndM (M := (Std.ExtTreeMap A · compare)) Φ (Iris.Std.insert (M := (Std.ExtTreeMap A · compare)) m i n)) :=
  tac_li_apply (pure_elim (Iris.Std.get? (M := (Std.ExtTreeMap A · compare)) m i = none) sep_elim_left fun hm =>
    sep_elim_right.trans (BigAndM.bigAndM_insert hm).2) h

/-- The bridge between the two spellings of a map insertion (for
`split_blocks` and `liAnd`): the port's `<[i := x]> m`
(`RefinedC.Caesium.MapInsert.insert`, the printer's spelling, `Std.ExtTreeMap.insert` underneath) and iris-lean's finite-map
interface's `insert m i x` (`Iris.Std.PartialMap.insert`, `Std.ExtTreeMap.alter` underneath), equal by extensionality,
not by `rfl` — the smallest shim: iris-lean's big-op lemmas, stated on its `insert`, carried over to the port's
spelling by this equation. -/
theorem insert_eq_mapinsert {K A : Type} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    (m : Std.ExtTreeMap K A compare) (i : K) (x : A) :
    Iris.Std.insert (M := (Std.ExtTreeMap K · compare)) m i x = <[i := x]> m := by
  apply Std.ExtTreeMap.ext_getElem?
  intro k
  simp only [Iris.Std.insert, Iris.Std.PartialMap.insert, RefinedC.Caesium.MapInsert.insert, Insert.insert,
    Std.ExtTreeMap.getElem?_alter, Std.ExtTreeMap.getElem?_insert]

/-- interpreter.v:1033 at the port's spelling of the map (`<[i := n]> m`, the printer's, the typing port's
`type_switch` maps): `tac_big_andM_insert` through the bridge. -/
theorem tac_big_andM_mapinsert (Δ : IProp GF) (M : LiModal GF) {A B : Type} [Ord A] [Std.TransOrd A] [Std.LawfulEqOrd A]
    (m : Std.ExtTreeMap A B compare) (i : A) (n : B) (Φ : A → B → IProp GF)
    (h : Entails' Δ (‖M‖ iprop(⌜Iris.Std.get? (M := (Std.ExtTreeMap A · compare)) m i = none⌝ ∗ (Φ i n ∧ bigAndM (M := (Std.ExtTreeMap A · compare)) Φ m)))) :
    Entails' Δ (‖M‖ bigAndM (M := (Std.ExtTreeMap A · compare)) Φ (<[i := n]> m)) := by
  rw [← insert_eq_mapinsert]; exact tac_big_andM_insert Δ M m i n Φ h

/-- interpreter.v:1019. -/
theorem tac_big_andM_empty (Δ : IProp GF) (M : LiModal GF) {A B : Type} [Ord A] [Std.TransOrd A] [Std.LawfulEqOrd A]
    (Φ : A → B → IProp GF) :
    Entails' Δ (‖M‖ bigAndM (M := (Std.ExtTreeMap A · compare)) Φ (∅ : Std.ExtTreeMap A B compare)) :=
  ((pure_intro trivial).trans BigAndM.bigAndM_empty.2).trans (M.li_modal_intro _)

/-- interpreter.v:1027: `liAnd`: `‖_‖ bi_and ?P _` ↦ `tac_do_split` (line 1030); `‖_‖ [∧ map] _↦_∈<[_:=_]>_, _` ↦
`tac_big_andM_insert` (line 1032); `‖_‖ [∧ map] _↦_∈∅, _` ↦ `tac_big_andM_empty` (line 1034); any other goal fails. -/
def liAnd : TacticM Unit := focus <| withMainContext do
  let (_, rhs) ← liEntailsGoal? "liAnd"
  let some (_, body) := liModal? rhs | liNoMatch m!"liAnd: no modality"
  let body := body.consumeMData
  if body.isAppOfArity ``BIBase.and 4 then
    discard <| liNotypeclassesRefine (← mkConstWithFreshMVarLevels ``tac_do_split)
  else if body.isAppOfArity ``Iris.BI.bigAndM 8 then
    -- [∧ map] _↦_∈ m, _: the map `<[_:=_]>_` (the finite-map interface's `insert`, or the port's `<[k := v]> m`) or `∅`
    let m := (body.getArg! 7).consumeMData
    if m.isAppOfArity ``Iris.Std.PartialMap.insert 7 then
      discard <| liNotypeclassesRefine (← mkConstWithFreshMVarLevels ``tac_big_andM_insert)
    else if m.isAppOfArity ``RefinedC.Caesium.MapInsert.insert 7 || m.isAppOfArity ``Insert.insert 5 then
      -- the port's spelling, the printer's (`<[k := v]> m`)
      discard <| liNotypeclassesRefine (← mkConstWithFreshMVarLevels ``tac_big_andM_mapinsert)
    else if m.isAppOfArity ``EmptyCollection.emptyCollection 2 then
      discard <| liNotypeclassesRefine (← mkConstWithFreshMVarLevels ``tac_big_andM_empty)
    else liNoMatch m!"liAnd: No matching clauses for match."
  else liNoMatch m!"liAnd: No matching clauses for match."

scoped elab (name := liAnd_tactic) "liAnd" : tactic => withoutRecover liAnd

/-! ### `liPersistent` (interpreter.v:1037–1055) -/

/-- interpreter.v:1041. Lean-forced: upstream states it on `envs_clear_spatial Δ`; here on what iris-lean's `Hyps.splitIntuitionisticSpatial` returns, `Δ ⊣⊢ Δᵢ ∗ Δₛ` with `Δᵢ ⊢ □ Δᵢ`. -/
theorem tac_persistent (Δ Δᵢ Δₛ : IProp GF) (M : LiModal GF) (P : IProp GF)
    (hΔ : Δ ⊣⊢ iprop(Δᵢ ∗ Δₛ)) (hI : Entails' Δᵢ (iprop(□ Δᵢ))) (h : Entails' Δᵢ (‖-‖ P)) : Entails' Δ (‖M‖ iprop(□ P)) :=
  hΔ.1.trans ((sep_mono_left (hI.trans (intuitionistically_mono h))).trans (sep_elim_left.trans (M.li_modal_intro _)))

/-- `liPersistent` on the hypotheses `hyps` of the goal's environment `Δ`: `tac_persistent` with its known parts from
iris-lean's `Hyps.split` with every spatial hypothesis sent to the right — the left `Hyps` is the intuitionistic ones
with their name annotations (upstream's `envs_clear_spatial Δ`), its `.tm` the new environment, the split's
equivalence `Δ ⊣⊢ Δᵢ ∗ Δₛ` — and `Δᵢ ⊢ □ Δᵢ` from `Hyps.splitIntuitionisticSpatial` of that left part; then
`li_pm_reduce` (where upstream computes `envs_clear_spatial`). -/
private def liPersistentGo (Δ M P : Expr) {u : Level} {prop : Q(Type u)} {bi : Q(BI $prop)} {e : Q($prop)}
    (hyps : Hyps bi e) : TacticM Unit := do
  let ⟨_, eS, hypsI, _, pf⟩ := Hyps.split bi (fun _ _ => true) hyps
  let ⟨_, _, _, pI⟩ := hypsI.splitIntuitionisticSpatial
  discard <| liNotypeclassesRefine (← liConstApp ``tac_persistent #[Δ, hypsI.tm, eS, M, P, pf, pI])
  li_pm_reduce

/-- interpreter.v:1051: `liPersistent`: `‖_‖ bi_intuitionistically ?P` ↦ `tac_persistent _ _ _ _; li_pm_reduce` (line
1054), the lemma's known parts from the goal's environment — parsed from the goal, or the let-bound binding the goal
names under option (A); any other goal the `lazymatch`'s `No matching clauses for match.`. -/
def liPersistent : TacticM Unit := focus <| withMainContext do
  let (Δ, rhs) ← liEntailsGoal? "liPersistent"
  let some (M, body) := liModal? rhs | liNoMatch m!"liPersistent: No matching clauses for match."
  let body := body.consumeMData
  unless body.isAppOfArity ``BIBase.intuitionistically 3 do liNoMatch m!"liPersistent: No matching clauses for match."
  let P := body.getArg! 2
  match parseIrisGoal? (← instantiateMVars (← getMainTarget)) with
  | some ig => liPersistentGo Δ M P ig.hyps
  | none =>
    let Δ' := Δ.consumeMData
    let some b := (← liEnvsBindings).find? (fun b => Δ'.isFVar && b.fvar == Δ'.fvarId!)
      | liNoMatch m!"liPersistent: the goal's environment is neither a hypotheses term nor a let-bound environment"
    liPersistentGo Δ M P b.hyps

scoped elab (name := liPersistent_tactic) "liPersistent" : tactic => withoutRecover liPersistent

/-! ### `liCase` (interpreter.v:1057–1120) -/

/-- interpreter.v:1061. -/
theorem tac_case_if (Δ : IProp GF) (M : LiModal GF) (P : Prop) (T1 T2 : IProp GF)
    (h1 : P → Entails' Δ (‖-‖ T1)) (h2 : ¬ P → Entails' Δ (‖-‖ T2)) : Entails' Δ (‖M‖ case_if P T1 T2) :=
  (and_intro (wand_intro (pure_elim P sep_elim_right fun hp => sep_elim_left.trans (h1 hp)))
    (wand_intro (pure_elim (¬ P) sep_elim_right fun hp => sep_elim_left.trans (h2 hp)))).trans (M.li_modal_intro _)

/-- interpreter.v:1073 (`bool_decide P` ↦ `decide P`, `Decision P` ↦ `[Decidable P]`). -/
theorem tac_case_destruct_bool_decide (Δ : IProp GF) (M : LiModal GF) (P : Prop) [Decidable P] (T : Bool → Bool → IProp GF)
    (h1 : P → Entails' Δ (‖M‖ T true true)) (h2 : ¬ P → Entails' Δ (‖M‖ T false true)) : Entails' Δ (‖M‖ case_destruct (decide P) T) := by
  unfold case_destruct
  by_cases hP : P
  · exact (h1 hP).trans (li_modal_mono M _ _ (by rw [decide_eq_true hP]; exact exists_intro true))
  · exact (h2 hP).trans (li_modal_mono M _ _ (by rw [decide_eq_false hP]; exact exists_intro true))

/-- interpreter.v:1085. -/
theorem tac_case_destruct {A : Type} (b : Bool) (Δ : IProp GF) (M : LiModal GF) (a : A) (T : A → Bool → IProp GF)
    (h : Entails' Δ (‖M‖ T a b)) : Entails' Δ (‖M‖ case_destruct a T) := h.trans (li_modal_mono M _ _ (exists_intro b))

/-- interpreter.v:1094: `non_trivial_destruct x`: succeeds unless destructing `x` (`case_eq x` after `clear`, the
trivial branches closed by `//`) leaves at most one goal, in which case the probe fails "trivial destruct" and the
tactic fails (lines 1095–1099: a `have : const False x` probe inside `first [ … | idtac ]`). -/
def non_trivial_destruct (x : Expr) : TacticM Unit := focus <| withMainContext do
  let x ← instantiateMVars x
  liFirst #[
    -- have : (const False x); [ clear; case_eq x; intros => //; [ idtac ]; fail 1 "trivial destruct" | ]: the probe
    -- on a fresh goal `const False x` (its mention of `x` keeps `x`'s hypotheses through the `clear`), the state
    -- restored whatever the outcome (the `have` never lands, its first branch ending in `fail`)
    do
      let s ← saveState
      try
        let ty ← mkAppM ``Function.const #[← inferType x, mkConst ``False]
        let probe ← mkFreshExprSyntheticOpaqueMVar (mkApp ty x)
        setGoals [probe.mvarId!]
        liClearAll
        liCaseEq x
        liAllGoals do
          liIntros
          liTry done  -- `=> //`
        -- `[ idtac ]`: exactly one goal remaining, else the selector's level-0 failure
        let n := (← getUnsolvedGoals).length
        unless n == 1 do liNoMatch m!"non_trivial_destruct: {n} goals remain, not one"
        liFail 1 "trivial destruct"
      finally s.restore,
    pure ()]

scoped elab (name := non_trivial_destruct_tactic) "non_trivial_destruct " x:(colGt term) : tactic => withoutRecover do
  non_trivial_destruct (← withMainContext (Tactic.elabTerm x none))

/-- interpreter.v:1101: `liCase`: `‖_‖ case_if ?P ?T1 ?T2` ↦ `tac_case_if` (line 1104); `‖_‖ case_destruct
(@bool_decide ?P ?b) ?T` ↦ `tac_case_destruct_bool_decide` (line 1106); `‖_‖ case_destruct ?x ?T` ↦ when
`non_trivial_destruct x` succeeds, `tac_case_destruct true` then `case_eq x`, else `tac_case_destruct false` (lines
1110–1115); any other goal the `lazymatch`'s `No matching clauses for match.`. Then, on every branch, `repeat (liForall
|| liImpl); try by [exfalso; can_solve]` (line 1120: the pruning that spares the normalisation of the introduced
hypotheses). -/
def liCase : TacticM Unit := focus <| withMainContext do
  let (_, rhs) ← liEntailsGoal? "liCase"
  let some (_, body) := liModal? rhs | liNoMatch m!"liCase: No matching clauses for match."
  let body := body.consumeMData
  if body.isAppOfArity ``case_if 4 then
    discard <| liNotypeclassesRefine (← mkConstWithFreshMVarLevels ``tac_case_if)
  else if body.isAppOfArity ``case_destruct 4 then
    let x := (body.getArg! 2).consumeMData
    if x.isAppOfArity ``Decidable.decide 2 then
      discard <| liNotypeclassesRefine (← mkConstWithFreshMVarLevels ``tac_case_destruct_bool_decide)
    else
      liTryIf (non_trivial_destruct x)
        (do discard <| liNotypeclassesRefine (← liConstApp ``tac_case_destruct #[mkConst ``Bool.true]); liCaseEq x)
        (discard <| liNotypeclassesRefine (← liConstApp ``tac_case_destruct #[mkConst ``Bool.false]))
  else liNoMatch m!"liCase: No matching clauses for match."
  -- repeat (liForall || liImpl); try by [exfalso; can_solve] (line 1120), on every branch. The `try by [exfalso;
  -- can_solve]` wraps the hook's default (upstream's own) and becomes an escalation site when the automation
  -- overrides `can_solve_hook` with `solve_goal` (automation.v:45); `by [t]`'s trailing `done` is not in `liSolve`
  -- (unobservable while the hook fails or closes; recorded on the row)
  -- Ltac's `;` is left-associative: `(refine; repeat …); try …` runs the `repeat` on every branch first, then the
  -- `try` on every branch (with both per branch, the second branch's
  -- `liImpl` searches would come after the first branch's `can_solve` ones, upstream's `False` searches last)
  liAllGoals (liRepeat (liFirst #[liProgress liForall, liImpl]))
  liAllGoals (liTry (liSolve do liExfalso; can_solve_hook))

scoped elab (name := liCase_tactic) "liCase" : tactic => withoutRecover liCase

/-! ### `liModal` (interpreter.v:1122–1135) -/

/-- interpreter.v:1126. -/
theorem tac_do_modal_id (Δ : IProp GF) (M : LiModal GF) (P : IProp GF) (h : Entails' Δ (‖M‖ P)) : Entails' Δ (‖-‖ ‖M‖ P) := h

/-- interpreter.v:1131: `liModal`: `‖-‖ ‖_‖ _` ↦ `tac_do_modal_id _ _ _ _` (line 1134); any other goal fails. -/
def liModal : TacticM Unit := focus <| withMainContext do
  let (_, rhs) ← liEntailsGoal? "liModal"
  let some (M, body) := liModal? rhs | liNoMatch m!"liModal: No matching clauses for match."
  unless M.consumeMData.isAppOf ``lm_id && (liModal? body).isSome do liNoMatch m!"liModal: No matching clauses for match."
  discard <| liNotypeclassesRefine (← mkConstWithFreshMVarLevels ``tac_do_modal_id)

scoped elab (name := liModal_tactic) "liModal" : tactic => withoutRecover liModal

/-! ### `liTactic` (interpreter.v:1137–1146) -/

/-- definitions.v:246: `unshelve_li_entails`: a goal `LiEntailsShelved Δ M Q` changed to `envs_entails Δ (‖M‖ Q)`; any
other goal shelved. Ported here with `liTactic`, its one caller. -/
def unshelve_li_entails : TacticM Unit := focus <| withMainContext do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData
  if t.isAppOfArity ``LiEntailsShelved 4 then
    liChange (← mkAppM ``Entails' #[t.getArg! 1, ← mkAppM ``LiModal.li_modal #[t.getArg! 2, t.getArg! 3]])
  else liShelve

scoped elab (name := unshelve_li_entails_tactic) "unshelve_li_entails" : tactic => withoutRecover unshelve_li_entails

/-- interpreter.v:1140: `liTactic`: a goal `envs_entails Δ (‖M‖ G)` is changed to `LiEntails Δ M G` and solved by
`unshelve solve [typeclasses eauto with li_entails]` (the `li_entails` database: the shelving hint on `LiEntailsShelve`
at cost 1, `li_vm_compute_tac` at 10, the clients' `li_tactic` hints), then `unshelve_li_entails` on the goals that
came back (lines 1143–1145). "This does not just apply to `li_tactic`, but can in principle be used to change arbitrary
goals", which is why it is `liStep`'s first branch. -/
def liTactic : TacticM Unit := focus <| withMainContext do
  let (_, rhs) ← liEntailsGoal? "liTactic"
  unless (liModal? rhs).isSome do liNoMatch m!"liTactic: No matching clauses for match."
  -- change (LiEntails Δ M G): the class is a structure here, so the goal is refined through its projection
  -- `LiEntails.li_entails`, the class goal left (the dictionary's `liTactic` entry)
  discard <| liNotypeclassesRefine (← mkConstWithFreshMVarLevels ``LiEntails.li_entails)
  -- unshelve solve [typeclasses eauto with li_entails]; unshelve_li_entails
  liUnshelve (liSolve (liTypeclassesEauto `li_entails))
  liAllGoals unshelve_li_entails

scoped elab (name := liTactic_tactic) "liTactic" : tactic => withoutRecover liTactic

/-! ### `liAccu` (interpreter.v:1148–1167) -/

/-- interpreter.v:1152. Lean-forced: upstream states it on `envs_clear_spatial Δ` and `env_to_prop (env_spatial Δ)`; here on `Hyps.splitIntuitionisticSpatial`'s `Δ ⊣⊢ Δᵢ ∗ Δₛ` with `Δᵢ ⊢ □ Δᵢ`, `Δₛ` the spatial hypotheses' conjunction. -/
theorem tac_do_accu (Δ Δᵢ Δₛ : IProp GF) (M : LiModal GF) (f : IProp GF → IProp GF)
    (hΔ : Δ ⊣⊢ iprop(Δᵢ ∗ Δₛ)) (hI : Entails' Δᵢ (iprop(□ Δᵢ))) (h : Entails' Δᵢ (‖-‖ f Δₛ)) : Entails' Δ (‖M‖ accu f) :=
  hΔ.1.trans ((sep_mono_left (hI.trans (intuitionistically_mono h))).trans
    (sep_comm.1.trans ((exists_intro (Ψ := fun Q => iprop(Q ∗ □ f Q)) Δₛ).trans (M.li_modal_intro _))))

/-- The append of two right-nested folds of `∗` (`emp` the empty fold), with the proof of `a ∗ b ⊣⊢ append a b`
(`BI.emp_sep`, `sep_emp`, `sep_assoc` composed; the class is `Iris.BI`). -/
partial def liAppendFold (a b : Expr) : MetaM (Expr × Expr) := do
  if a.isAppOfArity ``BIBase.emp 2 then
    return (b, ← mkAppOptM ``Iris.BI.emp_sep #[none, none, some b])
  else if b.isAppOfArity ``BIBase.emp 2 then
    return (a, ← mkAppOptM ``Iris.BI.sep_emp #[none, none, some a])
  else match a.appM? ``BIBase.sep with
    | some #[_, _, x, rest] =>
      let (f, p) ← liAppendFold rest b
      let assoc ← mkAppOptM ``Iris.BI.sep_assoc #[none, none, some x, some rest, some b]
      -- `sep_congr_right`'s `P` is not determined by its hypothesis: given
      let congr ← mkAppOptM ``Iris.BI.sep_congr_right #[none, none, some x, none, none, some p]
      return (← mkAppM ``BIBase.sep #[x, f], ← mkAppM ``Iris.BI.BIBase.BiEntails.trans #[assoc, congr])
    | _ =>
      let ab ← mkAppM ``BIBase.sep #[a, b]
      return (ab, ← mkAppOptM ``Iris.BI.BIBase.BiEntails.rfl #[none, none, some ab])

/-- Iris's `env_to_prop (env_spatial Δ)` (`proofmode/environments.v:84–88`): the spatial hypotheses oldest first,
right-nested (`A ∗ (B ∗ C)`), `emp` when there are none, a single one bare — built from
`Hyps.splitIntuitionisticSpatial`'s spatial conjunction (a tree with `emp` elided, the same leaves in the same
order) with the proof of the equivalence between the two, so that `tac_do_accu`'s shape is upstream's. -/
partial def liEnvToProp (e : Expr) : MetaM (Expr × Expr) := do
  if e.isAppOfArity ``BIBase.emp 2 then
    return (e, ← mkAppOptM ``Iris.BI.BIBase.BiEntails.rfl #[none, none, some e])
  else match e.appM? ``BIBase.sep with
    | some #[_, _, l, r] =>
      let (fl, pl) ← liEnvToProp l
      let (fr, pr) ← liEnvToProp r
      let (f, pa) ← liAppendFold fl fr
      return (f, ← mkAppM ``Iris.BI.BIBase.BiEntails.trans #[← mkAppM ``Iris.BI.sep_congr #[pl, pr], pa])
    | _ => return (e, ← mkAppOptM ``Iris.BI.BIBase.BiEntails.rfl #[none, none, some e])

/-- `liAccu` on the hypotheses `hyps` of the goal's environment `Δ`: `tac_do_accu` with its known parts — `Δᵢ` the
intuitionistic hypotheses with their annotations (`Hyps.split`, every spatial one sent right, as `liPersistent`),
`Δₛ` upstream's `env_to_prop (env_spatial Δ)` (`liEnvToProp` on `Hyps.splitIntuitionisticSpatial`'s spatial
conjunction), `Δ ⊣⊢ Δᵢ ∗ Δₛ` the split's equivalence composed with the fold's, `Δᵢ ⊢ □ Δᵢ` the split's — then
`li_pm_reduce`. -/
private def liAccuGo (Δ M f : Expr) {u : Level} {prop : Q(Type u)} {bi : Q(BI $prop)} {e : Q($prop)}
    (hyps : Hyps bi e) : TacticM Unit := do
  let ⟨_, _, hypsI, _, _⟩ := Hyps.split bi (fun _ _ => true) hyps
  let ⟨eI, eS, pf, pI⟩ := hyps.splitIntuitionisticSpatial
  let (fold, pFold) ← liEnvToProp eS
  let congr ← mkAppOptM ``Iris.BI.sep_congr_right #[none, none, some eI, none, none, some pFold]
  let hΔ ← mkAppM ``Iris.BI.BIBase.BiEntails.trans #[pf, congr]
  discard <| liNotypeclassesRefine (← liConstApp ``tac_do_accu #[Δ, hypsI.tm, fold, M, f, hΔ, pI])
  li_pm_reduce

/-- interpreter.v:1163: `liAccu`: `‖_‖ accu _` ↦ `tac_do_accu _ _ _ _; li_pm_reduce` (line 1166); any other goal
fails. -/
def liAccu : TacticM Unit := focus <| withMainContext do
  let (Δ, rhs) ← liEntailsGoal? "liAccu"
  let some (M, body) := liModal? rhs | liNoMatch m!"liAccu: No matching clauses for match."
  let body := body.consumeMData
  unless body.isAppOfArity ``accu 2 do liNoMatch m!"liAccu: No matching clauses for match."
  let f := body.getArg! 1
  match parseIrisGoal? (← instantiateMVars (← getMainTarget)) with
  | some ig => liAccuGo Δ M f ig.hyps
  | none =>
    let Δ' := Δ.consumeMData
    let some b := (← liEnvsBindings).find? (fun b => Δ'.isFVar && b.fvar == Δ'.fvarId!)
      | liNoMatch m!"liAccu: the goal's environment is neither a hypotheses term nor a let-bound environment"
    liAccuGo Δ M f b.hyps

scoped elab (name := liAccu_tactic) "liAccu" : tactic => withoutRecover liAccu

/-! ### `liTrace` (interpreter.v:1169–1175) -/

/-- interpreter.v:1170: `liTrace`: a goal `envs_entails Δ (‖M‖ li_trace ?info ?T)` is changed (`change_no_check`) to
`envs_entails Δ (‖M‖ T)` and `liTrace_hook info` run (lines 1173–1174); any other goal fails. -/
def liTrace : TacticM Unit := focus <| withMainContext do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData
  let (_, rhs) ← liEntailsGoal? "liTrace"
  let some (_, body) := liModal? rhs | liNoMatch m!"liTrace: No matching clauses for match."
  let body := body.consumeMData
  unless body.isAppOfArity ``li_trace 4 do liNoMatch m!"liTrace: No matching clauses for match."
  let info := body.getArg! 2
  let T := body.getArg! 3
  -- change_no_check (@envs_entails SI PROP Δ (‖M‖ T)): the goal rebuilt around `T`, `Δ` as it is
  let rhs' := mkAppN rhs.consumeMData.getAppFn (rhs.consumeMData.getAppArgs.set! 2 T)
  liChangeNoCheck (mkAppN t.getAppFn (t.getAppArgs.set! 3 rhs'))
  liTrace_hook info

scoped elab (name := liTrace_tactic) "liTrace" : tactic => withoutRecover liTrace

/-! ### `liStep` (interpreter.v:1177–1201) -/

/-- interpreter.v:1178: `liStep := first [liTactic | liExtensible | liSep | liAnd | liWand | liExist | liImpl |
liForall | liSideCond | liFindInContext | liCase | liTrace | liPersistent | liTrue | liFalse | liModal | liAccu |
liDoneEvar | liUnfoldLetGoal]`: the branches tried on the goal in this order, the first that succeeds taken, the
state restored between them and the failure levels as Ltac's (`liFirst`, the dictionary); when all fail, Coq's
`No applicable tactic.`, as `first` reports it. `liTactic` comes first "such that it can override arbitrary goals";
`liExist` is the notation of line 401, `liExist true`. -/
def liStep : TacticM Unit := withoutRecover <| focus <| withMainContext <|
  liFirst #[liTactic, liExtensible, liSep, liAnd, liWand, liExist true, liImpl, liForall, liSideCond,
    liFindInContext, liCase, liTrace, liPersistent, liTrue, liFalse, liModal, liAccu, liDoneEvar, liUnfoldLetGoal]

scoped elab (name := liStep_tactic) "liStep" : tactic => withoutRecover liStep

end RefinedC.Lithium
