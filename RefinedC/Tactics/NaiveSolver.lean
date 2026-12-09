import RefinedC.Lithium
import RefinedC.Tactics.HostPrims

/-!
# stdpp's `naive_solver` and Coq's `eauto`: upstream's generated spec for a tagged union (`examples/mutable_map.c`'s `item`, the oracle's
`generated_spec.v:21–43`) carries six `SimplBoth` instances whose proofs are `split; destruct c; naive_solver`, and
the Lean printer prints upstream's text (`split <;> cases c <;> naive_solver`) through a counterpart name.
`naive_solver` is stdpp's (`tactics.v:879–932`), not Lithium's, so it is a counterpart: its
control flow transcribed here at the level the six generated goals exercise — the arms the goals meet realised, the
arms they do not meet matched by their patterns and refused (unsupported capability, never a silent skip), the `Is_true`
arms absent as `refined_solver`'s are (the port's `bool` coercion is `= true` already). `eauto` (Coq's `auto.ml`: a
depth-first search, depth 5, over the `core` database with evars) is the `tac` the bare `naive_solver` passes; its
realisation here is the database's hints as the six goals meet them (`Print HintDb core` under the switch: `eq`'s
extern `reflexivity`, `True`'s `exact I`, `ex`'s `simple eapply ex_intro`, `and`'s `simple apply conj`), the search's
`eassumption` and `intro`; a goal headed by another constant the database has a hint for raises, as does an arrow
hypothesis Coq's `eauto` would `eapply`.
-/

namespace RefinedC.Tactics
open Lean Elab Meta Tactic RefinedC.Lithium

/-- Every head of the `core` database but the five the counterpart realises (`eq`, `True`, `ex`, `and`, `is_Some`): `Print HintDb core`
under the switch with `From refinedc.typing Require Import typing` (73 `For … ->` lines), the Coq
names as printed (their last components) and the host's and the port's spellings of them — `or` ↦ `Or`; `le`/`lt`/
`ge`/`gt`, `Nat.le`/`Nat.lt`, `N.le`, `String.le`, `Qp.le`, `Qcanon.Qcle`, `sidx_le` ↦ `LE.le`/`LT.lt`/`GE.ge`/`GT.gt`
and `Nat.le`/`Nat.lt` (every counterpart of `≤`/`<`, the port's `Int` ones included: a refusal where Coq's `eauto` has no
hint for `Z.le` is fail-closed, not a quietly different answer); `Nat.divide` ↦ `Dvd.dvd`; `subseteq`/`submseteq`/
`sublist`/`prefix`/`suffix`/`sqsubseteq` ↦ `HasSubset.Subset`, `List.Subperm`, `List.Sublist`, `List.IsPrefix`,
`List.IsSuffix`, `RefinedC.Caesium.SqSubsetEq`; `Is_true`/`is_true` are the port's `= true` (the `Eq`
arm's own refusal below); `prod`/`sig`/`sig2`/`sigT`/`sigT2`/`sum`/`sumbool`/`sumor`/`inhabited` ↦ `Prod`, `PProd`,
`Subtype`, `Sigma`, `PSigma`, `Sum`, `PSum`, `Nonempty`, `Inhabited`, `Decidable` (the port's `sumbool`); `Remainder` as it is; `eq_dep` ↦ `HEq`; `iff`/`not` ↦ `Iff`/`Not`/`Ne`;
`compose` ↦ `Function.comp`; `Forall`/`Forall2`/`Permutation`/`Sorted`/`HdRel`/`Exists` ↦ `List.Forall`, `List.Forall₂`,
`List.Perm`, `List.Sorted`, `List.Pairwise`, `List.Exists`; `equiv`/`dist`/`included`/`includedN`/`bi_entails`/
`bi_emp_valid`/`envs_entails`/`disjoint`/`map_disjoint` ↦ iris-lean's `Equiv`, `Dist`, `Included`, `IncludedN`, `Entails`,
`Disjoint`, `MapDisjoint`, `Envs` (matched by their last components). A goal whose head's full name or last component
is in the list is one Coq's `eauto` would apply a hint on, which this counterpart does not realise — refused. -/
def liEautoCoreHintHeads : List String :=
  -- the Coq names (the `For … ->` heads but `eq`, `True`, `ex`, `and`, `is_Some`)
  ["BiAffine", "bi_emp_valid", "bi_entails", "BoolSpec", "CmraTotal", "CompareSpec", "CompareSpecT", "compose", "CompSpec",
   "CompSpecT", "Reflexive", "Symmetric", "Transitive", "disjoint", "dist", "envs_entails", "eq_dep", "equiv", "ex2",
   "Exists", "Forall", "Forall2", "ge", "gt", "HdRel", "iff", "included", "includedN", "inhabited", "is_true",
   "Is_true", "le", "lt", "map_disjoint", "divide", "nf", "not", "or", "Over_rel", "Permutation", "prefix", "prod", "Qcle",
   "red", "Remainder", "sidx_le", "sig", "sig2", "sigT", "sigT2", "Sorted", "sqsubseteq", "sublist", "submseteq", "subseteq",
   "suffix", "sum", "sumbool", "sumor",
   -- the host's and the port's spellings
   "Or", "LE.le", "LT.lt", "GE.ge", "GT.gt", "Nat.le", "Nat.lt", "Dvd.dvd", "dvd", "HasSubset.Subset", "Subset",
   "List.Subperm", "Subperm", "List.Sublist", "Sublist", "List.IsPrefix", "IsPrefix", "List.IsSuffix", "IsSuffix",
   "RefinedC.Caesium.SqSubsetEq", "SqSubsetEq", "Prod", "PProd", "Subtype", "Sigma", "PSigma", "Sum", "PSum",
   "Nonempty", "Inhabited", "Decidable", "HEq", "Iff", "Not", "Ne", "Function.comp", "comp", "List.Forall", "List.Forall₂", "Forall₂",
   "List.Perm", "Perm", "List.Sorted", "List.Pairwise", "Pairwise", "List.Exists", "Equiv", "Dist", "Included", "IncludedN",
   "Entails", "Disjoint", "MapDisjoint", "Envs", "Refl", "Symm", "Trans"]

/-- The head's last component (no panic on a numeric one). -/
def liLastComponent : Name → String
  | .str _ s => s
  | _ => ""

/-- Whether a goal head is one `liEautoCoreHintHeads` names, by its full name or its last component. -/
def liEautoRefusedHead (n : Name) : Bool :=
  liEautoCoreHintHeads.contains n.toString || liEautoCoreHintHeads.contains (liLastComponent n)

/-- One alternative of Coq's `branching` (`eauto.ml:286–346`) on the first goal: Coq's cost (`-1` for `exact id` and
`intro`, the hint's otherwise), the step on that goal — the goals it leaves, a hint's dependent evars as goals after the
non-dependent ones (`newGoals := .nonDependentFirst`) — or, for a hint this counterpart does not realise, the refusal Coq's
`eauto` would be applying it (raised when the search reaches the alternative, never before: the cheaper alternatives
and their continuations run first, as Coq's do). -/
structure EautoAlt where
  cost : Int
  what : String
  run : TacticM (List MVarId)
  refuse : Option MessageData := none

/-- An alternative Coq's `eauto` would apply and this counterpart does not realise: raised when the search reaches it. -/
def EautoAlt.refusal (cost : Int) (what : String) (msg : MessageData) : EautoAlt :=
  { cost := cost, what := what, run := pure [], refuse := some msg }

/-- Coq's `branching` on the goal `g` (`eauto.ml:286–346`): `assumption_tacs` — `exact id` for every hypothesis, newest
first (`ids_of_named_context`), the unification assigning the goal's evars (`e_give_exact`); `intro_tac` — `Tactics.intro`
on a syntactic product (the unforced form: a constant unfolding to a product is no product to it); `rec_tacs` — the
hints `e_possible_resolve` finds on the conclusion's head: realised, `eq`'s extern `reflexivity` (cost 0), `True`'s `exact
I` (0), `ex`'s `simple eapply ex_intro` (2), `and`'s `simple apply conj` (2), `is_Some`'s extern `(eexists; fast_done)` (0)
and `simple eapply @mk_is_Some` (2); refused at their cost, the other thirteen `eq` hints (`eq_sym; trivial`, `f_equal_nat`,
`f_equal2_nat`, `f_equal2_mult`, `eq_add_S; trivial`, `absurd_eq_true`, `trans_eq_bool`, `plus_n_O`, `plus_n_Sm`,
`mult_n_O`, `mult_n_Sm`, `Qc_is_canon`, `eq_refl` beside the extern) once the extern and its continuation have failed,
the `Is_true` hints on the port's `b = true` spelling, every other head of `liEautoCoreHintHeads`, and the local
hypotheses that are products — after `whnf` with δ, Coq's `make_resolve_hyp` working on the hnf: `¬P` is a hint for
`False` — when the goal's head is not a constant, when their conclusion's head is not a constant, or when the heads
agree (Coq's `eauto` `eapply`s them; the cost their premises). -/
def eautoAlternatives (g : MVarId) : TacticM (Array EautoAlt) := g.withContext do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  let goalHead := t.getAppFn.constName?
  let decls := ((← getLCtx).decls.toArray.reverse).filterMap fun d? => d?.bind fun d => if d.isImplementationDetail then none else some d
  let mut alts : Array EautoAlt := #[]
  -- assumption_tacs
  for d in decls do
    let exact : TacticM (List MVarId) := g.withContext do
      -- Coq's `eauto` instantiates the goal's evars (its `exact`/`eassumption` steps unify): the engine's holes assignable
      -- here as in `eassumption`'s pass
      unless ← withAssignableSyntheticOpaque (isDefEq (← instantiateMVars d.type) t) do liNoMatch m!"eauto: exact {d.userName} does not unify"
      g.assign d.toExpr
      return []
    alts := alts.push { cost := -1, what := s!"exact {d.userName}", run := exact }
  -- intro_tac
  if t.isForall then
    let n := if t.bindingName!.isAnonymous || t.bindingName!.hasMacroScopes then `H else t.bindingName!
    let intro : TacticM (List MVarId) := do
      setGoals [g]
      let n' := (← g.withContext getLCtx).getUnusedName n
      discard <| liTacticCall `intro do (← li_intro_ref.get) (some n') false
      getUnsolvedGoals
    alts := alts.push { cost := -1, what := "intro", run := intro }
  -- rec_tacs
  if let some (_, a, b) := t.eq? then
    let boolOp (x : Expr) : Bool := x.consumeMData.getAppFn.constName?.any fun n =>
      n == ``Decidable.decide || n == ``and || n == ``or || n == ``not || n == ``Bool.and || n == ``Bool.or || n == ``Bool.not
        || liLastComponent n == "bool_decide"
    if (b.consumeMData.isConstOf ``Bool.true && boolOp a) || (a.consumeMData.isConstOf ``Bool.true && boolOp b) then
      alts := alts.push (.refusal 0 "the Is_true hints" (← addMessageContextFull m!"eauto: an `Is_true` hint of `core` on{indentExpr t}\nis not realised (outside the `eauto` counterpart's domain)"))
    else
      alts := alts.push { cost := 0, what := "reflexivity", run := g.withContext do setGoals [g]; liReflexivity; return [] }
      alts := alts.push (.refusal 1 "the other eq hints" (← addMessageContextFull m!"eauto: the other `eq` hints of `core` (`eq_sym; trivial`, `f_equal_nat`, `f_equal2_nat`, `f_equal2_mult`, `eq_add_S; trivial`, `absurd_eq_true`, `trans_eq_bool`, `plus_n_O`, `plus_n_Sm`, `mult_n_O`, `mult_n_Sm`, `Qc_is_canon`) on{indentExpr t}\nare not realised (outside the `eauto` counterpart's domain)"))
  else if t.isConstOf ``True then
    alts := alts.push { cost := 0, what := "exact I", run := g.withContext do g.assign (mkConst ``True.intro); return [] }
  else if t.isAppOfArity ``Exists 2 then
    let exIntro : TacticM (List MVarId) := do
      liHost .apply (g.apply (← mkConstWithFreshMVarLevels ``Exists.intro) { newGoals := .nonDependentFirst })
    alts := alts.push { cost := 2, what := "ex_intro", run := exIntro }
  else if t.isAppOfArity ``And 2 then
    let conj : TacticM (List MVarId) := do
      liHost .apply (g.apply (← mkConstWithFreshMVarLevels ``And.intro) { newGoals := .nonDependentFirst })
    alts := alts.push { cost := 2, what := "conj", run := conj }
  else if t.isAppOfArity ``RefinedC.Caesium.is_Some 2 then
    let extern : TacticM (List MVarId) := g.withContext do setGoals [g]; liEexists; fast_done; return []
    let mkIsSome : TacticM (List MVarId) := do
      liHost .apply (g.apply (← mkConstWithFreshMVarLevels ``RefinedC.Lithium.mk_is_Some) { newGoals := .nonDependentFirst })
    alts := alts.push { cost := 0, what := "the is_Some extern", run := extern }
    alts := alts.push { cost := 2, what := "mk_is_Some", run := mkIsSome }
  else if goalHead.any liEautoRefusedHead then
    alts := alts.push (.refusal 0 "a core hint" (← addMessageContextFull m!"eauto: a `core` hint on{indentExpr t}\nis one Coq's `eauto` would apply; not realised (outside the `eauto` counterpart's domain)"))
  -- the hypotheses as hints (make_resolve_hyp on the hnf)
  for d in decls do
    let ty ← whnf (← instantiateMVars d.type)
    unless ty.isForall && (← isProp ty) do continue
    let conclHead := ty.getForallBody.consumeMData.getAppFn.constName?
    if goalHead.isNone || conclHead.isNone || conclHead == goalHead then
      alts := alts.push (.refusal ty.getForallBinderNames.length s!"eapply {d.userName}" (← addMessageContextFull m!"eauto: the hypothesis {d.userName} : {ty} is one Coq's `eauto` would `eapply` on{indentExpr t}\nnot realised (outside the `eauto` counterpart's domain)"))
  return alts

/-- Coq's `explore` (`eauto.ml:254–275`) and its `compare`: the search state a depth and the goal list, depth-first;
success when no goal is left (an assigned evar goal is left no more); at depth 0 no alternative (`branching` is
empty); the first goal's alternatives run eagerly (`filter_tactics`: the failing ones dropped), sorted as Coq's
`compare` — the states that kept the depth (`exact`, `intro`, a hint that closed the goal) before those that
decremented it (a hint leaving subgoals), then by cost, then by goal count, the order kept otherwise —, each followed by
the search on the goals it leaves and the rest (`lgls @ rest`), the next alternative on that continuation's failure
(`explore_many`); a refusal at its position raises when the search reaches it. -/
partial def eautoExplore (depth : Nat) (goals : List MVarId) : TacticM Unit := do
  let goals ← goals.filterM fun g => return !(← g.isAssigned)
  match goals with
  | [] => return
  | g :: rest =>
    if depth == 0 then liNoMatch m!"eauto: the depth is exhausted"
    let alts ← eautoAlternatives g
    let base ← saveState
    let mut results : Array (EautoAlt × List MVarId × Tactic.SavedState) := #[]
    for a in alts do
      if a.refuse.isSome then results := results.push (a, [g], base); continue
      -- boundary: Coq's `filter_tactics` keeps the alternatives that apply; a level-0 failure drops one, the other
      -- classes escape
      match ← tryCatch (do let gs ← a.run; return some (gs, ← saveState)) (fun e => do
          if liUncatchable e then throw e
          unless liFailLevel e == 0 do throw (liFailDecr e)
          return (none : Option (List MVarId × Tactic.SavedState))) with
      | some (gs, st) => results := results.push (a, gs, st)
      | none => pure ()
      base.restore
    let key (r : EautoAlt × List MVarId × Tactic.SavedState) : Nat × Int × Nat :=
      ((if r.1.cost < 0 || r.2.1.isEmpty then 0 else 1), r.1.cost, r.2.1.length)
    let lt (x y : EautoAlt × List MVarId × Tactic.SavedState) : Bool :=
      let (a, b, c) := key x; let (d, e, f) := key y
      a < d || (a == d && (b < e || (b == e && c < f)))
    for (a, gs, st) in results.insertionSort lt do
      if let some msg := a.refuse then liUnsupported msg
      st.restore
      let depth' := if a.cost < 0 || gs.isEmpty then depth else depth - 1
      -- boundary: `explore_many`, the next alternative on the continuation's level-0 failure; the other classes escape
      match ← tryCatch (do eautoExplore depth' (gs ++ rest); return true) (fun e => do
          if liUncatchable e then throw e
          unless liFailLevel e == 0 do throw (liFailDecr e)
          return false) with
      | true => return
      | false => base.restore
    g.withContext do liNoMatch (← addMessageContextFull m!"eauto: no alternative succeeds on{indentExpr (← instantiateMVars (← g.getType))}")

/-- Coq's `eauto` (`eauto.ml`, depth 5, the `core` database with evars) on the main goal: `eautoExplore` follows its search order;
the goal closed with every goal of the search — the dependent evars included — or a level-0 failure. -/
def eautoTactic : TacticM Unit := focus do
  let g ← getMainGoal
  eautoExplore 5 [g]
  setGoals []

/-- stdpp `tactics.v:879–931`: `Tactic Notation "naive_solver" tactic(tac)` — `unfold iff, not in *` (as
`refined_solver`'s step: `Iff` rewritten by `iff_iff_implies_and_implies`, `Not` unfolded); the `∀ _, _ ∧ _` hypotheses'
`setoid_rewrite forall_and_distr`/`revert` (matched, refused: no generated goal has one); then `iter (fun n' => go n')
(seq 1 6)` — `go 1 || go 2 || … || go 6`. `go n`: `repeat match goal with` over the arms in upstream's order —
`fast_done`; `|- ∀ _, _ => intro`; `H : False => destruct H` (the bare `destruct` counterpart); `H : is_Some None` (refused); `H : _ ∧ _ =>
destruct_clear H` (refused); `H : ∃ _, _ => destruct_clear H as [??]` (the `destruct` counterpart); `H : ?P → ?Q, H2 : ?P =>
specialize (H H2)` (the `specialize` counterpart); `|- _ => progress simplify_eq/=` (`repeat (progress csimpl in * || simplify_eq)`: the
`simpl` counterpart everywhere, the port's `simplify_eq`); `|- _ ∧ _ => split`; `H : _ ∨ _ => destruct_clear H` (refused);
`|- _ => no_new_unsolved_evars (tac)` — the `Is_true` arms absent (the port's `bool` coercion is `= true`); then on
each goal left the backtracking `match goal`: `|- ∃ x, _ => no_new_unsolved_evars ltac:(eexists; go n)`; `|- _ ∨ _`
(refused); `_ => lazymatch n with S n' => match goal with H : _ → _ |- _ => … end end` (an implication hypothesis
present and `n > 0`: refused; none, or `n = 0`: upstream's level-0 failure). -/
partial def naiveSolverTactic (tac : TacticM Unit) : TacticM Unit := focus do
  liTacticCall `unfold do
    let mut thms : SimpTheorems := {}
    thms ← thms.addConst ``iff_iff_implies_and_implies
    liSimpAll thms
    liUnfoldInAllCore #[``Not]
  liRepeat <| withMainContext do
    let decls ← liHypDecls
    let arms ← decls.reverse.filterMapM fun d => do
      let ty ← instantiateMVars d.type
      let hit := ty.find? fun e => e.isForall && !e.isArrow && e.bindingBody!.consumeMData.isAppOfArity ``And 2
      unless hit.isSome do return none
      return some (liUnsupported m!"naive_solver: the `setoid_rewrite forall_and_distr in {d.userName}; revert {d.userName}` preprocessing is not realised (no generated goal exercises it)")
    liMatch arms "naive_solver"
  liOrElse (go 1) (liOrElse (go 2) (liOrElse (go 3) (liOrElse (go 4) (liOrElse (go 5) (go 6)))))
where
  typeOf (d : LocalDecl) : TacticM Expr := do return (← instantiateMVars d.type).consumeMData
  refused (what : String) : TacticM Unit :=
    liUnsupported m!"naive_solver: the arm `{what}` is matched but not realised (no generated goal exercises it)"
  /-- The `repeat match goal` arms (lines 886–912), the hypotheses most recent first. -/
  goArms : TacticM (Array (TacticM Unit)) := withMainContext do
    let t := (← instantiateMVars (← getMainTarget)).consumeMData
    let recent := (← liHypDecls).reverse
    let mut arms : Array (TacticM Unit) := #[]
    -- |- _ => fast_done
    arms := arms.push fast_done
    -- |- ∀ _, _ => intro
    if t.isForall then
      let n := if t.bindingName!.isAnonymous || t.bindingName!.hasMacroScopes then `H else t.bindingName!
      arms := arms.push (discard <| liIntroFresh n)
    -- H : False |- _ => destruct H   — the bare `destruct` counterpart, Coq's `destruct H` on `H : False` closing the
    -- goal by elimination (the libxml2 targets reach it once the specialise arm below has fired: `specialize (H16 H14)`
    -- leaves `H16 : False`, `destruct H16` closes, `tac` never reached), the hypotheses most recent first as upstream's `match goal` takes them
    for d in recent do
      if (← typeOf d).isConstOf ``False then arms := arms.push (discard <| liDestruct d.fvarId .none)
    -- H : is_Some None |- _ => destruct H as [? [=]]  (the port's `is_Some none`; an `is_Some x` with another `x`
    -- matches nothing, as upstream's pattern)
    for d in recent do
      let ty ← typeOf d
      if ty.getAppFn.constName?.any (fun n => liLastComponent n == "is_Some" || liLastComponent n == "isSome")
          && ty.getAppNumArgs ≥ 1 && (ty.getAppArgs.back!).consumeMData.isAppOf ``Option.none then
        arms := arms.push (refused "H : is_Some None |- _ => destruct H as [? [=]]")
    -- H : _ ∧ _ |- _ => destruct_clear H
    for d in recent do
      if (← typeOf d).isAppOfArity ``And 2 then arms := arms.push (refused "H : _ ∧ _ |- _ => destruct_clear H")
    -- H : ∃ _, _ |- _ => destruct_clear H as [??]
    for d in recent do
      if (← typeOf d).isAppOfArity ``Exists 2 then arms := arms.push (discard <| liDestruct d.fvarId .pair)
    -- H : ?P → ?Q, H2 : ?P |- _ => specialize (H H2)   — the libxml2 targets need this arm.
    -- Upstream's `match goal` on the libxml2 shape: `H` the most recent
    -- non-dependent product (a `∀ x, …` whose body mentions `x` is no `?P → ?Q`), `H2` the most recent other
    -- hypothesis whose type is `?P` up to conversion — Ltac1 checks a metavariable one hypothesis pattern bound against
    -- the next hypothesis pattern's by `is_conv`, so `H2 : f 0 = 1` matches `?P := id (f 0) = 1`; `is_conv` at
    -- `TransparentState.full`, through `Global Opaque`, so here `isDefEq` at `.all` — through
    -- `@[irreducible]`, the port's spelling of `Global Opaque` — with no hole assignable (`withNewMCtxDepth`), as Coq's
    -- conversion assigns none — and `specialize (H H2)`: the port's `specialize` counterpart under the same transparency
    -- (its premise pre-check is the same conversion; Coq's `specialize` types `H H2` through the opaque constant),
    -- `H : Q` under its name (re-created at the end of the context where Coq's replacing cut keeps its place);
    -- `H` used by another hypothesis fails the cut at level 0 and the match moves on, as the counterpart's
    -- `liClearRestrict`/`liHost .clear` do.
    for d in recent do
      let ty ← typeOf d
      unless ty.isArrow do continue
      for d2 in recent do
        if d2.fvarId == d.fvarId then continue
        unless ← withNewMCtxDepth (withTransparency .all (isDefEq (← typeOf d2) ty.bindingDomain!)) do continue
        arms := arms.push (discard <| withTransparency .all (liSpecialize d.fvarId d2.toExpr))
    -- |- _ => progress simplify_eq/=   (simplify_eq/= := repeat (progress csimpl in * || simplify_eq))
    arms := arms.push (liProgress (liRepeat (liOrElse liSimplAll simplify_eq)))
    -- |- _ ∧ _ => split
    if t.isAppOfArity ``And 2 then arms := arms.push liSplit
    -- H : _ ∨ _ |- _ => destruct_clear H
    for d in recent do
      if (← typeOf d).isAppOfArity ``Or 2 then arms := arms.push (refused "H : _ ∨ _ |- _ => destruct_clear H")
    -- |- _ => no_new_unsolved_evars (tac)
    arms := arms.push (no_new_unsolved_evars tac)
    return arms
  go (n : Nat) : TacticM Unit := do
    liRepeat <| withMainContext do liMatch (← goArms) "naive_solver"
    liAllGoals (goTail n)
  /-- The backtracking `match goal` on one goal (lines 914–931). -/
  goTail (n : Nat) : TacticM Unit := focus <| withMainContext do
    let t := (← instantiateMVars (← getMainTarget)).consumeMData
    let mut arms : Array (TacticM Unit) := #[]
    if t.isAppOfArity ``Exists 2 then arms := arms.push (no_new_unsolved_evars (do liEexists; go n))
    if t.isAppOfArity ``Or 2 then arms := arms.push (refused "|- _ ∨ _ => first [left; go n | right; go n]")
    arms := arms.push (do
      -- lazymatch n with S n' => match goal with H : _ → _ |- _ => is_non_dependent H; no_new_unsolved_evars
      -- ltac:(first [eapply H | opose proof* H]; clear H; go n') end end — `n = 0` and no implication hypothesis are
      -- upstream's level-0 failures (`lazymatch`/`match goal` with no matching clause)
      unless n > 0 do liNoMatch m!"naive_solver: No matching clauses for lazymatch (n = 0)."
      -- stdpp's `H : _ → _` is a product with a wildcard body: the dependent `∀ x, …` hypotheses match too;
      -- the `specialize` arm's `?P → ?Q` above is right to take non-dependent arrows alone
      let impls ← (← liHypDecls).filterM fun d => do return (← typeOf d).isForall
      if impls.isEmpty then liNoMatch m!"naive_solver: No matching clauses for match (no implication hypothesis)."
      refused "H : _ → _ |- _ => is_non_dependent H; no_new_unsolved_evars ltac:(first [eapply H | opose proof* H]; clear H; go n')")
    liMatch arms "naive_solver"

end RefinedC.Tactics
