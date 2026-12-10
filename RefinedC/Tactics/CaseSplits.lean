import RefinedC.Lithium
import RefinedC.Tactics.HostPrims
import RefinedC.Tactics.Reduction
import RefinedC.Tactics.Rewriting

/-!
# The case family: Coq's `case` on the
goal (`caseGoalTactic`), `case_eq x` (`caseEqTactic`), `destruct H as pat` (`destructTactic`, the pattern the
inventory's four), `destruct x eqn:H` (`destructEqnTactic`, `case_match`'s step), `destruct t as pat` on a term
(`destructTermTactic`) and stdpp's `destruct_decide`
(`destructDecideTactic`, `case_bool_decide`'s and `case_decide`'s step), registered into their refs, which the port's
`liCaseGoal`, `liCaseEq`, `liDestruct`, `liDestructEqn`, `liDestructTerm` and `liDestructDecide` read. Each counterpart sets the goals it
leaves (the records see them) and returns them. The case-split occurrence search (`caseSplitFindTactic`, `li_case_split_find_ref`) is here
too.
-/

namespace RefinedC.Tactics
open Lean Elab Meta Tactic RefinedC.Lithium

/-- The free variables of a goal's context, taken before a step so that `liBetaIotaGoal` finds the hypotheses the step
re-created. -/
def liCtxFVars (g : MVarId) : MetaM (Std.HashSet FVarId) := g.withContext do
  return (← getLCtx).foldl (fun s d => s.insert d.fvarId) {}

/-- The hypotheses of a goal's context in order (no implementation details), taken before a step for `liPlaceAt`. -/
def liCtxDecls (g : MVarId) : MetaM (Array LocalDecl) := g.withContext do
  return (← getLCtx).foldl (fun acc d => if d.isImplementationDetail then acc else acc.push d) #[]

/-- Coq's placement of the hypotheses a case split creates (probed under the switch's
stdpp): `destruct x` puts the constructor's fields at the destructed variable's or hypothesis's place and
re-introduces the dependents, normalised, in their places; `destruct t eqn:H` and `destruct (decide P)` (a term) put the
new hypotheses — the fields and the equation, or `H` — before the first hypothesis mentioning the term and move that one
and every later hypothesis after them, in their order (with no such hypothesis, at the end). The host's `cases` and
`by_cases` put the fields, the re-introduced dependents and `H` at the end. Here: `suffix` — the context before the step
from the anchor on (the declarations after the destructed hypothesis; or from the first one mentioning the term), in
order — is reverted in that order (a surviving hypothesis by its free variable, one the step re-created by its name
among the declarations the step added, in order: the host re-introduces the dependents and `replaceLocalDecl` the
rewritten ones in their order) and re-introduced under its names, so that the new hypotheses, left at the end by the
host, stand at the anchor's place. `case_bool_decide` is not placed (Coq's `destruct (bool_decide_reflect P)` leaves
`H` last, as the host's `by_cases` does). A suffix hypothesis neither surviving nor re-created is class 3 (no step of
the family clears one). -/
def liPlaceAt (before suffix : Array LocalDecl) (g : MVarId) : MetaM MVarId := g.withContext do
  if suffix.isEmpty then return g
  let lctx ← getLCtx
  let beforeSet := before.foldl (fun s d => s.insert d.fvarId) ({} : Std.HashSet FVarId)
  let added := lctx.foldl (init := #[]) fun acc d =>
    if beforeSet.contains d.fvarId || d.isImplementationDetail then acc else acc.push d
  let mut used : Std.HashSet FVarId := {}
  let mut toRevert : Array FVarId := #[]
  for d in suffix do
    if lctx.contains d.fvarId then toRevert := toRevert.push d.fvarId
    else
      let some d' := added.find? (fun d' => d'.userName == d.userName && !used.contains d'.fvarId)
        | liImplError m!"the case split's placement: the hypothesis {d.userName} is neither in the context nor re-created by the step"
      used := used.insert d'.fvarId
      toRevert := toRevert.push d'.fvarId
  let (fvs, g) ← g.revert toRevert (preserveOrder := true)
  let (_, g) ← g.introNP fvs.size
  return g


/-- A goal β-ι-normalised as Coq's `apply_type` normalises the goal `destruct` rebuilds: its target and the hypotheses the
step re-created — those absent from `before`: the constructor's fields, the dependents reverted and re-introduced, the
occurrences rewritten, the case hypothesis — each in place (`replaceLocalDeclDefEq`). A hypothesis the step left alone
keeps its form, as Coq's does (`destruct o` and `case_decide` leave `(if true then 1 else 0) ≤ a`
standing in a hypothesis that does not mention the destructed term). -/
def liBetaIotaGoalOn (hs : Array FVarId) (g : MVarId) : MetaM MVarId := g.withContext do
  -- `keepMData` on the goal: the host's metadata survives the goal's normalisation — the proof mode's hypothesis
  -- annotations are `mdata` nodes, which Coq's `nf_betaiota` after `case` has no counterpart for (its `envs_entails Δ G`
  -- keeps its `Envs` as it is); without it the environment of a proof-mode goal degrades to a bare `iprop(…)`,
  -- `let_bind_envs` finds no `Envs` and `liWand`'s intro arms fail at level 0 — a `prepare_parameters` over a
  -- pair-typed parameter under a persistent premise (`examples/tagged_ptr.c`'s `tag`, `untag`, `untag2`: `r : loc × Int`
  -- with a function-pointer premise). The re-created
  -- hypotheses are normalised as before (the host's `cases` annotates their binders, which upstream's `case_eq`
  -- never shows: `RefinedCTest/Tactics/Structural.lean`'s `n = 0`)
  let mut g ← liChangeTarget g (← liBetaIota (← instantiateMVars (← g.getType)) (keepMData := true))
  for h in hs do
    let ty ← instantiateMVars (← h.getType)
    let ty' ← liBetaIota ty
    if ty' != ty then g ← g.replaceLocalDeclDefEq h ty'
  return g

/-- `liBetaIotaGoalOn` over the hypotheses absent from `before` — the host's `cases` re-creates the fields and the
dependents of the destructed variable, nothing else. -/
def liBetaIotaGoal (before : Std.HashSet FVarId) (g : MVarId) : MetaM MVarId := g.withContext do
  let hs := (← getLCtx).foldl (init := #[]) fun acc d =>
    if before.contains d.fvarId || d.isImplementationDetail || d.isLet then acc else acc.push d.fvarId
  liBetaIotaGoalOn hs g

/-- The hypotheses mentioning `e` (the term `destruct` abstracts in every hypothesis as in the goal — Coq's
`allHypsAndConcl` — and so reverts, re-creates and normalises; a hypothesis without an occurrence keeps its form). -/
def liHypsMentioning (g : MVarId) (e : Expr) : MetaM (Array LocalDecl) := g.withContext do
  let e ← instantiateMVars e
  (← getLCtx).foldlM (init := #[]) fun acc d => do
    if d.isImplementationDetail || d.isLet then return acc
    if ((← instantiateMVars d.type).find? (· == e)).isSome then return acc.push d else return acc

/-- The suffix of `liPlaceAt` for a term the step abstracts (`destruct t eqn:H`, `destruct (decide P)`): the context
from the first hypothesis mentioning the term. -/
def liSuffixFromMention (g : MVarId) (before : Array LocalDecl) (e : Expr) : MetaM (Array LocalDecl) := do
  let some first := (← liHypsMentioning g e)[0]? | return #[]
  let some i := before.findIdx? (·.fvarId == first.fvarId) | return #[]
  return before.extract i before.size

/-- Upstream's constructor order on the dictionary's counterpart inductives whose Lean order differs:
`bool` is `true, false` (Lean's `Bool`: `false, true`), `option` is `Some, None` (Lean's `Option`:
`none, some`); every other inductive the port states keeps the order the host declares (`List`, `Nat`, `Prod`, `Sum`,
`And`, `Or`, `Exists`, `PUnit`, the typing's own — transcribed in upstream's order; `Decidable` is split by
`by_cases`, `P` first, as Coq's `left`). -/
def liUpstreamCtorOrder : Name → Option (List Name)
  | ``Bool => some [``Bool.true, ``Bool.false]
  | ``Option => some [``Option.some, ``Option.none]
  | _ => none

/-- The branches of a `cases` in upstream's constructor order (stable: a branch without a constructor name keeps its
place). -/
def liUpstreamOrder (subgoals : Array CasesSubgoal) : Array CasesSubgoal := Id.run do
  let some first := subgoals.findSome? (·.ctorName) | return subgoals
  let some order := liUpstreamCtorOrder first.getPrefix | return subgoals
  let rank (sg : CasesSubgoal) : Nat := match sg.ctorName with
    | some c => (order.findIdx? (· == c)).getD order.length
    | none => order.length
  return subgoals.qsort fun a b => rank a < rank b

/-- The pre-check of `case`/`case_eq`/`destruct`'s binder: its type
`whnfD`'d — an inductive application proceeds (a failure of the host's `cases` past it is class 3, `casesAfterPre`);
a product (a function-typed binder) is refused with the shape named — Coq's `case` applies the term to fresh goals
and destructs the result, which no site of the fragment reaches (class 2); anything else is Coq's
"Not an inductive product" (class 1). -/
def liCasesPre (what : String) (ty : Expr) : TacticM Unit := do
  let ty ← whnfD ty
  if ty.isForall then
    liUnsupported m!"{what}: a function-typed binder ({ty}) — Coq's `case` applies the term to fresh goals and destructs the result; refused"
  let some (.inductInfo _) := ty.getAppFn.constName?.bind (← getEnv).find?
    | liNoMatch m!"{what}: Not an inductive product ({ty})"

/-- Coq's `case` on a goal `∀ x : I, …` or `A → B` with `I`/`A` an inductive (`∃`, `∧`, a product, `unit`): the binder
destructed and its fields left universally quantified (Coq's `case` introduces nothing: `∀ p : A × B, G p` becomes
`∀ (a : A) (b : B), G (a, b)`), so the fields Lean's `cases` introduced are reverted. -/
def caseGoalTactic : TacticM (List MVarId) := do
  let fv ← liIntro `_c
  (← getMainGoal).withContext do liCasesPre "case" (← fv.getType)
  let before ← liCtxFVars (← getMainGoal)
  let subgoals ← tacticHost .casesAfterPre ((← getMainGoal).cases fv)
  let gs ← (liUpstreamOrder subgoals).toList.mapM fun sg => do
    let fields := sg.fields.filterMap fun e => if e.isFVar then some e.fvarId! else none
    let (_, g) ← sg.mvarId.revert fields (preserveOrder := true)
    liBetaIotaGoal before g
  replaceMainGoal gs
  return gs


/-- Coq's `case_eq x` (probed: `case_eq b` leaves `b = true → G` and `b = false → G`): the occurrences of `x` in the
goal generalised to a variable with the equation `x = x'`, the variable destructed, and in each branch the
constructor's fields and the equation left universally quantified — `∀ args, x = C args → G[C args]` — as `case_eq`
introduces nothing. -/
def caseEqTactic (x : Expr) : TacticM (List MVarId) := do
  let g ← getMainGoal
  let (fvs, g) ← g.generalize #[{ expr := x, xName? := some `_x, hName? := some `_H }]
  let #[xv, h] := fvs | throwError "case_eq: generalize did not produce the variable and its equation"
  g.withContext do liCasesPre "case_eq" (← xv.getType)
  let before ← liCtxFVars g
  let subgoals ← tacticHost .casesAfterPre (g.cases xv)
  let gs ← (liUpstreamOrder subgoals).toList.mapM fun sg => do
    let fields := sg.fields.filterMap fun e => if e.isFVar then some e.fvarId! else none
    let h' := (sg.subst.get h).fvarId!
    let (_, g) ← sg.mvarId.revert (fields.push h') (preserveOrder := true)
    liBetaIotaGoal before g
  replaceMainGoal gs
  return gs


/-- Coq's `destruct H as pat` on a hypothesis (`refined_solver`'s `destruct H as [H1 H2]`, `[x Hx]`, `[H1|H1]`
and `destruct H` on `H : False`, `done`'s `destruct_clear H as [? [=]]`): the branches by the host's `cases`, each with
its introduced fields; `destruct H` without a pattern on `H : False` closes the goal by elimination (the port's text,
`False.elim`). -/
def destructTactic (h : FVarId) (pat : LiIntroPat) : TacticM (List (MVarId × Array FVarId)) := do
  match pat with
  | .none =>
    (← getMainGoal).assign (← mkAppOptM ``False.elim #[some (← getMainTarget), some (mkFVar h)]); replaceMainGoal []
    return []
  | .pair | .disj | .someEq =>
    (← getMainGoal).withContext do liCasesPre "destruct" (← h.getType)
    let before ← liCtxFVars (← getMainGoal)
    let decls ← liCtxDecls (← getMainGoal)
    -- the fields at the hypothesis's place, the later hypotheses (the dependents re-created) after them
    let suffix := match decls.findIdx? (·.fvarId == h) with
      | some i => decls.extract (i + 1) decls.size
      | none => #[]
    let subgoals ← tacticHost .casesAfterPre ((← getMainGoal).cases h)
    let bs ← (liUpstreamOrder subgoals).toList.mapM fun sg => do
      let g ← liPlaceAt decls suffix (← liBetaIotaGoal before sg.mvarId)
      pure (g, sg.fields.filterMap fun e => if e.isFVar then some e.fvarId! else none)
    replaceMainGoal (bs.map (·.1))
    return bs

/-- Coq's `destruct x eqn:H` (`case_match`'s step): `x` generalised to a variable with the equation
`H : x = x'` in the goal and in every hypothesis mentioning it (Coq's `allHypsAndConcl`:
`destruct o eqn:Hd` turns `H : match o with … end = 0` into `H : z = 0` beside `Hd : o = Some z`, the variable and
the term case alike), the variable destructed by the host's `cases` — which reverts and re-introduces the dependents,
the generalised hypotheses and the equation among them —, the branches in upstream's order, each
β-ι-normalised, with their equation. -/
def destructEqnTactic (x : Expr) : TacticM (List (MVarId × FVarId)) := do
  -- the term is one of the goal's context: a bound variable in it is the caller's error (class 3, named;
  -- otherwise the host's `inferType` throws "unexpected bound variable #0" here)
  if x.hasLooseBVars then
    liImplError m!"destruct … eqn:H on a term with a bound variable ({x.dbgToString}): not a term of the goal's context"
  -- a constructor-headed scrutinee — Coq's `destruct` generalises and destructs it
  -- (`match Some 1 with …` gives the branches `n = 1`, `0 = 1`) — is refused with the shape named, class 2,
  -- never skipped silently
  let env ← getEnv
  if x.consumeMData.getAppFn.constName?.any (fun c => (env.find? c).any (·.isCtor)) then
    liUnsupported m!"destruct … eqn:H on a constructor-headed scrutinee ({x}) — Coq generalises and destructs it; refused"
  liCasesPre "destruct" (← inferType x)
  let hName := (← getLCtx).getUnusedName `H
  let g ← getMainGoal
  let hyps := (← liHypsMentioning g x).map (·.fvarId)
  let before ← liCtxFVars g
  -- the fields and the equation before the first hypothesis mentioning the term, that one and every later one
  -- after them
  let decls ← liCtxDecls g
  let suffix ← liSuffixFromMention g decls x
  let (_, fvs, g) ← g.generalizeHyp #[{ expr := x, xName? := some `_x, hName? := some hName }] hyps
  let #[xv, h] := fvs | throwError "destruct … eqn:H: generalize did not produce the variable and its equation"
  let subgoals ← tacticHost .casesAfterPre (g.cases xv)
  let bs ← (liUpstreamOrder subgoals).toList.mapM fun sg => do
    let g ← liPlaceAt decls suffix (← liBetaIotaGoal before sg.mvarId)
    pure (g, (sg.subst.get h).fvarId!)
  replaceMainGoal (bs.map (·.1))
  return bs

/-- Coq's `destruct t as pat` on a term that is not a variable (`generalizeHyp` then `liDestruct` alone would put the fields and the
mentioning hypotheses after a non-mentioning one Coq leaves in place): `Tactics.destruct` abstracts the term — every
occurrence, as `pattern` does — in the goal and in every hypothesis mentioning it (`allHypsAndConcl`,
`liHypsMentioning`: a let-bound hypothesis skipped where Coq abstracts in its body, a recorded departure), reverts and re-introduces those behind the fresh variable, then destructs it: the host's `generalizeHyp` over the
goal and the mentioning hypotheses (the port's `generalize` host row: `result is not type correct` the ordinary
failure, class 1, as Coq's `destruct t` fails to abstract at level 0), the variable's `cases` under the pattern as
`destructTactic`'s (the bare pattern on `False` closing the goal by elimination), the branches in upstream's order,
β-ι-normalised, and placed as `destructEqnTactic`'s: the fields before the first
hypothesis mentioning the term, that one and every later one after them (`liSuffixFromMention`/`liPlaceAt`; Coq's
`f, n, n0, l, H1, K, H2` for `H1 : length (f n) = 1`, `K : n = n`, `H2 : f n <> nil`). -/
def destructTermTactic (e : Expr) (pat : LiIntroPat) : TacticM (List (MVarId × Array FVarId)) := do
  let g ← getMainGoal
  let e ← instantiateMVars e
  unless pat matches .none do g.withContext do liCasesPre "destruct" (← inferType e)
  let hyps := (← liHypsMentioning g e).map (·.fvarId)
  let before ← liCtxFVars g
  -- the fields before the first hypothesis mentioning the term, that one and every later one after them
  let decls ← liCtxDecls g
  let suffix ← liSuffixFromMention g decls e
  let (_, fvs, g) ← liHost .generalize (g.generalizeHyp #[{ expr := e }] hyps)
  let #[xv] := fvs | liImplError m!"destruct on a term: generalize did not produce the variable"
  replaceMainGoal [g]
  match pat with
  | .none =>
    g.withContext do g.assign (← mkAppOptM ``False.elim #[some (← g.getType), some (mkFVar xv)])
    replaceMainGoal []
    return []
  | .pair | .disj | .someEq =>
    let subgoals ← tacticHost .casesAfterPre (g.cases xv)
    let bs ← (liUpstreamOrder subgoals).toList.mapM fun sg => do
      let g ← liPlaceAt decls suffix (← liBetaIotaGoal before sg.mvarId)
      pure (g, sg.fields.filterMap fun e => if e.isFVar then some e.fvarId! else none)
    replaceMainGoal (bs.map (·.1))
    return bs

/-- The normalisation after `destruct_decide`'s rewrite: the dependents (the hypotheses that mentioned the decided term,
re-created by the rewrite under new free variables, found by their names) and the case hypothesis — Coq's rebuilt
goal's premises — in place; a hypothesis `replaceLocalDecl` re-introduced behind them without an occurrence keeps its
form, as Coq's does (`case_decide` leaves `H1 : (if true then 1 else 0) ≤ a` standing). -/
def liBetaIotaDecide (deps : Array Name) (hName : Name) : TacticM (List MVarId × FVarId) := do
  -- the rewrite's `replaceLocalDecl` re-introduces every hypothesis behind the rewritten one, the case hypothesis
  -- among them, under new free variables: all found by name
  let gs ← (← getUnsolvedGoals).mapM fun g => g.withContext do
    let lctx ← getLCtx
    liBetaIotaGoalOn ((deps.push hName).filterMap fun n => (lctx.findFromUserName? n).map (·.fvarId)) g
  let some g := gs.head? | liImplError m!"destruct_decide: the rewrite left no goal"
  let h ← g.withContext do pure (← getLocalDeclFromUserName hName).fvarId
  return (gs, h)

/-- The case hypothesis `H` of the first goal left, by its name (after `liPlaceAt`, which re-introduces the suffix under
new free variables). -/
def liDecideH (gs : List MVarId) (hName : Name) : TacticM FVarId := do
  let some g := gs.head? | liImplError m!"destruct_decide: the rewrite left no goal"
  g.withContext do pure (← getLocalDeclFromUserName hName).fvarId

/-- stdpp's `destruct_decide dec as H` (on `bool_decide P` — the port's `decide P : Bool` —, or on `decide P` — the
port's `ite`/`dite`): the host's `by_cases` and the occurrences rewritten where they are (`decide_eq_true`/
`decide_eq_false`; `ite_eq_left`/`ite_eq_right`, `dite_eq_left`/`dite_eq_right` — on `decide P` every `ite`/`dite` on the decided condition and
instance, Coq's every occurrence of `decide P`), the two branches with their `H` returned and the goals set
(the port's `case_bool_decide` body and its `caseDecideOn`; the placements by `liPlaceAt`). -/
def destructDecideTactic (e : Expr) : TacticM (MVarId × FVarId × MVarId × FVarId) := focus <| withMainContext do
  if e.isAppOfArity ``Decidable.decide 2 then
    let P := e.getArg! 0
    let inst := e.getArg! 1
    let hName := (← getLCtx).getUnusedName `H
    let deps := (← liHypsMentioning (← getMainGoal) e).map (·.userName)
    let (pos, neg) ← (← getMainGoal).byCases P hName
    setGoals [pos.mvarId]
    liTacticCall `rewrite <| liRewriteOccurrences e (mkApp3 (← mkConstWithFreshMVarLevels ``decide_eq_true) P inst (mkFVar pos.fvarId))
    let (gs, posH) ← liBetaIotaDecide deps hName
    setGoals [neg.mvarId]
    liTacticCall `rewrite <| liRewriteOccurrences e (mkApp3 (← mkConstWithFreshMVarLevels ``decide_eq_false) P inst (mkFVar neg.fvarId))
    let (negGs, negH) ← liBetaIotaDecide deps hName
    setGoals (gs ++ negGs)
    return (gs.headD pos.mvarId, posH, negGs.headD neg.mvarId, negH)
  else
    -- the argument's shape before it is read: the `decide P` node is an `ite`/`dite` on the decided condition and instance with
    -- its five arguments (`sameDecide`'s shape, the search's); any other term is no decision — Coq's `destruct dec`
    -- on a term of no inductive type, class 1 — where an unguarded `getArg!` would panic and go on
    -- (the host's `panic!` returns `default`: a fail-open path)
    unless (e.isAppOf ``ite || e.isAppOf ``dite) && e.getAppNumArgs ≥ 5 do
      liNoMatch m!"destruct_decide: Not an inductive product — the term is neither `decide P` nor an `ite`/`dite` on one (the port's spelling of Coq's `decide P` occurrence):{indentExpr e}"
    let e := mkAppN e.getAppFn (e.getAppArgs.extract 0 5)
    let P := e.getArg! 1
    let inst := e.getArg! 2
    let hName := (← getLCtx).getUnusedName `H
    -- Coq's `destruct (decide P)` abstracts every occurrence of the term `decide P`: in the port's spelling every
    -- `ite`/`dite` on the same condition and instance, whatever its branches (rewriting only the one node the search returned would leave
    -- `H : (if decide (a = 1) then 1 else 0) = 0` standing beside `H2 : if decide (a = 1) then True else False`
    -- where Coq's `case_decide` reduces both)
    let sameDecide (t : Expr) : Bool :=
      (t.isAppOf ``ite || t.isAppOf ``dite) && t.getAppNumArgs ≥ 5 && t.getArg! 1 == P && t.getArg! 2 == inst
    let mentioning (g : MVarId) : MetaM (Array LocalDecl) := g.withContext do
      (← getLCtx).foldlM (init := #[]) fun acc d => do
        if d.isImplementationDetail || d.isLet then return acc
        if ((← instantiateMVars d.type).find? sameDecide).isSome then return acc.push d else return acc
    -- the first occurrence left (its five arguments), the goal then the hypotheses
    let firstLeft (g : MVarId) : MetaM (Option Expr) := g.withContext do
      let node (t : Expr) : Expr := mkAppN t.getAppFn (t.getAppArgs.extract 0 5)
      if let some t := (← instantiateMVars (← g.getType)).find? sameDecide then return some (node t)
      for d in ← mentioning g do
        if let some t := (← instantiateMVars d.type).find? sameDecide then return some (node t)
      return none
    -- the equation at its explicit arguments, its branch arguments left to the rewrite's unification; one rewrite per
    -- distinct node, until none is left
    let rewriteAll (h : FVarId) (posSide : Bool) : TacticM Unit := do
      for _ in [0:1000] do
        let some e' ← firstLeft (← getMainGoal) | return
        let lemma := if e'.isAppOf ``dite then (if posSide then ``dite_eq_left else ``dite_eq_right)
          else (if posSide then ``ite_eq_left else ``ite_eq_right)
        -- boundary: the host's `rewrite` failing on an occurrence it cannot abstract — one under a binder, carrying the
        -- bound variable (a congruence rewrite is not realised) — is class 2
        -- here, not the class-1 failure `solve_goal`'s `repeat` would swallow where Coq splits; every other class
        -- re-thrown
        try liTacticCall `rewrite <| liRewriteOccurrences e' (mkApp3 (← mkConstWithFreshMVarLevels lemma) P inst (mkFVar h))
        catch ex =>
          unless liIsNoMatch ex do throw ex
          liUnsupported m!"destruct_decide: an occurrence of the decided condition cannot be rewritten by the host's `rewrite` (under a binder: the congruence rewrite is not implemented; Coq's `destruct (decide P)` abstracts it) —{indentExpr e'}\nrefused"
      liImplError m!"destruct_decide: the occurrences of the decided term did not run out"
    let hyps ← mentioning (← getMainGoal)
    let deps := hyps.map (·.userName)
    -- `H` before the first hypothesis mentioning the term, that one and every later one after it (Coq's
    -- `destruct (decide P)`, a term); `case_bool_decide` above keeps the host's order, Coq's
    let decls ← liCtxDecls (← getMainGoal)
    let suffix := match hyps[0]? with
      | some first => match decls.findIdx? (·.fvarId == first.fvarId) with
        | some i => decls.extract i decls.size
        | none => #[]
      | none => #[]
    let (pos, neg) ← (← getMainGoal).byCases P hName
    setGoals [pos.mvarId]
    rewriteAll pos.fvarId true
    let (gs, _) ← liBetaIotaDecide deps hName
    let gs ← gs.mapM fun g => liPlaceAt decls suffix g
    let posH ← liDecideH gs hName
    setGoals [neg.mvarId]
    rewriteAll neg.fvarId false
    let (negGs, _) ← liBetaIotaDecide deps hName
    let negGs ← negGs.mapM fun g => liPlaceAt decls suffix g
    let negH ← liDecideH negGs hName
    setGoals (gs ++ negGs)
    return (gs.headD pos.mvarId, posH, negGs.headD neg.mvarId, negH)


/-- The case-split occurrence search (stdpp `decidable.v:188, 45`, `tactics.v:200`; registered into `li_case_split_find_ref`):
Coq's `match goal with | H : context [pat] |- _ => … | |- context [pat] => … end` — the first subterm of the kind in a
hypothesis, the most recent first, else in the goal (the host's `Expr.find?` pre-order on each): the port's
`liFirstOccurrence` and `case_match`'s scrutinee selection (`solvers.lean`). The result carries
the route (`LiCaseSplitFound`): reading the route off the scrutinee's shape would split
`match (if decide (a = 1) then Some 1 else None) with …` on the condition where Coq cases on the option. `boolDecide`: `bool_decide P` (the port's `decide P : Bool`); `decide`: `decide P`
(the port's `ite`/`dite`, the spelling of `if decide P then …`) — the found node, `destruct_decide`'s argument
(`decideNode`). `anyMatch`: the first `match x with …` — a matcher application, the host's `cond` (`if b then …` on a
`bool`), `ite`/`dite` — and Coq's `?x`, the scrutinee (`scrutinee`, `destruct x eqn:H`'s, whatever its own shape):
`cond b`'s `b`; `ite (b = true)`'s `b` (the typing's spelling of Coq's `if b then …` on a `bool`, Coq's `match b`);
a matcher's first non-constructor discriminant, else its first (a constructor-headed
scrutinee is the `destruct` counterpart's recorded refusal, class 2); for `if decide P then …` on any other proposition the
`ite`/`dite` node itself as a `decideNode` — Coq's scrutinee `decide P` has no term of its own in the port's spelling,
and `liDestructDecide` takes the node. `none` when no occurrence (the front's class 1). No record of its own (the
fronts' wrappers record the primitives). -/
def caseSplitFindTactic (kind : LiCaseSplitKind) : TacticM (Option LiCaseSplitFound) := withMainContext do
  let env ← getEnv
  let first (p : Expr → Bool) : TacticM (Option Expr) := do
    for d in (← liHypDecls).reverse do
      if let some e := (← instantiateMVars d.type).find? p then return some e
    return (← instantiateMVars (← getMainTarget)).find? p
  -- Ltac's `context [ … ?x … ]` binds a pattern variable to a closed term only (`constr_matching.ml:122–124`,
  -- `build_lambda`: `Vars.closed0`, else `PatternMatchingFailure` and the search goes on): an occurrence under a binder
  -- whose pattern variables — `?x` of `match ?x`, `?P`/`?dec` of `@bool_decide ?P ?dec` and `@decide ?P ?dec` — mention
  -- the binder is passed over (`xmlBufferDump`'s `case_match` meets a `match` on a bound variable inside a
  -- hypothesis's `∀`; Coq's `case_match` skips it)
  let closed (e : Expr) : Bool := !e.hasLooseBVars
  match kind with
  | .boolDecide => return (← first fun e => e.isAppOfArity ``Decidable.decide 2 && closed e).map .decideNode
  | .decide => return (← first fun e => (e.isAppOf ``ite || e.isAppOf ``dite) && e.getAppNumArgs ≥ 5
      && closed (e.getArg! 1) && closed (e.getArg! 2)).map .decideNode
  | .anyMatch =>
    let discrsOf (e : Expr) : Option (Array Expr) := do
      let c ← e.getAppFn.constName?
      let info ← Meta.Match.Extension.getMatcherInfo? env c
      guard (e.getAppNumArgs ≥ info.numParams + 1 + info.numDiscrs)
      return e.getAppArgs.extract (info.numParams + 1) (info.numParams + 1 + info.numDiscrs)
    let isCtor (e : Expr) : Bool := e.consumeMData.getAppFn.constName?.any fun c => (env.find? c).any (·.isCtor)
    -- the first `match` in Coq's subterm order, its scrutinee a constructor or not
    let isMatch (e : Expr) : Bool :=
      ((discrsOf e).any fun ds => ds.all closed)
      || (e.isAppOf ``cond && e.getAppNumArgs ≥ 4 && closed (e.getArg! 1))
      || ((e.isAppOf ``ite || e.isAppOf ``dite) && e.getAppNumArgs ≥ 5 && closed (e.getArg! 1) && closed (e.getArg! 2))
    -- the typing's spelling of Coq's `if b then …` on a `bool` is `ite (b = true)`: Coq's `match b`, so `destruct b
    -- eqn:H`; an `ite`/`dite` on any other proposition is Coq's `match decide
    -- P with`, `destruct (decide P)` — `destruct_decide`'s split
    let boolMatch? (e : Expr) : Option Expr := do
      guard (e.isAppOf ``ite || e.isAppOf ``dite)
      let p := (e.getArg! 1).consumeMData
      guard (p.isAppOfArity ``Eq 3 && (p.getArg! 0).consumeMData.isConstOf ``Bool)
      let r := (p.getArg! 2).consumeMData
      guard (r.isConstOf ``Bool.true || r.isConstOf ``Bool.false)
      return p.getArg! 1
    let some e ← first isMatch | return none
    if let some x := boolMatch? e then return some (.scrutinee x)
    if e.isAppOf ``ite || e.isAppOf ``dite then return some (.decideNode e)
    if e.isAppOf ``cond then return some (.scrutinee (e.getArg! 1))
    let some ds := discrsOf e | return none
    return ((ds.find? (fun d => !isCtor d)).orElse (fun _ => ds[0]?)).map .scrutinee

end RefinedC.Tactics
