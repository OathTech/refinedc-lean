import RefinedC.Lithium
import RefinedC.Tactics.HostPrims

/-!
# The rewriting family: Coq's `change pat with repl` on a
term (`changePatternTactic`), `rewrite` in the four forms of `LiRewrite` (`rewriteTactic`: `rewrite ->c in *`,
`setoid_rewrite c in H`, `setoid_rewrite c` on the goal, ssreflect's `rewrite /c`) and `autorewrite with db` with the
entries' `using` tactics (`autorewriteTactic`), registered into `li_change_pattern_ref`, `li_rewrite_ref` and
`li_autorewrite_ref`, which the port's `liChangePatternTerm`, `liRewrite` and `liAutorewrite` read.
-/

namespace RefinedC.Tactics
open Lean Elab Meta Tactic RefinedC.Lithium

/-- Coq's `Constr_matching.matches` for `change pat with repl` (`tactics.ml` through `Tacred.e_contextually`): `pat`'s holes (the fresh copy's metavariables) are the pattern variables, bound per occurrence —
an unassigned hole takes the term (the host's `isDefEq` on an unassigned metavariable assigns without reducing), a
repeated hole is compared syntactically with its binding (Coq's non-linear patterns); everything else as written —
constants by name with their universes unified (the pattern's levels are its own holes), applications and binders
structurally, metadata consumed, literals and free variables by identity, no δ, no β, no instance unfolding (`g (1
+ 1)` is not an occurrence of `g 2`; `g 2` is). The one Lean-forced allowance: an instance-typed hole — a
class instance the port's spellings carry where Coq's terms do not (`@BIBase.sep (IProp ?GF) ?i …`) — is matched by
`isDefEq` at reducible transparency, so that an instance spelled through a reducible alias meets it. -/
partial def liSyntacticMatch (pat e : Expr) : MetaM Bool := do
  let pat := pat.consumeMData
  let e := e.consumeMData
  if pat.isMVar then
    let m := pat.mvarId!
    if ← m.isAssigned then
      -- a repeated hole: its binding compared syntactically (Coq's non-linear patterns); the one allowance: a
      -- repeated instance-typed hole by `isDefEq` at reducible transparency (realised here,
      -- where an unassigned hole is bound by assignment whatever its type)
      if (← isClass? (← instantiateMVars (← m.getType))).isSome then return ← withReducible (isDefEq pat e)
      return (← instantiateMVars pat).consumeMData == e
    return ← withReducible (isDefEq pat e)
  match pat, e with
  | .app f a, .app g b => do
    unless ← liSyntacticMatch f g do return false
    liSyntacticMatch a b
  | .const n ls, .const n' ls' => do
    unless n == n' && ls.length == ls'.length do return false
    for (u, v) in ls.zip ls' do
      unless ← isLevelDefEq u v do return false
    return true
  | .lam _ d b _, .lam _ d' b' _ => do
    unless ← liSyntacticMatch d d' do return false
    withLocalDeclD `x d' fun x => liSyntacticMatch (b.instantiate1 x) (b'.instantiate1 x)
  | .forallE _ d b _, .forallE _ d' b' _ => do
    unless ← liSyntacticMatch d d' do return false
    withLocalDeclD `x d' fun x => liSyntacticMatch (b.instantiate1 x) (b'.instantiate1 x)
  | .letE _ t v b _, .letE _ t' v' b' _ => do
    unless ← liSyntacticMatch t t' do return false
    unless ← liSyntacticMatch v v' do return false
    withLetDecl `x t' v' fun x => liSyntacticMatch (b.instantiate1 x) (b'.instantiate1 x)
  | .sort u, .sort v => isLevelDefEq u v
  | .lit l, .lit l' => return l == l'
  | .fvar a, .fvar b => return a == b
  | .bvar i, .bvar j => return i == j
  | .proj sn i b, .proj sn' i' b' => do
    unless sn == sn' && i == i' do return false
    liSyntacticMatch b b'
  | _, _ => return false

/-- Coq's `change pat with repl` on a term (`tactics.ml:946`; the port's `liChangePatternTerm` but for the
counterpart wrapper, which the front keeps), `pat` with pattern variables instantiated per occurrence: every subterm of
`t` matching `pat` — a candidate shares the pattern's head constant and argument count, and matches a fresh copy of the
pattern syntactically (`liSyntacticMatch`), the term's own metavariables read-only — is replaced by `repl` under the
same instantiation; the node before its children (a partial application is a subterm, as Coq's `bi_sep ?a`), a replaced
occurrence not traversed, a binder's body under a local. No occurrence is no change, as Coq's `change` (hence upstream's `progress change`). The result is
convertible with `t` where each pair is (the callers' `liChangeTarget` checks it). -/
partial def changePatternTactic (t : Expr) (mk : TermElabM (Expr × Expr)) : TacticM Expr := do
  -- the pair elaborated in a Term state of its own (its holes are the match's, never the goal's pending problems)
  let mkPair : MetaM (Expr × Expr) := mk.run' {} {}
  let (pat0, _) ← withNewMCtxDepth mkPair
  let head := pat0.getAppFn
  let arity := pat0.getAppNumArgs
  -- the node as an occurrence (Coq's `e_contextually`, `tacred.ml:1185–1230`: the node tested before its children, a
  -- match returned without traversing the replacement: `change (pf ?x) with (pg x)` on
  -- `pf (pf 1)` is `pg (pf 1)`): the replacement under the match's binding, or none
  let atNode (e : Expr) : TacticM (Option Expr) := do
    -- a candidate: the pattern's head constant (by name — the pattern's universes are its own holes) and arity
    unless e.getAppFn.constName? == head.constName? && e.getAppFn.isConst && e.getAppNumArgs == arity do return none
    -- the match: a fresh copy of the pattern, its holes assignable, the term's metavariables not
    withNewMCtxDepth do
      let (pat, repl) ← mkPair
      unless ← liSyntacticMatch pat e do return none
      -- the replacement's holes the pattern does not determine are its classes (an `Ord` of a matched key type):
      -- synthesized now that the match fixed their types
      let r ← instantiateMVars repl
      for m in ← getMVars r do
        if !(← m.isAssigned) then
          let ty ← instantiateMVars (← m.getType)
          if (← isClass? ty).isSome then m.assign (← liHost .synth (synthInstance ty))
      some <$> instantiateMVars r
  let rec go (e : Expr) : TacticM Expr := do
    if let some r ← atNode e then return r
    match e with
      | .app .. =>
        let f ← go e.appFn!
        let a ← go e.appArg!
        pure (mkApp f a)
      | .lam n d b bi =>
        let d ← go d
        withLocalDecl n bi d fun x => do
          let b ← go (b.instantiate1 x)
          mkLambdaFVars #[x] b
      | .forallE n d b bi =>
        let d ← go d
        withLocalDecl n bi d fun x => do
          let b ← go (b.instantiate1 x)
          mkForallFVars #[x] b
      | .letE n ty v b _ =>
        let ty ← go ty; let v ← go v
        withLetDecl n ty v fun x => do
          let b ← go (b.instantiate1 x)
          mkLetFVars #[x] b
      | .mdata m b => pure (.mdata m (← go b))
      | .proj s i b => pure (.proj s i (← go b))
      | e => pure e
  go t

/-- The port's `liRewriteWhere lhs heq` (`solvers.lean`): `rewrite [heq] in *` restricted to where `lhs` occurs —
the goal and each hypothesis containing it, every occurrence (the host's `MVarId.rewrite`). The `leibnizInAll` form reads
`lhs` from the lemma's type; the case family (`CaseSplits.lean`) passes the occurrence it splits on with the equation
instantiated at it (`decide_eq_true`, `ite_eq_left`, … — their left sides carry the branch holes). -/
def liRewriteOccurrences (lhs : Expr) (heq : Expr) : TacticM Unit := withMainContext do
  let mut g ← getMainGoal
  let target ← instantiateMVars (← g.getType)
  if (target.find? (· == lhs)).isSome then
    let r ← g.withContext do liHost .rewrite (g.rewrite target heq)
    g ← g.replaceTargetEq r.eNew r.eqProof
  -- Coq's `rewrite … in *` skips the hypotheses the proof depends on (`clear_for_rewrite_in_hyps`, `equality.ml:470–484`):
  -- a local equation `H : x = 3` is not rewritten in itself
  let deps := (collectFVars {} (← instantiateMVars heq)).fvarSet
  g ← liEachHyp g fun g d ty => do
    if deps.contains d.fvarId then return none
    if (ty.find? (· == lhs)).isNone then return none
    let r ← liHost .rewrite (g.rewrite ty heq)
    return some (← g.replaceLocalDecl d.fvarId r.eNew r.eqProof).mvarId
  replaceMainGoal [g]

/-- Coq's `rewrite` in the forms of `LiRewrite` (`equality.ml:434`, `rewrite.ml`), each the port's realisation:
`leibnizInAll heq` — `rewrite ->heq in *`: the goal and each hypothesis where the equation's left side occurs (read from
the lemma's type; the port's `liRewriteWhere` took it from its caller), every occurrence by the host's `MVarId.rewrite`,
a location without the left side untouched (the port's "restricted to where `lhs` occurs"); `setoidInHyp lemma h rep` —
`setoid_rewrite lemma in H` (`refined_solver`'s `forall_and_distr`): `simp only [lemma]` on the hypothesis's type, under
binders, to a fixpoint (`rep` makes no difference: one fixpoint both), the hypothesis replaced by its proof, never
closed; `unfoldSlash cs` — ssreflect's `rewrite /c₁/c₂` on the goal: the `unfold` counterpart's unfolding through the `unfold` front;
`setoidGoal lemma rep` — ssreflect's `rewrite !c`/`rewrite c` on the goal (the typing's `iEval (rewrite /introduce_typed_stmt
!fmap_insert fmap_empty)`): the host's `rewrite` repeated while it succeeds (`rep`) or once, the side goals
left to the caller. -/
def rewriteTactic : LiRewrite → TacticM Unit
  | .leibnizInAll heq => withMainContext do
    let ty ← instantiateMVars (← inferType heq)
    let some (_, lhs, _) := ty.eq?
      | liNoMatch m!"rewrite: Expected an equality or iff proof, got{indentExpr ty}"
    liRewriteOccurrences lhs heq
  | .setoidInHyp lemma h _rep => withMainContext do
    let g ← getMainGoal
    let ty ← instantiateMVars (← h.getType)
    let mut thms : SimpTheorems := {}
    -- any proof term, as Coq's `rewrite H`/`rewrite (lem args)` take one: a
    -- constant by name (its universe levels fresh), a hypothesis or a compound proof as the term it is
    thms ← match lemma with
      | .const n _ => thms.addConst n
      | .fvar h => thms.add (.fvar h) #[] lemma
      | e => thms.add (.other `setoid_rewrite) #[] e
    let ctx ← Simp.mkContext {} (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
    let (r, _) ← g.withContext do Meta.simp ty ctx
    let some (_, g) ← applySimpResultToLocalDecl g h r (mayCloseGoal := false)
      | throwError "refined_solver: the rewrite closed the goal"
    replaceMainGoal [g]
  | .unfoldSlash cs => withMainContext do
    let g ← getMainGoal
    replaceMainGoal [← liChangeTarget g (← liUnfoldExpr cs (← instantiateMVars (← g.getType)))]
  | .setoidGoal lemma rep => withMainContext do
    -- ssreflect's `rewrite !c` (`rep`) / `rewrite c` on the goal (the `iEval (rewrite …)` site): the host's
    -- `MVarId.rewrite` with the lemma's left side unified with the first closed instance, every occurrence of it
    -- abstracted (no offset constraints, as the `autorewrite` step), the side goals left to the caller as Coq's are;
    -- `!` repeats while it succeeds (bounded), the plain form rewrites once and fails class 1 with no instance
    -- any proof term: a constant with fresh universe levels at each repetition; any
    -- other term — a hypothesis, a compound proof — with its unassigned metavariables (a hole: `Nat.add_0_r _`)
    -- abstracted once and re-opened at each repetition, as Coq re-interprets the term's holes per iteration
    -- (`rewrite !(Nat.add_0_r _)` on `(a + 0) + (b + 0) = a + b` gives `a + b = a + b`)
    let abs? ← match lemma with
      | .const _ _ => pure none
      | e => do let e ← instantiateMVars e; if e.hasMVar then pure (some (← abstractMVars e)) else pure none
    let mut g ← getMainGoal
    let mut side : List MVarId := []
    let mut count := 0
    for _ in [0:1000] do
      let heq ← match lemma, abs? with
        | .const n _, _ => mkConstWithFreshMVarLevels n
        | _, some a => do let (_, _, e) ← openAbstractMVarsResult a; pure e
        | e, none => pure e
      let target ← g.withContext do instantiateMVars (← g.getType)
      let r? ← g.withContext do
        try
          let r ← liHost .rewrite (g.rewrite target heq (config := { offsetCnstrs := false }))
          pure (some r)
        -- boundary: the repetition's end — class 1 (no instance) stops ssreflect's `!` on the restored state; the
        -- plain form re-raises it; class 2 and 3 propagate
        catch ex => do
          unless liIsNoMatch ex do throw ex
          if rep && count > 0 then pure none else throw ex
      let some r := r? | break
      g ← g.replaceTargetEq r.eNew r.eqProof
      side := side ++ (← r.mvarIds.filterM fun m => return !(← m.isAssigned))
      count := count + 1
      unless rep do break
    if count ≥ 1000 then liImplError m!"setoid_rewrite {lemma}: no fixpoint after 1000 rewrites"
    replaceMainGoal (g :: side)

/-- The entry's `using` tactic on one side goal of a rewrite — Coq's `rewrite … ~tac` with `Naive` conditions
(`equality.ml:128–131`, `side_tac`: `tclTHENSFIRSTn tac [|tclUNIT ()|] sidetac`, the side goal's tactic run in the
proof's own proofview; `autorewrite.ml:384–388`): the tactic as ordinary Ltac, under the default transparency
(not `Simp`'s reducible dischargers), `can_solve` the solver hook, `fast_done` the port's, `lia` the `lia` front
(`loc_eq.v`'s three `using lia` entries); `true` when it closes the goal,
`false` when it fails (the rewrite is then abandoned); the host's abort inside the tactic is class 3 with its message.
The run is in the proof's own `Term.State` (the goal list the side goal alone and the
pending-problem discipline `Tactic.run`'s, as the port's `[instance]` elaborator runs its tactic) — never a
`Term.State` of its own: the proof's root, which the port's shelf reads from the pending tactic block
(`liProofRoot`), is invisible there, and a discharger's first shelving step (`solve_goal`'s `normalize_goal`, whose
`notypeclasses refine` leaves its `?P1` to the shelf as Coq's `refine` shelves it) would raise class 3 where Coq shelves
onto the proof's shelf (`min_array` and `fsm_probe` reach it). An entry
without `using` closes nothing: Coq's `rewrite` would leave the side condition as a goal, a position no entry of the
fragment is in, so a Lean-side hypothesis the Coq lemma lacks leaves the rule unapplied — recorded. -/
def liRewriteUsing (usingTac : Option Name) (m : MVarId) : TacticM Bool := do
  let some tacName := usingTac | return false
  let tac : TacticM Unit :=
    if tacName == `fast_done then fast_done else if tacName == `lia then liLia else can_solve_hook
  try
    let aux : TacticM (List MVarId) := do liSolve tac; getUnsolvedGoals
    let pendingMVarsSaved := (← getThe Term.State).pendingMVars
    modifyThe Term.State fun s => { s with pendingMVars := [] }
    let gs ← try
        m.withContext <| withDefault <| liAbortToImplError s!"autorewrite's `using {tacName}` discharger"
          ((aux { elaborator := .anonymous }).run' { goals := [m] })
      finally modifyThe Term.State fun s => { s with pendingMVars := pendingMVarsSaved }
    pure gs.isEmpty
  catch ex => do
    if liUncatchable ex then throw ex
    pure false

/-- One rule of the base to its fixpoint — Coq's `tclREPEAT_MAIN (tclTHENFIRST (try_rewrite h tac) tac_main)`
(`autorewrite.ml:379–389`), the rewrite `general_rewrite … AllOccurrences ~tac:(tac, Naive)`:
the host's `MVarId.rewrite` — the lemma's left side unified with the first instance found (`kabstract`: the node before
its children, the function before the argument, no subterm under a binder, the holes fixed at the first match), every
occurrence of that instance abstracted — then the entry's `using` tactic on each side goal, the whole attempt abandoned
(the state restored) when the tactic fails on one or when no instance is found; repeated while it succeeds (with
`P2` in the context the first instance `bool_decide P1` fails `fast_done` and the rule leaves `bool_decide P1 = true ∧
bool_decide P2 = true` as it is; the conjuncts swapped, `true = true ∧ bool_decide P1 = true`; nothing under a
binder). The rounds bounded (class 3 past the bound: a rule rewriting into its own instance). -/
def liAutorewriteRule (g : MVarId) (en : LiRewriteEntry) : TacticM MVarId := do
  let mut g := g
  for _ in [0:1000] do
    let s ← saveState
    let next? ← try
        g.withContext do
          let heq ← mkConstWithFreshMVarLevels en.lemma
          let target ← instantiateMVars (← g.getType)
          -- the host's failures through the host-primitive table (`liHost`: no instance and no equation are class 1);
          -- an untagged host exception is class 3 and escapes every catch
          -- no offset constraints: the host's `?n + 0 =?= t` would be solved by `?n := t` (`Nat.add` reduces on its
          -- second argument), a vacuous instance of `Nat.add_0_r` at every `Nat` term where Coq's `plus ?n 0` is stuck
          let r ← liHost .rewrite (g.rewrite target heq (config := { offsetCnstrs := false }))
          let g' ← g.replaceTargetEq r.eNew r.eqProof
          for m in r.mvarIds do
            unless ← m.isAssigned do
              unless ← liRewriteUsing en.usingTac m do
                liNoMatch m!"autorewrite: the `using` tactic leaves the side goal{indentExpr (← m.getType)}"
          pure (some g')
      -- boundary: the rule's own end — class 1 alone (no instance; a side goal the `using` tactic leaves) ends the
      -- repetition on the restored state, Coq's `tclREPEAT_MAIN` stopping at the failing `rewrite`; class 2 and 3 propagate
      catch ex => do
        unless liIsNoMatch ex do throw ex
        s.restore
        pure none
    match next? with
    | some g' => g := g'
    | none => return g
  liImplError m!"autorewrite with {en.lemma}: no fixpoint after 1000 rewrites"

/-- `autorewrite with db` (`autorewrite.ml:366–396`), as upstream's control flow: for each entry
of the set in upstream's order — `find_rewrites` (`:339–342`) sorts the base's rules by their registration index
descending, so the most recently declared rule comes first and `Hint Rewrite A B` runs `B` before `A`; `one_base`'s
`tclMAP_rev` (`:362`) then applies them in that list order — read from the port's `hint_rewrite` table
(`liRewriteEntries`) and reversed, each rule `rewrite`n to its fixpoint with the entry's own `using` tactic on its
side goals (`liAutorewriteRule`: not `Meta.simp` with the one theorem, which rewrites every
instance independently and under binders, where Coq's `rewrite` takes the first closed instance and fails the rule when
the tactic fails on it); the rules repeated while a round progresses (`tclREPEAT_MAIN (tclPROGRESS …)`), the rounds
bounded (class 3 past the bound). Coq's `rewrite` normalises the new goal by `nf_betaiota` (`(fun x => x) (n + 0)`
rewrites to `n`) — the host's `MVarId.rewrite` β-reduces the motive's instance likewise. -/
def autorewriteTactic (db : Name) : TacticM Unit := withMainContext do
  let entries := liRewriteEntries (← getEnv) db
  if entries.isEmpty then
    throwError "autorewrite: the `{db}` set has no entry (`hint_rewrite … : {db}`)"
  let mut g ← getMainGoal
  for _ in [0:1000] do
    let before := g
    for en in entries.reverse do
      g ← liAutorewriteRule g en
    if g == before then
      replaceMainGoal [g]
      return
  liImplError m!"autorewrite with {db}: no fixpoint after 1000 rounds"

end RefinedC.Tactics
