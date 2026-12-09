import RefinedC.Lithium
import RefinedC.Tactics.HostPrims
import RefinedC.Tactics.NatNormal
import RefinedC.Tactics.Reduction

/-!
# The constructor family: Coq's `split`, `constructor`/`constructor n` (`left`, `right`) and `eexists`
with the reductions they share — `liReduceToQuantifiedInd` (Coq's `reduce_to_quantified_ind`), `liStrictIntEq?` and
`liDecidedIntComparison` (the strict-comparison rule; `discriminate`'s and `reflexivity`'s counterparts
read them too), `liApplyNoEvars` (Coq's `apply` without evars) — registered into `li_split_ref`, `li_constructor_ref`
and `li_eexists_ref`, which the port's `liSplit`, `liConstructor`/`liConstructorNth` and `liEexists` read under the
counterpart wrapper.
-/

namespace RefinedC.Tactics
open Lean Elab Meta Tactic RefinedC.Lithium

/-- A new goal of Coq's `apply` as `Clenv.mk_refgoals` builds it (`clenv.ml:782`): its statement β-ι-normalised
(`nf_betaiota`) — the device the case family has for `apply_type`'s (`liBetaIota`), on the target alone (the
hypotheses are the goal's own). Without it `split` on `SimplBoth (1 = 1) True` leaves `bif
true then (1 = 1 ↔ True) else …` where Coq's `split`, `constructor 1`, `apply`, `simple apply`, `refine` and
`econstructor` all leave `1 = 1 ↔ True` (a reduction, not display: with `safe := b` a variable the `if b` stays). -/
def liBetaIotaTarget (g : MVarId) : MetaM MVarId := g.withContext do
  liChangeTarget g (← liBetaIota (← instantiateMVars (← g.getType)))

/-- Coq's `apply c` on a goal, without evars: `c`'s premises become goals, and a premise's metavariable left
undetermined by the unification with the goal while another premise's type mentions it is refused (Coq's `Unable to
find an instance for the variable`; Lean's `apply` would make it a witness goal: Coq's
`split` cannot close `∃ y, x = y`); each new goal's statement β-ι-normalised as `mk_refgoals` leaves it
(`liBetaIotaTarget`). -/
def liApplyNoEvars (g : MVarId) (c : Expr) : MetaM (List MVarId) := do
  let gs ← liHost .apply (g.apply c)
  for m in gs do
    for m' in gs do
      if m != m' && ((← instantiateMVars (← m'.getType)).findMVar? (· == m)).isSome then
        liNoMatch m!"apply: unable to find an instance for the variable {mkMVar m}"
  gs.mapM liBetaIotaTarget

/-- A closed comparison on `Int` — `≤`, `<`, `≥`, `>`, `≠`, both sides without variable or metavariable — decided by
its `Decidable` instance's evaluation (`whnf` to `isTrue h`): `some h` when it holds, `none` when it does not hold or
the goal is no such comparison. The host's step for what Coq computes on `Z.compare` (`Z.le a b` is `(a ?= b) <> Gt`,
`Z.lt a b` is `(a ?= b) = Lt`): `discriminate`'s counterpart and the constructor tactics' strict-comparison rule use it.
Not on `Nat`, whose `le` is an inductive in upstream too. -/
def liDecidedIntComparison (t : Expr) : MetaM (Option Expr) := do
  let t := t.consumeMData
  let closed (e : Expr) : Bool := !e.hasFVar && !e.hasMVar && !e.hasLooseBVars
  -- the sides: `Ne α a b`, `R α inst a b` otherwise
  let sides? : Option (Expr × Expr × Expr) :=
    if t.isAppOfArity ``Ne 3 then some (t.getArg! 0, t.getArg! 1, t.getArg! 2)
    else if [``LE.le, ``LT.lt, ``GE.ge, ``GT.gt].any (t.isAppOfArity · 4) then some (t.getArg! 0, t.getArg! 2, t.getArg! 3)
    else none
  let some (α, a, b) := sides? | return none
  unless α.isConstOf ``Int && closed a && closed b do return none
  let inst ← synthInstance (← mkAppM ``Decidable #[t])
  -- the instance's verdict by evaluation (`liDecideEval`: since Lean 4.35.0 `Decidable` is a structure, no `isTrue` to read)
  let some (true, h) ← liDecideEval t inst | return none
  return some h

/-- Coq's `Z.lt a b` is `(a ?= b) = Lt` (and `a > b` is `b < a`): an equality, an inductive with one constructor, so
`constructor`, `split`, `eexists` and `left` close it when `Z.compare` computes to `Lt` — `eq_refl` — and fail
otherwise (the comparison open, or computing to another constructor); `Z.le`/`Z.ge` are negations none of them
takes (probed under the switch: `split` closes `(1 < 2)%Z`, fails on `(3 < 2)%Z`, on `a < b` and on `(1 ≤ 2)%Z`). The
host's `a < b`/`a > b` on `Int` — `Int.lt`, `Int.NonNeg (b - (a + 1))` after reduction — treated as that equality
before the reduction: `some h`, the goal's
proof, when it decides true; an error when it does not; `none` for any other goal. -/
def liStrictIntEq? (what : String) (t : Expr) : MetaM (Option Expr) := do
  let t := t.consumeMData
  unless (t.isAppOfArity ``LT.lt 4 || t.isAppOfArity ``GT.gt 4) && (t.getArg! 0).isConstOf ``Int do return none
  match ← liDecidedIntComparison t with
  | some h => return some h
  | none => liNoMatch m!"{what}: {t} is upstream's `(_ ?= _) = Lt`, an equality `eq_refl` does not close here"

/-- Coq's `Tacred.reduce_to_quantified_ind`, the reduction `constructor`, `split`, `eexists`, `left` and `right` apply
to the goal before looking for its inductive (`Tactics.constructor_tac`): `whd_all` at the head and under the products
it finds (the quantified inductive `∀ xs, I args`), the products then introduced (`intros`) before the constructor is
applied. Here: the target `whnf`ed (default transparency) and replaced, a product introduced under a fresh name and
the body reduced again, to the inductive's declaration with the goal to apply to
(`done`'s `split` on `(ty_of_rty (int i32)).ty_has_op_type (UntypedOp ly) MCNone`, whose head reduces to
`∀ x, …` over `is_int_ot`'s `ly = it_layout i32`; probed under the switch: Coq's `split` and `constructor` succeed on
it, `intros` and `reflexivity` do not). -/
partial def liReduceToQuantifiedInd (what : String) (g : MVarId) : MetaM (MVarId × InductiveVal) := g.withContext do
  let t ← whnf (← instantiateMVars (← g.getType))
  let g ← liChangeTarget g t
  if t.isForall then
    let (_, g') ← g.intro1P
    liReduceToQuantifiedInd what g'
  else
    let some (.inductInfo info) := t.getAppFn.constName?.bind (← getEnv).find?
      | liNoMatch m!"{what}: not an inductive goal"
    -- the host's `Int.le a b` is `Int.NonNeg (b - a)`, an inductive with one constructor, where upstream's `Z.le`
    -- is a negation (`(a ?= b) <> Gt`) that `constructor`, `split` and `eexists` cannot take (`splitting_fast_done`
    -- would close `1 ∈ i32` through it where upstream's cannot, so
    -- `normalize_and_simpl_impl` would introduce the premise without upstream's `SimplAndImpl` search; upstream's
    -- `done` closes such a bound by `discriminate`, `liDiscriminate`'s counterpart of it)
    -- (a strict comparison, Coq's `(a ?= b) = Lt`, is taken before the reduction by `liStrictIntEq?`)
    if info.name == ``Int.NonNeg then
      liNoMatch m!"{what}: `Int.NonNeg` is the host's spelling of `Z.le`, a negation in upstream, not an inductive"
    return (g, info)

/-- Coq's `constructor` and `constructor n` (`tactics.ml:2359`, `constructor_tac`; the port's `liConstructor` and
`liConstructorNth` under the extension point's two arguments — the expected constructor count, `left`/`right`'s
`some 2`, and the index): with no index the goal's inductive found after reduction (`liReduceToQuantifiedInd`), its
constructors tried in order, each by `apply` without evars (`liApplyNoEvars`); with an index the `n`-th constructor
applied without evars. The expected count is checked first, as Coq's `check_number_of_constructors` does
("Not an inductive goal with k constructors": `left` fails on `True` and on the strict comparison `(1 < 2)%Z`, an
equality with one constructor). -/
def constructorTactic (count? : Option Nat) (n? : Option Nat) : TacticM Unit := withMainContext do
  let what : String := match count?, n? with | some 2, some 1 => "left" | some 2, some 2 => "right" | _, _ => "constructor"
  let checkCount (nconstr : Nat) : TacticM Unit := do
    if let some k := count? then
      unless k == nconstr do liNoMatch m!"{what}: not an inductive goal with {k} constructors"
  match n? with
  | none =>
    if let some h ← liStrictIntEq? "constructor" (← getMainTarget) then
      checkCount 1
      (← getMainGoal).assign h; replaceMainGoal []; return
    let (g, info) ← liReduceToQuantifiedInd "constructor" (← getMainGoal)
    checkCount info.ctors.length
    liFirst (info.ctors.toArray.map fun c => do
      replaceMainGoal (← liApplyNoEvars g (← mkConstWithFreshMVarLevels c)))
  | some n =>
    if let some h ← liStrictIntEq? what (← getMainTarget) then
      checkCount 1
      unless n == 1 do liNoMatch m!"{what}: not an inductive goal with {n} constructors"
      (← getMainGoal).assign h; replaceMainGoal []; return
    let (g, info) ← liReduceToQuantifiedInd what (← getMainGoal)
    checkCount info.ctors.length
    let some c := info.ctors[n - 1]? | liNoMatch m!"{what}: not an inductive goal with {n} constructors"
    replaceMainGoal (← liApplyNoEvars g (← mkConstWithFreshMVarLevels c))

/-- Coq's `split`: `constructor 1` on a goal whose head, after reduction, is an inductive with exactly one constructor
(`Not an inductive goal with 1 constructor.` otherwise), the constructor applied without evars
(an existential whose witness the goal does not determine is refused,
as Coq's `split` refuses it); the reduction through the products. -/
def splitTactic : TacticM Unit := withMainContext do
  if let some h ← liStrictIntEq? "split" (← getMainTarget) then (← getMainGoal).assign h; replaceMainGoal []; return
  let (g, info) ← liReduceToQuantifiedInd "split" (← getMainGoal)
  unless info.ctors.length == 1 do liNoMatch m!"split: not an inductive goal with 1 constructor ({info.ctors.length})"
  replaceMainGoal (← liApplyNoEvars g (← mkConstWithFreshMVarLevels info.ctors[0]!))

/-- Coq's `eexists`: `split` with evars — the one constructor of the goal's inductive (found after reduction) applied
with the arguments the goal does not determine left as metavariables a later unification may assign (an
existential's witness: stdpp's `core` hint `eexists; fast_done` on `is_Some _`, `solvers.lean`). The
witness is an evar off the goal list (`newGoals := .nonDependentOnly`), as Coq's `eexists` leaves it:
`MVarId.apply`'s default would append it as a goal, so `refined_solver`'s `∃` clause would run `go` on
it and `fast_done`'s `eassumption` assign the first hypothesis of its type, where Coq's `no_new_unsolved_evars`
(`solve [unshelve tac]`) finds the witness unassigned and the clause fails. The goals left are β-ι-normalised as
`liApplyNoEvars`'s (`mk_refgoals`); the witness evar's type is not a goal's statement. -/
def eexistsTactic : TacticM Unit := withMainContext do
  if let some h ← liStrictIntEq? "eexists" (← getMainTarget) then (← getMainGoal).assign h; replaceMainGoal []; return
  let (g, info) ← liReduceToQuantifiedInd "eexists" (← getMainGoal)
  unless info.ctors.length == 1 do liNoMatch m!"eexists: not an inductive goal with 1 constructor ({info.ctors.length})"
  let gs ← liHost .apply (g.apply (← mkConstWithFreshMVarLevels info.ctors[0]!) { newGoals := .all })
  -- Coq's goal list (`clenv_dependent`): a hole is a goal unless it occurs in another
  -- hole's type, the types read after the unification's assignments — `?h : ?p ?w` with `?p := fun _ => True` mentions
  -- no `?w`, so `eexists` on `∃ n : nat, True` leaves two goals, `nat` then `True`, and on `∃ n, P n` one; the host's
  -- `nonDependentOnly` reads the types as declared and shelves the witness in both
  let gs ← gs.filterM fun m => gs.allM fun o => do
    if o == m then return true
    return !((← instantiateMVars (← o.getType)).findMVar? (· == m)).isSome
  replaceMainGoal (← gs.mapM fun g => liftMetaM (liBetaIotaTarget g))

/-! ## The intro family (`introTactic` is the port's `liIntro`'s body under the extension point's two arguments — the name, and the
form: forced, the user-level `intro`, which head-reduces the conclusion to find its binder (the host's `MVarId.intro`);
unforced, `trivial`'s `Tactics.intro`, which takes a syntactic product only, every caller today passing the forced form
(`trivial`'s arm checks the product itself first) —, `introsTactic` the port's `liIntrosCore` returning the binders
introduced). -/

/-- Coq's `intro [H]` (`tactics.ml:1132`): the binder introduced under the name given (the binder's own when none),
after head-reduction of the conclusion in the forced form (`liHost .intro`'s `MVarId.intro`), on a syntactic product
only in the unforced form ("No product even after head-reduction", class 1, otherwise). -/
def introTactic (n? : Option Name) (forced : Bool) : TacticM FVarId := do
  let g ← getMainGoal
  unless forced do
    unless (← instantiateMVars (← g.getType)).isForall do liNoMatch m!"intro: No product even after head-reduction"
  let (fv, g) ← liHost .intro (match n? with | some n => g.intro n | none => g.intro1)
  replaceMainGoal [g]
  return fv

/-- Coq's `intros`: every leading binder introduced (each through `liIntro`, the port's front: a reducible product
only — `whnfR` —, so `a ≠ b` stays), the binders returned. -/
partial def introsTactic : TacticM (Array FVarId) := do
  let g ← getMainGoal
  if ← g.withContext do return (← whnfR (← instantiateMVars (← g.getType))).isForall then
    let fv ← liIntroFresh `H
    return #[fv] ++ (← introsTactic)
  else return #[]

/-! ## `injection`, `subst`, `specialize` and the bare `clear`, registered into `li_injection_ref`, `li_subst_ref`,
`li_specialize_ref`, `li_clear_all_ref`; the port's `liInjection`, `liSubst`, `liSpecialize`, `liClearAll` read them. -/

/-- The host's `omega` as a proof device for a `Nat` equation the pass finds (`liDiscriminateAlong`'s kin): the
proposition proved on a fresh goal under the current context; a failure is an implementation error (class 3), the
criterion having decided. -/
def liProveByOmega (ty : Expr) : TacticM Expr := do
  let m ← mkFreshExprSyntheticOpaqueMVar ty
  -- boundary: the host's `omega` on the device's own goal; its failure is class 3 (the criterion decided), the
  -- interrupt and runtime exceptions re-thrown
  let gs ← tryCatchThe Exception (Tactic.run m.mvarId! (evalTactic (← `(tactic| omega)))) fun e => do
    if e.isInterrupt || e.isRuntime then throw e
    liImplError m!"the device could not prove {ty} by `omega`: {e.toMessageData}"
  unless gs.isEmpty do liImplError m!"the device left goals proving {ty}"
  instantiateMVars m

/-- The `Nat` pass's view of an equation's two sides (the injection rule): `S x = S y` as `whnfNat` sees them —
Coq's `whd_all` descending `S`-towers — or not. -/
def liNatSuccPair? (a b : Expr) : MetaM (Option (Expr × Expr)) := do
  let δ ← NatNormal.delta
  let a' ← natNormal a; let b' ← natNormal b
  let ha ← NatNormal.bounded a' (NatNormal.whnfNat δ a'); let hb ← NatNormal.bounded b' (NatNormal.whnfNat δ b')
  match ha, hb with
  | .succ x, .succ y => return some (← natNormal x, ← natNormal y)
  | _, _ => return none

/-- The leaf `x = y` from a `Nat` equation `e : S x = S y` (the pass's view), proved by the device and asserted under
`e`'s name, `e` cleared (the injection rule): the new hypothesis and the goal. -/
def liNatLeaf (g : MVarId) (e : FVarId) : TacticM (FVarId × MVarId) := g.withContext do
  let ty ← instantiateMVars (← e.getType)
  let some (_, a, b) := ty.consumeMData.eq? | liImplError m!"injection: the Nat equation vanished"
  let some (x, y) ← liNatSuccPair? a b | liImplError m!"injection: the pass's successor vanished"
  let ty' ← mkEq x y
  let pf ← liProveByOmega ty'
  let (e', g') ← (← g.assert (← e.getUserName) ty' pf).intro1P
  pure (e', ← g'.tryClear e)

/-- Coq's `injection H`'s descent (`equality.ml`'s `find_positions` and `inject_at_positions`; the host's `Meta.injection`
on `h` after the root pre-check, `injectionAfterPre`), then on each derived equality, in derivation order: one between
proofs is dropped (Coq's `keep_proofs` false); one whose two sides are convertible is dropped (`find_positions`
returns no position for a convertible pair, `equality.ml:813`: `(n, 1) = (n, 2)` yields `0 =
1` alone); a `Nat` equality whose sides the pass sees as `S x = S y` is descended to `x = y` as Coq's `whd_all` descends
`S`-towers (`(n, 1) = (m, 2)` gives the leaf `0 = 1`), the new hypothesis proved
by the device and the old cleared; one whose two sides are the same constructor is descended (the innermost differing
subterms); a leaf has its two sides through the `simpl` counterpart (`inject_at_positions`' `simplify_args`: `(n, 2 + 3)
= (m, k)` leaves `5 = k`). -/
partial def liInjectionRec (g : MVarId) (h : FVarId) : TacticM (MVarId × Array FVarId) := do
  match ← tacticHost .injectionAfterPre (Meta.injection g h) with
  | .solved => liImplError m!"injection: the host closed the goal past the root pre-check"
  | .subgoal g eqs _ =>
    let mut g := g
    let mut out := #[]
    for e in eqs do
      let (g', eqs') ← liInjectionLeaf g e
      g := g'; out := out ++ eqs'
    return (g, out)
where
  /-- One derived equation: dropped, descended (through the pass or the constructors) or kept as a leaf. -/
  liInjectionLeaf (g : MVarId) (e : FVarId) : TacticM (MVarId × Array FVarId) := do
    let kind ← g.withContext do
      let ty ← instantiateMVars (← e.getType)
      let some (α, a, b) := ty.consumeMData.eq? | return (0 : Nat)
      if ← Meta.isProp α then return 3
      if ← withDefault (withNewMCtxDepth (isDefEq a b)) then return 3
      if (← whnfD α).isConstOf ``Nat then
        return if (← liNatSuccPair? a b).isSome then 2 else 0
      let some ca ← matchConstructorApp? (← whnfD a) | return 0
      let some cb ← matchConstructorApp? (← whnfD b) | return 0
      return if ca.name == cb.name then 1 else 0
    match kind with
    | 1 => liInjectionRec g e
    | 2 =>
      let (e', g') ← liNatLeaf g e
      liInjectionLeaf g' e'
    | 3 => return (← g.tryClear e, #[])
    | _ =>
      -- the leaf: its two sides through the `simpl` counterpart (Coq's `simplify_args`), in place
      let g' ← g.withContext do
        let ty ← instantiateMVars (← e.getType)
        let some (α, a, b) := ty.consumeMData.eq? | return g
        let a' ← liSimplExpr a; let b' ← liSimplExpr b
        if a' == a && b' == b then return g
        g.replaceLocalDeclDefEq e (mkApp3 (mkConst ``Eq [← getLevel α]) α a' b')
      return (g', #[e])

/-- Coq's `injection H`: the root pre-check first (`injEqThen`, `equality.ml:1281–1300`) — the sides through the `Nat` pass: on a `Nat` root the pass's `whnfNat` view decides (no `whnfD` after the pass, which would turn the host's stuck `n + 1` into `succ (n + 0)`), `S x = S y`
handled like a leaf — the leaf through the device and the descent from it (`1 + n = S m` yields `n = m`, as Coq's),
anything else "Nothing to inject." (`n + 1 = S m` fails class 1, as Coq's); on another root both sides `whnfD`'d (Coq's
`whd_all`): different constructors or no constructor pair "Nothing to inject." (class 1; Rocq 9.1's `NothingToInject`,
`equality.ml:1278`) — then the descent (`liInjectionRec`); no equation left is Coq's "No information can be deduced from
this equality and the injectivity of constructors …" (class 1, `:1295`); the equations reverted into the goal as
premises in Coq's order — the last-derived first, each reverted in turn
(`(x, 1) = (y, 2)` gives `0 = 1 → x = y → …`) — the goal set; the goal and the equations as derived returned. -/
def injectionTactic (h : FVarId) : TacticM (MVarId × Array FVarId) := do
  let natRoot ← (← getMainGoal).withContext do
    let ty ← whnfD (← instantiateMVars (← h.getType))
    let some (α, a, b) := ty.eq? | liNoMatch m!"injection: Nothing to inject. ({ty} is not an equality)"
    if (← whnfD α).isConstOf ``Nat then
      unless (← liNatSuccPair? a b).isSome do liNoMatch m!"injection: Nothing to inject. (no constructor pair in the pass's view: {a} = {b})"
      return true
    let a ← whnfD a; let b ← whnfD b
    match ← constructorApp? a, ← constructorApp? b with
    | some (ca, _), some (cb, _) =>
      unless ca.name == cb.name do liNoMatch m!"injection: Nothing to inject. (a discriminable root: {a} = {b})"
    | _, _ => liNoMatch m!"injection: Nothing to inject. (no constructor pair: {a} = {b})"
    return false
  let (g, eqs) ←
    if natRoot then do
      let (e', g') ← liNatLeaf (← getMainGoal) h
      liInjectionRec.liInjectionLeaf g' e'
    else liInjectionRec (← getMainGoal) h
  if eqs.isEmpty then
    liNoMatch m!"injection: No information can be deduced from this equality and the injectivity of constructors. This may be because the terms are convertible, or due to pattern matching restrictions in the sort Prop."
  let g ← eqs.foldlM (fun g e => do pure (← g.revert #[e]).2) g
  replaceMainGoal [g]
  return (g, eqs)

/-- Coq's `subst`: the host's `subst_vars` (never failing with nothing to substitute, as Coq's). -/
def substTactic : TacticM Unit := do evalTactic (← `(tactic| subst_vars))

/-- Coq's bare `clear` (probed under the switch's `coqc`: every hypothesis the goal does not mention is cleared, the
goal's and their dependencies kept): the hypotheses absent from the goal cleared, most recent first, each where
nothing left depends on it (`tryClear`). -/
def clearAllTactic : TacticM Unit := do
  let g ← getMainGoal
  let g ← g.withContext do
    let t ← instantiateMVars (← g.getType)
    let decls := (← getLCtx).foldl (fun acc d => if d.isImplementationDetail then acc else acc.push d.fvarId) #[]
    decls.reverse.foldlM (init := g) fun g fv => do
      if t.hasAnyFVar (· == fv) then pure g else g.tryClear fv
  replaceMainGoal [g]

/-- The evar occurrences of a term as Coq's `check_and_clear_in_constr` visits them (`evarutil.ml:515`): every
application of an unassigned metavariable with its arguments — Coq's instance — the node before its children, a bare
metavariable with none; the term instantiated first. -/
partial def liMVarOccurrences (e : Expr) : MetaM (Array (MVarId × Array Expr)) := do
  let e ← instantiateMVars e
  let mut out : Array (MVarId × Array Expr) := #[]
  let rec go (e : Expr) (acc : Array (MVarId × Array Expr)) : Array (MVarId × Array Expr) :=
    -- Concrete source-code DAGs can be large but contain no occurrences to
    -- restrict. Skip only those subtrees; preserve the order and multiplicity
    -- of every metavariable occurrence and its actual argument instance.
    if !e.hasMVar then acc else
    match e with
    | .app .. =>
      let f := e.getAppFn
      if f.isMVar then
        e.getAppArgs.foldl (fun acc a => go a acc) (acc.push (f.mvarId!, e.getAppArgs))
      else go f (e.getAppArgs.foldl (fun acc a => go a acc) acc)
    | .mvar m => acc.push (m, #[])
    | .lam _ d b _ | .forallE _ d b _ => go b (go d acc)
    | .letE _ t v b _ => go b (go v (go t acc))
    | .mdata _ b => go b acc
    | .proj _ _ b => go b acc
    | _ => acc
  out := go e out
  return out

/-- Coq's `check_and_clear_in_constr` (`evarutil.ml:490–569`) on a term, for the hypotheses `ids` being cleared: every
undefined evar occurring in it is read with its instance (`liMVarOccurrences`) and restricted where an entry of its
context must go — an entry of `ids` itself (the identity instance, `:533`), an entry whose instance argument mentions
one of `ids` (`collect_vars a`, `:534–536`: here a binder of the metavariable's type applied to such an argument, the
shape the host's `elimMVarDeps` makes whenever a goal holding a natural metavariable is reverted), and, transitively, every later entry whose declaration mentions a dropped one (`check_vars`, `:537–546`: a
later context entry or a later binder's domain); an evar whose type mentions a dropped entry is the level-0 failure
`EvarTypingBreak` (`:559`, "cannot remove H: it is used in the type of ?e"), its type otherwise cleared recursively
with the dropped set (`:559`); the evar then defined as a fresh one of its kind and name over the restricted context
and the kept binders (`restrict_evar`, `:567`): `?m := fun xs => ?m' xs_kept`. Returned: the pairs (old, new), for the
goal list to follow (Coq's `advance`; the port's shelf follows by `liAdvance`). A metavariable with a delayed
assignment — the host's hole under a binder, no counterpart in Coq, which restricts the hole there — carrying a dropped entry is refused as unsupported capability (class 2): restricting it would detach its
pending assignment; `liUnfoldLetEverywhere` would manufacture the shape on the target, and its
caller `li_unfold_lets_containing` has no caller in upstream or the port. -/
partial def liClearInMVars (ids : Array FVarId) (e : Expr) : MetaM (Array (MVarId × MVarId)) := do
  let mut out : Array (MVarId × MVarId) := #[]
  -- the occurrences re-read after a restriction (an occurrence of a restricted evar instantiates to the new one, whose
  -- own instance is then checked), bounded
  for _ in [0:8] do
    let mut progress := false
    for (m, args) in ← liMVarOccurrences e do
      if ← m.isAssigned then continue
      let d ← m.getDecl
      -- the context entries to drop: `ids` in the context, then transitively the later entries mentioning a dropped one
      let mut droppedCtx : Array FVarId := #[]
      for decl in d.lctx do
        if ids.contains decl.fvarId then droppedCtx := droppedCtx.push decl.fvarId
        else if !droppedCtx.isEmpty then
          let ty ← instantiateMVars decl.type
          let inValue ← match decl.value? with
            | some v => pure ((← instantiateMVars v).hasAnyFVar (droppedCtx.contains ·))
            | none => pure false
          if ty.hasAnyFVar (droppedCtx.contains ·) || inValue then droppedCtx := droppedCtx.push decl.fvarId
      let ty ← instantiateMVars d.type
      -- the binders applied (the instance's non-identity entries): under the evar's own context
      let r ← withLCtx d.lctx d.localInstances do
        forallBoundedTelescope ty (some args.size) fun xs body => do
          let mut droppedX : Array FVarId := #[]
          for i in [0:xs.size] do
            let x := xs[i]!
            let dom ← instantiateMVars (← inferType x)
            let argMentions := i < args.size && args[i]!.hasAnyFVar (ids.contains ·)
            let domMentions := dom.hasAnyFVar fun f => droppedCtx.contains f || droppedX.contains f
            if argMentions || domMentions then droppedX := droppedX.push x.fvarId!
          if droppedCtx.isEmpty && droppedX.isEmpty then return none
          let dropped := droppedCtx ++ droppedX
          if (← getDelayedMVarAssignment? m).isSome then
            -- class 2 (`liUnsupported`'s raise, which is `TacticM`'s; this runs in `MetaM`)
            throw (Exception.error .missing (.tagged liUnsupportedTag (← addMessageContext
              m!"unsupported capability: clear: the metavariable {mkMVar m} carrying {mkFVar dropped[0]!} has a delayed assignment (the host's hole under a binder), which a restriction would detach")))
          let body ← instantiateMVars body
          if let some fv := dropped.find? (fun fv => body.containsFVar fv) then
            liNoMatch m!"clear: cannot remove {mkFVar fv}: it is used in the type of {mkMVar m}"
          let inner ← liClearInMVars dropped body
          let body ← instantiateMVars body
          let keep := xs.filter fun x => !droppedX.contains x.fvarId!
          let ty' ← mkForallFVars keep body
          let lctx' := droppedCtx.foldl (fun l fv => l.erase fv) d.lctx
          let insts' := d.localInstances.filter fun i => !droppedCtx.contains i.fvar.fvarId!
          -- the scope arguments the host counts on the evar (`elimMVarDeps`'s), less the binders dropped among them
          let scope := d.numScopeArgs - (xs.toList.take d.numScopeArgs).countP (fun x => droppedX.contains x.fvarId!)
          let m' ← mkFreshExprMVarAt lctx' insts' ty' d.kind d.userName scope
          m.assign (← mkLambdaFVars xs (mkAppN m' keep))
          return some (inner, (m, m'.mvarId!))
      if let some (inner, pair) := r then
        out := out ++ inner |>.push pair
        progress := true
    unless progress do break
  return out

/-- Coq's `clear_hyps_in_evi` on the goal for `H` (`evarutil.ml:600`, `:573–590`): the restriction over the instantiated
conclusion and every other hypothesis's type and value (`liClearInMVars`), the goal list following a restricted entry
(Coq's `advance`, `:610`; the port's shelf by `liAdvance`); an unknown hypothesis Coq's "No such hypothesis" (level 0).
The step the `clear` counterpart and the replacing sites share (`specialize`'s `clear_for_replacing`). -/
def liClearRestrict (g : MVarId) (h : FVarId) : TacticM Unit := do
  let pairs ← g.withContext do
    let some decl := (← getLCtx).find? h | liNoMatch m!"clear: No such hypothesis: {mkFVar h}"
    let mut terms : Array Expr := #[← g.getType]
    for d in ← getLCtx do
      if d.fvarId == decl.fvarId || d.isImplementationDetail then continue
      terms := terms.push d.type
      if let some v := d.value? then terms := terms.push v
    let mut pairs : Array (MVarId × MVarId) := #[]
    for t in terms do
      pairs := pairs ++ (← liClearInMVars #[h] t)
    pure pairs
  unless pairs.isEmpty do
    setGoals ((← getGoals).map fun g => (pairs.find? (·.1 == g)).map (·.2) |>.getD g)

/-- Coq's `clear H` (`tactics.ml:349–370` `clear_gen` → `evarutil.ml:600` `clear_hyps_in_evi`): `H` erased from
the goal's context — the conclusion and every other hypothesis must not mention it (`OccurHypInSimpleClause`, level 0:
"H is used in the conclusion" / "… in hypothesis X"), and the undefined evars they hold whose contexts or instances
carry `H` are restricted (`liClearRestrict`). The host's `MVarId.clear` refuses the restriction case outright —
`exprDependsOn` reads an unassigned metavariable whose context holds `H` as a may-dependency
(`MetavarContext.lean:707–712`) — so the counterpart restricts first and runs the host's `clear` after, under `liHost .clear`
for the syntactic cases (class 1, as Coq's `error_clear_dependency`). The witness: `use_permute`'s `LET_GOAL`
at `liShow`'s `li_unfold_lets_in_context`, whose target held a pending `Inhabited Int` hole created under `LET_GOAL`
(probed under the switch: `clear H` restricts the evar, `H cannot be used`, and fails
at level 0 when the evar's type mentions `H`). -/
def clearTactic (h : FVarId) : TacticM Unit := do
  let g ← getMainGoal
  liClearRestrict g h
  replaceMainGoal [← liHost .clear (g.clear h)]

/-- Coq's `specialize (H t)`: `H` replaced in place by `H t` — `assert` + `intro1P` (the new `H` last),
then the old `H` cleared as Coq's replacing cut clears it (`internal_cut replace`, `tactics.ml:546–566`, through
`clear_hyps2_in_evi` and `clear_for_replacing`, `:371`): the restriction of `clear H`'s counterpart (`liClearRestrict`) and
the host's `clear` under `liHost .clear` — class 1 where it fails, Coq's `error_replacing_dependency` at level 0. Not
a `tryClear`, which would keep the old hypothesis silently when a witness
carries it in its context: fail-open. The new hypothesis returned (`refined_solver`'s two sites). -/
def specializeTactic (h : FVarId) (t : Expr) : TacticM FVarId := do
  let g ← getMainGoal
  let d ← h.getDecl
  let ty := (← instantiateMVars d.type).consumeMData
  -- the premise pre-check: `t`'s type converts to `H`'s premise,
  -- else Coq's ill-typed application (level 0, class 1); past it the host's `assert` has no ordinary failure
  unless ty.isForall do liNoMatch m!"specialize: {d.userName} is not a product"
  let fits ← g.withContext do isDefEq (← inferType t) ty.bindingDomain!
  unless fits do liNoMatch m!"specialize: the argument {t} does not have the premise's type {ty.bindingDomain!}"
  let (h', g) ← tacticHost .specializeAfterPre do (← g.assert d.userName (ty.bindingBody!.instantiate1 t) (mkApp d.toExpr t)).intro1P
  liClearRestrict g h
  replaceMainGoal [← liHost .clear (g.clear h)]
  return h'

/-- Coq's `f_equal` (`plugins/cc/cctac.ml:552`): on a goal `f v₁ … vₙ = f v'₁ … v'ₙ` — one head, one arity — the
subgoals `vᵢ = v'ᵢ`, in argument order, each closed when `eq_refl` applies (Coq's `cut (vᵢ = v'ᵢ)` then `try apply
eq_refl`; here the host's `congrN 1` without its own closers, then `rfl` on each subgoal: the host's `congrPre` would
also close a subgoal by `assumption`, which upstream's per-argument step never does), the main goal closed by the
congruence (upstream's `try congruence` over the cuts, which always closes a one-head goal); a goal that is no
equality or whose sides are no applications is left as it is (upstream's `tclUNIT`, lines 571 and 573); two
different heads, where upstream leaves the cut subgoals and the residual main goal with the cuts as hypotheses, are
unsupported capability (class 2): the shape is transcribed by no use. The first use: `prepare_loc_eq`'s
`val_of_loc _ = val_of_loc _` arm (`typing/automation/loc_eq.v:33`). -/
def fEqualTactic : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData
  let some (_, lhs, rhs) := t.eq? | return  -- `tclUNIT ()`: not an equality
  let lhs := lhs.consumeMData; let rhs := rhs.consumeMData
  unless lhs.isApp && rhs.isApp do return  -- `tclUNIT ()`: not applications
  let gs ← g.congrN 1 (closePre := false) (closePost := false)
  if gs == [g] then
    liUnsupported m!"f_equal: the sides {lhs} and {rhs} have different heads or arities; upstream's cut-and-residual shape there is not transcribed"
  let mut left := #[]
  for h in gs do
    -- `try apply eq_refl` on each cut, at the default transparency: the host's `refl` failing to apply is the one ordinary
    -- failure absorbed (Coq's `try`, level 0); classes 2 and 3 and the runtime's propagate (a catch-all
    -- would absorb them)
    match ← tryCatch (do liHost .rfl h.refl; pure true) (fun e => if liUncatchable e then throw e else pure false) with
    | true => pure ()
    | false => left := left.push h
  replaceMainGoal left.toList

end RefinedC.Tactics
