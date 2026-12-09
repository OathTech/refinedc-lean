import RefinedC.Lithium
import RefinedC.Typing.TypeRelations
import RefinedC.Tactics.HostPrims
import RefinedC.Tactics.NatNormal
import RefinedC.Tactics.Structural

/-!
# The closing counterparts (`fast_done`, `reflexivity`,
`symmetry`, `assumption`/`eassumption`, `discriminate`, `contradiction`, `trivial`, `done`)

The realisations of Coq's primitives the ported Ltac calls, with their
`liHost` wrappers, constructors and the port's table; registered into the port's extension points by
`Register.lean`. A composite primitive's arms go through the port's ref-reading definitions (`liEassumption`,
`liSymmetry`, `liReflexivity`), so that each arm is its own record and its own extension point, as upstream's
`fast_done` is composed of its own primitives.

stdpp is a dependency, not ported: each arm of its tactic gets the host's procedure, the control flow transcribed, the
arms on their ledger rows (`RefinedC/Lithium/CORRESPONDENCE.md`, the `primitive` rows `fast_done`, `reflexivity`, …).
The arms: `eassumption` ↦ `assumption` (Lean's unifies with the goal's metavariables as `eassumption` does);
`symmetry` ↦ `symm`; `apply not_symmetry` ↦ `apply Ne.symm` (the shim: stdpp's lemma is over any `Symmetric`
relation, the host's over `≠`, the negated relation of the fragment); `reflexivity` ↦ `reflexivityTactic`; `trivial` ↦
`trivialTactic`.
-/

namespace RefinedC.Tactics
open Lean Elab Meta Tactic RefinedC.Lithium

/-- The rows of `reflexivity` realised by their own lemma (no `@[refl]` lemma, no `Std.Refl` instance in the host): `≡` on
types, `RefinedC.Typing.TypeEquiv` (`type_equiv_refl`; upstream's `Equivalence_Reflexive` on `type_equiv`'s
`Equivalence`), keyed by the relation's head constant. -/
def reflexiveLemmas : List (Name × Name) := [(``RefinedC.Typing.TypeEquiv, ``RefinedC.Typing.type_equiv_refl)]

/-- The local context restricted to the hypotheses the terms mention, transitively through their types and values,
each carried with its type and value instantiated, when none of those carries a metavariable (`none` otherwise): the
context the kernel's conversion check can be given — it refuses a metavariable, and a hypothesis's type in the
elaborator's context may still spell an assigned one — as the `reflexivity` counterpart's `eq` arm uses it. -/
def closedContextFor (es : Array Expr) : MetaM (Option LocalContext) := do
  let lctx ← getLCtx
  let mut seen : Std.HashMap FVarId (Expr × Option Expr) := {}
  let mut work : Array Expr := #[]
  for e in es do
    let e ← instantiateMVars e
    if e.hasMVar then return none
    work := work.push e
  while !work.isEmpty do
    let e := work.back!
    work := work.pop
    for fv in (collectFVars {} e).fvarIds do
      unless seen.contains fv do
        let some d := lctx.find? fv | return none
        let ty ← instantiateMVars d.type
        if ty.hasMVar then return none
        work := work.push ty
        let v? ← d.value?.mapM instantiateMVars
        if v?.any (·.hasMVar) then return none
        if let some v := v? then work := work.push v
        seen := seen.insert fv (ty, v?)
  let mut lctx' := lctx
  for d in lctx do
    if d.isImplementationDetail then continue
    match seen[d.fvarId]? with
    | none => lctx' := lctx'.erase d.fvarId
    | some (ty, v?) =>
      lctx' := lctx'.modifyLocalDecl d.fvarId fun d => match d, v? with
        | .cdecl idx fv n _ bi k, _ => .cdecl idx fv n ty bi k
        | .ldecl idx fv n _ _ nd k, some v => .ldecl idx fv n ty v nd k
        | d, _ => d
  return some lctx'

/-- Coq's `apply` of a reflexivity lemma `∀ x, R x x` on the conclusion `R a b` (`unification.ml`'s `w_unify`
under `apply`'s flags, `modulo_delta` full): the first argument assigns `?x := a`, the second is compared with it by
conversion, `a ≡ b`, and the application fails at level 0 when they are not convertible. The host's whole-goal unification
(`liExact` on `R a a` against `R a b`) decides the same pairs but, once the arguments differ, unfolds the relation and
the arithmetic beneath it (its lazy δ), where `Int.le`'s `Int.sub` on a bound literal against an open term is the host's
structural `Nat.sub` to the recursion bound — `↑i + 1 ≤ max_int i32`, the loop increment's bound side condition —
while Coq's `Z.le`/`Z.compare` over binary numerals is a case tree there and the same expansion costs nothing. So the
arguments' conversion is decided first, by the host's `isDefEq` at default transparency (Coq's `modulo_delta` full;
`↑i + 1 =?= max_int i32` is `false` at once, `Int.ofNat (i + 1)` against `Int.ofNat 2147483647`), and the proof is
assigned only then — its type `R a a` unifying with `R a b` at the arguments, no δ beneath. The host's own `rfl`
(`MVarId.applyRfl`) decides its `@[refl]` rows the same way (`isDefEq lhs rhs` before the lemma), so the arms agree. -/
def liReflApply (t pf : Expr) : TacticM Unit := do
  let a := t.appFn!.appArg!; let b := t.appArg!
  unless ← isDefEq a b do liNoMatch m!"reflexivity: {a} and {b} are not convertible"
  liExact pf

/-- Whether Coq's `reflexivity` would unify on the goal at all, so that the host's `rfl` may be asked: the goal
read as the host's `applyRfl` reads it (`whnfR`, a binary application) has an equality type at its head — `Eq`, `HEq`,
Coq's phase (1), `match_with_equality_type` — or a relation with a `@[refl]` lemma in the host's table
(`Lean.Meta.Rfl.reflExt`, keyed by the relation: phase (2)'s rows the host carries, `Iff`, iris-lean's `⊢`, `⊆` on
`CoPset`, `≡ₚ`). On any other binary application Coq finds no `Reflexive` instance and fails at level 0 before any
unification, where the host's `applyRfl` compares the two arguments by `isDefEq` before it looks the relation up — on
`A ∧ B` with the bounds as `A` and `B` (`↑i + 1 ∈ i32` unfolded by `normalize_and_simpl_goal`'s `simpl_and_unsafe`) that
comparison descends into `Int.sub` on the bound literal to the recursion bound. -/
def liHostRflApplies (t : Expr) : MetaM Bool := do
  let t ← whnfR t
  if t.getAppNumArgs < 2 then return false
  if t.isAppOf ``Eq || t.isAppOf ``HEq then return true
  return !(← (Lean.Meta.Rfl.reflExt.getState (← getEnv)).getMatch t.appFn!.appFn!).isEmpty

/-- Coq's `reflexivity` (`tactics.ml:3259–3265`): (1) the conclusion
as it is, when its head is an inductive with one constructor taking no argument beyond the parameters (`eq`, `True`,
`unit`), is closed by that constructor (`one_constructor 1`): `True.intro`, `Unit.unit`/`PUnit.unit`; `eq` through the
host's `rfl` below (`Eq.refl` with the sides' convertibility); and Coq's `(a ?= b) = Lt` — `Z.lt` on a closed
comparison — computes to `eq_refl`: the port's strict-`Int` step (`liStrictIntEq?`, as `split` takes it; probed
under the switch: `Goal (1 < 2)%Z. reflexivity.` closes); (2) otherwise the conclusion read as `R x y` and a
`Reflexive R` instance applied — here the rows of upstream's `Print Instances Reflexive` in the typing's scope
that the port states: the relations with a host `@[refl]` lemma (`eq`, `iff`, `HEq`, iris-lean's `⊢`, `⊆` on
`CoPset`, `≡ₚ`: `rfl`), then those with a `Std.Refl` instance (`PreOrder_Reflexive`: `≤` on `Int` and `Nat` through
`Std.instReflLeOfIsPreorder`, the typing's `⊑` through `type_le_preorder`'s instance), `exact`'s unification
deciding whether `x` and `y` are convertible; every failure ordinary. Not reflexive in upstream's scope and not here:
`Z.ge`/`a ≥ a` (probed: "The relation Z.ge is not a declared reflexive relation"), a product `P → P`. The `True`/`unit`
case is rule (1)'s nullary constructor. -/
def reflexivityTactic : TacticM Unit := withMainContext do
  liFirst #[
    -- (1) a closed strict comparison on `Int`: Coq's equation `(a ?= b) = Lt`, `eq_refl` when it computes
    do
      let t := (← instantiateMVars (← getMainTarget)).consumeMData
      let some h ← liStrictIntEq? "reflexivity" t | liNoMatch m!"reflexivity: {t} is no strict comparison"
      (← getMainGoal).assign h; replaceMainGoal [],
    -- (1) the one-constructor inductives whose constructor takes no argument: `True`, `unit`
    do
      let t := (← instantiateMVars (← getMainTarget)).consumeMData
      if t.isConstOf ``True then liExact (mkConst ``True.intro)
      else if t.isConstOf ``Unit then liExact (mkConst ``Unit.unit)
      else if t.isConst && t.constName! == ``PUnit then liExact (mkConst ``PUnit.unit t.constLevels!)
      else liNoMatch m!"reflexivity: not `True` or `unit`",
    -- (1) `eq`, and (2) the rows with a host `@[refl]` lemma — asked only where Coq's `reflexivity` would unify
    -- (`liHostRflApplies`): an equality type or a relation with a `@[refl]` lemma, never any binary application
    do
      let t := (← instantiateMVars (← getMainTarget)).consumeMData
      unless ← liHostRflApplies t do liNoMatch m!"reflexivity: {t.getAppFn} is no equality type and has no `@[refl]` row"
      liHost .rfl (evalTactic (← `(tactic| rfl))),
    -- (1) `eq` by conversion where the host's `rfl` is weaker than Coq's: `Meta.isDefEq` is stuck on a computation over
    -- a string literal's structure (a `gmap` lookup through a key comparison — `split_blocks`'s `big_sepM_insert`
    -- side condition `<["#1" := _]> ∅ !! "#7" = None` on a two-block map), where Coq's conversion
    -- computes it; the kernel's judgement on the closed equation, as `liIsConvertible` takes it for `change`
    do
      let t := (← instantiateMVars (← getMainTarget)).consumeMData
      let some (_, a, b) := t.eq? | liNoMatch m!"reflexivity: {t} is not an equation"
      -- the kernel judges closed terms: the two sides and the hypotheses they mention (transitively) must carry no
      -- metavariable; the rest of the context is left out, so an unrelated hypothesis's evar does not stop the route
      let some lctx ← closedContextFor #[a, b] | liNoMatch m!"reflexivity: {a} = {b} is not closed for the kernel"
      match Kernel.isDefEq (← getEnv) lctx a b with
      | .ok true => (← getMainGoal).assign (← mkEqRefl a); replaceMainGoal []
      | .ok false => liNoMatch m!"reflexivity: {a} and {b} are not convertible"
      | .error ex => liImplError m!"reflexivity: the kernel's conversion check threw: {ex.toMessageData {}} on{indentExpr a}\n={indentExpr b}",
    -- (2) the rows with their own lemma: `≡` on types (`Equivalence_Reflexive` on upstream's `type_equiv`)
    do
      let t := (← instantiateMVars (← getMainTarget)).consumeMData
      let some (_, lemma) := t.getAppFn.constName?.bind fun h => reflexiveLemmas.find? (·.1 == h)
        | liNoMatch m!"reflexivity: no lemma row for {t.getAppFn}"
      unless t.getAppNumArgs ≥ 2 do liNoMatch m!"reflexivity: {t} is not a binary relation"
      liReflApply t (← mkAppM lemma #[t.appFn!.appArg!]),
    -- (2) the rows with a `Std.Refl` instance
    do
      let t := (← instantiateMVars (← getMainTarget)).consumeMData
      unless t.getAppNumArgs ≥ 2 do liNoMatch m!"reflexivity: {t} is not a binary relation"
      let R := t.appFn!.appFn!
      -- a binary relation on one type: `R : α → α → Prop` (Coq's `Reflexive R` has that type)
      let .forallE _ α (.forallE _ α' (.sort .zero) _) _ ← whnf (← inferType R)
        | liNoMatch m!"reflexivity: {R} is not a binary relation"
      unless α == α' do liNoMatch m!"reflexivity: {R} is not a relation on one type"
      let inst ← liHost .synth (synthInstance (← mkAppM ``Std.Refl #[R]))
      liReflApply t (← mkAppOptM ``Std.Refl.refl #[none, some R, some inst, some t.appFn!.appArg!]),
    -- the recorded refusal: `⊆` on lists (Coq's `list_subseteq` `PreOrder`, `l ⊆ l` by `reflexivity`) — the host has
    -- no preorder instance for `List.Subset` (`Std.Refl` fails) and no `@[refl]` lemma: refused with the shape named,
    -- never an ordinary failure a chain could step over. Kept over a guarded
    -- `List.Subset.refl` row: a lemma row stands in for an upstream instance the port states
    -- with a lemma of its own (`type_equiv_refl` for `type_equiv`'s); `list_subseteq`'s instance maps to the host's
    -- library, where `List.Subset` has none, so a row would be an instance table of the project's own over the
    -- host's library, for a shape no fragment goal has — unexercised; the refusal names the gap where one arises
    do
      let t := (← instantiateMVars (← getMainTarget)).consumeMData
      if t.isAppOfArity ``HasSubset.Subset 4 && (t.getArg! 0).isAppOf ``List then
        liUnsupported m!"reflexivity: `⊆` on lists ({t}) — Coq's `list_subseteq` is a `PreOrder` whose reflexivity `reflexivity` applies; the host has no preorder instance for `List.Subset`: refused"
      else liNoMatch m!"reflexivity: {t} is not a refused shape"]

/-- The relations Coq's `symmetry` turns in the typing's scope (`Print Instances Symmetric`) that the port states,
each with the host's step: `eq`, `≠` (`neq_Symmetric`: `Ne a b` and `¬ (a = b)`, the row's lookup), `iff`, `##`
(`disjoint_sym`, `map_disjoint_sym`) through the host's `symm` (their `@[symm]` lemmas), `≡ₚ` (`Equivalence_Symmetric`
on `Permutation`) through `List.Perm.symm`, `≡` on types (`Equivalence_Symmetric` on upstream's `type_equiv`;
`RefinedC.Typing.TypeEquiv`) through `type_equiv_symm`. A conjunction is not among them: Lean's `And.symm` is
`@[symm]`, Coq's `symmetry` fails on `∧`. Upstream's other instances (`PER`, `Forall2`, `prod_relation`,
`option_Forall2`, `env_Forall2`, `sc`, `pointwise`, `sum_relation`, `Equivalence` on relations other than the two
above) have no relation the port states on the fragment's goals: no row, Coq's message (class 1). -/
def symmetricRelations : List (Name × TacticM Unit) := [
  (``Eq, do liHost .symm (evalTactic (← `(tactic| symm)))),
  (``Ne, do liHost .symm (evalTactic (← `(tactic| symm)))),
  (``Iff, do liHost .symm (evalTactic (← `(tactic| symm)))),
  (``Iris.Std.Disjoint.disjoint, do liHost .symm (evalTactic (← `(tactic| symm)))),
  (``List.Perm, do liHost .apply (evalTactic (← `(tactic| apply List.Perm.symm)))),
  (``RefinedC.Typing.TypeEquiv, do liHost .apply (evalTactic (← `(tactic| apply RefinedC.Typing.type_equiv_symm))))]

/-- Coq's `symmetry` (`tactics.ml:3316–3322`): the conclusion `R a b`
with `R` a declared symmetric relation (the table), the goal `R b a`; else "The relation R is not a declared symmetric
relation" (class 1). Coq reads the conclusion as it is and then reduced (`symmetry_red`: `Z.lt a b` is its equation
`(a ?= b) = Lt`, turned into `Lt = (a ?= b)`); here the head as it is, then after `whnf` — where the host's `Int.lt` is
`Int.NonNeg …`, no equation: a recorded Lean-forced miss (the chain's verdict is the same, the arm's next step
failing on both sides). -/
def symmetryTactic : TacticM Unit := withMainContext do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData
  -- the `≠` row in both of the host's spellings: `Ne a b` and `¬ (a = b)` (Coq's `x <> y` is `not (x = y)`, one
  -- relation, `neq_Symmetric`) — the second through `Ne.symm` applied, the goal out `a ≠ b`
  let row (e : Expr) : Option (TacticM Unit) :=
    if e.isAppOfArity ``Not 1 && (e.appArg!).consumeMData.isAppOfArity ``Eq 3 then
      some (do liHost .apply (evalTactic (← `(tactic| apply Ne.symm))))
    else e.getAppFn.constName?.bind fun h => (symmetricRelations.find? (·.1 == h)).map (·.2)
  match row t with
  | some step => step
  | none =>
    match row (← whnf t) with
    | some step => step
    | none => liNoMatch m!"symmetry: The relation {t.getAppFn} is not a declared symmetric relation"

/-- Coq's conversion on two of the dictionary's `Z` order propositions, decided as Coq's `infer_conv` and `Clenv.unify` decide
it (`done`'s `eassumption` and `trivial`'s `assumption` on the loop increment's bound side
condition against the context's bound hypotheses, `↑i + 1 ≤ max_int i32` against `H_5 : ↑i ≤ max_int i32`): `Z.le x y :=
(x ?= y) <> Gt` and `Z.lt x y := (x ?= y) = Lt` — after one δ two propositions with different relation heads have different
shapes (`not` against `eq`, or different constructors) and never convert; with the same head they convert iff their
`Z.compare` scrutinees do, which on open terms is the arguments pairwise (a `match` on a stuck scrutinee against another;
the closed-term coincidence — `(1 <= 2)%Z` and `(3 <= 4)%Z` both `Lt <> Gt` — recorded). The
host's `Int.le a b := Int.NonNeg (b - a)` and `Int.lt a b := Int.le (a + 1) b` share one shape, so the host's `isDefEq`
descends into `b - a` under the unifier's lazy δ once the arguments differ: `max_int it - (↑n + 1)` is `Int.subNatNat` on
the bound literal, the host's structural `Nat.sub` to the recursion bound. The rule is applied wherever the
comparison first meets two such propositions with the same head (otherwise the descent survives one connective
down): the two terms are read in parallel through the propositional connectives the fragment spells — `¬`, `∧`, `∨`, `↔`,
a non-dependent `→`, the membership `z ∈ it` through its instance's body (`min_int it ≤ z ∧ z ≤ max_int it`) — and the
flips `≥`/`>` through their reducible unfolding (`GE.ge a b := b ≤ a`, `GT.gt a b := b < a`, as the host reads them; Coq's
`Z.ge`/`Z.gt` are definitions of their own, `<> Lt`/`= Gt`, so `a ≥ b` converts with `b ≤ a` here and not in Coq —
recorded); at a pair of `Int` `≤`/`<` propositions the rule decides, at a pair of anything else the host's `isDefEq` of
that pair, the whole kept only when every pair converts (the state restored otherwise); `¬ p` against an arrow read as
`p → False` (Coq's `not`). `none` when the two terms are not both
propositions of those shapes at the head — the caller's host unification then. -/
partial def liIntOrderConv? (p q : Expr) : MetaM (Option Bool) := do
  let rel? (e : Expr) : Option (Name × Expr × Expr) :=
    let e := e.consumeMData
    let onInt := e.getAppNumArgs == 4 && (e.getArg! 0).consumeMData.isConstOf ``Int
    if !onInt then none
    else if e.isAppOf ``LE.le then some (``LE.le, e.getArg! 2, e.getArg! 3)
    else if e.isAppOf ``LT.lt then some (``LT.lt, e.getArg! 2, e.getArg! 3)
    else if e.isAppOf ``GE.ge then some (``LE.le, e.getArg! 3, e.getArg! 2)
    else if e.isAppOf ``GT.gt then some (``LT.lt, e.getArg! 3, e.getArg! 2)
    else none
  -- the membership through its instance's body: the instance `RefinedC.Caesium.int_elem_of_it` is `implicitReducible`, which the
  -- reducible level never unfolds, so the instances level (`whnfI`: `whnfR` leaves the head `Membership.mem`
  -- and the reading would never fire)
  let mem? (e : Expr) : MetaM (Option Expr) := do
    let e := e.consumeMData
    unless e.isAppOfArity ``Membership.mem 5 && (e.getArg! 0).consumeMData.isConstOf ``Int do return none
    let e' ← whnfI e
    return if e'.isAppOfArity ``And 2 then some e' else none
  -- the two terms in parallel: `some` at the shapes read, the pairs beneath decided each by the rule or by the host
  let rec conv (p q : Expr) (fuel : Nat) : MetaM (Option Bool) := do
    match fuel with
    | 0 => return none
    | fuel + 1 =>
    let p := p.consumeMData; let q := q.consumeMData
    if p == q then return some true
    match rel? p, rel? q with
    | some (r1, a, b), some (r2, c, d) =>
      if r1 != r2 then return some false
      return some ((← isDefEq a c) && (← isDefEq b d))
    | some _, none | none, some _ =>
      -- an order proposition against another shape: Coq's bodies have distinct heads (`not`/`eq` against the other's)
      -- unless the other unfolds to one — the membership — so the other is read and the pair decided by the host otherwise
      match ← mem? p, ← mem? q with
      | some p', _ => conv p' q fuel
      | _, some q' => conv p q' fuel
      | none, none => return none
    | none, none =>
      match ← mem? p, ← mem? q with
      | some p', some q' => conv p' q' fuel
      | some p', none => conv p' q fuel
      | none, some q' => conv p q' fuel
      | none, none =>
        -- the connectives, in parallel; a pair of anything else by the host
        let pair (a c : Expr) : MetaM Bool := do
          match ← conv a c fuel with
          | some b => pure b
          | none => isDefEq a c
        let both (a b c d : Expr) : MetaM (Option Bool) := do
          if !(← pair a c) then return some false
          return some (← pair b d)
        if p.isAppOfArity ``Not 1 && q.isAppOfArity ``Not 1 then
          return some (← pair (p.getArg! 0) (q.getArg! 0))
        -- `¬ p` against an arrow: Coq's `not p := p → False`, unfolded by `infer_conv`
        let asArrow (e : Expr) : Expr :=
          if e.isAppOfArity ``Not 1 then mkForall `h .default (e.getArg! 0) (mkConst ``False) else e
        let p := if q.isArrow then asArrow p else p
        let q := if p.isArrow then asArrow q else q
        for cn in [``And, ``Or, ``Iff] do
          if p.isAppOfArity cn 2 && q.isAppOfArity cn 2 then
            return ← both (p.getArg! 0) (p.getArg! 1) (q.getArg! 0) (q.getArg! 1)
        if p.isArrow && q.isArrow then
          return ← both p.bindingDomain! p.bindingBody! q.bindingDomain! q.bindingBody!
        return none
  -- the top: `none` when neither side is a shape the rule reads at the head
  let p0 := p.consumeMData; let q0 := q.consumeMData
  let readable (e : Expr) : MetaM Bool := do
    if (rel? e).isSome then return true
    if (← mem? e).isSome then return true
    return e.isAppOfArity ``Not 1 || e.isAppOfArity ``And 2 || e.isAppOfArity ``Or 2 || e.isAppOfArity ``Iff 2 || e.isArrow
  unless (← readable p0) && (← readable q0) do return none
  -- the assignments kept only when the whole converts
  let saved ← saveState
  let r ← conv p0 q0 64
  unless r == some true do saved.restore
  return r

/-- Coq's `assumption` (`false`) and `eassumption` (`true`) (`tactics.ml`'s `assumption`, `eauto.ml`'s `e_assumption`),
over the hypotheses newest first (the named context's order). The plain form is Coq's two passes — a hypothesis
syntactically the goal (`eq_constr`, the first pass), then one whose type converts to it (`infer_conv`, full δ) — "No
such assumption." when none. The unifying form is `e_assumption`'s single pass by unification (`Clenv.unify` under
`eauto_unif_flags`, or `exact_check` where neither side carries an evar: full δ either way), newest first, so the newest
unifying hypothesis wins and the goal's evars are assigned by it (on `P ?x` with an older `P ?x` and a
newer `P 4`, Coq's `eassumption` closes with the newer and assigns `?x := 4` where the syntactic pass would take the
older and leave `?x`); "No applicable tactic." on an empty context. Both conversions by the host's `isDefEq` (assigning
in the plain form too — Coq's `assumption` instantiates no evar: unobservable at its sites, the row), the dictionary's
`Z` order propositions decided first as Coq's conversion decides them (`liIntOrderConv?`): the host's `assumption`
runs its `isDefEq` on every hypothesis as it stands, the bound hypotheses of a loop (`H_5 : ↑i ≤ max_int i32`, `H_8 : ↑i <
↑n`) against `↑i + 1 ≤ max_int i32` descending into `Int.sub` on the literal. The failure ordinary (class 1). -/
def assumptionTactic (unifying : Bool) : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let concl ← instantiateMVars (← g.getType)
  let hyps := ((← getLCtx).foldl (init := (#[] : Array LocalDecl)) fun acc d =>
    if d.isImplementationDetail then acc else acc.push d).reverse
  let close (d : LocalDecl) : TacticM Unit := do g.assign (mkFVar d.fvarId); replaceMainGoal []
  let converts (d : LocalDecl) : TacticM Bool := do
    let t ← instantiateMVars d.type
    match ← liIntOrderConv? t concl with
    | some b => pure b
    | none => isDefEq t concl
  if unifying then
    -- Coq's `e_assumption` unifies, instantiating the goal's evars: the engine's holes — `.syntheticOpaque`
    -- (`Apply.lean`'s docstring), assignable under the engine's own context — are assigned in this pass and in no
    -- conversion pass:
    -- a counterpart assigns the holes exactly where upstream's primitive instantiates evars (`initialized`'s
    -- `TCFastDone` premises under `fast_done` need it)
    if hyps.isEmpty then liNoMatch m!"eassumption: No applicable tactic."
    for d in hyps do
      if ← withAssignableSyntheticOpaque (converts d) then return ← close d
    liNoMatch m!"eassumption: No applicable tactic."
  else
    -- the first pass: syntactically the goal
    for d in hyps do
      if (← instantiateMVars d.type) == concl then return ← close d
    -- the second pass: by conversion
    for d in hyps do
      if ← converts d then return ← close d
    liNoMatch m!"assumption: No such assumption."

/-! ## Coq's `discriminate` and `contradiction` (registered into `li_discriminate_ref` and `li_contradiction_ref`, which `liDiscriminate` and `liContradiction`
read under the counterpart wrapper). The discriminate rule: the
sides compared position by position as Coq's `find_positions` does, over the `Nat` normal-form pass (`natNormal`,
`whnfNat`) where the host's `whnf` departs from Coq's `whd_all` (the host's
`cases` closes a cyclic equation by acyclicity: no constructor position differs, so it is not discriminable here); and
`contradiction`'s three arms written out (`contradiction.ml:59–103`), nothing more. -/

/-- Coq's `is_empty_type`: `ty` (head-normal) an inductive type with no constructor. -/
def liIsEmptyInductive (ty : Expr) : MetaM Bool := do
  let .const I _ := ty.getAppFn | return false
  let some (.inductInfo iv) := (← getEnv).find? I | return false
  return iv.ctors.isEmpty

/-- Coq's `match_with_unit_or_eq_type` on `ty` (head-normal): an inductive with one constructor taking no argument
beyond the parameters (`True`, `unit`, `eq`), as that constructor applied to the parameters (`eq_refl` on `eq A x`). -/
def liUnitOrEqWitness? (ty : Expr) : MetaM (Option Expr) := do
  let .const I ls := ty.getAppFn | return none
  let some (.inductInfo iv) := (← getEnv).find? I | return none
  let [c] := iv.ctors | return none
  let cv ← getConstInfoCtor c
  unless cv.numFields == 0 do return none
  return some (mkAppN (mkConst c ls) (ty.getAppArgs.extract 0 iv.numParams))

/-- Coq's positions on two `Nat` terms by the pass's head reduction (`whnfNat`: `1 + n` is `S n`, `n + 1` stuck, as
Coq's `whd_all` has them), at any depth: differing constructors discriminate, `S`/`S` descends, anything else is no
position. -/
partial def liNatDiscriminable (δ : Expr → Option Expr) (a b : Expr) : NatNormal.NatM Bool := do
  let ha ← NatNormal.whnfNat δ a; let hb ← NatNormal.whnfNat δ b
  match ha, hb with
  | .zero, .succ _ | .succ _, .zero => return true
  | .succ x, .succ y => liNatDiscriminable δ x y
  | _, _ => return false

/-- Whether an inductive eliminates into `Type` (Coq's `elim_sorts`, the sorts `find_positions` collects along the
path): every inductive outside `Prop`; one in `Prop` only through singleton elimination, which the host grants
exactly when its recursor's motive is universe-polymorphic (`And`, `Eq`, `True`: yes; `Or`, `Exists`: no). -/
def liElimsIntoType (iv : InductiveVal) : MetaM Bool := do
  let isProp ← forallTelescopeReducing iv.type fun _ s => pure (s == .sort .zero)
  unless isProp do return true
  let rv ← getConstInfoRec (mkRecName iv.name)
  return rv.levelParams.length > iv.levelParams.length

/-- Coq's `find_positions` (`equality.ml:769–816`) on two sides, each `whd_all`'d — both first put through the pass
(`natNormal`: `decide (1 + n ≤ 0)` is `false`), then, for a `Nat` term, the pass's heads (`liNatDiscriminable`), for
any other type the host's `whnf`: fully applied constructors that differ discriminate — when every inductive along
the path, this one included, eliminates into `Type` (`DiscrFound` is raised only with `Type` among the collected
sorts: `Or.inl p = Or.inr q` is not discriminable, nor a `Nat` mismatch under `Exists`) —; the
same constructor descends into the fields position by position; anything else contributes nothing. The result is the
field path to the first discriminable position (`[]` at the root — a `Nat` equation counts as a root, the device
refuting it whole), `none` when there is none ("Not a discriminable equality"). -/
partial def liDiscriminablePath (a b : Expr) (elimsIntoType : Bool := true) : MetaM (Option (List Nat)) := do
  let a ← natNormal a; let b ← natNormal b
  if (← whnfD (← inferType a)).isConstOf ``Nat then
    let δ ← NatNormal.delta
    -- the pass's heads under its step bound (NatNormal.lean's header): exhaustion is class 2 naming the side
    return if elimsIntoType && (← NatNormal.bounded a (liNatDiscriminable δ a b)) then some [] else none
  -- Coq's `whd_all` is full δ whatever the ambient transparency (`done` runs under the engine's reducible setting,
  -- where `whnf` would leave `Not` and `Ne` folded): `whnfD`
  let a ← whnfD a; let b ← whnfD b
  match ← constructorApp? a, ← constructorApp? b with
  | some (ca, argsA), some (cb, argsB) =>
    let elims := elimsIntoType && (← liElimsIntoType (← getConstInfoInduct ca.induct))
    if ca.name != cb.name then return if elims then some [] else none
    for i in [ca.numParams : min argsA.size argsB.size] do
      if let some p ← liDiscriminablePath argsA[i]! argsB[i]! elims then return some ((i - ca.numParams) :: p)
    return none
  | _, _ => return none

/-- The closing device for a discriminable equation `h` along its path (a proof device, not a mirror: proofs are not
mirrored): the host's `cases` where its unifier sees the mismatch — every position outside `Nat` arithmetic, and the
`Nat` positions where the host's `whnf` agrees with Coq's `whd_all` (closed arithmetic, `S n * 2`, `decide (0 ≤ m)`);
otherwise the descent by the host's `injection` to the `Nat` equation the pass found absurd, which `omega` refutes
(`1 + n = 0`: Coq's `whd_all` sees `S n`, the host's `whnf` is stuck; a `decide` read as its proposition and
`Nat.pred` as `- 1` first). A failure of the device past the criterion is an implementation error (class 3), never
"not discriminable". -/
partial def liDiscriminateAlong (h : FVarId) (path : List Nat) : TacticM Unit := withDefault do
  let s ← saveState
  -- boundary: the device's own probe of the host's `cases` (its failure is no verdict: the fallback below decides)
  let byCases ← tryCatchThe Exception (do let gs ← (← getMainGoal).cases h; pure gs.isEmpty) fun e => do
    if e.isInterrupt || e.isRuntime then throw e else pure false
  if byCases then replaceMainGoal []; return
  s.restore
  match path with
  | [] =>
    replaceMainGoal [← (← getMainGoal).exfalso]
    -- boundary: the device's preprocessing may make no progress (caught, nothing lost); the device's failure past the
    -- criterion is raised as class 3, never read as "not discriminable"
    tryCatch
      (do
        tryCatchThe Exception (evalTactic (← `(tactic| simp only [Nat.pred_eq_sub_one, decide_eq_true_eq, decide_eq_false_iff_not] at *)))
          fun e => if e.isInterrupt || e.isRuntime then throw e else pure ()
        evalTactic (← `(tactic| omega)))
      fun e => do
        if e.isInterrupt || e.isRuntime then throw e
        liImplError m!"discriminate: the device could not refute the equation the criterion finds absurd: {e.toMessageData}"
  | i :: rest =>
    match ← Meta.injection (← getMainGoal) h with
    | .solved => replaceMainGoal []
    | .subgoal g eqs _ =>
      replaceMainGoal [g]
      let some h' := eqs[i]? | liImplError m!"discriminate: `injection` gave {eqs.size} equations, position {i} wanted"
      liDiscriminateAlong h' rest

/-- Coq's `discriminate` (no argument: `discr_tac None` is `discrEverywhere`, `equality.ml:1095–1101` — `tclREPEAT
introf`, the forced intro, which `hnf`s through `not`, then `tryAllHyps`): every leading product introduced, then the
goal closed by the first hypothesis whose type, reduced to its equation (`reduce_to_quantified_ind`:
`H : MyEq` with `MyEq := 1 = 2` discriminates), has sides that, `whd_all`'d, differ at a constructor position
(`liDiscriminablePath`, Coq's criterion over the pass; not
the host's `cases`, which unifies `n + 1` with `S n` where Coq's `whd_all` is stuck and closes `n + 1 = 0`,
`n + 1 + 1 = 0 + 1` that Coq leaves, fails `1 + n = 0` that Coq closes, and closes `xs = 1 :: xs` by acyclicity),
the proof by the device `liDiscriminateAlong`. -/
def discriminateTactic : TacticM Unit := withMainContext do
  liIntros
  -- Coq's `discriminate` on `Z.le a b` — `(a ?= b) <> Gt`, a disequality it decides by computing `Z.compare` (probed
  -- under the switch: `discriminate` closes `min_int i32 ≤ 1`, `split` and `intros` do not): here the host's spelling
  -- `Int.le a b` (`Int.NonNeg (b - a)`) and its kin on `Int` decided by their `Decidable` instance's evaluation when
  -- both sides are closed; not on `Nat`, whose `le` is an inductive
  -- in upstream too (`3 < 5` stays, as the `done` row records)
  let decided ← withMainContext do
    match ← liDecidedIntComparison (← instantiateMVars (← getMainTarget)) with
    | some h => (← getMainGoal).assign h; replaceMainGoal []; return true
    | none => return false
  if decided then return
  -- `discrEverywhere`'s `tclREPEAT introf` is the forced intro, which `hnf`s through `not`: `liIntros` above introduces
  -- the reducible products only, so the conclusion `hnf`'d to a product `t = u → False` (through `Ne` and `Not`) is
  -- introduced here — one forced intro gated on an equation domain, an approximation of the repeated forced intro
  -- that reaches the same outcome on every probed shape; without it
  -- `1 ≠ 2` is not introduced and `discriminate` fails on it
  let negated ← withMainContext do
    let c ← whnfD (← instantiateMVars (← getMainTarget))
    let .forallE n T U bi := c | return false
    let codomainEmpty ← withLocalDecl n bi T fun x => do liIsEmptyInductive (← whnfD (U.instantiate1 x))
    return codomainEmpty && (← whnfD T).eq?.isSome
  if negated then
    let (_, g) ← (← getMainGoal).intro ((← (← getMainGoal).withContext getLCtx).getUnusedName `H)
    replaceMainGoal [g]
  let g ← getMainGoal
  let hs ← g.withContext do
    (← getLCtx).foldlM (init := #[]) fun acc d => do
      if d.isImplementationDetail then return acc
      -- the hypothesis type reduced to its equation (Coq's `reduce_to_quantified_ind`, `whd_all` at the head)
      match (← whnfD (← instantiateMVars d.type)).eq? with
      | some (_, a, b) => return acc.push (d.fvarId, a, b)
      | none => return acc
  liFirst (hs.map fun (h, a, b) => do
    let some path ← liDiscriminablePath a b | liNoMatch m!"discriminate: Not a discriminable equality"
    liDiscriminateAlong h path)

/-- Coq's `simplest_elim` on a proof of an empty inductive: the goal closed by the host's `cases` on it (no branch). -/
def liElimEmpty (pf : Expr) : TacticM Unit := do
  let g ← (← getMainGoal).assert `contra (← inferType pf) pf
  let (fv, g) ← g.intro1P
  let gs ← liHost .cases (g.cases fv)
  unless gs.isEmpty do liImplError m!"contradiction: `cases` on a proof of an empty inductive left goals"
  replaceMainGoal []

/-- Coq's `contradiction` (`contradiction.ml:138–140`: `intros`, then `contradiction_context` `:59–103`; not the host's `contradiction`, whose decidable evaluation and constructor-mismatch arms Coq's
lacks): the hypotheses newest first, each type `whd_all`'d (`whnfD`): (a) an empty inductive, eliminated; (b) a product
whose codomain is empty, its domain a one-constructor inductive without fields — the codomain and the domain tested
as they stand after the whole type's `whd_all`, which stops at the product (`Hipattern`'s matchers reduce nothing:
`¬ MyTrue` and `Q → MyFalse` fail, `MyFalse` closes) — the constructor on the parameters
applied, where that typechecks (`H eq_refl`: `x ≠ x` closes, `¬ 1 = 2` does not); else (c) a hypothesis convertible
to the domain, newest first, applied; nothing else — no decidable evaluation (`3 < 2` stays), no constructor-mismatch
equation (`discriminate`'s, tried before it in `done`). Failure: "No such contradiction" (class 1). The `intros` is
the OCaml tactic's own, no step of its own (`introsTactic`, not the recorded `liIntros`). Coq's `whd_all` and `is_conv_leq` are full δ whatever
the ambient transparency (`done` runs under the engine's reducible setting, where `whnf` leaves `Not` folded):
`whnfD`, and the conversions under `withDefault`. -/
def contradictionTactic : TacticM Unit := withMainContext do
  discard introsTactic
  withMainContext <| withDefault do
    let decls := ((← getLCtx).foldl (fun acc d => if d.isImplementationDetail then acc else acc.push d) #[]).reverse
    for d in decls do
      let ty ← whnfD (← instantiateMVars d.type)
      let hd := mkFVar d.fvarId
      if ← liIsEmptyInductive ty then liElimEmpty hd; return
      if let .forallE n T U bi := ty then
        let codomainEmpty ← withLocalDecl n bi T fun x => do liIsEmptyInductive (U.instantiate1 x)
        if codomainEmpty then
          -- (b): the domain as it stands
          let witness ← do
            match ← liUnitOrEqWitness? T with
            | some p => if ← isDefEq (← inferType p) T then pure (some p) else pure none
            | none => pure none
          if let some p := witness then liElimEmpty (mkApp hd p); return
          -- (c): the dictionary's `Z` order propositions decided first as Coq's `is_conv` decides them
          -- (`liIntOrderConv?`: the negated bound hypothesis against the domain would send
          -- the host's `isDefEq` into `Int.sub` on the literal, as `assumption`'s would), the host's `isDefEq` on the rest
          for d' in decls do
            if d'.fvarId != d.fvarId then
              let t ← instantiateMVars d'.type
              let converts ← match ← liIntOrderConv? t T with
                | some b => pure b
                | none => isDefEq t T
              if converts then liElimEmpty (mkApp hd (mkFVar d'.fvarId)); return
    liNoMatch m!"contradiction: No such contradiction"

/-! ## Coq's `trivial` and the `core` hint database it consults (`trivialTactic` is the port's `liTrivialCore`, registered into `li_trivial_ref`
that `liTrivial` reads under the counterpart wrapper — one `trivial` record per call, the `intro; trivial` recursion inside
the realisation's own; its `assumption` arm the host's step, as Coq's `trivial` runs `assumption` inside itself with no
step of its own). The `core` hints themselves — the registrations, an extern's body or a `Hint Resolve`'s term — stay
in the port: upstream facts, read here through `base.lean`'s `liHintExternExt`; a `resolve` entry's term is
applied here through its conclusion's pre-check (`liRunCoreHint`). -/

/-- The head constant a hint is indexed by: its pattern's (`Hint_db` keys the hints by the head of the pattern),
`none` for a pattern whose head is bound. -/
def liHintHead (h : LiHintExtern) : Option Name := Id.run do
  let mut e := h.pattern.expr
  for _ in [:h.pattern.numMVars] do
    let .lam _ _ b _ := e | return none
    e := b
  return e.getAppFn.constName?

/-- The `core` hints of cost 0 for a goal with head `head`, in the database's order (`Print HintDb core`'s, the
search order; `trivial` takes only cost 0, `priority` in `trivial_resolve`). -/
def liCoreHints (head : Option Name) : CoreM (Array LiHintExtern) := do
  return (liHintExternExt.getState (← getEnv)).filter fun h => h.db == `core && h.cost == 0 && liHintHead h == head

/-- Whether a hint's pattern matches the goal — the pattern's holes fresh metavariables, unified with the goal up to
conversion (the default transparency, as the body's `exact` unifies), nothing assigned: Coq's discrimination net
selects a hint by its pattern, so an inapplicable hint is rejected before its body runs (a pattern rejects an arm
before the body is invoked, the failure rule). Coq's net is syntactic; here the match is up to conversion because the
port's spellings of a dependency's notation differ from the pattern's syntactically where upstream's goal carries
the pattern's own text (`mtE ⊆ ⊤` written `mtE ⊆ CoPset.full` by the typing package, the `(_ ⊆ ⊤)` hint's `Top.top`
unfolding to it only through its instance), and the body's unification is up
to conversion in both. Selecting by the head alone and letting each body fail at level 0
is not possible: every host failure outside a primitive's ordinary one is an implementation error (an `exact c'` elaborated against a goal of another shape fails outside
`exact`'s ordinary failure: a stuck `Affine` instance problem). -/
def liHintPatternMatches (h : LiHintExtern) (goal : Expr) : MetaM Bool := withoutModifyingState do
  let (_, _, pat) ← openAbstractMVarsResult h.pattern
  isDefEq pat goal

/-- A registered hint's tactic by name, through the host's `run_tac` (the engine runs the externs the same way). -/
def liRunHint (decl : Name) : TacticM Unit := withoutRecover do
  evalTactic (← `(tactic| run_tac $(mkIdent (`_root_ ++ decl)):term))

/-- Coq's `Res_pf` hint applied under `tclCOMPLETE` — a local hint (`make_resolve_hyp`, `hints.ml:989–998`) or a
`core` `Hint Resolve` term (`make_apply_entry`, `:921–952`), both by `unify_resolve_nodelta` (`auto.ml:66, 307`): the
hint's conclusion (`liHintConclusion`: Coq's clenv conclusion — `hnf` at the top, the syntactic products stripped,
no reduction between them) unified with the goal first — the one ordinary failure (class 1: the hint does not apply),
the `isDefEq` pre-check — then `c` applied by the host's
`apply` under the counterparts' own row (`localHint` or `resolveHint`), whose head list is empty (a failure past the
pre-check is an implementation error, never the next hint), no goal left; `h` is the hint's name for the messages
(an expression piece is lazy and `liMessageText` drops it). Without the pre-check the host's "Tactic `apply` failed" would be read as the ordinary failure through
the port's table (`.apply`), where an ill-formed application says the same. -/
def liSimpleApplyComplete (row : TacticHostPrim) (h : Name) (c : Expr) : TacticM Unit := do
  let goal ← getMainTarget
  let fits ← withoutModifyingState do isDefEq (← liHintConclusion (← inferType c)) goal
  unless fits do liNoMatch m!"trivial: the hint `{h}`'s conclusion does not unify with the goal"
  let gs ← tacticHost row ((← getMainGoal).apply c)
  unless gs.isEmpty do liNoMatch m!"trivial: `{h}` applied leaves goals"
  replaceMainGoal []

/-- A `core` hint run as Coq's `trivial` runs it (`auto.ml:283–303`, each under the caller's `tclCOMPLETE`): an extern
is its tactic (`liRunHint`); a `Hint Resolve` entry is its term — `Res_pf {rhint_term = c}` — applied through the
conclusion pre-check (`liSimpleApplyComplete` under the row `resolveHint`), the universe levels of the constant fresh. -/
def liRunCoreHint (h : LiHintExtern) : TacticM Unit :=
  match h.kind with
  | .extern => liRunHint h.decl
  | .resolve => do liSimpleApplyComplete .resolveHint h.decl (← mkConstWithFreshMVarLevels h.decl)

/-- Coq's `trivial`'s local hints (`make_local_hint_db`, `make_resolve_hyp`): every hypothesis whose type, head-normal,
is a product whose binders all occur in its conclusion — no premise, no missing argument, cost 0 (`nb_hyp` and
`clenv_missing` on the hnf'd type's syntactic products, no reduction between them: `h : ∀ x, ¬ P x` is a cost-0 hint
whose conclusion is `¬ P ?x`; a reducing telescope would read it as `P x → False`, cost 1) — `simple apply`ed, complete; newest first (the named context's order). A hypothesis whose type is no
product is `assumption`'s. -/
def liTrivialLocalHints : TacticM (Array (TacticM Unit)) := withMainContext do
  let hs ← (← getLCtx).foldlM (init := (#[] : Array (TacticM Unit))) fun acc d => do
    if d.isImplementationDetail then return acc
    let ty ← whnf (← instantiateMVars d.type)
    unless ty.isForall do return acc
    let cost0 ← forallTelescope ty fun xs concl => return xs.all fun x => concl.containsFVar x.fvarId!
    if cost0 then return acc.push (liSimpleApplyComplete .localHint d.userName (mkFVar d.fvarId)) else return acc
  return hs.reverse

/-- Coq's `trivial` (`auto.ml`, `trivial_fail_db`): `first [assumption | intro; trivial | <local hints> | <the `core`
hints of cost 0 for the goal's head>]`, each hint complete (an extern by its tactic, a `Hint Resolve` by its term through
the conclusion pre-check: `liRunCoreHint`). Nothing more: no conjunction split, no `contradiction`,
no `decide` (the host's `trivial` has all three: Coq's `solve [trivial]`
fails on `True ∧ True`). The goal's head as Coq's `decompose_app_bound` takes it (no reduction; `≠` counted as `not`,
Coq's `a ≠ b` being the notation `¬ a = b`), a bound head consulting no hint. -/
partial def trivialTactic : TacticM Unit := focus <| withMainContext do
  let goal := (← instantiateMVars (← getMainTarget)).consumeMData
  let head := match goal.getAppFn.constName? with | some ``Ne => some ``Not | h => h
  let locals ← liTrivialLocalHints
  let hints ← (← liCoreHints head).filterM fun h => liHintPatternMatches h goal
  liFirst (#[
    -- Coq's `trivial` runs its `assumption` as the OCaml primitive (`auto.ml`): the counterpart's, with its conversion
    assumptionTactic false,
    do
      -- `intro`: Coq's `trivial` introduces on a syntactic product only (`Tactics.intro`, `intro_then_gen ~force:false`);
      -- the counterpart takes a product after reducible unfolding, as `liIntros` does — coinciding on the fragment (`Ne` the
      -- one reducible case, the `not` hints closing it either way; the proof mode's `Entails'` is no product under
      -- either)
      unless (← whnfR goal).isForall do liNoMatch m!"intro: no product"
      discard <| liIntroFresh `H
      trivialTactic]
    ++ locals.map liSolve
    ++ hints.map fun h => liSolve (liRunCoreHint h))



/-- stdpp `tactics.v:68`: `fast_done := solve [ eassumption | symmetry; eassumption | apply not_symmetry; eassumption |
reflexivity ]`, the arms over the port's extension points. -/
def fastDoneTactic : TacticM Unit := focus <| withMainContext do
  liSolve (liFirst #[
    liEassumption,
    do liSymmetry; liEassumption,
    do liHost .apply (evalTactic (← `(tactic| apply Ne.symm))); liEassumption,
    liReflexivity])

/-! ## stdpp's `done` (`doneTactic` is the port's `done` body, composed of the counterparts above through their port fronts, and
its `liHypsWhere`). -/

/-- The hypotheses matching `H : pat` for upstream's `match goal with H : pat |- _`, newest first (Coq's order). -/
def liHypsWhere (p : Expr → MetaM Bool) : TacticM (Array FVarId) := withMainContext do
  let hs ← (← getLCtx).foldlM (init := #[]) fun acc d => do
    if d.isImplementationDetail then return acc
    if ← p (← instantiateMVars d.type).consumeMData then return acc.push d.fvarId else return acc
  return hs.reverse

/-- stdpp `tactics.v:88`: `done` — the port's realisation (`solve [repeat first [ … ]]` over the arms in the
upstream's order, each arm its counterpart), registered into `li_done_ref`; `done` reads it under the counterpart wrapper. -/
def doneTactic : TacticM Unit := focus <| withMainContext do
  liSolve (liRepeat (liFirst #[
    fast_done,
    liSolve liTrivial,
    liProgress liIntros,
    liSolve (do liSymmetry; liTrivial),
    liSolve (do liHost .apply (evalTactic (← `(tactic| apply Ne.symm))); liTrivial),
    liDiscriminate,
    liContradiction,
    liSplit,
    -- match goal with H : is_Some None |- _ => destruct_clear H as [? [=]] end
    do
      let hs ← liHypsWhere fun ty => pure (ty.isAppOfArity ``RefinedC.Caesium.is_Some 2
        && (ty.getArg! 1).consumeMData.isAppOfArity ``Option.none 1)
      liMatch (hs.map fun h => do
        discard <| liDestruct h .someEq
        -- the `[=]` pattern on the equation `None = Some x`: a discrimination (ssreflect/stdpp's `[=]` is `injection`,
        -- which discriminates distinct constructors), not Coq's `contradiction`, whose three arms
        -- do not close a constructor mismatch
        liAllGoals liDiscriminate) "done: is_Some None",
    -- match goal with H : ¬_ |- _ => case H; clear H; fast_done end
    do
      let hs ← liHypsWhere fun ty => pure (ty.isAppOfArity ``Not 1 || ty.isAppOfArity ``Ne 3)
      liMatch (hs.map fun h => do
        liTacticCall `case do
          liExfalso
          replaceMainGoal (← liHost .apply ((← getMainGoal).apply (mkFVar h)))
        liTacticCall `clear do replaceMainGoal [← liHost .clear ((← getMainGoal).clear h)]
        fast_done) "done: ¬_"]))


end RefinedC.Tactics
