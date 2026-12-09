import RefinedC.Search.Mode

/-!
# The net: Coq's bounded discrimination net over a database's hints

Rocq's `Btermdn`/`Dn` (`tactics/btermdn.ml`, `tactics/dn.ml`; `hints.ml`'s `Bounded_net` per head entry) as
`typeclasses eauto` relies on it — the filter between a database's hints under the goal's head and the
candidates unification is tried on, under the database's transparent state, at depth 8 (`dnet_depth`, set
nowhere else at the pin). The net never reorders (Coq's `Stored` order is `pri_order_int`, the engine's candidate order), it
only drops; `no match … N possibilities` counts its survivors over every consulted database and the local one
(`class_tactics.ml:428–429`: the local database is discriminated too, under the first consulted database's state,
`:1091`).

The labels, keyed in the trie with the arity of their sub-terms (`dn.ml`: `(label * int) option`, `none` the
wildcard): `gr c` (Coq's `GRLabel`: an inductive, a constructor, a constant NOT evaluable at the database's opacity —
`btermdn.ml:68–72` `evaluable_constant`: a body AND transparent — so a theorem, an axiom, an `opaque`, a recursor or a
quotient labels always, a definition labels when `liWithHintDb`'s predicate refuses to unfold it), `var f` (`GRLabel
(VarRef id)`: a free variable without a value, or with one under `Hint Variables Opaque`), `prod` (the sub-terms
`[domain, body]`; the stack dropped as Coq's), `sort` (every universe one label); no `case` label (N1: Lean has no
`Case` term). A projection: upstream has one spelling, the non-primitive projection constant applied (`Primitive
Projections` is set nowhere at the pin, so it never forms a `Proj` term, N4), labelled by `label_of_opaque_constant`'s
`None` arm `:83` — `gr` with the parameters on the stack where the constant is opaque, `Everything` where it unfolds;
Lean spells the same projection two ways, the constant form `S.a ps c` and the
syntactic `Expr.proj S i c` (what a structure projection elaborates to), and the net labels the second as it labels
the first — the parameters read off `c`'s type (`projParams?`), the projection function's opacity deciding — except
where Lean's unifier identifies a projection with anything: `isDefEqSingleton` (`Meta/ExprDefEq.lean`) solves
`(?m …).1 =?= v` on a non-class, non-recursive one-field structure as `?m := ⟨v⟩` at any transparency, so a
metavariable-headed `Expr.proj` of such a structure is a wildcard (parted from the
constant form it would prune `Pr (?m.1)` for `Pr (S1.a Nat x)`, which the unifier accepts); on the pattern side every
metavariable-headed `Expr.proj` is a wildcard (an extern's pattern is matched syntactically, and a node whose reading
stops at a hole instance — `?inst.1 ?a ?b` for `?a ≤ ?b` at an unknown type — may spell to any head on the goal
side; the metavariable-headedness decided as the unifier decides it, `isDefEqSingleton`'s `whnf s` under
`applyHint`'s configuration, `unifierWhnf`). `proj S i 0` (`ProjLabel (p, 0)`) is the
label whenever the constant form cannot be read — `projParams?` fails: the value's type does not reduce to `S` applied
at default transparency (an alias type `@[irreducible]`), or the node lies under a binder (loose bound variables) —
and there the two spellings part again: both falling back label alike with the parameters
dropped (laxer than the constant form's partition by its parameters, N4: `N` only); one falling back is parted from
the constant form's `gr S.f ps` (pruned where upstream's one label keeps the pair: `N` only — in the shapes
constructible the unifier refuses such a pair too, a projection function it cannot unfold against a `.proj` node, the
singleton rule failing on a type that does not read to `S`). On the goal side (`constr_val_discr` `:95–133`, after `shrink_eta`) a wildcard is `everything`
(every edge: a metavariable, a lambda, an evaluable constant, a transparent projection or let-bound variable) or
`nothing` (the wildcard edge alone: a bound variable, a `letE`, a non-numeral literal, the depth bound); on the
pattern side both are `none` (`constr_pat_discr` `:135–167`; `Bnet.constr_pattern` `:233–238` labels an instance's
conclusion with the goal-side function, `Everything | Nothing → None`). Numerals (N2): Coq's are constructor terms
(`O`, `S`; `Z0`, `Zpos`), so a `Nat` numeral in any spelling — `Expr.lit`, `OfNat.ofNat Nat n _` — labels as its
constructor form (`Nat.zero`; `Nat.succ` over `n − 1`, the depth bound cutting the chain), an `Int` numeral in any
spelling as `Int.ofNat` over the `Nat` chain; every spelling of one numeral labels alike, as `isDefEq` identifies
them. An extern's pattern is labelled syntactically (`constr_pat_discr_syntactic` `:169–190`: a constant a label
whatever its opacity, `prod`/`sort` only unapplied, every other shape a wildcard), the goal's side under the
opacity nonetheless. The lookup (`dn.ml:78–88`): `nothing` → the wildcard edge; `label (l, v)` → the wildcard edge, then
the `(l, |v|)` edge followed through `v` in order; `everything` → every edge (`skip_arg`); the entries at the nodes
reached.

Every node is read through `whnf` at the `instances` level before it is labelled (`spell`, N9) under the database's
configuration as the unifier has it (`liWithHintDb`): the database's opaque set and the
`@[irreducible]` seals never unfold, let-bound variables as the database has them; the level is the predicate's
(`spellUnfold`), the call at `.default` transparency so that a match inside a term is reduced under the same
predicate (Lean's `whnfMatcher` swaps in its own at `.reducible` and `.instances`); the
reading is the dictionary's layer alone — a class field, a registered instance, a reducible abbreviation — and
stops at a structure's projection function, at an `@[implicit_reducible]` definition that is no instance
(`Nat.add`, `Nat.sub`, `Nat.mul`, `List.length`) and at a definition whose unfolding is
not a plain delta-beta (`plainUnfolding`: a `_sunfold` sibling, or a matcher, auxiliary-recursor, recursor or quotient
constant anywhere in the body — a definition by `match` or by structural recursion, or one whose body carries such a
node in an argument, a `let`, a constructor's field or a proof, which the delta step exposes and `whnfCore` reduces
on the spot with the full `whnf` on the discriminant or the major premise), read as upstream's net reads its constants, unreduced. The loop of the reading (`readWhnf`) is
`whnf`'s without its native `Nat` step (`reduceNat?`: `Nat.add 2 3` to `5`, outside every predicate) — and the full
`whnf` still runs inside `whnfCore` on the discriminant of a matcher application, the structure argument of a
projection and the major premise of a recursor application that stand at a node themselves (a `match`, a `casesOn`
or a `.proj` written in the term: Coq's `Case` and `Fix`, N1's territory), never one a constant's unfolding exposed
(the body-wide stop: iris-lean's algebra instances and
`<[i := x]> l`'s `Insert` instance are not read through). The definitions a labelling
consults — their reducibility status, class status and instance registration — are noted (`Standing`), so that a
net cached per (database, head) is reused only while each stands as it did (Coq's `rebuild_db` on
`set_transparent_state`).
-/

namespace RefinedC.Search
open Lean Meta RefinedC.Lithium

/-- Coq's `term_label` (`btermdn.ml:22`), without `CaseLabel` (N1); `proj` only for an `Expr.proj` the host cannot
read as its constant form (the module's note). -/
inductive Label where
  | gr (c : Name)
  | var (f : FVarId)
  | proj (s : Name) (i : Nat) (missing : Nat)
  | prod
  | sort
  deriving BEq, Hashable, Repr, Inhabited

/-- The trie's key (`dn.ml`): `none` the wildcard, `some (label, arity)`. -/
abbrev Key := Option (Label × Nat)

/-- `constr_val_discr`'s result: `Nothing`, `Everything`, or a label with its sub-terms (the stack). -/
inductive Discr where
  | nothing
  | everything
  | label (l : Label) (args : List Expr)
  deriving Inhabited

/-- The net's depth (`btermdn.ml:20` `dnet_depth = ref 8`). -/
def netDepth : Nat := 8

/-- The constants a labelling consults, gathered while a net is built (`some` while building; `Hint.buildNet` sets
and reads it): every constant whose unfoldability `evaluableConst` or `spell`'s `whnf` decided. -/
initialize consultedRef : IO.Ref (Option (Array Name)) ← IO.mkRef none

def noteConsulted (n : Name) : CoreM Unit := consultedRef.modify (·.map (·.push n))

/-- A definition's standing as the labelling reads it: its reducibility status (`evaluableConst`'s `isIrreducible`;
`spell`'s `canUnfoldDefault` at `instances`: the reducible and the implicit-reducible — an instance's status, so an
`[instance]` on a constant the `instances` reading unfolds is a status move), whether it is a class
(`typeclass_instances`'s state keeps the classes folded, `LiHintDb.canUnfold`) and whether it is a registered
instance (the reading stops at an `@[implicit_reducible]` definition that is none, `spellUnfold`; a scoped
`[instance]` is in the scope's state, as Lean's `isInstance` reads it). Lean lets a status move after a
declaration (`[local irreducible]`, `[local semireducible]`, in-module `[reducible]`; every move under
`allowUnsafeReducibility`), so a cached net is reused only while each consulted definition stands as it did. Only
a definition is noted: a theorem, an axiom, an `opaque`, a recursor never unfold and never become definitions. -/
structure Standing where
  name : Name
  status : ReducibilityStatus
  isClass : Bool
  isInstance : Bool
  deriving BEq, Inhabited

def standingOf (n : Name) : CoreM Standing := do
  return { name := n, status := ← getReducibilityStatus n, isClass := isClass (← getEnv) n, isInstance := ← isInstance n }

/-- Whether every standing still holds. -/
def standingsHold (st : Array Standing) : CoreM Bool :=
  st.allM fun c => do return (← standingOf c.name) == c

/-- The constants whose application `whnfCore` reduces on the spot, reading the discriminant or the major premise by
the full `whnf`: a matcher, an auxiliary recursor (`casesOn`, `recOn`, `brecOn`), a recursor, a quotient operator. -/
def nonPlainConst (env : Environment) (f : Name) : Bool :=
  isMatcherCore env f || isAuxRecursor env f ||
    (match env.find? f with | some (.recInfo _) | some (.quotInfo _) => true | _ => false)

/-- The application spine with `mdata` looked through at every position — Coq's `decomp` through a `Cast` wherever
it sits (`btermdn.ml:104`), `whnfCore`'s spine flattened by `updateFn` (`Meta/WHNF.lean:684`:
`(mdata (mA.match_1 motive)) Nat.zero alts` is not stuck, `whnfCore` reduces it): the
head and the arguments, the inner ones first. -/
partial def spineThroughMData (e : Expr) : Expr × Array Expr :=
  let e := e.consumeMData
  let f := e.getAppFn.consumeMData
  if f.isApp then
    let (h, inner) := spineThroughMData f
    (h, inner ++ e.getAppArgs)
  else (f, e.getAppArgs)

/-- `e` with its spine flattened through `mdata` (`spineThroughMData`); `e` itself where no `mdata` sits in it. -/
def flattenSpine (e : Expr) : Expr :=
  let e := e.consumeMData
  if e.getAppFn.isMData then let (h, args) := spineThroughMData e; mkAppN h args else e

/-- The scrutinees of Coq's `Case` as Lean writes it:
what `whnfCore` reduces on — every discriminant of a matcher application (`MatcherInfo`: the
parameters, the motive, then the discriminants; Lean's match compiler splits on whichever column decides, `match x, y
with | _, 0 => …` on `y`), the major premise of an auxiliary recursor (`casesOn`, `recOn`, `brecOn`, `below`, …:
the first binder of its type whose domain is the inductive itself, after the parameters, the motive and the
indices), a recursor's (`getMajorIdx`), a quotient operator's (`Quot.lift`'s sixth argument, `Quot.ind`'s fifth, as
`reduceQuotRec` reads them) — the head and the arguments through `mdata` anywhere in the spine (`spineThroughMData`);
`none` where the head is none of these or the application does not reach the position. -/
def caseScrutinees? (env : Environment) (e : Expr) : Option (List Expr) := do
  let (f, args) := spineThroughMData e
  let c ← f.constName?
  let positions : List Nat ←
    if let some mi := Match.Extension.getMatcherInfo? env c then
      some ((List.range mi.numDiscrs).map (mi.numParams + 1 + ·))
    else if isAuxRecursor env c then
      match env.find? c with
      | some ci =>
        let I := c.getPrefix
        let rec major (t : Expr) (k : Nat) : Option Nat :=
          match t with
          | .forallE _ d b _ => if d.getAppFn.constName? == some I then some k else major b (k + 1)
          | _ => none
        (major ci.type 0).map ([·])
      | none => none
    else match env.find? c with
      | some (.recInfo rv) => some [rv.getMajorIdx]
      | some (.quotInfo qv) => match qv.kind with | .lift => some [5] | .ind => some [4] | _ => none
      | _ => none
  if positions.all (· < args.size) then some (positions.map (args[·]!)) else none

/-- Whether unfolding the definition `ci` is a plain delta-beta — the one step upstream's `evaluable_constant`
stands for (an `Everything` node is a constant with a body; Coq's net reduces nothing else: no ι, no fixpoint). Not
so for a definition by structural recursion (a `_sunfold` sibling: `unfoldDefinition?` goes through the sibling's
marked matches, `smartUnfoldingReduce?` reducing each by `reduceMatcher?`, and checks the recursive argument by the
full `whnf`), nor for a body containing — anywhere, not only at its head — a matcher application, an auxiliary
recursor (`casesOn`, `recOn`, `brecOn`), a recursor or a quotient operator: `whnfCore` reduces such a node on the
spot wherever the reading meets it, reading the discriminant or the major premise by the full `whnf` (Lean's
`whnfMatcher`; `reduceRec`'s `whnf major` with `cleanupNatOffsetMajor`), where `reduceNat?` folds closed `Nat`
arithmetic and an offset `x + 3` reads `Nat.succ (x + 2)`, outside every predicate — at the head
(`isZ (2 + 3)` and `isZ (x + 3)` would read to `0` where the pattern's `isZ (?a + ?b)` stays at the stuck
matcher) or in an argument the delta step exposes and `pathOf` then spells (`gArg n := Nat.succ
(match n with …)`, the goal `gArg (2 + 3)` would read to `Nat.succ 0`'s path where the pattern's stays at the stuck matcher
under `Nat.succ` — pruned where the syntactic matcher matches). The
reading stops at such a definition on both sides — `everything` for the goal's evaluable constant, `gr isZ` for the
pattern's: upstream's labels. `Expr.find?` over the value, so a definition whose proof fields carry an `Eq.rec` is
stopped too when the proof is inlined — laxer than a head check, toward upstream's `Everything` on
every such node; a proof the elaborator abstracted into an auxiliary theorem (`gSub.proof_1`) is not entered, and
nothing is exposed: a theorem is never unfolded below `.all`. -/
def plainUnfolding (env : Environment) (ci : ConstantInfo) : Bool :=
  if hasSmartUnfoldingDecl env ci.name then false
  else match ci.value? with
    | none => true
    | some v => (v.find? fun e => e.isConst && nonPlainConst env e.constName!).isNone

/-- The plainness decided per build and memoised for it (`buildNet` resets the memo): a definition's plainness is a
function of its value and of the matcher and auxiliary-recursor tags, all fixed at its declaration, and a build reads
the same constants many times over. -/
initialize plainMemoRef : IO.Ref (Std.HashMap Name Bool) ← IO.mkRef {}

def plainUnfoldingM (ci : ConstantInfo) : CoreM Bool := do
  if let some b := (← plainMemoRef.get)[ci.name]? then return b
  let b := plainUnfolding (← getEnv) ci
  plainMemoRef.modify (·.insert ci.name b)
  return b

/-- Coq's `evaluable_constant` at the database's state (`btermdn.ml:68–72`: a body in the environment AND transparent):
only a definition has a body the unfolder uses (a theorem or an `opaque` is never unfolded below `.all`, which no
counterpart sets; an axiom, an inductive, a constructor, a recursor, a quotient have none), an `@[irreducible]` never
unfolds (`liWithHintDb`'s first clause), the rest the database's `LiHintDb.canUnfold` — the same predicate the
application's unification runs under, so the net is the filter for that unifier as Coq's is for `w_unify`. -/
def evaluableConst (db : LiHintDb) (c : Name) : MetaM Bool := do
  let some ci := (← getEnv).find? c | return false
  unless ci matches .defnInfo _ do return false
  noteConsulted c
  if ← isIrreducible c then return false
  db.canUnfold ci

/-- A `Nat` numeral `n` as Coq's constructor form (N2): `Nat.zero`, or `Nat.succ` over the numeral `n − 1`. -/
def natNumeral (n : Nat) (stack : List Expr) : Discr :=
  if n == 0 then .label (.gr ``Nat.zero) stack else .label (.gr ``Nat.succ) (mkRawNatLit (n - 1) :: stack)

/-- A numeral in the `OfNat.ofNat α (lit n) inst` spelling, when `α` is `Nat` or `Int` (N2): the `Nat` chain, or
`Int.ofNat` over it; `none` for any other type (the constant rule applies). -/
def ofNatNumeral? (e : Expr) : Option Discr :=
  if e.isAppOfArity ``OfNat.ofNat 3 then
    match e.getArg! 1 with
    | .lit (.natVal n) =>
      if (e.getArg! 0).isConstOf ``Nat then some (natNumeral n [])
      else if (e.getArg! 0).isConstOf ``Int then some (.label (.gr ``Int.ofNat) [mkRawNatLit n])
      else none
    | _ => none
  else none

/-- `spell`'s unfolding as the unifier has it (`liWithHintDb`), at the `instances` level (N9): a constant unfolds
when it is not `@[irreducible]`, when the database's state allows it (`LiHintDb.canUnfold`: the `Hint Opaque` set,
the classes of `typeclass_instances`, `Hint Projections Opaque`, `Hint Constants Opaque`) and when the dictionary's
layer unfolds it — a class field (what `.instances` transparency unfolds through `unfoldProjInst?`, the instance
projection then reduced by `whnfCore`; the unifier at `.default` through `unfoldDefault`) but NOT a structure's
projection function — upstream's own `Record` projection (`li_fst`, `ty_own`) or Coq's `fst`, a constant its net
reads as it is (`Everything` where transparent, `fst (a, b)` never `a`), where Lean's `@[reducible]` on every
structure projection reads `li_fst (li_pair a b)` to `a` and a pattern's `li_fst ?x` to `?x.1`
(the cost-99 `SimplifyGoal` extern, its pattern's `_.1ₗ` a projection of a hole, would survive every
place with a variable location) — and NOT an `@[implicit_reducible]`
definition that is no registered instance (Lean's status for `Nat.add`, `Nat.sub`, `Nat.mul`, `List.length` and the
like, and for a `def` of class type never registered), whose recursion on a literal or constructor argument read
`x + 3` to `Nat.succ (Nat.add x 2)` where a pattern's `?a + ?b` stops at `Nat.add ?a ?b` — pruned where the
syntactic matcher matches: upstream's net reduces nothing, `Nat.add x 3` is
`Everything` on its goal side (an evaluable constant) and `GRLabel Nat.add` on its pattern side, which is what the
label rule gives once the reading stops there (N9's reading is the class-method layer over the instances, never a
recursor's; `n + 1`, the dictionary's spelling of upstream's `S n`, is `everything` then where upstream has
`GRLabel S` — laxer, `N` only, on N9's row) — and NOT a definition whose unfolding is no plain delta-beta
(`plainUnfolding`: a definition by `match` or by structural recursion, whose unfolding `whnfCore` reduces on the spot
with the full `whnf` on the discriminant or the major premise — `isZ (2 + 3)` read to `0`, `isZ (x + 3)` by the
offset reading likewise, where the pattern's `isZ (?a + ?b)` stayed at the stuck matcher;
the same labels then as at `Nat.add`, upstream's, on both sides) — else `canUnfoldDefault` at `.instances` (the
reducible abbreviations and the instances), whatever transparency the call site holds:
with Lean's default configuration the reading would unfold what the unifier keeps folded (an instance registered
`hint_opaque`, a let-bound variable under `Hint Variables Opaque`). Each constant decided on is noted for the net's
cache, its instance registration among its standings (its body's shape and its `_sunfold` sibling are fixed at its
declaration: nothing to note for `plainUnfolding`). -/
def spellUnfold (db : LiHintDb) (cfg : Meta.Config) (ci : ConstantInfo) : CoreM Bool := do
  noteConsulted ci.name
  if ← isIrreducible ci.name then return false
  unless ← db.canUnfold ci do return false
  if let some pi ← getProjectionFnInfo? ci.name then return pi.fromClass
  if (← getReducibilityStatus ci.name) == .implicitReducible && !(← isInstance ci.name) then return false
  unless ← plainUnfoldingM ci do return false
  canUnfoldDefault { cfg with transparency := .instances } ci

/-- `whnf` under the database's configuration as the unifier has it, deciding at the `instances` level
(`spellUnfold`; `zetaDelta := false` under `Hint Variables Opaque`, as `liWithHintDb` sets it). The call runs at
`.default` transparency: Lean's `whnfMatcher` (`Meta/WHNF.lean`) keeps the ambient predicate there and swaps in
`canUnfoldAtMatcher` — its own `.instances` predicate with the match-pattern definitions, `OfNat.ofNat`, the `decEq`
family and the nested `dite`s — at `.reducible` and `.instances`, a reading inside a match discriminant the database
cannot configure and the cache cannot see (a status moved on a constant consulted
only there, the cached net reused where a fresh build would differ); at `.default` the discriminant is read under
the database's predicate like every other node and its constants are noted. The level is the predicate's, so the
transparency moves nothing else: the WF-recursor bump to `.all` and `unfoldProjInstWhenInstances?` (`.instances`'s
class-field route, `spellUnfold`'s clause) decide through it. The loop is Lean's `whnfImp` without its `reduceNat?`
step (the kernel's native `Nat` arithmetic on closed literals — `Nat.add 2 3` to `5`, `Nat.sub`, `Nat.mul`, `Nat.div`,
`Nat.beq`, … — which no unfolding predicate reaches: `withNatValue` refuses a free variable or a metavariable, so
`x + 3` stops at `Nat.add x 3` under `spellUnfold` while `2 + 3` would be folded past it):
`whnfCore` then `unfoldDefinition?` under the predicate, to a fixpoint; upstream's net reduces nothing, so a closed
`Nat.add` is `everything` on its goal side as `Nat.add x 3` is. The unifier folds such a node (`isDefEq` through
`whnf`): the net laxer there, `N` only. The loop's own steps fold none; inside `whnfCore` the full `whnf` — with
`reduceNat?` and `reduceRec`'s offset reading — still runs on the discriminant of a matcher application, on the
structure argument of a projection and on the major premise of a recursor application, and inside
`unfoldDefinition?` on a smart unfolding's recursive argument (`isZ (2 + 3)` read to
`0` through its matcher, `isZ (x + 3)` through the offset `Nat.succ (x + 2)`, where the pattern's `isZ (?a + ?b)`
stayed stuck). With the stop at a definition whose body carries a matcher, auxiliary-recursor, recursor or quotient
constant anywhere (`plainUnfolding`, `spellUnfold`'s clause; body-wide and not at the head alone:
`gArg n := Nat.succ (match n with …)` unfolded and the exposed match, spelled as
a sub-term, would reduce `gArg (2 + 3)` to `Nat.succ 0`'s path) those readings are reached only from a node that is
itself such an application — a `match`, a `casesOn`, a `.proj` written in the term (Coq's `Case` and `Fix`, N1's
territory) — never one a constant's unfolding exposed: a definition by `match` or by recursion, or carrying one, is
read as upstream reads its constant, unreduced. -/
partial def readWhnf (db : LiHintDb) (e : Expr) : MetaM Expr := do
  let read := withTransparency .default <| withCanUnfoldPred (spellUnfold db) <| loop e
  if db.variablesOpaque then withConfig (fun c => { c with zetaDelta := false }) read else read
where
  loop (e : Expr) : MetaM Expr := withIncRecDepth do
    let e ← whnfCore e
    match ← unfoldDefinition? e with
    | some e' => loop e'
    | none => return e

/-- The projection function of the structure `S`'s field `i`, when the host knows it. -/
def projFnOf (S : Name) (i : Nat) : CoreM (Option Name) := do
  let env ← getEnv
  let some info := getStructureInfo? env S | return none
  let some field := info.fieldNames[i]? | return none
  return getProjFnForField? env S field

/-- The parameters of the structure value `c : S ps`, read off its type at default transparency (the kernel's typing
of `Expr.proj S i c`; the type is not a node of the net, so the database's predicate is not consulted — but every
constant the reading decides on is noted for the cache as `spellUnfold` notes it: an alias type made
`[irreducible]` after the cache fills moves the label to the `proj S i 0` fallback, which the cached net could not
see): the stack an opaque projection constant carries before the value
(`label_of_opaque_constant`'s `None` arm) — the syntactic `Expr.proj` labelled as the constant form `S.a ps c`.
`none` under a binder (loose bound variables) or when the type does not reduce to `S` applied (the module's note:
the fallback's cases). -/
def projParams? (S : Name) (c : Expr) : MetaM (Option (List Expr)) := do
  let c ← instantiateMVars c
  if c.hasLooseBVars then return none
  let ty ← withCanUnfoldPred (fun cfg ci => do noteConsulted ci.name; canUnfoldDefault cfg ci) <| withDefault <|
    whnf (← instantiateMVars (← inferType c))
  unless ty.getAppFn.isConstOf S do return none
  return ty.getAppArgs.toList

/-- `whnf` under the unifier's configuration as `applyHint` runs it (`liWithHintDb`): `.default` transparency,
the predicate `@[irreducible]` first then the database's `LiHintDb.canUnfold`, `zetaDelta := false` under `Hint
Variables Opaque`; every constant decided on noted for the cache as `spellUnfold` notes it. Not the net's own reading
(`readWhnf`, the `instances` level): the unifier unfolds a plain definition where the net leaves it folded. -/
def unifierWhnf (db : LiHintDb) (e : Expr) : MetaM Expr := do
  let read := withTransparency .default <| withCanUnfoldPred (fun _ ci => do
    noteConsulted ci.name
    if ← isIrreducible ci.name then return false
    db.canUnfold ci) <| whnf e
  if db.variablesOpaque then withConfig (fun c => { c with zetaDelta := false }) read else read

/-- Whether `whnfCore`, as the unifier runs it (`unifierWhnf`'s configuration: `.default`, `@[irreducible]` then the
database's `canUnfold`, every constant noted), reduces the `Case` node `e` — a matcher, auxiliary-recursor, recursor
or quotient application whose scrutinees are `ss` — past its `Case`: a matcher's discriminants read by `whnfMatcher`
(`reduceMatcher?`), a recursor's major by the full `whnf` with `toCtorWhenK`, `toCtorIfLit`, `cleanupNatOffsetMajor`
and `toCtorWhenStructure` (`reduceRec`: `2 + 3` to a successor, a closed `Nat.add` or `Nat.beq` to its value, a
structure's eta, K), a quotient's by `reduceQuotRec`. An auxiliary recursor's unfolding to the primitive recursor on
the same major is no firing: a stuck `casesOn x` reads to `Nat.rec … x` and keeps the port's label for Coq's stuck
`CaseLabel` (decided directly: the discriminants' labels
would approximate it and miss the major's reading by `whnf`). An auxiliary recursor whose body is not a recursor application on the major reads as fired — `Nat.brecOn` at
this toolchain is `(Nat.brecOn.go t F).1` with `brecOn.go` a plain reducible definition, so `whnfCore`'s delta-beta
leaves a projection head, no `Case`, and a stuck `brecOn x` is `everything` under every database: laxer, `N` only, the
pairs kept and refused, on no shape the tree has (a node fires
only when the step past its `Case` was an iota, not a delta-beta to another head). -/
def caseFires (db : LiHintDb) (e : Expr) (ss : List Expr) : MetaM Bool := do
  let read := withTransparency .default <| withCanUnfoldPred (fun _ ci => do
    noteConsulted ci.name
    if ← isIrreducible ci.name then return false
    db.canUnfold ci) <| whnfCore e
  let r ← if db.variablesOpaque then withConfig (fun c => { c with zetaDelta := false }) read else read
  if r == e then return false
  match caseScrutinees? (← getEnv) r with
  | some ss' => return !(ss'.any fun s' => ss.any (· == s'))
  | none => return true

/-- Whether the structure value of an `Expr.proj` is metavariable-headed as the unifier reads it — `isDefEqSingleton`'s
`whnf s` under `applyHint`'s configuration (`unifierWhnf`: decided under the net's own
reading, `(wrap ?m).1` with `wrap` a plain definition would be no wildcard where the unifier reads `wrap ?m` to `?m` and
assigns, and `Pr ((wrap ?m).1)` would be pruned for `Pr (S.a Int y)` under a database with the projections opaque). -/
def projHeadIsMVar (db : LiHintDb) (c : Expr) : MetaM Bool := do
  let c ← instantiateMVars c
  if c.hasLooseBVars then return false
  return (← unifierWhnf db c).getAppFn.isMVar

/-- Lean's singleton rule (`isDefEqProj` → `isDefEqSingleton`, `Meta/ExprDefEq.lean`): on a non-class, non-recursive
structure with one field, `(?m …).1 =?= v` is solved as `?m := ⟨v⟩` at any transparency, no unfolding — so a
metavariable-headed `Expr.proj` of such a structure unifies with any term of the field's type whatever the
database's opacity, and the goal-side function makes it a wildcard. The structure's
class status is an input of the labelling and is noted for the cache like a consulted definition's (`Standing.isClass`;
`attribute [class] S` after the cache filled would leave a cached survivor the unifier refuses,
the singleton rule being off for a class); its constructor and field count are fixed at its declaration. -/
def singletonProj (db : LiHintDb) (S : Name) (c : Expr) : MetaM Bool := do
  let env ← getEnv
  noteConsulted S
  if isClass env S then return false
  let some ctor := getNonRecStructureCtor? env S | return false
  unless ctor.numFields == 1 do return false
  projHeadIsMVar db c

/-- A node as the dictionary spells upstream's term (N9): the metadata stripped (Coq's `Cast` looked through), a
constant-headed application or a projection read through `whnf` at `instances` transparency — the reducible
abbreviations and the instances: Lean's class-method, instance and abbreviation layer is the counterpart dictionary's
spelling of upstream's constants (`n ≤ m` is `LE.le Int Int.instLEInt n m` here and `Z.le n m` there, which only
the instance's unfolding shows — `whnfR` leaves it, instances being above `reducible`; `(3 : Int)` is `OfNat.ofNat
Int 3 _` here and `Zpos (xI xH)` there; the opaque set maps `Z.le` to `Int.le`), as `hintTypeR` reads an instance's
type through the abbreviation of a notation — under the database's configuration (`readWhnf`) — then eta-reduced
(`shrink_eta`). A variable, a metavariable, a sort, a binder, a literal are left as they are; a plain definition
(`tyexists`, `Int.le`) is never unfolded here, its opacity decides its label. -/
def spell (db : LiHintDb) (e : Expr) : MetaM Expr := do
  let e := flattenSpine e   -- the gate and the reading through `mdata` anywhere in the spine
  -- a sub-term under a binder (a product's body, a bound variable inside it) is left as it is: Coq's `Rel` is
  -- `Nothing`, and `whnf` does not read a term with loose bound variables
  let e ← if !e.hasLooseBVars && (e.getAppFn.isConst || e.isProj) then readWhnf db e else pure e
  return e.consumeMData.eta

/-- The goal side, `constr_val_discr env sigma ts t` (`btermdn.ml:95–133`) under the database's opacity, after
`shrink_eta` (the root's metadata — Coq's `Cast` — stripped, the lambda chain eta-reduced: `Expr.eta`), each node
spelled as the dictionary spells it (`spell`, N9). Coq's `Case` arm (`:124–129`) first, before any reading, on the
scrutinees (`caseScrutinees?`: what `whnfCore` reduces on, the spine flattened through `mdata`): `Everything` where
any scrutinee is `Everything` (a hole the unifier may assign, a let-bound variable, a lambda — Coq's `Evar` and
evaluable arms), and where the host's `whnfCore` fires the `Case` (`caseFires`: the major read by the full `whnf` —
a constructor, a numeral's constructor chain, `2 + 3` as a successor, a closed `Nat.add`, a structure's eta, K — as the
unifier reads it, laxer than Coq's `Construct` rule exactly where the unifier is laxer, the filter's invariant); a stuck
`Case` is left to the reading — the matcher constant's label with its stack under an opaque database, `everything`
under an evaluating one (N1). Were the reading to run first, `whnfCore`'s iota on a
constructor scrutinee, which no predicate stops, would label the node by its alternative where Coq's is `Everything`;
the firing approximated by the discriminants' labels — a constructor label
or `everything` — would miss `2 + 3`, a closed `Nat.add`, a mid-spine `mdata`. -/
partial def valDiscr (db : LiHintDb) (e : Expr) : MetaM Discr := do
  let e := flattenSpine e
  if let some ss := caseScrutinees? (← getEnv) e then
    for s in ss do
      if (← valDiscr db s) matches .everything then return .everything
    if ← caseFires db e ss then return .everything
  go [] (← spell db e)
where
  go (stack : List Expr) (e : Expr) : MetaM Discr := do
    match e with
    | .mdata _ b => go stack b
    | .app .. =>
      if let some d := ofNatNumeral? e then return d
      head (e.getAppArgs.toList ++ stack) e.getAppFn
    | _ => head stack e
  head (stack : List Expr) (f : Expr) : MetaM Discr := do
    match f with
    | .mdata _ b => go stack b
    | .app .. => go stack f
    | .proj S i c =>
      -- the singleton rule's wildcard, else the constant form's label through the `.const` arm (N4): `gr` with the
      -- parameters on the stack where the projection function is opaque, a wildcard where it unfolds
      if ← singletonProj db S c then return .everything
      match (← projFnOf S i), (← projParams? S c) with
      | some f, some ps => head (ps ++ c :: stack) (mkConst f)
      | _, _ => return .label (.proj S i 0) (c :: stack)
    | .const c _ =>
      match (← getEnv).find? c with
      | some (.inductInfo _) | some (.ctorInfo _) => return .label (.gr c) stack
      | _ =>
        if ← evaluableConst db c then return .everything
        -- an opaque projection function included (N4): upstream's non-primitive projection constant, its
        -- parameters on the stack (`label_of_opaque_constant`'s `None` arm)
        return .label (.gr c) stack
    | .fvar x =>
      let d ← x.getDecl
      if d.isLet && !db.variablesOpaque then return .everything else return .label (.var x) stack
    | .forallE _ d b _ => return .label .prod [d, b]
    | .lam .. => return .everything
    | .sort _ => return .label .sort []
    | .mvar _ => return .everything
    | .lit (.natVal n) => return natNumeral n stack
    | .lit (.strVal _) => return .nothing
    | .bvar _ | .letE .. => return .nothing

/-- The pattern side of an extern, `constr_pat_discr_syntactic` (`btermdn.ml:169–190`): transparency ignored, a
constant a label whatever its opacity (a projection function's with its parameters, N4; a syntactic `Expr.proj` as
the constant form), `prod` and `sort` only unapplied, every other shape (a hole, a lambda, a bound variable, a
projection of a hole) a wildcard — returned as `nothing`, the wildcard of the pattern side; the nodes spelled under
the database's configuration as the goal side's are (N9), the pattern's holes metavariables so that the reading
goes through them as it goes through the goal's terms (`hintPath`); a `match`, `casesOn` or recursor application
`None` before any reading, as `PCase` and `PFix` are (`:169–190`: the
matcher constant's label there would prune a goal whose match on a constructor the unifier reduces). -/
partial def patDiscrSyntactic (db : LiHintDb) (e : Expr) : MetaM Discr := do
  let e := flattenSpine e   -- the `Case` test and the gate through `mdata` anywhere in the spine
  if (caseScrutinees? (← getEnv) e).isSome then return .nothing
  go [] (← spell db e)
where
  go (stack : List Expr) (e : Expr) : MetaM Discr := do
    match e with
    | .mdata _ b => go stack b
    | .app .. =>
      if let some d := ofNatNumeral? e then return d
      head (e.getAppArgs.toList ++ stack) e.getAppFn
    | _ => head stack e
  head (stack : List Expr) (f : Expr) : MetaM Discr := do
    match f with
    | .mdata _ b => go stack b
    | .app .. => go stack f
    | .proj S i c =>
      -- a projection of a hole is a wildcard: the extern is matched syntactically, and a node whose reading stops
      -- at a hole instance (`?inst.1 ?a ?b`, the spelling of `?a ≤ ?b` at an unknown type) spells to any head on
      -- the goal side; otherwise the constant form's label
      if ← projHeadIsMVar db c then return .nothing
      match (← projFnOf S i), (← projParams? S c) with
      | some f, some ps => head (ps ++ c :: stack) (mkConst f)
      | _, _ => return .label (.proj S i 0) (c :: stack)
    | .const c _ => return if nonPlainConst (← getEnv) c then .nothing else .label (.gr c) stack
    | .fvar x => return .label (.var x) stack
    | .forallE _ d b _ => return if stack.isEmpty then .label .prod [d, b] else .nothing
    | .sort _ => return if stack.isEmpty then .label .sort [] else .nothing
    | .lit (.natVal n) => return natNumeral n stack
    | _ => return .nothing

/-- The trie (`dn.ml`): the entries at a node, the edges by key. -/
inductive Trie where
  | node (entries : Array Nat) (edges : Array (Key × Trie))
  deriving Inhabited

def Trie.empty : Trie := .node #[] #[]

def Trie.entries : Trie → Array Nat
  | .node es _ => es

def Trie.edges : Trie → Array (Key × Trie)
  | .node _ es => es

/-- `Trie.next tm lbl`: the sub-trie of the edge `k`, if any. -/
def Trie.next (t : Trie) (k : Key) : Option Trie :=
  (t.edges.find? fun (k', _) => k' == k).map (·.2)

/-- The path of a pattern (`dn.ml:48–62` `path_of`): preorder, the key of each node followed by its sub-terms' paths;
`depth` the bound (`bounded_constr_pat_discr`: at 0 a wildcard, a sub-term one less). -/
partial def pathOf (discr : Expr → MetaM Discr) (e : Expr) (depth : Nat := netDepth) : MetaM (List Key) := do
  if depth == 0 then return [none]
  match ← discr e with
  | .nothing | .everything => return [none]
  | .label l args =>
    let rest ← args.mapM fun a => pathOf discr a (depth - 1)
    return some (l, args.length) :: rest.flatten

/-- `Dn.add`: the entry `i` at the end of `path`. -/
partial def Trie.insert (t : Trie) (path : List Key) (i : Nat) : Trie :=
  match path, t with
  | [], .node es edges => .node (es.push i) edges
  | k :: rest, .node es edges =>
    match edges.findIdx? (fun (k', _) => k' == k) with
    | some j => .node es (edges.modify j fun (k', sub) => (k', sub.insert rest i))
    | none => .node es (edges.push (k, Trie.empty.insert rest i))

/-- `skip_arg n tm` (`dn.ml:67–76`): every edge, a label edge adding its arity to what is still to skip. -/
partial def Trie.skipArg (n : Nat) (t : Trie) : List Trie :=
  if n == 0 then [t]
  else t.edges.toList.flatMap fun (k, sub) =>
    match k with
    | none => sub.skipArg (n - 1)
    | some (_, m) => sub.skipArg (n - 1 + m)

/-- `Dn.lookup` (`dn.ml:78–88`) with the bound (`bounded_constr_val_discr`: at depth 0 `Nothing`): the entries at the
nodes the goal's labels reach — `nothing` the wildcard edge, a label the wildcard edge and its own followed through
the sub-terms, `everything` every edge. -/
partial def Trie.lookup (t : Trie) (discr : Expr → MetaM Discr) (e : Expr) (depth : Nat := netDepth) :
    MetaM (Array Nat) := do
  let nodes ← lookrec e depth t
  let mut out := #[]
  let mut seen : Std.HashSet Nat := {}
  for n in nodes do
    for i in n.entries do
      unless seen.contains i do seen := seen.insert i; out := out.push i
  return out
where
  tmOf (t : Trie) (k : Key) : List Trie := match t.next k with | some sub => [sub] | none => []
  lookrec (e : Expr) (depth : Nat) (t : Trie) : MetaM (List Trie) := do
    if depth == 0 then return tmOf t none
    match ← discr e with
    | .nothing => return tmOf t none
    | .everything => return t.skipArg 1
    | .label l v =>
      let mut acc := tmOf t (some (l, v.length))
      for c in v do
        let mut next := []
        for tm in acc do next := next ++ (← lookrec c (depth - 1) tm)
        acc := next
      return tmOf t none ++ acc

end RefinedC.Search
