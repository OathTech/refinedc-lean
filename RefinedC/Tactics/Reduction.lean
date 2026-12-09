import RefinedC.Lithium
import RefinedC.Tactics.NatNormal

/-!
# The `simpl` counterpart: Coq's `simpl` on a term — the
dictionary's entry — `dsimp` with no lemmas and the builtin simprocs less the silenced ones,
and the projection, `Arguments … /`, fixpoint, literal-map, `match` and `bif` rules at every subterm, the two passes to a
fixpoint (`simplTactic`), registered into `li_simpl_ref`, which the port's `liSimplExpr` reads: the goal (`liSimplTac`),
every hypothesis (`liSimplAll`, `cbn … in *|-`). Rule (c) applies to any definition not
`simpl never` (upstream's rule in full — its
other half the scrutinee δ, `liReduceScrutineeDelta`), the counterpart criterion kept for class projections; the list fixpoints are those the dictionary's list
rows name, rule (c) through a conditional body; the `Nat` pass runs before the literal arithmetic where each rewrite is a conversion the host checks, the
first-argument shapes left as they came, a Lean-forced observable difference. The list rows are under Coq's `Arguments`, the elimination-constant criterion is Rocq's
`compute_constant_elimination`. The Lean-side silencing table (it names Lean simprocs, not upstream facts)
is a list here, not an environment extension with a registration
command: an `initialize`d extension cannot be read by a command of its own module.
-/

namespace RefinedC.Tactics
open Lean Meta Elab Tactic RefinedC.Lithium

/-! The silenced simprocs. stdpp's `Arguments … : simpl never` on the integer operations (`numbers.v:514–518`: `Z.of_nat`, `Z.mul`, `Z.add`,
`Z.sub`) and Lithium's `base.v:31–39` (`mult`, `Z.testbit`, the shifts of `Z`, `N` and `Pos`) through the dictionary
(Coq's `simpl` leaves `(1 + 1)%Z` and `Z.of_nat 1` where it computes nat `1 + 1`). Lean
computes closed arithmetic through `dsimp`'s builtin simprocs, so such a registration names the simproc that computes
the counterpart and the `simpl` counterpart runs without it: `Z.add`/`Z.sub`/`Z.mul` ↦ `Int`'s `+`/`-`/`*`,
`Int.reduceAdd`/`reduceSub`/`reduceMul`; `Z.of_nat` ↦ `Nat.cast` into `Int` and `Int.ofNat`, `Int.reduceNatCast`,
`Int.reduceNatCast'`, `Int.reduceOfNat`; `mult` ↦ `Nat`'s `*`, `Nat.reduceMul` (nat `+` has no registration, as the
upstream's); `N.shiftl`/`N.shiftr` ↦ `Nat.shiftLeft`/`shiftRight`, `Nat.reduceShiftLeft`/`reduceShiftRight`; `Z.testbit`,
`Z.shiftl`, `Z.shiftr` ↦ `RefinedC.Caesium.Z.testbit`/`shiftl`/`shiftr`, definitions no simproc computes and the projection
rule never unfolds (registered for the record, in effect already); `Pos.shiftl`/`Pos.shiftr` have no counterpart (no
positive type); `apply_dfun` (`base.v:290`) is not mirrored. stdpp's `Arguments lookup/insert … !_ !_ / : simpl
nomatch` (`base.v:1316, 1343`), unfolded only on a constructor map, which no goal of the theories holds: iris-lean's
`PartialMap.get?`/`insert` registered as never. The rest of stdpp's list (`numbers.v:512–536`: `Z.opp`, `Z.pow`,
`Z.to_nat`, `Z.quot`, `Z.rem`, `Z.div`, `Z.modulo`, …) at the dictionary's cores
(upstream's `simpl` leaves `- - (3)`, `(2 ^ 3)%Z`, `Z.to_nat 7`, ``7 `quot` 2`` and
`max_int size_t `quot` 2`): `Z.opp` ↦ `Int`'s `-`, `Int.reduceNeg`; `Z.pow` ↦ `RefinedC.Caesium.Z.pow` over `Int`'s `^`,
`Int.reducePow`; `Z.to_nat` ↦ `Int.toNat`, `Int.reduceToNat`; `Z.quot`/`rem`/`div`/`modulo` ↦ `RefinedC.Caesium.Z.quot`/`rem`/
`div`/`modulo` over `Int.tdiv`/`tmod`/`fdiv`/`fmod`, `Int.reduceTDiv`/`reduceTMod`/`reduceFDiv`/`reduceFMod`. The
port's own definitions among those spellings (`RefinedC.Caesium.Z.quot`, …, `RefinedC.Caesium.Z.to_nat`, the `abbrev`s `Z.lor`/`land`/
`lxor`/`lnot`) are rule (c)'s elimination constants through their cores' matchers, which upstream's directive stops
and only the `simpl never` table can (`liSimplNever`, the port's registrations). -/
def liSimplNeverSimprocs : List Name :=
  [``Int.reduceAdd, ``Int.reduceSub, ``Int.reduceMul, ``Int.reduceNatCast, ``Int.reduceNatCast', ``Int.reduceOfNat, ``Nat.reduceMul, ``Nat.reduceShiftLeft, ``Nat.reduceShiftRight,
   ``Int.reduceNeg, ``Int.reducePow, ``Int.reduceToNat, ``Int.reduceTDiv, ``Int.reduceTMod, ``Int.reduceFDiv, ``Int.reduceFMod]

/-- Coq's `simpl` on a projection applied to a transparent constant: δ on the constant when ι follows — the instance
unfolds to its constructor and the projection takes the field, so `(SG.simplify_goal_proof T).i2p_P` reduces to the
registered lemma's statement, the step every derivation needs (the dictionary's `simpl` entry
has the diagnosis). Mechanism: on a projection function applied to a major argument that `whnf` at default
transparency (Coq's transparent constants: every definition but an `@[irreducible]` one, instances included, which
are `implicitReducible`, below `whnfR`) brings to a constructor application, the field applied to the remaining
arguments and β-reduced, revisited. The criterion: only a projection of a class or
record that is the counterpart of an upstream class or record reduces — one declared under a namespace of the port or of
iris-lean (`liIsCounterpartStructure`); Lean core's and Std's classes (`OfNat`, `HAdd`, `Ord`, `BEq`, `Inhabited`,
`Decidable`, …) are the host's spelling of Coq's definitions and constructors, which `simpl` leaves applied, so their
projections never reduce (`compare a b`, `default`, `a == b`, `(1 : Int)`, `x + 1` stay as spelled). Among the
counterparts, a projection registered `simpl never` (`liSimplNever`, the table above) and a parent projection
(`BI.toBIBase`: the Lean encoding of a flat Coq record, no reduction Coq's `simpl` makes) are left. The criterion's
predicates (`liCounterpartNamespaces`, `liIsCounterpartName`, `liIsCounterpartStructure`) live in `NatNormal.lean`, which
the pass's δ oracle shares. -/
def liReduceInstanceProj (e : Expr) : MetaM TransformStep := do
  let some fnName := e.getAppFn.constName? | return .continue
  let env ← getEnv
  if liSimplNever env fnName then return .continue
  let some info ← getProjectionFnInfo? fnName | return .continue
  let args := e.getAppArgs
  unless args.size > info.numParams do return .continue
  let structName := fnName.getPrefix
  unless liIsCounterpartStructure structName do return .continue
  if let some sinfo := getStructureInfo? env structName then
    if let some field := sinfo.fieldNames[info.i]? then
      if (isSubobjectField? env structName field).isSome then return .continue
  let s' ← withDefault <| whnf args[info.numParams]!
  unless s'.isAppOf info.ctorName do return .continue
  let .ctorInfo ci ← getConstInfo info.ctorName | return .continue
  let sargs := s'.getAppArgs
  unless sargs.size == ci.numParams + ci.numFields do return .continue
  let field := sargs[ci.numParams + info.i]!
  return .visit (mkAppN field (args.extract (info.numParams + 1) args.size)).headBeta

/-- The host's spellings of the stdlib list fixpoints the dictionary maps (`fold_right` ↦ `List.foldr`, `fold_left` ↦
`List.foldl`, `map`/`f <$> l`/`l.*1`/`l.*2` ↦ `List.map`, `app`/`++` ↦ `List.append` through core's `HAppend`/`Append`
instances, `zip_with`/`zip` ↦ `List.zipWith`/`List.zip`, `length` ↦ `List.length`): fixpoints on the list(s) in both
hosts, so Coq's `simpl` and the fixpoint rule agree on them — unfolded on a constructor list, left applied on a variable
one. Core's other recursive definitions (`Nat.add`, recursing on the other
argument than Coq's) stay, the simprocs computing their literal cases. -/
def liCoreListFixpoints : List Name :=
  [``List.foldr, ``List.foldl, ``List.map, ``List.append, ``List.zipWith, ``List.zip, ``List.length,
   -- the rest of the dictionary's list rows — `list_insert` (`<[i := x]> l`) ↦
   -- `List.set`, `omap`/`mjoin` ↦ `filterMap`/`flatten`, `sum_list` ↦ `sum` (its `foldr`), `replicate`, `seq` ↦
   -- `range'`, `rev` ↦ `reverse` (through `reverseAux`), `take`, `drop`, `head` ↦ `head?`, `tail`, `resize` ↦
   -- Batteries' `takeD` — Coq's `simpl` contracting each on a constructor list (`<[1 := 9]> [1; 2; 3]` is
   -- `[1; 9; 3]`, `<[0 := 9]> (x :: l)` is `9 :: l`, `<[1 := 9]> l` stays), each under upstream's `Arguments`
   -- behaviour (`liListRowGuard`; `mapM` dropped: the host's `List.mapM` is a front over
   -- `mapM.loop`, Coq's `mapM Some (x :: l)` unfolds to `mapM Some l ≫= …`, no spelling of which the counterpart gives)
   ``List.set, ``List.filterMap, ``List.flatten, ``List.sum, ``List.replicate, ``List.range', ``List.reverse,
   ``List.reverseAux, ``List.take, ``List.drop, ``List.head?, ``List.tail, ``List.takeD]

/-- A literal list: `[]` or a `::` whose tail is one. -/
partial def liLiteralList (l : Expr) : Bool :=
  let l := l.consumeMData
  l.isAppOfArity ``List.nil 1 || (l.isAppOfArity ``List.cons 3 && liLiteralList (l.getArg! 2))

/-- Upstream's `Arguments` behaviours on the list rows: stdpp's `take`/`drop` are
`!_ !_ /` (`list_basics.v:25–26`) — unfolded only when the count and the list both evaluate to constructors (`take 1 (x ::
l)` is `x :: take 0 l`, `take 0 l` stays), where the host's smart unfolding of `take 0 l` would give `[]`; stdpp's
`resize n y l` recurses on the list and then matches the count (`resize 1 0 (x :: l)` is `x :: resize 0 0 l`, `resize 1
0 l` stays), where Batteries' `takeD` recurses on the count: both constructors required; `rev (x :: l)` is `rev l ++
[x]` and `sum_list (x :: l)` is `x + sum_list l`, where the host's smart unfolding gives `reverseAux l [x]` and `x + foldr
(· + ·) 0 l` — the contraction without the refolding: `reverse`, `reverseAux` and
`sum` restricted to a literal list (`rev [a; b]` is `[b; a]`, `sum_list [a; b]` is `a + (b +
0)` on both sides; the variable-tail shapes a recorded difference). -/
def liListRowGuard (c : Name) (args : Array Expr) : MetaM Bool := do
  let ctorAt (i : Nat) : MetaM Bool := do
    let some a := args[i]? | return false
    isConstructorApp (← whnfR (← instantiateMVars a))
  if c == ``List.take || c == ``List.drop || c == ``List.takeD then return (← ctorAt 1) && (← ctorAt 2)
  if c == ``List.reverse || c == ``List.reverseAux then return args[1]?.any liLiteralList
  if c == ``List.sum then return args[3]?.any liLiteralList
  -- a fixpoint of the project being checked (`liCarriedFixpoint`): Coq's `simpl` contracts a `Fixpoint` only when its
  -- recursive argument is constructor-headed, where the host's smart unfolding also fires on `n + 1` (Coq's `n + 1` is
  -- a stuck `Nat.add`); so the structural argument must be a constructor application or a literal as it stands
  unless liIsCounterpartName c || liCoreListFixpoints.contains c do
    if let some i ← getStructuralRecArgPos? c then return ← ctorAt i
  return true

/-- The memo of `liProjectModules`: the main module, the number of imported modules, the answer. -/
initialize liProjectModulesCache : IO.Ref (Option (Name × Nat × Array Bool)) ← IO.mkRef none

/-- For each imported module, whether it belongs to the project being checked: it is not a module of the library
(`RefinedC.…`) and its import closure reaches one — a generated module, a side file, a test; the criterion of
`RefinedC/Search/Hint.lean`'s `moduleRegion?` for a consumer. A dependency (Lean core, Std, Batteries, Mathlib,
iris-lean) cannot import the library, so it is told by that, not by a list of prefixes. The modules are in import
order, a module after its imports, so one pass over the direct imports suffices. -/
def liProjectModules : CoreM (Array Bool) := do
  let env ← getEnv
  let names := env.header.moduleNames
  if let some (m, n, r) ← liProjectModulesCache.get then
    if m == env.header.mainModule && n == names.size then return r
  let mut reaches : Array Bool := #[]
  let mut own : Array Bool := #[]
  for i in [0:names.size] do
    let library := (`RefinedC).isPrefixOf names[i]!
    let r := library || env.header.moduleData[i]!.imports.any fun imp =>
      (env.getModuleIdx? imp.module).any fun j => reaches[j.toNat]?.getD false
    reaches := reaches.push r
    own := own.push (r && !library)
  liProjectModulesCache.set (some (env.header.mainModule, names.size, own))
  return own

/-- The fixpoints rule (b) contracts: a counterpart's, a stdlib list fixpoint of the dictionary's rows (core's other
recursive definitions, `Nat.add` among them, stay — the simprocs and the pass own their literal cases), or
[USER 2026-11-26] a definition of the project being checked (`liProjectModules`, and the current module unless it is
the library's): a recursive specification function of a side file is a `Fixpoint` of the user's, which Coq's `simpl`
contracts on a constructor like any other. The dependencies' fixpoints stay as before, and the `simpl never` table is
read after this criterion at both of its uses. The scrutinee δ and the projection rule keep the counterpart
criterion. Such a fixpoint contracts only on a constructor-headed recursive argument (`liListRowGuard`). -/
def liCarriedFixpoint : CoreM (Name → Bool) := do
  let env ← getEnv
  let own ← liProjectModules
  let mainOwn := !(`RefinedC).isPrefixOf env.header.mainModule
  return fun c => liIsCounterpartName c || liCoreListFixpoints.contains c ||
    match env.getModuleIdxFor? c with
    | some i => own[i.toNat]?.getD false
    | none => mainOwn && env.contains c

/-- Coq's `simpl` on a fixpoint: a `Fixpoint` applied to a constructor in its principal argument unfolds and
ι-reduces, and stays applied when the match would be stuck — the host's smart unfolding (`unfoldDefinition?`, `none`
when the unfolded match does not reduce) of a recursive definition (`hasSmartUnfoldingDecl`) declared under a
counterpart namespace, less the `simpl never` set; a reducible abbreviation over one (iris-lean's `bigSepL` over
`bigOpL`, the host's spelling of upstream's notation `big_sepL := big_opL bi_sep`) unfolded to reach it, kept only when
the fixpoint then reduces; the stdlib's list fixpoints at their host spellings (`liCoreListFixpoints`) under the same
rule. Core's other recursive definitions (`Nat.add`) stay, the simprocs computing the literal cases the
upstream computes (the dictionary's `simpl` entry). Upstream's `simpl` reduces
`big_sepL2` on `[arg_out]`/`[…]` to `own arg_out ∶ … ∗ emp` and on `[]`/`[]` to `emp`.

The chain (`tfree`'s side condition `sum_list [ly_size (it_layout size_t); ly_size void*]`, which
Coq's `simpl in *` computes to `16`): Rocq 9.1's `compute_constant_elimination` (`pretyping/tacred.ml:382–421`) reads a
constant's body by a β-ι-ζ whd with δ deactivated and then one δ of a constant transparent in `reds_never` (the
transparent state less the `simpl never` set, `make_reds :703–719`), repeated, so a chain of such constants ending in a
`fix` is one elimination constant (`EliminationFix`): stdpp's `sum_list` is the notation `sum_list_with id`, whose body
is the bare `fix go` — and the host's `List.sum` spelling is one too under that rule (`mysum := fold_right
Nat.add 0`: the whd β-reduces the outer lambdas before the `Fix` is seen). The
dictionary spells it `RefinedC.Caesium.sum_list`, an `abbrev` over the host's `List.sum`, itself `foldr (· + ·) 0` — an
abbreviation over a wrapper over the fixpoint, not one abbreviation with the fixpoint
directly beneath (as `bigSepL` over `bigOpL`). So the rule is re-applied to the unfolding, as far as this rule's own domain
reaches — a reducible abbreviation or a row of `liCoreListFixpoints` at each level, `liSimplNever` read at each (Rocq's
`reds_never`), never a plain `def`: `RefinedC.Caesium.max_list`, a `def` over `List.foldr max 0` by the dictionary's convention (a
local definition where core has no operation), stays folded where Coq's `max_list_with` contracts, an open shape — each row's `Arguments` guard read at its own head
(`liListRowGuard` at `List.sum`: a literal list), and the
term left folded, the abbreviation intact, when the chain ends in no contraction (`sum_list (x :: l)` stays;
never a quietly unfolded abbreviation). The same chain carries the dictionary's other abbrevs over a row's
wrapper (`rev` over `reverse` over `reverseAux`). Terminating: each step unfolds a definition, which names only earlier
ones. -/
partial def liReduceFixpoint (carried : Name → Bool) (e : Expr) : MetaM TransformStep := do
  let some fnName := e.getAppFn.constName? | return .continue
  let env ← getEnv
  let unfoldFix (e : Expr) : MetaM (Option Expr) := do
    let some c := e.getAppFn.constName? | return none
    unless carried c && !liSimplNever env c && hasSmartUnfoldingDecl env c do return none
    unless ← liListRowGuard c e.getAppArgs do return none
    unfoldDefinition? e
  if let some e' ← unfoldFix e then return .visit e'
  -- `++`: the host's spelling of stdlib's `app`, core's `HAppend`/`Append` instances over `List.append` — reached at
  -- the instances' transparency, the fixpoint then unfolded when it reduces, the `++` kept as it is otherwise
  if fnName == ``HAppend.hAppend || fnName == ``Append.append then
    let e1 ← withTransparency .instances (whnf e)
    if let some e' ← unfoldFix e1 then return .visit e' else return .continue
  unless carried fnName && !liSimplNever env fnName && ((← isReducible fnName) || liCoreListFixpoints.contains fnName) do
    return .continue
  unless ← liListRowGuard fnName e.getAppArgs do return .continue
  let some e1 ← unfoldDefinition? e | return .continue
  let e1 := e1.headBeta
  if let some e' ← unfoldFix e1 then return .visit e'
  -- the chain: the abbreviation's unfolding is a wrapper of the rows or a further abbreviation — the rule again,
  -- its result the contraction or nothing (the abbreviation stays folded)
  liReduceFixpoint carried e1

/-- A literal list of pairs whose keys are closed terms (no variable, no metavariable, no bound variable; the values
free): `[(k₁, v₁), …, (kₙ, vₙ)]`. -/
partial def liLiteralKeyedPairs (l : Expr) : Bool :=
  let closed (x : Expr) : Bool := !x.hasFVar && !x.hasMVar && !x.hasLooseBVars
  let l := l.consumeMData
  if l.isAppOfArity ``List.nil 1 then true
  else if l.isAppOfArity ``List.cons 3 then
    let p := (l.getArg! 1).consumeMData
    p.isAppOfArity ``Prod.mk 4 && closed (p.getArg! 2) && liLiteralKeyedPairs (l.getArg! 2)
  else false

/-- Compute a lookup in a literal map as in upstream's `simpl`. Weak-head
reduction handles `list_to_map`. For an insert chain, literal keys suggest
a result; the actual lookup and insertion instances must compute to it. -/
def liReduceMapLookup (e : Expr) : MetaM TransformStep := do
  unless e.isAppOfArity ``RefinedC.Caesium.Lookup.lookup 7 do return .continue
  let k := (e.getArg! 5).consumeMData
  let m := (e.getArg! 6).consumeMData
  unless !k.hasFVar && !k.hasMVar && !k.hasLooseBVars do return .continue
  if m.isAppOf ``RefinedC.Caesium.list_to_map && liLiteralKeyedPairs m.appArg! then
    let r ← whnf e
    if r.isAppOfArity ``Option.some 2 || r.isAppOfArity ``Option.none 1 then return .visit r else return .continue
  -- the insert chain `<[kₙ := vₙ]> (… (<[k₁ := v₁]> ∅))` — the fold's result, which rule (c) through `list_to_map`'s
  -- wrapper now exposes as Coq's `simpl` does, and the code maps' own spelling — with the keys closed string literals:
  -- the newest insert first, the first key equal to `k` syntactically (Coq's `gmap_lookup` on the keys' encodings),
  -- `∅` the end; a key that is no literal stays (the host's `whnf` cannot look the tree up)
  match ← liChainLookup? k m (← inferType e) with
  | some r =>
    if !e.hasLooseBVars && (← withNewMCtxDepth (liIsConvertible e r)) then return .visit r
    return .continue
  | none => return .continue
where
  /-- One insert of the chain at its host spellings: the key, the value, the rest (as `compute_map_lookup` reads them). -/
  insert? (m : Expr) : Option (Expr × Expr × Expr) :=
    let m := m.consumeMData
    if m.isAppOfArity ``RefinedC.Caesium.MapInsert.insert 7 then some (m.getArg! 4, m.getArg! 5, m.getArg! 6)
    else if m.isAppOfArity ``Insert.insert 4 && (m.getArg! 2).consumeMData.isAppOfArity ``Prod.mk 4 then
      let p := (m.getArg! 2).consumeMData
      some (p.getArg! 2, p.getArg! 3, m.getArg! 3)
    else if m.isAppOfArity ``Std.ExtTreeMap.insert 7 then some (m.getArg! 5, m.getArg! 6, m.getArg! 4)
    -- iris-lean's `PartialMap.insert m k v` (`{M} {K} [inst] {V} m k v`): the fold of `ofList`, `list_to_map`'s body
    else if m.isAppOfArity ``Iris.Std.PartialMap.insert 7 then some (m.getArg! 5, m.getArg! 6, m.getArg! 4)
    else none
  strLit? (e : Expr) : Option String := match e.consumeMData with | .lit (.strVal s) => some s | _ => none
  liChainLookup? (k m ty : Expr) : MetaM (Option Expr) := do
    let some ks := strLit? k | return none
    let mut m := m.consumeMData
    for _ in [0:10000] do
      if let some (k', v, rest) := insert? m then
        let some ks' := strLit? k' | return none
        if ks' == ks then return some (← mkAppM ``Option.some #[v])
        m := rest.consumeMData
      else if m.isAppOf ``EmptyCollection.emptyCollection then
        let some vty := (← whnfD ty).app1? ``Option | return none
        return some (← mkAppOptM ``Option.none #[some vty])
      else return none
    return none

/-- A `Decidable p` instance's verdict by evaluation — `decide p` under the instance `whnfD`'d to `true`/`false` (the
instance computing, as upstream's `Decision` instances compute under δι) — with the proof the branch takes: `p` by
`of_decide_eq_true`, `¬p` by `of_decide_eq_false`, each on `rfl` (the kernel checks the evaluation). Since Lean 4.35.0
`Decidable p` is the structure `⟨decide, reflects_decide⟩` and `isTrue`/`isFalse` are abbreviations of its constructor,
so the shape after `whnf` is not the verdict. `none` when the
instance does not compute (a variable's `decide (x < 2)` stays, as upstream's `bool_decide (x < 2)` does). -/
def liDecideEval (p inst : Expr) : MetaM (Option (Bool × Expr)) := do
  let d ← withDefault <| whnf (mkApp2 (mkConst ``Decidable.decide) p inst)
  match d.consumeMData with
  | .const ``Bool.true _ => return some (true, mkApp3 (mkConst ``of_decide_eq_true) p inst (← mkEqRefl (mkConst ``Bool.true)))
  | .const ``Bool.false _ => return some (false, mkApp3 (mkConst ``of_decide_eq_false) p inst (← mkEqRefl (mkConst ``Bool.false)))
  | _ => return none

/-- Coq's ι on `if b then x else y` (a `match` on `bool`) with `b` a constructor: the host's `cond` (`bif`), the
spelling of upstream's `if` in the port's statements (`simpl_impl_unsafe_impl`'s `bif changed then … else …`,
instantiated by the search), reduced when its scrutinee is `true` or `false` syntactically — as far as the counterpart's
own passes have brought it, as Coq's `simpl` reduces the scrutinee before the `match` (`ite`/`dite`, the spelling
of `if decide …`, have the host's `dreduceIte`/`dreduceDIte` in the builtin set). -/
def liReduceCond (e : Expr) : MetaM TransformStep := do
  if e.isAppOf ``cond && e.getAppNumArgs ≥ 4 then
    let args := e.getAppArgs
    let branch ← match args[1]!.consumeMData with
      | .const ``Bool.true _ => pure args[2]!
      | .const ``Bool.false _ => pure args[3]!
      | _ => return .continue
    return .visit (mkAppN branch (args.extract 4 args.size)).headBeta
  -- Coq's δι on `if decide P then … else …` once `decide P` computes (`min`'s
  -- `if true = true then typed_stmt … else …` — the typing's `if b' then` on a `bool`, the host's `ite (b' =
  -- true)` — must not be left standing; probed under the switch: `simpl` turns `if bool_decide (true = true) then 1 = 1 else 2 = 3`
  -- and `if bool_decide (1 < 2) then …` into `1 = 1`): the host's `ite`/`dite` (the spelling of `if decide P then`)
  -- and `decide P` (the spelling of `bool_decide P`) whose `Decidable` instance `whnf`s to `isTrue h`/`isFalse h` — the
  -- host's spelling of upstream's `Decision` instances, computing where upstream's do — reduced to the branch (the
  -- proof `h` given to `dite`'s) or to `true`/`false`; a stuck instance (`decide (x < 2)` on a variable) left, as the
  -- upstream's `simpl` leaves `bool_decide (x < 2)`
  -- since Lean 4.35.0 `Decidable p` is the structure `⟨decide, reflects_decide⟩` (`isTrue`/`isFalse` abbreviations of
  -- its constructor), so the instance's verdict is its `decide` field evaluated (`whnfD`, the instance computing as the
  -- upstream's `Decision` instance does under δι) and the branch's proof `of_decide_eq_true`/`of_decide_eq_false` on it
  -- (a proof, irrelevant to the result)
  let decided (p inst : Expr) : MetaM (Option (Bool × Expr)) := do liDecideEval p (← instantiateMVars inst)
  if (e.isAppOf ``ite || e.isAppOf ``dite) && e.getAppNumArgs ≥ 5 then
    let args := e.getAppArgs
    let some (b, h) ← decided args[1]! args[2]! | return .continue
    let branch := if b then args[3]! else args[4]!
    let branch := if e.isAppOf ``dite then mkApp branch h else branch
    return .visit (mkAppN branch (args.extract 5 args.size)).headBeta
  if e.isAppOfArity ``Decidable.decide 2 then
    let some (b, _) ← decided (e.getArg! 0) (e.getArg! 1) | return .continue
    return .visit (mkConst (if b then ``Bool.true else ``Bool.false))
  return .continue

/-- Coq's βζ at the head before the ι-redex (`whd_simpl_stack`): the unfolded body β-reduced, its head `let`s
instantiated (a `let z := 1 in match o with …` body computes under upstream's `simpl`). -/
partial def liHeadBetaZeta (e : Expr) : Expr :=
  let e := e.headBeta
  if e.isLet then liHeadBetaZeta (e.letBody!.instantiate1 e.letValue!) else e

/-- Class 2 from `MetaM` (the port's `liUnsupported` is `TacticM`'s; the same tag, the same text). -/
def liUnsupportedM {α : Type} (what : MessageData) : MetaM α := do
  throw (Exception.error .missing (.tagged liUnsupportedTag (← addMessageContext m!"unsupported capability: {what}")))

/-- The memo of `liEliminationConstant` (without it `min`'s proof goes through the
descent on every constant occurrence of every `simpl` call and does not finish). -/
initialize liEliminationConstantCache : IO.Ref (NameMap Bool) ← IO.mkRef {}

/-- Rocq 9.1's `compute_constant_elimination` (`pretyping/tacred.ml:382–421`), its `srec` on a constant's value: under
the binders, the body normalised at the head without δ (`whd_stack_gen allowed_reds_no_delta`: `whnfCore`), then — a
`match` whose scrutinee is one of the binders (`Case … when isRel d`): an elimination constant; a `match` on anything
else: Coq descends into the scrutinee for a primitive projection of a binder (`onlyproj`), which the port's records
never have (RefinedC's records are not primitive, their projections constants `srec` unfolds to a `match` it then
refuses in that mode), so none; a transparent head constant that is not `simpl never` (`isTransparentEvalRef`):
unfolded one step, the descent continued — the wrappers `g b := negb b`, `q o := from_option id 0 o` are elimination
constants through `negb`/`from_option`; a fixpoint at the head (Coq's `Fix` arm) an elimination constant when its arguments are distinct binders
(`check_fix_reversibility`), a projection of a binder one too (`EliminationProj`); anything else none. The dictionary's
spellings of Coq's `match b` on a `bool` binder: `cond x`, `ite`/`dite`/`decide` on `x = true`/`x = false` with `x` a
binder; on any other proposition they are Coq's `match decide P with`, whose scrutinee is no `Rel` (`bool_decide (x =
y)`, `if decide (x = y) then …` stay folded in Coq). A `casesOn` at the head is a `Case` on its major premise. -/
partial def liEliminationConstant (c : Name) : MetaM Bool := do
  -- the criterion is the constant's alone: memoised per process (a constant's value never changes once declared)
  if let some b := (← liEliminationConstantCache.get).find? c then return b
  let env ← getEnv
  let some v := (env.find? c).bind (·.value?) | return false
  let b ← lambdaTelescope v fun xs body => srec (xs.map (·.fvarId!)) body 64
  liEliminationConstantCache.modify (·.insert c b)
  return b
where
  srec (binders : Array FVarId) (body : Expr) : Nat → MetaM Bool
    | 0 => return false
    | fuel + 1 => do
      let env ← getEnv
      let body ← whnfCore body
      let isArg (x : Expr) : Bool := let x := x.consumeMData; x.isFVar && binders.contains x.fvarId!
      let boolEqArg (p : Expr) : Bool :=
        let p := p.consumeMData
        p.isAppOfArity ``Eq 3 && (p.getArg! 0).consumeMData.isConstOf ``Bool && isArg (p.getArg! 1)
          && ((p.getArg! 2).consumeMData.isConstOf ``Bool.true || (p.getArg! 2).consumeMData.isConstOf ``Bool.false)
      if body.isLambda then
        return ← lambdaTelescope body fun ys b => srec (binders ++ ys.map (·.fvarId!)) b fuel
      if let .proj _ _ d := body then return isArg d
      let some f := body.getAppFn.constName? | return false
      if let some info := Meta.getMatcherInfoCore? env f then
        let discrs := body.getAppArgs.extract info.getFirstDiscrPos (info.getFirstDiscrPos + info.numDiscrs)
        return discrs.size == info.numDiscrs && discrs.all isArg
      if isCasesOnRecursor env f then
        let some (.inductInfo ind) := env.find? f.getPrefix | return false
        return (body.getAppArgs[ind.numParams + 1 + ind.numIndices]?).any isArg
      -- Coq's Case ↦ the host's primitive recursor as well: `cast h a :=
      -- h ▸ a` is `Eq.rec` on the binder `h`, as upstream's `eq_rect` is a `match` on its proof argument — an
      -- elimination constant; `Eq.mpr h b := h.symm ▸ b` is none (its major `Eq.symm h`, no binder), as Coq's
      -- `eq_rect_r` is none (its `eq_sym e`)
      if let some (.recInfo rv) := env.find? f then
        return (body.getAppArgs[rv.getMajorIdx]?).any isArg
      if f == ``cond && body.getAppNumArgs ≥ 2 then return isArg (body.getArg! 1)
      if (f == ``ite || f == ``dite) && body.getAppNumArgs ≥ 2 then return boolEqArg (body.getArg! 1)
      if f == ``Decidable.decide && body.getAppNumArgs ≥ 1 then return boolEqArg (body.getArg! 0)
      -- a transparent head constant, not `simpl never`: unfolded one step
      unless (env.find? f).any (·.isDefinition) && !liSimplNever env f && (← getReducibilityStatus f) != .irreducible do
        return false
      if hasSmartUnfoldingDecl env f then
        -- Coq's `Fix` arm with `check_fix_reversibility` (`tacred.ml:393–404`, `compute_constant_reversibility`): the
        -- fixpoint's arguments are distinct binders (`Rel`s bound by the lambdas) occurring nowhere in the fixpoint
        -- (closed here) — `hv l := myf l` is an elimination constant, `hh l := myf (l ++ l)`, `hh2 l := myf (1 :: l)`,
        -- `hh3 l n := myf (n :: l)` are none
        let args := body.getAppArgs
        let fvs := args.filterMap fun a => let a := a.consumeMData; if isArg a then some a.fvarId! else none
        return fvs.size == args.size && fvs.toList.eraseDups.length == fvs.size
      -- Coq's `Proj … when isRel d` and the non-primitive projection, a constant whose body is a `match` on the `Rel`
      -- (`EliminationProj`/`EliminationCases`): a projection function applied to a binder is an elimination constant
      -- (`fst' p := fst p` computes on `(1, 2)`)
      if ← isProjectionFn f then
        let some info ← getProjectionFnInfo? f | return false
        return (body.getAppArgs[info.numParams]?).any isArg
      let some body' ← unfoldDefinition? body | return false
      srec binders body' fuel

/-- Coq's `simpl` on a non-recursive definition whose body is a `match` on an argument given as a constructor:
`simpl` unfolds a constant applied to arguments when the unfolding admits an
ι-reduction (`Tacred`'s `red_elim_const` and `reduce_case :942`: the constant's body an elimination — a `match` — with the
matched argument a constructor) and leaves it folded otherwise. The counterpart: a definition under a counterpart namespace,
not `simpl never`, not recursive (the fixpoint rule's), whose δβ-unfolding is a matcher application the host's
`reduceMatcher?` reduces — the reduced branch; a matcher stuck on a variable leaves the application as it is
(`is_int_ot ot it` stays, `is_int_ot (IntOp i32) i32` becomes `i32 = i32`, `ot_layout (IntOp i32)` becomes
`it_layout i32`, as upstream's `simpl` computes them; the body β-reduced and its head `let`s instantiated first,
Coq's βζ before ι). The rule is on any
definition, the stdlib's own included (`Option.map Nat.succ (some 1)` computes as upstream's `option_map S (Some 1)`);
the counterpart criterion is the projection rule's alone. -/
def liReduceMatch (carried : Name → Bool) (e : Expr) : MetaM TransformStep := do
  let some c := e.getAppFn.constName? | return .continue
  let env ← getEnv
  -- upstream's rule (c) as stated — any definition not `simpl
  -- never` whose δβ body is an elimination that fires is unfolded (its other half, a constant in a scrutinee's or a
  -- principal argument's position, is `liReduceScrutineeDelta`'s); the counterpart criterion stays with the projection
  -- rule alone (core's classes left applied as Coq leaves them). `Option.map S (Some 1)` computes as Coq's `option_map`
  -- does; on a variable it stays. The constant an elimination constant by Rocq's own descent
  -- (`liEliminationConstant`), the elimination then fired on the actual arguments through the
  -- same chain of unfoldings (`fire`): `g4 true` with `g4 b := !b` computes to `false` through `Bool.not`
  unless !liSimplNever env c && !hasSmartUnfoldingDecl env c do return .continue
  unless (env.find? c).any (·.isDefinition) do return .continue
  unless ← liEliminationConstant c do return .continue
  -- the list rows' `Arguments` guards hold for a wrapper too (`List.reverse` over `reverseAux`, `List.sum` over `foldr`:
  -- a literal list only)
  unless ← liListRowGuard c e.getAppArgs do return .continue
  -- the chain under the command's budget (no sub-budget of the counterpart's own): a constant whose elimination the host cannot fire within the
  -- command's budget — `field_members struct_basic`'s `omap` on the layout's member list sends the default budget's
  -- `whnf` through the generated layout — stops with the host's own message, never
  -- left folded (a quietly different answer where Coq's `simpl` computes it)
  match ← fire e 64 with
  | some r => return .visit r
  | none => return .continue
where
  /-- The elimination fired on the actual term: the head unfolded one step (δβ, the head `let`s), then the matcher
  reduced (`reduceMatcher?`), or the dictionary's conditional (`cond`/`ite`/`dite`/`decide` evaluated by
  `liReduceCond` — `bool_to_Z true` is `1`), or a fixpoint at the head unfolded when it fires (rule (b)'s
  contraction on the revisit), or a further elimination constant at the head descended; a stuck chain leaves the
  constant folded (Coq's `red_elim_const` unfolds only when the elimination fires). -/
  fire (e : Expr) : Nat → MetaM (Option Expr)
    | 0 => return none
    | fuel + 1 => do
      let env ← getEnv
      let some e1 ← unfoldDefinition? e | return none
      let e1 := liHeadBetaZeta e1
      -- Coq's non-primitive projection of a constructor, a `match` that ι-reduces (`EliminationProj`:
      -- `fst' p := fst p` computes on `(1, 2)`): the host's `.proj` node, or a projection function
      -- applied to a constructor, projected
      if let .proj _ i sarg := e1 then
        if sarg.consumeMData.getAppFn.constName?.any (fun n => (env.find? n).any (·.isCtor)) then
          if let some r ← projectCore? sarg i then return some r
        return none
      match ← Meta.reduceMatcher? e1 with
      | .reduced r => return some r.headBeta
      | _ =>
        if let .visit r ← liReduceCond e1 then return some r
        let some f := e1.getAppFn.constName? | return none
        -- Coq's Case on a constructor through the host's primitive recursor (`eq_rect … eq_refl` to its branch):
        -- the recursor's major premise constructor-headed, or `rfl`, the dictionary's spelling of
        -- `eq_refl` — never a variable proof (Coq has no K) and never a literal (a half-step);
        -- the ι the host's `whnfCore` (K idle on a constructor), the branch head-β-reduced
        if let some (.recInfo rv) := env.find? f then
          let some major := e1.getAppArgs[rv.getMajorIdx]? | return none
          let major := major.consumeMData
          let ctorHeaded := major.getAppFn.constName?.any (fun n => (env.find? n).any (·.isCtor)) || major.isAppOfArity ``rfl 2
          unless ctorHeaded do return none
          let r ← whnfCore e1
          if r.getAppFn.isConstOf f then return none
          return some r.headBeta
        if ← isProjectionFn f then
          let some info ← getProjectionFnInfo? f | return none
          let some sarg := e1.getAppArgs[info.numParams]? | return none
          unless sarg.consumeMData.getAppFn.constName?.any (fun n => (env.find? n).any (·.isCtor)) do return none
          let some e2 ← unfoldDefinition? e1 | return none
          if let .proj _ i sarg' := liHeadBetaZeta e2 then return ← projectCore? sarg' i
          return none
        if hasSmartUnfoldingDecl env f then
          -- a fixpoint rule (b) contracts (`liCarriedFixpoint`), under its row's guard: a wrapper over another stays
          -- folded with it (`List.mapM` over `mapM.loop`; a wrapper over `Nat.add`, the `Nat` pass's territory)
          unless carried f && (← liListRowGuard f e1.getAppArgs) do return none
          return (← unfoldDefinition? e1).map (fun _ => e1)
        if (env.find? f).any (·.isDefinition) && !liSimplNever env f && (← liEliminationConstant f) then
          fire e1 fuel
        else return none

/-- Coq's `Arguments c a₁ … aₙ /` under `simpl`: a constant so registered
(`simpl_arguments`, `base.lean`) applied to at least the n arguments before the `/` — each `!`-marked one evaluating
to a constructor — is unfolded (δβ), whatever its body; applied to fewer it stays (`fn_ret_prop` at its three
implicit arguments, `sizeof ly`). -/
def liReduceSlash (e : Expr) : MetaM TransformStep := do
  let some c := e.getAppFn.constName? | return .continue
  let env ← getEnv
  let some (n, bangs) := liSimplArguments env c | return .continue
  if liSimplNever env c then return .continue
  unless e.getAppNumArgs ≥ n do return .continue
  let args := e.getAppArgs
  for i in bangs do
    let some a := args[i]? | return .continue
    unless ← isConstructorApp (← whnfR (← instantiateMVars a)) do return .continue
  let some e' ← unfoldDefinition? e | return .continue
  return .visit e'.headBeta

/-- The memo of `liCasedDiscrs` (the device runs on every goal the case family builds). -/
initialize liCasedDiscrsCache : IO.Ref (NameMap (Array Bool)) ← IO.mkRef {}

/-- The traversal of `liCasedDiscrs`: the discriminants (`discrSet`) occurring in a matcher's body other than as a
direct argument of an alternative (`altSet`) or inside a motive argument (`motivePositions` of the head constant). -/
partial def liCasedOccurrences (altSet discrSet : Std.HashSet FVarId) (motivePositions : Name → MetaM (Array Nat)) :
    Expr → StateT (Std.HashSet FVarId) MetaM Unit
  | .fvar id => do if discrSet.contains id then modify (·.insert id)
  | e@(.app ..) => do
    let h := e.getAppFn
    if h.isFVar && altSet.contains h.fvarId! then return
    let skip ← if let some c := h.constName? then motivePositions c else pure #[]
    liCasedOccurrences altSet discrSet motivePositions h
    let args := e.getAppArgs
    for i in [0:args.size] do
      unless skip.contains i do liCasedOccurrences altSet discrSet motivePositions args[i]!
  | .lam _ t b _ => do
    liCasedOccurrences altSet discrSet motivePositions t; liCasedOccurrences altSet discrSet motivePositions b
  | .forallE _ t b _ => do
    liCasedOccurrences altSet discrSet motivePositions t; liCasedOccurrences altSet discrSet motivePositions b
  | .letE _ t v b _ => do
    liCasedOccurrences altSet discrSet motivePositions t; liCasedOccurrences altSet discrSet motivePositions v
    liCasedOccurrences altSet discrSet motivePositions b
  | .mdata _ b => liCasedOccurrences altSet discrSet motivePositions b
  | .proj _ _ b => liCasedOccurrences altSet discrSet motivePositions b
  | _ => return

/-- Which discriminants a matcher cases on: Coq's `fMATCH` gates a `match` on its one
discriminant, and a Lean matcher with several — `match o, h with | some z, _ => … | none, _ => …` — cases on some and
passes the others to its alternatives (a proof or a hypothesis the alternatives bind as a variable), which the gate must
not read. Read off the matcher's compiled body: a discriminant is passed through when its every occurrence is a direct
argument of an alternative or lies in the motive argument of a `casesOn`/recursor application; any other occurrence — the
major premise of a `casesOn`, a sparse `casesOn` or a recursor, the condition of the `dite` a literal pattern compiles to
(`n = 5`, `s = "a"`), a cast on an equation discriminant — cases on it (so a dependent index is read as cased: the strict
side). -/
def liCasedDiscrs (f : Name) (info : Meta.Match.MatcherInfo) : MetaM (Array Bool) := do
  if let some r := (← liCasedDiscrsCache.get).find? f then return r
  let env ← getEnv
  let all := Array.replicate info.numDiscrs true
  let r ← do
    let some v := (env.find? f).bind (·.value?) | pure all
    lambdaTelescope v fun xs body => do
      if xs.size < info.getFirstAltPos + info.numAlts then return all
      let discrs := xs.extract info.getFirstDiscrPos (info.getFirstDiscrPos + info.numDiscrs)
      let alts := xs.extract info.getFirstAltPos (info.getFirstAltPos + info.numAlts)
      let altSet := alts.foldl (fun s a => s.insert a.fvarId!) ({} : Std.HashSet FVarId)
      let discrSet := discrs.foldl (fun s d => s.insert d.fvarId!) ({} : Std.HashSet FVarId)
      -- the motive positions of a head constant: its binders named `motive` (recursors, `casesOn`, the sparse `casesOn`)
      let motivePositions (c : Name) : MetaM (Array Nat) := do
        let some ci := env.find? c | return #[]
        let mut ps := #[]
        let mut i := 0
        let mut t := ci.type
        while t.isForall do
          if t.bindingName! == `motive then ps := ps.push i
          i := i + 1
          t := t.bindingBody!
        return ps
      let (_, cased) ← (liCasedOccurrences altSet discrSet motivePositions body).run {}
      return discrs.map fun d => cased.contains d.fvarId!
  liCasedDiscrsCache.modify (·.insert f r)
  return r

/-- Rule (c)'s other half: Coq's `simpl` reduces a `match`'s scrutinee, a projection's major argument and a fixpoint's recursive
argument to find their constructor with every transparent constant unfoldable and the `Arguments` table set aside
(`Tacred`'s `whd_construct`, `tacred.ml:962–989`, under `reduce_case :942`, `reduce_projection :938` and `reduce_fix
:910`), where the rules of this file fire on the head constant alone. The port's δ at those positions, under the
counterpart criterion: for a `Nat` fixpoint's recursive argument it is the `Nat` pass's (`NatNormal.whnfNat` with the
`whdConstruct` oracle — Coq's positions per operator; `bytes_per_addr_log + 1` is `4`, `2 ^ n_never` computes
whatever `n_never`'s `simpl never`, `n + bytes_per_addr_log` stays as Coq's `add` on a variable does); here the two
other positions: (i) a primitive projection `s.i` — the unfold counterpart's form of `ly_size s` once `unfold ly_size` has
removed the `simpl never` projection function, Coq's `let (ly_size, _) := s in ly_size` — of a counterpart structure
whose struct `whnf`s at default transparency to its constructor: the field, as `liReduceInstanceProj` takes it for the
projection function (a parent projection left likewise; the `whnf` unbounded, as that rule's); (ii) a matcher's cased
discriminant that is not yet a constructor or literal: a `Nat` one through the pass's `whnfNat` (`match
bytes_per_addr_log with | 0 => … | _ + 1 => …` reduces its `S` branch, as Coq's `reduce_case` does), another through the
oracle's δ until a constructor heads it — the application rebuilt and revisited, the host's ι then firing. Matchers
alone: on a recursor's major premise the literal the arm would write is a half-step the host's ι
does not consume (`Nat.rec … bytes_per_addr_log` stays where Coq's `nat_rect` computes — a recorded difference), and a
`casesOn` reaches the counterpart as the recursor. A variable or a non-counterpart constant in either position stays, as Coq's `match`/`fix` stays stuck on
a variable; an argument in no such position is never unfolded (lithium's `Arguments mult : simpl never` keeps Coq's
`bytes_per_addr * 2` as it is, and the pass leaves `*` at the head). -/
def liReduceScrutineeDelta (e : Expr) : MetaM TransformStep := do
  let env ← getEnv
  match e with
  | .proj S i s =>
    unless liIsCounterpartStructure S do return .continue
    if let some sinfo := getStructureInfo? env S then
      if let some field := sinfo.fieldNames[i]? then
        if (isSubobjectField? env S field).isSome then return .continue
    unless (getStructureInfo? env S).isSome do return .continue
    let ctor := getStructureCtor env S
    let s' ← withDefault <| whnf s
    unless s'.isAppOf ctor.name do return .continue
    let sargs := s'.getAppArgs
    unless sargs.size == ctor.numParams + ctor.numFields do return .continue
    return .visit sargs[ctor.numParams + i]!
  | _ =>
    let some f := e.getAppFn.constName? | return .continue
    let args := e.getAppArgs
    -- the positions the elimination cases on: a matcher's cased discriminants, a recursor's major premise
    let positions : Array Nat ← do
      if let some info := Meta.getMatcherInfoCore? env f then
        if args.size < info.getFirstDiscrPos + info.numDiscrs then pure #[] else do
        let cased ← liCasedDiscrs f info
        pure <| (Array.range info.numDiscrs).filterMap fun j => if cased[j]? == some true then some (info.getFirstDiscrPos + j) else none
      else pure #[]
    if positions.isEmpty then return .continue
    let δ := NatNormal.whdConstruct env
    let ctorOrLit (d : Expr) : Bool :=
      let d := d.consumeMData
      d.isRawNatLit || (d.isAppOfArity ``OfNat.ofNat 3 && (d.getArg! 1).consumeMData.isRawNatLit)
        || (d.getAppFn.constName?.any fun n => (env.find? n).any (·.isCtor))
    let mut args' := args; let mut changed := false
    for k in positions do
      let d := args[k]!
      if ctorOrLit d then continue
      let dTy ← instantiateMVars (← inferType d)
      let d' : Option Expr ←
        if dTy.consumeMData.isConstOf ``Nat then
          match ← NatNormal.bounded d (NatNormal.whnfNat δ d) with
            | .zero => pure (some (NatNormal.mkLit 0))
            | .succ x => pure (some (NatNormal.fold (NatNormal.mkSucc x)))
            | .stuck => pure none
        else
          let rec toCtor (t : Expr) (fuel : Nat) : Option Expr :=
            if ctorOrLit t then some t else match fuel, δ t with
              | fuel' + 1, some t' => toCtor t' fuel'
              | _, _ => none
          pure (toCtor d 64)
      if let some d' := d' then args' := args'.set! k d'; changed := true
    if changed then return .visit (mkAppN e.getAppFn args') else return .continue

/-- The projection rule, the scrutinee δ rule, the `Arguments … /` rule, the fixpoint rule, the literal-map rule,
the `match` rule, then the `bif` rule, at a subterm. -/
def liReduceSimplStep (carried : Name → Bool) (e : Expr) : MetaM TransformStep := do
  match ← liReduceInstanceProj e with
  | .continue =>
   match ← liReduceScrutineeDelta e with
   | .continue =>
    match ← liReduceSlash e with
    | .continue =>
      match ← liReduceFixpoint carried e with
      | .continue =>
        match ← liReduceMapLookup e with
        | .continue =>
          match ← liReduceMatch carried e with
          | .continue => liReduceCond e
          | s => return s
        | s => return s
      | s => return s
    | s => return s
   | s => return s
  | s => return s

/-- The builtin simprocs without those upstream's `simpl never` set silences (`liSimplNeverSimprocs`). -/
def liSimplSimprocs : CoreM Simp.Simprocs := do
  return liSimplNeverSimprocs.foldl (fun s n => s.erase n) (← Simp.getSimprocs)

/-- The conversion check of the `Nat` pass: the host's `isDefEq` at default transparency, the goal's metavariables held rigid,
under the command's budget (no sub-budget of the counterpart's own): a conversion the host does not
finish within the command's budget is the host's own stop, visible as such, never a quietly different answer. -/
def liCheckedConversion (r t : Expr) : MetaM Bool :=
  withDefault (withNewMCtxDepth (isDefEq r t))

/-- The `Nat` pass at `simpl`: `natNormal`'s rewriting at each `Nat` node, kept only where the host converts the result to the node (`isDefEq` at
default transparency, the goal's metavariables held rigid) — the counterpart replaces the goal by `change`, so a rewrite
that is no conversion (the first-argument shapes, `1 + n` to `S n`) is left as it came, a recorded difference. -/
def natNormalChecked (e : Expr) : MetaM Expr := do
  let δ ← NatNormal.delta
  Meta.transform e (post := fun t => do
    if t.isMData then return .continue
    -- each node under the pass's step bound (NatNormal.lean's header): exhaustion is class 2 naming the node
    let r ← NatNormal.bounded t do
      match ← NatNormal.decideStep δ t with
      | some r => pure r
      | none => NatNormal.step.natNormalCore δ t
    if r == t then return .continue
    if ← liCheckedConversion r t then return .done r else return .continue)


/-- The two passes to a fixpoint: Coq's `simpl` is one normalisation, so the simprocs run again after the projection
rule exposes a redex. -/
partial def liSimplFix (ctx : Simp.Context) (simprocs : Simp.Simprocs) (carried : Name → Bool) (e : Expr) : MetaM Expr := do
  -- the `Nat` pass before the literal arithmetic, each rewrite kept where
  -- it is a conversion the host checks (`natNormalChecked`); the first-argument shapes are not (`1 + n` and `Nat.succ
  -- n` are not definitionally equal, `Nat.add` recursing on its second argument) and stay as they came — a
  -- recorded Lean-forced difference; `S n + 1` to `S (n + 1)` and `2 * 3 + 1` to `7`
  -- convert and are matched
  let e0 ← natNormalChecked e
  let (e1, _) ← Meta.dsimp e0 ctx (simprocs := #[simprocs])
  -- the literal-map rule head-first (Coq's `strong whd_simpl` reduces a term's head before its arguments: the lookup
  -- on `list_to_map [(k, v), …]` computes before the fold's own unfolding — rule (c) through `list_to_map`'s wrapper
  -- — would expose the insert chain the host's `whnf` cannot look up)
  let e2 ← Meta.transform e1
    (pre := fun e => do match ← liReduceMapLookup e with | .visit r => pure (.visit r) | _ => pure .continue)
    (post := liReduceSimplStep carried)
  if e2 == e then pure e else liSimplFix ctx simprocs carried e2

/-- Coq's `simpl` on a term (the port's `liSimplExpr` body, registered into `li_simpl_ref`): `dsimp` with no lemmas and the builtin simprocs less the silenced ones (the dictionary's
entry), and the projection, `Arguments … /`, fixpoint and `match` rules above at every subterm, the two to a fixpoint; the goal is replaced, never closed
(Coq's `simpl` leaves a goal `True` or `1 = 1` standing where Lean's `dsimp` would close it). -/
def simplTactic (e : Expr) : MetaM Expr :=

  -- the host's structure η off (`etaStruct := .none`, in the passes and in `dsimp`'s own reductions): Coq's `simpl` has
  -- none, so `match p with | (a, b) => …` on a variable `p` stays folded
  withConfig (fun c => { c with etaStruct := .none }) do
    let ctx ← Simp.mkContext { etaStruct := .none } (simpTheorems := #[]) (congrTheorems := ← getSimpCongrTheorems)
    -- the fixpoint rule's criterion read once for the call, not at every subterm
    liSimplFix ctx (← liSimplSimprocs) (← liCarriedFixpoint) (← instantiateMVars e)


/-! ## `unfold` with the `W` iteration, `reduce_closed`/`is_closed_term`, the map literal,
registered into `li_unfold_ref`, `li_reduce_closed_ref`, `li_is_closed_term_ref` and `li_map_literal_ref`, which the
port's `liUnfoldExpr`, `liReduceClosedExpr`, `liIsClosedTerm` and `liMapLiteral` read. The `W` iteration's two noisy stops — the
constructor-headedness check and the round bound — are class 2 (a refused shape), not class 3. -/

/-- Coq's `unfold c` on a term — every occurrence of `c` replaced by its body (δ) and the redexes reduced: the host's
`Meta.unfold` (the equations of `c`) iterated until no occurrence of `c` is left, so that a structural recursion
(`W.to_stmt`) is unfolded through its recursive calls as Coq's `unfold` of a `Fixpoint` leaves a bare `fix` that
`simpl` then reduces (`W.to_stmt`/`W.to_expr` being `simpl never`, the `simpl` counterpart does not reach the nested calls
itself). -/
partial def liUnfoldAll (e : Expr) (c : Name) : MetaM Expr := do
  -- Coq's `eval unfold` ends on a variable argument (the `fix` stays stuck) where the host's equations would unfold a
  -- `match` on it round after round: every occurrence's argument constructor-headed, else a noisy stop
  -- — class 2, a refused shape
  let env ← getEnv
  if let some bad := e.find? fun o => o.isApp && o.getAppFn.isConstOf c
      && !(o.appArg!.consumeMData.getAppFn.constName?.any fun n => (env.find? n).any (·.isCtor)) then
    liUnsupportedM m!"unfold {c}: the argument is not constructor-headed (Coq's `unfold` would leave the `fix` stuck):{indentExpr bad}"
  let r ← Meta.unfold e c
  if r.expr == e || (r.expr.find? (·.isConstOf c)).isNone then return r.expr
  liUnfoldAll r.expr c

/-- Coq's `nf_betaiota` (`tactics.ml:2305–2313`: `apply_type` normalises every goal `case`, `case_eq` and `destruct`
build — β and ι at every subterm, no δ, no ζ: `betaiota` is `fBETA; fMATCH; fFIX; fCOFIX`, so a `let` and a let-bound
hypothesis of the context stay folded — the typing goals' `LET_ID` lets, which `liUnfoldLetGoal` unfolds one step at a
time): at every subterm, under binders, the host's `whnfCore` with `zeta` and `zetaDelta` off — β, a matcher,
`casesOn` or recursor on a constructor, a projection of a constructor — and the dictionary's spellings of Coq's
`match` on a constructor condition: `cond` on a literal `true`/`false`, `ite`/`dite` whose `Decidable` instance
evaluates to `isTrue`/`isFalse` (the instance evaluated by `whnfD`: `if b then … else …` on a `bool` is Coq's `match b`,
spelled here through `instDecidableEqBool b true` — the spelling's own δ, not the term's); structure η off. The host's `cases` leaves the `match`/`if` on the destructed constructor standing
where Coq's branch goals have it reduced. Coq's `fst (a, b)` stays (`fst` a definition in Coq)
where the host's primitive projection `(a, b).1` reduces here: the dictionary's spelling, recorded on the row. With
`zeta` on, a `let` is reduced too, and with `keepMData` the host's metadata survives: the `unfold` counterpart's side flags
(`liUnfoldSideReduce`, below); the case family runs it with both off (the one device for both). -/
partial def liBetaIota (e : Expr) (zeta : Bool := false) (keepMData : Bool := false) : MetaM Expr :=
  -- the transparency pinned: the device's own δ is the host's `@[reducible]` abbreviations
  -- alone — `whnfCore`'s projection path and, past the discriminant check below, `whnfMatcher`'s `match_pattern`/
  -- `OfNat`/`decEq` set — whatever the caller's (`simp`'s reducible, a discharger's default); the `Decidable` arm
  -- (`decided`) does none, reading `isTrue`/`isFalse` (abbreviations since Lean 4.35.0) by their heads
  withReducible <| withConfig (fun c => { c with etaStruct := .none, zeta := zeta, zetaDelta := false }) do
    (go e).run
where
  /-- Coq's `fMATCH`: a `match` fires on a constructor only. A matcher or `casesOn`/recursor application reduces here only
  when each discriminant it cases on (`liCasedDiscrs`; the major premise) `whnfCore`s without δ to a constructor or a literal — `Nat`'s raw literal or
  its `OfNat.ofNat` spelling: for a matcher the view `whnfMatcher` sees through, for a recursor the one `recMajorLiteral`
  spells as the raw literal `toCtorIfLit` takes. `whnfCore`'s
  matcher path `whnf`s the discriminant at the ambient transparency, so ungated `match n + 1 with …` and `match 2 + 3 with …`
  would reduce here where Coq's `unfold`/`nf_betaiota` leave them stuck, `match 5 with …` computing on both
  sides. -/
  fmatchable (t : Expr) : MetaM Bool := do
    let env ← getEnv
    let some f := t.getAppFn.constName? | return true
    let ctorOrLit (d : Expr) : MetaM Bool := do
      let d ← withConfig (fun c => { c with iota := false }) (whnfCore d)
      let d := d.consumeMData
      if d.isRawNatLit then return true
      if d.isAppOfArity ``OfNat.ofNat 3 && (d.getArg! 1).consumeMData.isRawNatLit then return true
      return d.getAppFn.constName?.any fun n => (env.find? n).any (·.isCtor)
    if let some info := Meta.getMatcherInfoCore? env f then
      let discrs := t.getAppArgs.extract info.getFirstDiscrPos (info.getFirstDiscrPos + info.numDiscrs)
      if discrs.size < info.numDiscrs then return false
      -- the discriminants the matcher cases on alone: a passed-through proof or hypothesis
      -- does not hold the match
      let cased ← liCasedDiscrs f info
      return ← (discrs.zip cased).allM fun (d, c) => if c then ctorOrLit d else pure true
    if let some (.recInfo rv) := env.find? f then
      let some major := t.getAppArgs[rv.getMajorIdx]? | return false
      return ← ctorOrLit major
    return true
  /-- The literal view through to a recursor's major: `fmatchable` reads a `Nat`
  numeral's `OfNat.ofNat Nat n (instOfNatNat n)` as the literal it is — for a matcher's discriminant the host does the
  same, `whnfMatcher` unfolding `OfNat.ofNat` and `instOfNatNat` (`canUnfoldAtMatcher`) — but `whnfCore`'s `reduceRec`
  takes a recursor's major to a constructor by `toCtorIfLit` on a raw literal only, after a `whnf` at the device's
  reducible transparency that unfolds neither (both `isReducible` false): `split` on a field `P (Nat.rec … 2)` would leave the
  recursor standing where Coq's `fFIX`/`fMATCH` reduce `(fix …) 2` (the numeral `S (S O)` there) to `0`. So the major is
  spelled as the raw literal before the reduction — a conversion by `instOfNatNat`'s unfolding alone, which the
  callers' kernel check passes. A numeral of another type under its recursor (`OfNat.ofNat Int 2 _`: the host takes no
  constructor view of it) refuses, class 2, rather than standing where Coq reduces it — the row's other arm, nothing
  beyond the one shape. A `casesOn` on the numeral is an aux definition `whnfCore` unfolds to the recursor on the same
  major: `go`'s next pass brings it here. -/
  recMajorLiteral (t : Expr) : MetaM Expr := do
    let some f := t.getAppFn.constName? | return t
    let some (.recInfo rv) := (← getEnv).find? f | return t
    let args := t.getAppArgs
    let some major := args[rv.getMajorIdx]? | return t
    let major := (← withConfig (fun c => { c with iota := false }) (whnfCore major)).consumeMData
    unless major.isAppOfArity ``OfNat.ofNat 3 && (major.getArg! 1).consumeMData.isRawNatLit do return t
    unless (major.getArg! 0).consumeMData.isConstOf ``Nat && (major.getArg! 2).consumeMData.isAppOfArity ``instOfNatNat 1 do
      liUnsupportedM m!"betaiota: a recursor on the numeral {major}, of a type other than `Nat`, whose constructor view the host does not take (Coq's `fFIX`/`fMATCH` reduce a `match` on it) —{indentExpr t}\nrefused"
    return mkAppN t.getAppFn (args.modify rv.getMajorIdx fun _ => (major.getArg! 1).consumeMData)
  /-- The head's reduction: `whnfCore` with ι gated by `fmatchable` (β, ζ by the flag, a projection of a constructor
  always; a `match`/`casesOn` only on a constructor or literal discriminant, a recursor's `Nat` numeral spelled raw by
  `recMajorLiteral`), then the dictionary's conditionals. -/
  head (t : Expr) : MetaM Expr := do
    let t ← withConfig (fun c => { c with iota := false }) (whnfCore t)
    let t ← if ← fmatchable t then whnfCore (← recMajorLiteral t) else pure t
    if t.isAppOfArity ``cond 4 then
      match (t.getArg! 1).consumeMData with
      | .const ``Bool.true _ => return ← head (t.getArg! 2)
      | .const ``Bool.false _ => return ← head (t.getArg! 3)
      | _ => return t
    if t.isAppOfArity ``ite 5 then
      let some (b, _) ← decided (t.getArg! 1) (t.getArg! 2) | return t
      return ← head (if b then t.getArg! 3 else t.getArg! 4)
    if t.isAppOfArity ``dite 5 then
      let some (b, h) ← decided (t.getArg! 1) (t.getArg! 2) | return t
      return ← head (mkApp (if b then t.getArg! 3 else t.getArg! 4) h).headBeta
    return t
  /-- The `Decidable` instance of an `ite`/`dite` as `nf_betaiota` sees it: no δ — `whnfCore`
  alone, the literal constructor read by its head (`isTrue h`/`isFalse h`, since Lean 4.35.0 `@[reducible]` abbreviations
  of the structure's constructor `⟨decide, reflects_decide⟩`, which `whnfCore` leaves folded —
  the branch handed the constructor's own `h`, as Coq's `match left h with left h' => b h'` gives `b h`; or that
  constructor with its `decide` field a literal, the branch handed `of_decide_eq_true`/`of_decide_eq_false` on `rfl`,
  no `h` existing), or the dictionary's spelling of Coq's `match b` on a literal,
  `instDecidableEqBool` on two `Bool` literals, evaluated (the spelling's own δ, not the term's); any other instance —
  `decide (Some n = None)`'s — left as Coq's `nf_betaiota` leaves it (`destruct o` keeps
  `if decide (Some n = None) then 1 else 0` stuck). -/
  decided (p inst : Expr) : MetaM (Option (Bool × Expr)) := do
    -- the verdict without δ: the instance `whnfCore`d is `isTrue h`/`isFalse h` (the constructors before 4.35.0, read by
    -- their heads as then, the proof handed over their own `h` as then) or the structure's constructor with its `decide`
    -- field a literal
    let inst' ← whnfCore inst
    let lit (x : Expr) : Option Bool := let x := x.consumeMData
      if x.isConstOf ``Bool.true then some true else if x.isConstOf ``Bool.false then some false else none
    let verdict (b : Bool) : MetaM (Option (Bool × Expr)) := do
      let h ← if b then pure (mkApp3 (mkConst ``of_decide_eq_true) p inst (← mkEqRefl (mkConst ``Bool.true)))
              else pure (mkApp3 (mkConst ``of_decide_eq_false) p inst (← mkEqRefl (mkConst ``Bool.false)))
      return some (b, h)
    if inst'.isAppOfArity ``Decidable.isTrue 2 then return some (true, inst'.getArg! 1)
    if inst'.isAppOfArity ``Decidable.isFalse 2 then return some (false, inst'.getArg! 1)
    if inst'.isAppOfArity ``Decidable.intro 3 then
      if let some b := lit (← whnfCore (inst'.getArg! 1)) then return ← verdict b
    let i := inst.consumeMData
    if i.isAppOfArity ``instDecidableEqBool 2 && (lit (i.getArg! 0)).isSome && (lit (i.getArg! 1)).isSome then
      if let some (b, _) ← liDecideEval p i then return ← verdict b
    return none
  -- Repeated subterms share a normal form within this traversal. The key keeps
  -- metadata and binder annotations; fresh local IDs distinguish open bodies.
  -- This is Lean's standard traversal cache, discarded before any later proof
  -- step can change metavariable assignments or the reduction configuration.
  go (e : Expr) : MonadCacheT ExprStructEq Expr MetaM Expr :=
    checkCache { val := e : ExprStructEq } fun _ => do
      -- `keepMData`: the host's metadata kept where it stands (`whnfCore` consumes it) — the `unfold` side flags run over
      -- whole goals, whose proof-mode environment names its hypotheses by metadata (Coq's IPM keeps them as data); the
      -- case family consumes it as before (the `cases` annotations on the hypotheses it re-creates)
      if keepMData then if let .mdata m b := e then return mkMData m (← go b)
      let e ← head e
      let r ← match e with
        | .forallE n d b bi => withLocalDecl n bi (← go d) fun x => do mkForallFVars #[x] (← go (b.instantiate1 x))
        | .lam n d b bi => withLocalDecl n bi (← go d) fun x => do mkLambdaFVars #[x] (← go (b.instantiate1 x))
        | .letE n t v b nd => withLetDecl n (← go t) (← go v) fun x => do mkLetFVars #[x] (← go (b.instantiate1 x)) (usedLetOnly := nd)
        | .app .. => pure (mkAppN (← go e.getAppFn) (← e.getAppArgs.mapM go))
        | .mdata m b => pure (mkMData m (← go b))
        | .proj s i b => pure (mkProj s i (← go b))
        | _ => pure e
      let r' ← head r
      if r' == r then pure r else go r'

/-- Coq's `unfold_side_flags` (`tacred.ml:1278`: `fBETA; fMATCH; fFIX; fCOFIX; fZETA` — "Removing fZETA for finer
behaviour would break many developments"), the normal form `unfold` leaves after its δ (`clos_norm_flags (unfold_red
name)`, `:1296`: the whole term, not the exposed redexes alone — a redex standing elsewhere in the goal is reduced too,
and a goal with no occurrence is still normalised): `liBetaIota` with ζ on, at reducible transparency, so that the
host's reductions that consult the ambient transparency (a projection of a non-constructor, a matcher's discriminant)
see no δ beyond `@[reducible]` heads — Coq's `unfold` unfolds the named constants and nothing else. The host's `Meta.unfold` (`deltaExpand` for a definition without an unfold equation) leaves the redexes
the unfolding exposes — `(fun x => iprop(True)) ty -∗ …` after `unfold LET_GOAL`, a `have`, a `match` on a constructor —
where Coq's `unfold` reduces them. -/
def liUnfoldSideReduce (e : Expr) : MetaM Expr := liBetaIota e (zeta := true) (keepMData := true)

/-- Coq's δ on a primitive projection's compatibility constant — `li_prod`'s `li_fst`/`li_snd` under `red_li_prod`'s
`cbv [li_fst li_snd]`; the records tagged `li_primitive_projections`, the port's mirror of `#[projections(primitive)]`
(`RefinedC/Lithium/base.lean`): the constant unfolds to the projection node, which the flags ι-reduce on a constructor —
`li_fst (li_pair a b)` is `a` — and otherwise leave as the projection of its argument, a term Coq's patterns match as
`li_fst _` and print as `y.1ₗ` (a non-primitive record's projection
unfolds to its `match`, which `Meta.unfold`'s `.proj` node stands for). The host's `.proj` node is no application
of the projection function, which the port's patterns are (`IsEx (li_fst _)`, `ContainsEx`'s `context [li_fst _]`, the
typing's `_.1ₗ` forms): so every occurrence applied to a constructor application takes the field (the further arguments
kept) and every other stays applied. -/
def liUnfoldPrimitiveProjection (e : Expr) (c : Name) (info : ProjectionFunctionInfo) : MetaM Expr := do
  let some (.ctorInfo ctor) := (← getEnv).find? info.ctorName
    | liUnsupportedM m!"unfold {c}: no constructor {info.ctorName} behind the projection"
  return e.replace fun t =>
    if t.isAppOf c && t.getAppNumArgs > info.numParams then
      let args := t.getAppArgs
      let s := args[info.numParams]!.consumeMData
      if s.isAppOfArity info.ctorName (ctor.numParams + ctor.numFields) then
        some (mkAppN s.getAppArgs[ctor.numParams + info.i]! (args.extract (info.numParams + 1) args.size))
      else none
    else none

/-- Coq's `unfold c₁ … cₙ` on a term (`tacred.ml:1296`): each named constant unfolded where it occurs — a
plain constant by the host's `Meta.unfold` (its equations, every occurrence at once; the port's realisation at every
`unfold c` site), a primitive projection's compatibility constant (the record tagged `li_primitive_projections`) by
`liUnfoldPrimitiveProjection`, a structural fixpoint (`hasSmartUnfoldingDecl`: `W.to_stmt`, `W.to_expr` and the host's mutual block
members) by `liUnfoldAll`, through its recursive calls — the set iterated to a fixpoint, the `W` block together (caesium `tactics.v:681`'s `unfold W.to_stmt, W.to_expr` and `automation.v:161`'s: the host's
structural recursion through the nested lists splits each into a mutual block, so the one Coq fixpoint's unfolding is
the block's members unfolded together); the rounds are bounded, a
remainder refused (class 2: a reified statement is a constructor tree, so the unfolding always
ends). After each round the side flags' normal form (`liUnfoldSideReduce`); with no constant to unfold the
counterpart is that normal form alone — the port's `unfold H` on a let-bound `H` substitutes the body itself (the
variable's δ, the host's `zetaDeltaFVars`) and calls it so. -/
def unfoldTactic (cs : Array Name) (e : Expr) : MetaM Expr := do
  let env ← getEnv
  -- the term instantiated first: an occurrence inside an assigned metavariable is an occurrence (`red_li_prod`'s goal
  -- under `iintro` is one; Coq's terms carry no uninstantiated evar at this point)
  let mut e ← instantiateMVars e
  for _ in [0:10000] do
    let before := e
    for c in cs do
      if (e.find? (·.isConstOf c)).isSome then
        e ← if hasSmartUnfoldingDecl env c then liUnfoldAll e c
          else if let some info ← getProjectionFnInfo? c then
            let primitive := match env.find? info.ctorName with
              | some (.ctorInfo cv) => liPrimitiveProjectionsAttr.hasTag env cv.induct
              | _ => false
            if primitive then liUnfoldPrimitiveProjection e c info else pure (← Meta.unfold e c).expr
          else pure (← Meta.unfold e c).expr
    e ← liUnfoldSideReduce e
    if e == before then return e
  liUnsupportedM m!"unfold {cs}: no fixpoint after 10000 rounds:{indentExpr e}"

/-- Coq's `cbv [c₁ … cₙ]` on a term (`tacred.ml:1344`, `cbv_norm_flags`: βιζ-fix with δ restricted to the list — the
flag set of `unfold c₁ … cₙ`, `:1278–1298`, so the normal forms coincide): the listed constants that occur unfolded by
`unfoldTactic`, a constant the unfolding exposes taken up in the next round (Coq's `cbv` unfolds a listed constant
wherever it appears during the normalisation), the rounds bounded; the predicate selects the constants (the ref's shape).
The context's let-bindings stay folded
and the hypothesis annotations are kept — `unfoldTactic`'s side flags do both (`zetaDelta := false`, `keepMData`). -/
def cbvTactic (unfold : Name → Bool) (e : Expr) : MetaM Expr := do
  let mut e ← instantiateMVars e
  for _ in [0:100] do
    let cs := e.getUsedConstants.filter unfold
    if cs.isEmpty then return ← liUnfoldSideReduce e
    let e' ← unfoldTactic cs e
    -- a round that changes nothing is the normal form only when every listed constant left is a tagged primitive
    -- projection of a non-constructor (`li_fst y`), which Coq's `cbv` leaves too (`liUnfoldPrimitiveProjection`); any
    -- other remaining constant is the refusal below (an `opaque` constant on the list
    -- must not return silently)
    if e' == e then
      let env ← getEnv
      let primitive ← cs.allM fun c => do
        let some info ← getProjectionFnInfo? c | return false
        return match env.find? info.ctorName with
          | some (.ctorInfo cv) => liPrimitiveProjectionsAttr.hasTag env cv.induct
          | _ => false
      if primitive then return e
      liUnsupportedM m!"cbv: the listed constants {cs.filter fun c => (e.find? (·.isConstOf c)).isSome} cannot be unfolded further:{indentExpr e}"
    e := e'
  liUnsupportedM m!"cbv: the listed constants keep appearing after 100 rounds:{indentExpr e}"

/-- `eval vm_compute in x` on a closed term (`redexpr.ml:30`; the port's `reduce_closed`): the host's `Meta.reduce` at the default transparency — full reduction, the counterpart of
`vm_compute` by the kernel's reduction alone, neither compiled evaluation nor an `ofReduce*` axiom; whatever the
ambient strategies, as Coq's `vm_compute` ignores `Opaque` (under a discharger's
`withReducible` it would leave a closed product as it came) — its raw numerals re-expressed as the elaborated
`OfNat.ofNat` literals the host's tactics read, a literal already so spelled left alone. -/
def reduceClosedTactic (x : Expr) : MetaM Expr := do
  let r ← withDefault (Meta.reduce x)
  return r.replace fun e =>
    if e.isAppOfArity ``OfNat.ofNat 3 then some e
    else match e with | .lit (.natVal n) => some (mkNatLit n) | _ => none

/-- stdpp's `is_closed_term x` (`tactics.v:839`): closed iff, with every hypothesis unfolded where let-bound and
cleared, nothing remains that `x` mentions — the port's syntactic reading, no free variable, metavariable or loose
bound variable (a let-bound hypothesis with a closed body counts as open here, matched by design). -/
def isClosedTermTactic (x : Expr) : MetaM Bool := do
  let x ← instantiateMVars x
  return !(x.hasFVar || x.hasMVar || x.hasLooseBVars)

/-- The Lean-forced step of `compute_map_lookup` (lithium `solvers.v:140`): a code map in the
quotation's literal spelling, `Std.ExtTreeMap.ofList [(k, s), …]`, as its fold of inserts (`ofList_eq_foldl`, the fold
computed on the literal list), the chain the walk expects — the term and the proof of the equality; `none` where no
literal occurs or the fold leaves the term as it was. -/
def mapLiteralTactic (t : Expr) : MetaM (Option (Expr × Expr)) := do
  unless (t.find? (·.isAppOf ``Std.ExtTreeMap.ofList)).isSome do return none
  let mut thms : SimpTheorems := {}
  for n in [``Std.ExtTreeMap.ofList_eq_foldl, ``List.foldl_cons, ``List.foldl_nil] do thms ← thms.addConst n
  let ctx ← Simp.mkContext {} (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let (r, _) ← Meta.simp t ctx
  if r.proof?.isNone && r.expr == t then return none
  return some (r.expr, ← r.getProof)

end RefinedC.Tactics
