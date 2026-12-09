import RefinedC.Search.Net

/-!
# Hints and the index

Global instances have two explicit matching contracts. Active `[li_instance]`
registrations use the upstream net described below. Other active Lean instances use
Lean's index on the actual goal and native instance transparency. Both paths feed
the same cost/order/search machinery. Marker changes never alter Lean's instance
table; scopes and erasures of that table remain authoritative for availability.

An upstream candidate for a goal with head constant `k`: marked global instances of `k` (Lean's instance table queried with `k`
applied to fresh metavariables — the database's entry set under `k`), the port's hint externs of the consulted
databases headed by `k`, and the local hypotheses (class-typed under `only_classes`, every one otherwise), each source
a database the goal's modes may drop and each filtered by the net (Coq's `Bounded_net` lookup over
the entries under `k`, under the database's opacity — the entry set and its net built once per (database, head) and
environment state, the survivors reopened per search; the local hints netted per search under the first consulted
database's state, `class_tactics.ml:1091`). The kind
and the unstated cost follow the static classification with the closure; a global instance's cost is the
table's `1001 − priority`. The order: cost ascending, the local ones first among equals, then the most
recent — shim S1, the recency key the REGISTRATION order: a global's
`(module index, 1, entry index)` — the entry's position in its extension's entries for the module that registered it
(Lean's instance extension for instances, the port's extern extension for externs: the attribute's application
order within a module, the environment's import order across modules, the current module after every import), a
`local` registration (no exported entry) its declaration's `(module index, 0, line)`, a local hypothesis `(0, 0, its
position)`. An instance against an extern of one module at one cost — two sequences the entry indices cannot
interleave — is ordered by the declarations' positions, the later first (as on `init_int`'s
`Subsume`: `subsume_bytewise_eq_inst` against `uninit_mono_hint`, bytes.v:109 and 248), under the precondition that
the module registers each at its declaration (the port's form: the `attribute [instance …]` on the line after the
`[instance …]` definition, the extern's attribute on its definition); a registration outside its declaration's
module breaks that reading and such a tie refuses.
-/

namespace RefinedC.Search
open Lean Meta Elab Tactic RefinedC.Lithium

/-- The engine's refusal of a surface it does not model (a departure not established unobservable where it would
become observable, a flag it does not realise), tagged with the port's uncatchable tag so that no combinator of the
dictionary — `liFirst`, `liTry`, the enumerator's refusal — absorbs it: the run stops there, fail-closed. -/
def engineRefuse {m : Type → Type} [MonadExcept Exception m] {α : Type} (msg : MessageData) : m α :=
  -- class 2 of the port's failure classes: an unsupported capability, uncatchable by every
  -- combinator, never an alternative's cue
  throw (Exception.error .missing (.tagged liUnsupportedTag m!"typeclasses eauto: {msg}"))

inductive HintKind where
  | exact
  | apply (eapply : Bool)
  | extern
  deriving Inhabited, BEq, Repr

inductive HintSrc where
  /-- a global instance, its constant with fresh universe levels -/
  | const (e : Expr)
  | fvar (id : FVarId)
  | extern (e : LiHintExtern)
  deriving Inhabited

/-- S1's key, `(region, a, b, c)`, larger more recent (the
upstream's registration counter across files): region 1 is upstream's files — Lithium's, Caesium's and the typing's —
in Coq's load order, a positioned registration `(1, the file's load index, 2, the upstream line)` from
`RefinedC/Lithium/base.lean`'s table; region 0 upstream's dependencies (iris-lean, Lean core: Iris and stdpp load
before `lithium/base.v`) at `(0, module index, 1 for a registration event or 0 for a declaration, event or line)`;
region 2 every other unpositioned registration — a consumer's (after every upstream file, as a consumer's registrations
load after upstream's) and the port's own counterparts, whose equal-cost tie with a positioned hint on a goal
`checkMixedTie` refuses (upstream has no event to decide it by). A local hypothesis's `(0, 0, 0, position)`. -/
abbrev Seq := Nat × Nat × Nat × Nat

/-- The registration sequence of the environment's hints (S1): one ordering
of the registration events across instances and externs. The host records, per module, the instance extension's
entries in registration order and the port's extern extension's likewise, but no order across the two kinds; the
upstream's one hint list is in registration order across kinds. The one sequence is built here per module as the
events' *declaration* order (the registration-at-declaration discipline: `instance`, `@[li_hint_extern]`, or
`attribute [instance]` right after the declaration — the port's shapes, audited by
`scripts/reports/registration-shapes.py`), and consumed by the tie key; where the discipline is not established
the shape is unsupported and a tie that depends on it refuses:
- a module whose registrations of one kind are not in declaration order (the host shows that: entry order against
  declaration lines) is `unsupported` — a late `attribute [instance]` among instances, visible;
- a cross-kind tie within a module is read from the sequence only when the module is `audited`: the port's
  modules (the audit script's domain) or a module that declared
  `li_engine_registrations_at_declaration` (the engine's own probes) — the late registration the host cannot
  show (an instance declared, an extern registered, the instance registered after it: Rocq's most recent is the
  instance) is otherwise refused, never decided by a position upstream does not use.
A name registered twice keeps its latest entry. -/
structure RegOrder where
  /-- the raw registration events: `(module index, 1, event index)`, placed into the key by `recencyOf` -/
  seq : Std.HashMap Name (Nat × Nat × Nat) := {}
  /-- the import index of each module (the current module at `moduleNames.size`) -/
  moduleIdx : Std.HashMap Name Nat := {}
  /-- the modules holding a positioned registration (`RefinedC/Lithium/base.lean`'s table): an unpositioned hint of
  such a module, like one of the port's, is a port-side counterpart whose tie with a positioned hint refuses
  (`Search.lean`'s `checkMixedTie`) -/
  positionedModules : Std.HashSet Nat := {}
  /-- the modules whose registrations of one kind are out of declaration order (index into `moduleNames`; the
  current module is `moduleNames.size`) -/
  unsupported : Std.HashSet Nat := {}
  /-- the modules whose registrations are at their declarations by audit or declaration -/
  audited : Std.HashSet Nat := {}
  /-- the key's region of each module's unpositioned hints, by module index (the current module last): `0` a
      dependency's, `2` the project's (the port's counterparts, a consumer's); `none` a module the classification
      refuses to place (`moduleRegion?`), every keying of one of its hints raising class 2 (a whitelist of
      dependency prefixes would silently key Batteries and Qq as consumers) -/
  regions : Array (Option Nat) := #[]

/-- The modules under the port's registration-shape audit (`scripts/reports/registration-shapes.py`). -/
def auditedPrefixes : List Name := [`RefinedC.Lithium, `RefinedC.Typing, `RefinedC.Iris, `RefinedC.Caesium, `Iris]

/-- The port's packages (the two-zone rule's: the four counterparts of upstream's theories and the port
`RefinedCFrontend`): an unpositioned registration of theirs — a counterpart's, or the port's own (its AST's derived instances)
— has no event in upstream's registration sequence, so it is a port-side hint (region 2 of the key, its tie with a
positioned hint refused by `Search.checkMixedTie`), not a dependency's or a consumer's. -/
def portPrefixes : List Name := [`RefinedC.Caesium, `RefinedC.Iris, `RefinedC.Lithium, `RefinedC.Typing, `RefinedCFrontend]

/-- The project's own packages outside `portPrefixes` (region 2 of the key: a consumer's registrations come after every
upstream file's, as upstream's generated files load after the theories): the rest of the library (`RefinedC`: the
search, the tactic counterparts, the adequacy), its tests, the example proofs and the frontend's execution harness. A
module outside both lists is placed by its import closure (`moduleRegion?`): a consumer when it imports the project,
a dependency otherwise. -/
def consumerPrefixes : List Name :=
  [`RefinedC, `RefinedCTest, `RefinedCExamples, `CaesiumHarness]

/-- A module of the project's own packages, by name: the port's or a declared consumer's. -/
def isProjectModule (m : Name) : Bool :=
  portPrefixes.any (·.isPrefixOf m) || consumerPrefixes.any (·.isPrefixOf m)

/-- The key's region of a module's unpositioned hints, from its name and
whether its import closure reaches a module of the project (`isProjectModule`): the project's own modules are region
2 (the port's counterparts, refused on a tie with a positioned hint; a consumer's, after every upstream file); a module
of no project package that imports none is a dependency's — Lean core, Batteries, Qq, iris-lean, LemLib, the
semantics (whose ~130 generated roots share no prefix, so a dependency is told by what it is — a package the project
depends on, which cannot import the project — rather than by a list of prefixes that goes stale: a
whitelist `Init`/`Std`/`Lean`/`Iris` keys Batteries' and Qq's registrations as consumers, more recent than
every upstream hint, and an `Inhabited Unit` search then takes Batteries'
`instInhabitedLibraryNote` first) — region 0, as the dependencies load before `lithium/base.v`; a module of no project
package that does import the project is a consumer of the project — a user's project built on the consumer assembly
(`refinedc-frontend`: its generated spec module registers the typedefs' derived
instances), whose files load after every theory in upstream as any consumer's generated files do — region 2
(`recencyOf`'s refusal at keying is
reachable only for a module index outside the regions table, never for a classified module). -/
def moduleRegion? (m : Name) (importsProject : Bool) : Option Nat :=
  if isProjectModule m || importsProject then some 2
  else some 0

/-- The modules that declared their registrations at their declarations (`li_engine_registrations_at_declaration`). -/
initialize registrationsAtDeclarationExt : SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun s n => s.push n
    addImportedFn := fun ess => ess.foldl (· ++ ·) #[] }

/-- The current module declares that every explicit Lithium registration is at its declaration (the probes' modules: the
shape the audit script checks for the port). -/
elab "li_engine_registrations_at_declaration" : command => do
  let m := (← getEnv).header.mainModule
  modifyEnv fun env => registrationsAtDeclarationExt.addEntry env m

def instanceEntryName : ScopedEnvExtension.Entry InstanceEntry → Option Name
  | .global e => e.globalName?
  | .scoped _ e => e.globalName?

/-- A global's declaration position: its module (the current one after every import) and line. -/
def declaredAt (n : Name) : CoreM (Nat × Nat) := do
  let env ← getEnv
  let m := match env.getModuleIdxFor? n with
    | some i => i.toNat
    | none => env.header.moduleNames.size
  match ← findDeclarationRanges? n with
  | some r => return (m, r.range.pos.line)
  | none => return (m, 0)

/-- One module's events merged: each kind's entries in their own registration order (recorded by the host), the
two kinds interleaved by declaration line (the registration-at-declaration reading; an entry without a declaration
range takes its predecessor's line, so it follows it); a kind whose entries are out of declaration order marks the
module `unsupported` — its cross-kind ties cannot be read, its same-kind ties still follow the entries. -/
def mergeModule (reg : RegOrder) (i : Nat) (insts externs : Array Name) : CoreM RegOrder := do
  let lines (names : Array Name) : CoreM (Array (Nat × Name) × Bool) := do
    let mut out := #[]; let mut last := 0; let mut mono := true
    for n in names do
      let (_, line) ← declaredAt n
      let line := if line == 0 then last else line
      if line < last then mono := false
      last := max last line
      out := out.push (line, n)
    return (out, mono)
  let (is, monoI) ← lines insts
  let (xs, monoX) ← lines externs
  let mut seq := reg.seq
  let mut k := 0
  let mut a := 0; let mut b := 0
  while a < is.size || b < xs.size do
    let takeInst := b ≥ xs.size || (a < is.size && is[a]!.1 ≤ xs[b]!.1)
    if takeInst then seq := seq.insert is[a]!.2 (i, 1, k); a := a + 1
    else seq := seq.insert xs[b]!.2 (i, 1, k); b := b + 1
    k := k + 1
  return { reg with seq, unsupported := if monoI && monoX then reg.unsupported else reg.unsupported.insert i }

/-- The imported modules' part of the sequence, in import order. -/
def importedRegistrationOrder : CoreM RegOrder := do
  let env ← getEnv
  let mut reg : RegOrder := {}
  let declared := registrationsAtDeclarationExt.getState env
  -- whether each module's import closure reaches the project (`moduleRegion?`): the modules are in import order, a
  -- module after its imports (`importModulesCore`'s post-order), so one pass over the direct imports suffices
  let mut reaches : Array Bool := #[]
  for i in [0:env.header.moduleNames.size] do
    let mname := env.header.moduleNames[i]!
    reg := { reg with moduleIdx := reg.moduleIdx.insert mname i }
    let mut r := isProjectModule mname
    for imp in env.header.moduleData[i]!.imports do
      let some j := env.getModuleIdx? imp.module
        | liImplError m!"the module {imp.module}, imported by {mname}, is not in the environment's module list"
      let some rj := reaches[j.toNat]?
        | liImplError m!"the module {imp.module} is listed after {mname}, which imports it: the import order is not the post-order the region classification reads"
      r := r || rj
    reaches := reaches.push r
    reg := { reg with regions := reg.regions.push (moduleRegion? mname r) }
    let insts := ((instanceExtension.ext.getModuleEntries env i).filterMap instanceEntryName).filter
      (isLiInstance env)
    let externs := (liHintExternExt.getModuleEntries env i).map (·.decl)
    reg ← mergeModule reg i insts externs
    if auditedPrefixes.any (·.isPrefixOf mname) || declared.contains mname then
      reg := { reg with audited := reg.audited.insert i }
  for n in liUpstreamPositioned env do
    if let some i := env.getModuleIdxFor? n then
      reg := { reg with positionedModules := reg.positionedModules.insert i.toNat }
  return reg

/-- The imported part cached for the process. Marker membership is part of the
key: local opt-ins or erasures of imported declarations change the upstream events.
Ordinary Lean registrations never contribute upstream provenance or ordering. -/
initialize importedRegistrationOrderCache : IO.Ref (Option (Name × Nat × NameSet × RegOrder)) ← IO.mkRef none

def registrationOrder : CoreM RegOrder := do
  let env ← getEnv
  let nmods := env.header.moduleNames.size
  let marked := liInstanceExt.getState env
  let mut reg ← match ← importedRegistrationOrderCache.get with
    | some (mm, n, previous, r) =>
      if mm == env.header.mainModule && n == nmods && Std.TreeSet.beq marked previous then pure r
      else importedRegistrationOrder
    | none => importedRegistrationOrder
  importedRegistrationOrderCache.set (some (env.header.mainModule, nmods, marked, reg))
  -- the current module: the entries added so far, most recent first in the state
  let insts := ((instanceExtension.ext.getState env).newEntries.reverse.filterMap instanceEntryName).filter
    (isLiInstance env)
  let externs := (liHintExternExt.getEntries env).reverse.map (·.decl)
  reg ← mergeModule reg nmods insts.toArray externs.toArray
  reg := { reg with moduleIdx := reg.moduleIdx.insert env.header.mainModule nmods }
  -- the module under elaboration is the consumer of the search, whatever its name (a file through `lake env lean` is
  -- `_stdin`): its registrations are the most recent, as upstream's current file's — region 2; a port name
  -- still reads as port-side in `Search.checkMixedTie`
  reg := { reg with regions := reg.regions.push (some 2) }
  -- the current module holds a positioned registration (`positionedModules`, the mixed-tie refusal) when one of its
  -- own entries positions a name declared in it — read from the module's entries (`liUpstreamPosExt.getEntries`), never
  -- by a scan of the imported table: a positioned name declared here is registered here (a registration realises an
  -- existing declaration, and an import cannot name this module's), so the test is the same; the scan of every
  -- positioned name per call (751 names, 11.4 k heartbeats a search) would double
  -- the search's cost
  if (liUpstreamPosExt.getEntries env).any fun e => (env.getModuleIdxFor? e.decl).isNone then
    reg := { reg with positionedModules := reg.positionedModules.insert nmods }
  let declared := registrationsAtDeclarationExt.getState env
  if auditedPrefixes.any (·.isPrefixOf env.header.mainModule) || declared.contains env.header.mainModule then
    reg := { reg with audited := reg.audited.insert nmods }
  return reg

structure Hint where
  kind : HintKind
  name : Name
  cost : Nat
  isLocal : Bool
  seq : Seq
  /-- a global's declaration `(module index, line)`: the cross-kind tie-break within a module (S1) -/
  declPos : Nat × Nat := (0, 0)
  src : HintSrc
  /-- Unmarked Lean globals use native indexing and transparency. -/
  leanInstance : Bool := false
  deriving Inhabited

/-- Coq's text for the hint in the trace. -/
def Hint.text (h : Hint) : String :=
  match h.kind with
  | .exact => s!"exact {h.name}"
  | .apply false => s!"simple apply {h.name}"
  | .apply true => s!"simple eapply {h.name}"
  | .extern => s!"(*external*) {h.name}"

/-- The engine's parameters for one call: the databases consulted, `only_classes`, the depth limit, the
registration sequence of the environment's hints (S1; `registrationOrder`, taken once per call). -/
structure Ctx where
  dbs : List Name
  onlyClasses : Bool
  limit : Option Nat := none
  regOrder : RegOrder := {}

/-- The number of syntactic products. -/
def countForalls : Expr → Nat
  | .forallE _ _ b _ => countForalls b + 1
  | _ => 0

/-- A hint's type as Coq reads upstream's: with the reducible abbreviations at the head of each product and at
the conclusion's head unfolded (`whnfR` along the telescope and on the conclusion). The dictionary renders an upstream
`Notation` (`SimplBoth P Ps := ∀ b, SimplAndImpl b true true P Ps`, simpl_classes.v:32; `SimplImpl P Ps :=
SimplAndImpl true true true P Ps`) as an `abbrev`; Coq sees the notation's expansion — the products and the class
head it exposes, the class's arguments the notation fixes — and so must the engine's indexing, classification,
`simple apply` and the net (otherwise `simpl_it_elem_of`, stated through `SimplBoth`, is never applied on
`SimplAndImpl true _ _ (n ∈ i32) _`, and an instance stated through `SimplImpl` is a root wildcard of the net,
its conclusion's head the abbreviation, where upstream's pattern reads `SimplAndImpl true true true P Ps`). Nothing
beyond reducible transparency: Coq's `simple apply` unfolds no definition. `noting`: at a net's build (`hintPath`,
`globalEntries`' kinds and costs) every constant the reading decides on is noted for the cache (an abbrev
at a class's head made irreducible after the cache filled would leave a cached survivor a fresh build
drops, and would move a cached entry's kind and cost); the per-candidate reading in `applyHint` and the local hints'
are not noted — nothing of theirs is cached — and keep Lean's `whnf` cache, which a predicate turns off. The noting
reading runs at `.default` transparency, where Lean's `whnfMatcher` keeps the ambient predicate for a matcher's
discriminant (at `.reducible` it swaps in its own `canUnfoldAtMatcher`, a reading the cache could not see:
an abbrev consulted only in a conclusion's match discriminant, made irreducible after the cache filled,
would leave a stale net), the predicate deciding as `whnfR`'s reading does: `canUnfoldAtMatcher` at `.reducible` — what the
swap applies to a discriminant, applied everywhere. Two differences from `whnfR` remain, both excluded by one
argument: the constants `canUnfoldAtMatcher` lists beyond the reducible status (`OfNat.ofNat`, the `decEq` family,
the `[match_pattern]` definitions and the rest of its list) are now unfolded outside a discriminant too, and
`unfoldDefault`'s `backward.whnf.reducibleClassField` clause — a `[reducible]` class field's unfolding reducing the
instance projection at `.instances`, fired at `.reducible` only — is skipped at `.default`; neither such a constant nor
a reducible class projection is ever a class goal's head, so the reduct is `whnfR`'s on every hint type (checked over
the typing environment's instance conclusions, 0 differing). -/
def hintTypeR (ty : Expr) (noting : Bool := false) : MetaM Expr :=
  if noting then
    withTransparency .default <| withCanUnfoldPred (fun cfg ci => do
        noteConsulted ci.name; canUnfoldAtMatcher { cfg with transparency := .reducible } ci) <|
      forallTelescopeReducing ty fun xs b => do mkForallFVars xs (← whnf b)
  else withReducible <| forallTelescopeReducing ty fun xs b => do mkForallFVars xs (← whnfR b)

/-- The static classification of a hint's type, with the closure: `(premises, missing)`.
A binder is determined when the conclusion mentions it, or the type of a determined binder does; a binder a later
binder's type mentions that is not determined is missing; the rest are premises. -/
def classifyBinders (ty : Expr) (noting : Bool := false) : MetaM (Nat × Nat) := do forallTelescope (← hintTypeR ty noting) fun xs concl => do
  let n := xs.size
  let tys ← xs.mapM fun x => do instantiateMVars (← inferType x)
  let concl ← instantiateMVars concl
  let mut determined : Array Bool := Array.replicate n false
  for i in [0:n] do
    if concl.containsFVar xs[i]!.fvarId! then determined := determined.set! i true
  let mut changed := true
  while changed do
    changed := false
    for j in [0:n] do
      if determined[j]! then
        for i in [0:n] do
          if !determined[i]! && tys[j]!.containsFVar xs[i]!.fvarId! then
            determined := determined.set! i true
            changed := true
  let mut prem := 0
  let mut miss := 0
  for i in [0:n] do
    let later := (List.range n).any fun j => j > i && tys[j]!.containsFVar xs[i]!.fvarId!
    if determined[i]! then pure ()
    else if later then miss := miss + 1
    else prem := prem + 1
  return (prem, miss)

/-- The kind and the unstated cost of a hint from its type: no product → `exact` at 0; else `apply`, `eapply`
when a binder is missing, at premises + missing. -/
def kindOfType (ty : Expr) (noting : Bool := false) : MetaM (HintKind × Nat) := do
  let ty ← hintTypeR ty noting
  if !ty.isForall then return (.exact, 0)
  let (prem, miss) ← classifyBinders ty noting
  return (.apply (miss > 0), prem + miss)

/-- The table's reading of an instance's cost. -/
def costOfPriority (prio : Nat) : Nat := if prio ≤ 1001 then 1001 - prio else 0

/-- A hint's upstream position as its key: `(the upstream file's load
index, 2, the upstream line)` from `RefinedC/Lithium/base.lean`'s table — upstream's registration sequence across files,
independent of the environment's linearisation of the port's modules; `2` above the port-only key's `1`, so that a
port-only registration of a module standing for the same file is older than every positioned one of that file. -/
def upstreamKey? (n : Name) : CoreM (Option Seq) := do
  let some (file, line) := liUpstreamPos? (← getEnv) n | return none
  return some (1, file, 2, line)

/-- S1: a global hint's key (`Seq`) — its upstream position when it carries one (`upstreamKey?`); else from its registration
event, or (a `local` registration leaves no entry) its declaration's module and line, placed in its module's region
(`RegOrder.regions`, `moduleRegion?`): a dependency's in region 0, the project's in region 2; a
module the classification does not place refuses (class 2, the port's uncatchable tag: no combinator absorbs it),
never a silent region. -/
def recencyOf (reg : RegOrder) (n : Name) : CoreM Seq := do
  if let some sq ← upstreamKey? n then return sq
  let env ← getEnv
  let modName (i : Nat) : Name := if h : i < env.header.moduleNames.size then env.header.moduleNames[i] else env.header.mainModule
  let place (m k e : Nat) : CoreM Seq := do
    match reg.regions[m]? with
    | some (some r) => return (r, m, k, e)
    | _ => throw (Exception.error .missing (.tagged liUnsupportedTag m!"typeclasses eauto: unsupported capability: the hint `{n}` is registered by the module `{modName m}`, which has no region in the registration order (a dependency's is region 0, the project's and its consumers' region 2, `moduleRegion?`): unclassified for the key's regions, refused rather than placed in a region upstream's load order does not give it"))
  if let some (m, k, e) := reg.seq[n]? then return ← place m k e
  let (m, l) ← declaredAt n
  place m 0 l

/-- The head constant of the product-stripped conclusion (Coq's `decompose_app_bound`). -/
def goalHead? (ty : Expr) : Option Name := ty.getForallBody.getAppFn.consumeMData.constName?

/-- The active `[li_instance]` entries under class `k`, from Lean's index for `k` applied to fresh
metavariables (`getUnify`: the root key `k/arity`, every argument a hole) — name and priority, the erased left out —
with the query's arity: the entry set under `k` of `typeclass_instances`, and what the net's cache holds to tell a
change of the table under `k` (`attribute [local instance]` goes to the scope's state
and not to the extension's entries; a scope's activation or end, an erasure, a re-registration move this set and
nothing counted). A constant that is not a class has no entries (and its arity, should it become one). -/
def instanceSignature (k : Name) : MetaM (Array (Name × Nat) × Nat) := do
  let arity := countForalls (← getConstInfo k).type
  unless isClass (← getEnv) k do return (#[], arity)
  let idx ← getGlobalInstancesIndex
  let erased ← getErasedInstances
  let env ← getEnv
  -- the query's metavariables (named after the class's binders) are discarded with its state: left in the context
  -- they would shadow the goal's own in the trace's rendering (a hole `?n` printed `?n✝` after the query)
  withoutModifyingState do
    let c ← mkConstWithFreshMVarLevels k
    let (ms, _, _) ← forallMetaTelescope (← inferType c)
    let es ← idx.getUnify (mkAppN c ms)
    pure (es.filterMap (fun e => match e.val with
      | .const n _ => if erased.contains n || !isLiInstance env n then none else some (n, e.priority)
      | _ => none), ms.size)

/-- The sentinel of a count that met an entry not cached. -/
def badCount : Nat := 0xFFFFFFFFFFFF

/-- The values at an index node counted against the cached set (name → priority), the erased left out; `badCount` at
the first that is not there — index recursion, no allocation per value (a `for` in `Id` boxes its step per
iteration: measured dearer than the query it stands in for). -/
partial def countVals (erased : PHashSet Name) (marked : NameSet) (cached : Std.HashMap Name Nat) (vs : Array InstanceEntry) (i n : Nat) : Nat :=
  if h : i < vs.size then
    match vs[i].val with
    | .const nm _ =>
      if erased.contains nm || !marked.contains nm then countVals erased marked cached vs (i + 1) n
      else if cached.contains nm && cached.getD nm 0 == vs[i].priority then countVals erased marked cached vs (i + 1) (n + 1)
      else badCount
    | _ => countVals erased marked cached vs (i + 1) n
  else n

mutual
/-- A subtree's values counted (`countVals`), the node's then its children's. -/
partial def trieCount (erased : PHashSet Name) (marked : NameSet) (cached : Std.HashMap Name Nat) : DiscrTree.Trie InstanceEntry → Nat → Nat
  | .node vs cs, n =>
    let n := countVals erased marked cached vs 0 n
    if n == badCount then badCount else childrenCount erased marked cached cs 0 n
partial def childrenCount (erased : PHashSet Name) (marked : NameSet) (cached : Std.HashMap Name Nat)
    (cs : Array (DiscrTree.Key × DiscrTree.Trie InstanceEntry)) (i n : Nat) : Nat :=
  if h : i < cs.size then
    let n := trieCount erased marked cached cs[i].2 n
    if n == badCount then badCount else childrenCount erased marked cached cs (i + 1) n
  else n
end

/-- Whether the table's entries under `k` are still the `cached` ones (name → priority), read off Lean's instance
index in place: the subtree under the root key `k/arity` — the whole of it, as the entry query's holes take it — and
the root wildcard's own values (`getStarResult`), the erased left out, each looked up in `cached` and counted against
its size. Unmarked entries are excluded on every walk, so marking, unmarking and
scope changes invalidate the upstream cache even when Lean membership is unchanged.
A walk and no allocation, where the query itself allocated its result per search (measured 0.64 M of
contig's 10.5 M engine heartbeats). -/
def instanceSignatureHolds (k : Name) (arity : Nat) (cached : Std.HashMap Name Nat) : CoreM Bool := do
  let idx ← getGlobalInstancesIndex
  let erased ← getErasedInstances
  let marked := liInstanceExt.getState (← getEnv)
  let n := match idx.root.find? (.const k arity) with
    | some t => trieCount erased marked cached t 0
    | none => 0
  if n == badCount then return false
  let n := match idx.root.find? .star with
    | some (.node vs _) => countVals erased marked cached vs 0 n
    | none => n
  return n != badCount && n == cached.size

/-- The global instances of the class `k`, static (the entry set under `k` of `typeclass_instances`): the
kind, cost and keys from the table (`sig`, `instanceSignature`'s list), the constant with its level parameters as a
placeholder — `reopen` gives a survivor its fresh universe levels per search. -/
def globalEntries (reg : RegOrder) (sig : Array (Name × Nat)) : MetaM (Array Hint) := do
  let mut out := #[]
  for (n, prio) in sig do
    let (kind, _) ← kindOfType (← getConstInfo n).type (noting := true)
    let seq ← recencyOf reg n
    let declPos ← declaredAt n
    out := out.push { kind, name := n, cost := costOfPriority prio, isLocal := false, seq, declPos, src := .const (mkConst n) }
  return out

/-- A survivor reopened for the search: a global instance with fresh universe levels (`isDefEq` assigns
the level metavariable of `List.nil.{?u} Nat` against `List.{0} Nat`). -/
def Hint.reopen (h : Hint) : MetaM Hint := do
  match h.src with
  | .const _ => if h.isLocal then return h else return { h with src := .const (← mkConstWithFreshMVarLevels h.name) }
  | _ => return h

/-- Restore native instance unfolding, including Lean's normal cache and matcher
behavior, independently of an enclosing upstream predicate. -/
def withLeanInstanceTransparency {α : Type} (action : MetaM α) : MetaM α :=
  withConfig (fun cfg => { cfg with transparency := .instances, canUnfoldPredicateConfig := .default }) <|
    withReader (fun ctx => { ctx with customCanUnfoldPredicate? := none }) action

/-- Ordinary instances use Lean's index on the actual goal. Query afresh for
scope and goal changes; only marked rules enter the cached upstream net. -/
def leanInstanceCandidates (reg : RegOrder) (goal : Expr) : MetaM (Array Hint) :=
    withLeanInstanceTransparency do
  let env ← getEnv
  let index ← getGlobalInstancesIndex
  let entries ← forallTelescopeReducing goal fun _ concl => do
    -- Like Lean's instance lookup, recognize reducible aliases of classes.
    unless (← isClass? concl).isSome do return #[]
    index.getUnify concl
  -- Lean consumes its stable priority-sorted index results from the back. This
  -- preserves the index's preference for specific entries over generic ones.
  let entries := (entries.insertionSort fun a b => a.priority < b.priority).reverse
  let erased ← getErasedInstances
  let sig ← entries.filterMapM fun e => match e.val with
    | .const n _ =>
      pure <| if erased.contains n || isLiInstance env n || (env.isExporting && !env.contains n) then none
      else some (n, e.priority)
    | _ => throwError "Lithium: non-constant entry in Lean's global instance index"
  (← globalEntries reg sig).mapM fun h => do
    return { (← h.reopen) with leanInstance := true }

/-- An abstracted pattern is a lambda over its holes (`abstractMVars`); its body's head is the pattern's. -/
def stripLambdas : Expr → Expr
  | .lam _ _ b _ => stripLambdas b
  | e => e

/-- The port's externs of the database `db` whose pattern is headed by `k`, static: only the databases
the call names are consulted — `core` (Coq's `trivial`'s, the port's `solvers.lean`) is never
consulted by a `typeclass_instances` or `li_entails` search (probe P14). -/
def externEntries (reg : RegOrder) (db : Name) (k : Name) : CoreM (Array Hint) := do
  let mut out := #[]
  for e in liHintExternExt.getState (← getEnv) do
    unless e.db == db do continue
    unless (stripLambdas e.pattern.expr).getForallBody.getAppFn.consumeMData.constName? == some k do continue
    -- a term hint (`.resolve`) is not an extern: the consumer fails closed on the entry's kind — even for an entry
    -- registered past the attribute's refusal — until the term-hint application path exists
    if e.kind matches .resolve then
      throw (Exception.error .missing (.tagged liUnsupportedTag m!"typeclasses eauto: unsupported capability: the term hint `{e.decl}` (`li_hint_resolve`) in the database `{e.db}` — the engine applies tactic hints only until the term-hint application path exists"))
    let seq ← recencyOf reg e.decl
    let declPos ← declaredAt e.decl
    out := out.push { kind := .extern, name := e.decl, cost := e.cost, isLocal := false, seq, declPos, src := .extern e }
  return out

/-- The path of a hint's pattern: an instance's or a hypothesis's `DefaultPattern` — its conclusion with
metavariables for its binders (`clenv_type`, `hnf = false`: `classes.ml:52`, `hints.ml:1643`), read through
`hintTypeR` as `applyHint` and `kindOfType` read it (a hypothesis `SimplBoth P Q` is the
upstream's `∀ b, SimplAndImpl b true true P Q` — read as it is, its `prod` label would prune it for every goal of the class
the unifier applies it to), labelled by the goal-side function under the database's opacity, a metavariable a
wildcard; an extern's `SyntacticPattern`, its holes reopened as metavariables (`openAbstractMVarsResult`, as
`matchExtern` reopens them) and wildcards — reopened, not stripped to bound variables, so that `spell` reads a node
under a hole as it reads the goal's (with the holes left as loose bound variables no
node containing one would be spelled, and `Normalize _ ((_ : Nat) - 0) _` would label `gr HSub.hSub` where the goal's `n - 0`
reads `Nat.sub n 0` — pruned where the syntactic matcher matches, once `Nat.sub` is opaque). The metavariables are
discarded with the state. -/
def hintPath (db : LiHintDb) (h : Hint) : MetaM (List Key) := withoutModifyingState do
  match h.src with
  | .extern e =>
    let (_, _, pat) ← openAbstractMVarsResult e.pattern
    pathOf (patDiscrSyntactic db) pat
  | .const _ =>
    let c ← mkConstWithFreshMVarLevels h.name
    let (_, _, concl) ← forallMetaTelescope (← hintTypeR (← inferType c) (noting := true))
    pathOf (valDiscr db) concl
  | .fvar x =>
    let (_, _, concl) ← forallMetaTelescope (← hintTypeR (← instantiateMVars (← x.getType)) (noting := true))
    pathOf (valDiscr db) concl

/-- The net over the entries `mkHints` builds — each entry's path inserted (`Dn.add`) — with the standing of every
constant the build consulted (`Standing`, the net's cache), each noted once: the entries' kinds and costs read through
`hintTypeR` are built under the noting too (were the kinds read before the noting
began, a status moved on an abbrev at a class's head would leave a cached entry's kind and cost stale). -/
def buildNet (db : LiHintDb) (mkHints : MetaM (Array Hint)) : MetaM (Array Hint × Trie × Array Standing) := do
  consultedRef.set (some #[])
  plainMemoRef.set {}
  try
    let hs ← mkHints
    let mut t := Trie.empty
    for i in [0:hs.size] do
      t := t.insert (← hintPath db hs[i]!) i
    let names := (← consultedRef.get).getD #[]
    let mut seen : Std.HashSet Name := {}
    let mut st := #[]
    for n in names do
      unless seen.contains n do seen := seen.insert n; st := st.push (← standingOf n)
    return (hs, t, st)
  finally consultedRef.set none

/-- What a (database, head)'s net was built from — Coq's net is the database value's, current at every registration
(`addkv`, `add_tac`) and rebuilt when the transparent state changes (`rebuild_db` on `set_transparent_state`): the
module and its imports (fixed while a module elaborates); the extern table's entries (the port's extension is
append-only and global, so their count); the database's own record (its opacity). Beside the key, a cached net
holds the table's entries under its head it was built from (`CachedNet.insts`, checked in place by
`instanceSignatureHolds`: every registration kind, scope and erasure moves them, where a
count of the extension's entries would miss `attribute [local instance]`) and the standings of the constants the
labelling consulted (`standingsHold`). The two host options the reading obeys are in the key as well
(`smartUnfolding`, which `unfoldDefinition?` consults; `backward.whnf.reducibleClassField`, which `whnfR` consults on a
`@[reducible]` class field — `hintTypeR`'s reading): set per command, so a net built under one value and reused under
another in the same module is constructible, and the key has no stated limit. -/
structure NetKey where
  mainModule : Name
  nmods : Nat
  nExt : Nat
  db : Bool × Bool × Bool × Array Name × Array Name
  opts : Bool × Bool
  deriving BEq

def netKey (d : LiHintDb) : CoreM NetKey := do
  let env ← getEnv
  let o ← getOptions
  return { mainModule := env.header.mainModule, nmods := env.header.moduleNames.size,
           nExt := (liHintExternExt.getEntries env).length,
           db := (d.constantsOpaque, d.variablesOpaque, d.projectionsOpaque, d.transparentConsts, d.opaqueConsts),
           opts := (smartUnfolding.get o, backward.whnf.reducibleClassField.get o) }

/-- A cached net: its key, the table's entries under its head (name → priority) with the query's arity, the standings
it consulted, the entry set and the trie. -/
structure CachedNet where
  key : NetKey
  insts : Std.HashMap Name Nat
  arity : Nat
  standings : Array Standing
  hints : Array Hint
  trie : Trie

/-- The nets, one per (database, head). -/
initialize netCache : IO.Ref (Std.HashMap (Name × Name) CachedNet) ← IO.mkRef {}

/-- The engine's refusal of a database created without `discriminated`: Coq's net for
such a database is the `ts = None` net (`btermdn.ml:71,76,79,119`; `hints.ml:671` `dn_ts`: every bodied constant and
every projection evaluable, a lambda `Nothing` at an empty stack, an `exact` hint pattern-less at `:754`) — not
modelled; the port's own databases are all `discriminated` (`core`, which the engine never consults, is not). Class
2, uncatchable: never netted as if discriminated. -/
def refuseUndiscriminated (d : LiHintDb) : MetaM Unit := do
  unless d.discriminated do
    engineRefuse m!"unsupported capability: the database `{d.name}` was created without `discriminated` — the engine models Coq's net under a transparent state and not the undiscriminated net (`ts = None`: every bodied constant evaluable, a lambda `Nothing` at an empty stack, an `exact` hint pattern-less), so a search consulting it is refused rather than netted as if discriminated"

/-- The entry set under `k` in `db` and its net, built once per environment state and reused while the key holds
and every consulted constant stands as it did: `typeclass_instances`'s instances of `k` (Lean's table) with the
database's externs headed by `k`; another database's externs alone. -/
def dbNet (reg : RegOrder) (db k : Name) : MetaM (Array Hint × Trie) := do
  let d ← getLiHintDb (m := MetaM) db
  refuseUndiscriminated d
  let key ← netKey d
  let withInstances := db == `typeclass_instances
  if let some c := (← netCache.get)[(db, k)]? then
    if c.key == key && (!withInstances || (← instanceSignatureHolds k c.arity c.insts)) && (← standingsHold c.standings) then
      return (c.hints, c.trie)
  let (sig, arity) ← if withInstances then instanceSignature k else pure (#[], 0)
  let (hs, t, st) ← buildNet d do
    let gl ← globalEntries reg sig
    let ex ← externEntries reg db k
    pure (gl ++ ex)
  let insts := sig.foldl (fun m (n, prio) => m.insert n prio) ({} : Std.HashMap Name Nat)
  netCache.modify (·.insert (db, k) { key, insts, arity, standings := st, hints := hs, trie := t })
  return (hs, t)

/-- The database's survivors for the goal's conclusion `concl` (the products stripped), reopened, with the entry set's
size: `Hint_db.map_eauto`'s `lookup_tacs` over `sentry_bnet`, the goal labelled under the database's opacity. A
survivor's recency key (S1) is read from the call's registration sequence here, never from the cache: a registration
after the build under another head moves the current module's sequence (`mergeModule`'s interleaving by
declaration line), and the net knows nothing of it. -/
def netCandidates (reg : RegOrder) (db k : Name) (concl : Expr) : MetaM (Array Hint × Nat) := do
  let d ← getLiHintDb (m := MetaM) db
  let (hs, t) ← dbNet reg db k
  let idxs ← t.lookup (valDiscr d) concl
  let mut out := #[]
  for i in idxs do
    let h ← hs[i]!.reopen
    out := out.push { h with seq := ← recencyOf reg h.name }
  return (out, hs.size)

/-- Whether `whnfR` leaves the head of `e` where it is — so that `hintTypeR` reads the head `goalHead?` reads
(`localEntries`): a free variable without a value, a metavariable (instantiated already), a sort, a literal, a
constant that reducible transparency neither unfolds (not `@[reducible]`: `canUnfoldDefault` at `.reducible` takes
that status alone) nor reduces (no matcher, no auxiliary recursor — `casesOn`, `recOn`, `brecOn`, which `whnfCore`
delta-reduces at every transparency — no recursor or quotient operator). A `@[reducible]` constant (a reducible
projection function included: `whnfR` unfolds it to a `.proj` node whatever its argument),
a let-bound variable (`zetaDelta`), a lambda, a `let`, a projection node, a bound variable: not
rigid, the reading decides. On the profile set the reading on every hypothesis of a (b)/(c) search cost 8 % of
contig's engine heartbeats (`cand` 2.89 M → 3.68 M), the rigid heads being most of a
Lithium context's (`l ◁ₗ ty` with `ty` a variable, a pure fact under a class method). -/
def rigidAtReducible (e : Expr) : MetaM Bool := do
  match e.getAppFn.consumeMData with
  | .fvar x => return !(← x.getDecl).isLet
  | .mvar _ | .sort _ | .lit _ | .forallE .. => return true
  | .const c _ =>
    let env ← getEnv
    if isMatcherCore env c || isAuxRecursor env c then return false
    match env.find? c with
    | some (.recInfo _) | some (.quotInfo _) => return false
    | _ => pure ()
    return (← getReducibilityStatus c) != .reducible
  | _ => return false

/-- The head `hintTypeR` reads, by one `whnfR` per product level: the reduct a product is entered (`hintTypeR`'s
`forallTelescopeReducing`), else its head — `hintTypeR` itself reduces each body twice (the telescope's test for a
product and its own `whnfR`) and rebuilds the type, which the head does not need. -/
partial def goalHeadR (ty : Expr) : MetaM (Option Name) := do
  match ← whnfR ty with
  | .forallE n d b bi => withLocalDecl n bi d fun x => goalHeadR (b.instantiate1 x)
  | b => return b.getAppFn.consumeMData.constName?

/-- The local hypotheses as hints: under `only_classes` the goal's local instances of `k`, else every
hypothesis whose conclusion head is `k` through `hintTypeR` — as `kindOfType`, `hintPath` and `applyHint` read the
type, and as Coq's `make_resolves` sees the notation's expansion: a hypothesis `SimplBoth P Q` is collected under
`SimplAndImpl` (on the type as it is its head is the abbreviation and it would never be
an entry of (b)/(c)); the reading is run only where it can move the head (`rigidAtReducible`, then `goalHeadR`), the
syntactic head being the read head everywhere else; the position in the context is the recency. The local database is netted too
(`make_hints`, `class_tactics.ml:428–429`: `Hint_db.empty st true` under the first consulted database's state,
`:1091`), per search: the hypotheses' entries, their net, the survivors for `concl`. -/
def localEntries (ctx : Ctx) (k : Name) : MetaM (Array Hint) := do
  let mut out := #[]
  if ctx.onlyClasses then
    for li in ← getLocalInstances do
      if li.className == k then
        let decl ← li.fvar.fvarId!.getDecl
        let (kind, cost) ← kindOfType (← instantiateMVars decl.type)
        out := out.push { kind, name := decl.userName, cost, isLocal := true, seq := (0, 0, 0, decl.index), src := .fvar decl.fvarId }
  else
    let decls := (← getLCtx).foldl (init := #[]) fun acc d => acc.push d
    for decl in decls do
      if decl.isImplementationDetail then continue
      let ty ← instantiateMVars decl.type
      let hd ← if ← rigidAtReducible ty.getForallBody then pure (goalHead? ty) else goalHeadR ty
      if hd == some k then
        let (kind, cost) ← kindOfType ty
        out := out.push { kind, name := decl.userName, cost, isLocal := true, seq := (0, 0, 0, decl.index), src := .fvar decl.fvarId }
  return out

def localCandidates (ctx : Ctx) (k : Name) (concl : Expr) : MetaM (Array Hint × Nat) := do
  -- the local database is always discriminated (`Hint_db.empty st true`) under the first consulted database's state;
  -- that database created without `discriminated` is the search's refusal, here as in `dbNet`
  let d ← getLiHintDb (m := MetaM) (ctx.dbs.headD `typeclass_instances)
  refuseUndiscriminated d
  let hs ← localEntries ctx k
  if hs.isEmpty then return (#[], 0)
  let (_, t, _) ← buildNet d (pure hs)
  let idxs ← t.lookup (valDiscr d) concl
  return (idxs.map (hs[·]!), hs.size)

private def seqLt (a b : Seq) : Bool :=
  a.1 < b.1 || (a.1 == b.1 && (a.2.1 < b.2.1 || (a.2.1 == b.2.1 &&
    (a.2.2.1 < b.2.2.1 || (a.2.2.1 == b.2.2.1 && a.2.2.2 < b.2.2.2)))))

def Hint.isExtern (h : Hint) : Bool := match h.src with | .extern _ => true | _ => false

/-- S1's recency between two globals: by module (the later import first); within a module by the one registration
sequence across kinds (`RegOrder`: the later event first). -/
def moreRecent (a b : Hint) : Bool :=
  seqLt b.seq a.seq

/-- Cost ascending. Among equals, the explicit database precedes ordinary Lean
globals. Its local-first/registration-recency order is unchanged; ordinary
globals retain the effective Lean index order supplied by `leanInstanceCandidates`.
The insertion sort is stable within that native group. -/
def orderCandidates (hs : Array Hint) : Array Hint :=
  hs.insertionSort fun a b =>
    a.cost < b.cost || (a.cost == b.cost &&
      -- At equal cost the explicit database (including locals/externs) comes
      -- first. Native candidates retain their already-sorted Lean index order;
      -- upstream recency must not reorder the host library's specific/generic rules.
      if a.leanInstance != b.leanInstance then !a.leanInstance
      else if a.leanInstance then false
      else (a.isLocal && !b.isLocal) || (a.isLocal == b.isLocal &&
        (moreRecent a b || (!moreRecent b a && Name.lt a.name b.name))))

/-- The unsupported registration shapes refused: an equal-cost tie between two globals of one module is decided
by the sequence only where the sequence is the registration order — refused when the module's registrations of one
kind are out of declaration order (`unsupported`), when the tie is across kinds and the module is not `audited`
(the cross-kind order is not recorded by the host), or when one was registered from another module than its
declaration's (a late `attribute [instance]` elsewhere). The mixed tie of a positioned and an unpositioned
port hint on a goal is `Search.lean`'s `checkMixedTie`, beside the
application it tests with. -/
def checkTieKeys (reg : RegOrder) (hs : Array Hint) : TacticM Unit := do
  -- Native entries are ordered by Lean's index, not upstream registration events.
  let hs := hs.filter (!·.leanInstance)
  let env ← getEnv
  let modName (i : Nat) : Name := if h : i < env.header.moduleNames.size then env.header.moduleNames[i] else env.header.mainModule
  -- the module a hint was registered from (its event's), else its declaration's
  let modOf (h : Hint) : Nat := (reg.seq[h.name]?.map (·.1)).getD h.declPos.1
  for i in [1:hs.size] do
    let a := hs[i-1]!; let b := hs[i]!
    if a.cost == b.cost && !a.isLocal && !b.isLocal && modOf a == modOf b then
      let m := modOf a
      -- the upstream positions: two positioned hints are ordered by upstream's
      -- sequence, nothing to refuse; the shapes below concern two unpositioned registrations of one module
      if (← upstreamKey? a.name).isSome || (← upstreamKey? b.name).isSome then continue
      if a.isExtern != b.isExtern && reg.unsupported.contains m then
        engineRefuse m!"the equal-cost candidates {a.name} and {b.name} are an instance and an extern of one module, {modName m}, whose registrations of one kind are not in declaration order: the sequence across the kinds is not recorded by the host (an unsupported registration shape, F3)"
      if a.isExtern != b.isExtern && !reg.audited.contains m then
        engineRefuse m!"the equal-cost candidates {a.name} and {b.name} are an instance and an extern of one module, {modName m}, whose order across kinds is not recorded by the host and which is neither in the audited port nor declared `li_engine_registrations_at_declaration`: an unsupported registration shape, refused rather than decided by a position upstream does not use"
      for h in [a, b] do
        if h.seq.2.2.1 == 1 && h.declPos.1 != modOf h then
          engineRefuse m!"the equal-cost candidates {a.name} and {b.name} are of one module, and {h.name} was registered from another module than its declaration's: the registration sequence across them is not recorded by the host (an unsupported registration shape, F3)"

/-- The candidates of a goal with head `k`, in order, with the size of the entry sets the nets filtered (the
profile's root figure); run under the goal's context. Each consulted database the goal's modes admit contributes its
net's survivors (`hintmap_of` over `local_db :: db_list`), the local database its own. -/
def candidatesOf (ctx : Ctx) (k : Name) (goal : Expr) : MetaM (Option (Array Hint × Nat)) := do
  let concl := goal.getForallBody
  -- each consulted database with its vectors for `k`; the local database's are their union
  let dbVecs ← ctx.dbs.mapM fun db => do return (db, ← modeVectors db k)
  let localOk ← admits (dbVecs.foldl (fun acc (_, vs) => acc ++ vs) #[]) concl
  let admitted ← dbVecs.filterMapM fun (db, vs) => do return if ← admits vs concl then some db else none
  if !localOk && admitted.isEmpty then return none
  let (lo, nlo) ← if localOk then localCandidates ctx k concl else pure (#[], 0)
  -- Lean's instance table is the `typeclass_instances` database's hint set: entry (b) consults it only when named
  let mut hs := lo
  let mut entries := nlo
  for db in admitted do
    let (c, n) ← netCandidates ctx.regOrder db k concl
    hs := hs ++ c; entries := entries + n
    if db == `typeclass_instances then
      let native ← leanInstanceCandidates ctx.regOrder goal
      hs := hs ++ native; entries := entries + native.size
  return some (orderCandidates hs, entries)

end RefinedC.Search
