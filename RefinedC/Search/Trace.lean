import RefinedC.Lithium

/-!
# The trace

Coq's `Typeclasses Debug` lines at verbosity 1, event by event: `looking for`, the successful application with its
subgoal count, the re-entry line, the subgoal entry, `no match`. The path is Coq's `search_depth` list rendered
as `pr_depth`. The events accumulate in an `IO.Ref` the differential drains and go to the trace class
`RefinedC.Search.search` for a proof under `set_option`.

The search's result — its goal with the holes assigned, the
assignments at Lithium's boundary — is recorded at each search's end as the event `result` (`1: result (goal)`), or
`no solution` on exhaustion; Coq's debug prints no such line (verbosity 2 prints the fixpoint's goal counts, never an
assignment), so the differential records it on this side and reads upstream's assignment off its next search's goal.
`traceLines` (the engine's tests) leaves the results out; `traceLinesWithResults` (the replay's drain) keeps them.
Goals are rendered with the binders' types (`pp.funBinderTypes`), as Coq prints them, so that the structural comparison
of the differential compares the types on both sides.
-/

/-- Coq formats a debug line only under `Set Typeclasses Debug` (`ppdebug` takes a thunk); the engine renders and
records an event only under this option or the trace class (the unconditional rendering of every
goal would be half the engine's time, in the consumer's plain build too). The engine's tests, the
replay form and the differential's drains set it; a plain build records nothing. -/
register_option RefinedC.Search.trace : Bool := {
  defValue := false
  descr := "record the search engine's trace (Coq's `Set Typeclasses Debug`): the events rendered into the engine's IO ref for the tests, the replay form and the differential's drains" }

register_option RefinedC.Search.profile : Bool := {
  defValue := false
  descr := "the search engine's profile: per outermost search the wall nanoseconds and heartbeats by frame (the loop, the candidate pass, the applications, the externs' matching and bodies, the continuations), the counts, and the per-class against the index-pruned candidate counts" }

namespace RefinedC.Search
open Lean Meta Elab Tactic

/-- Coq's `search_depth`: the most recent index first. -/
abbrev Path := List Nat

/-- `pr_depth`: the list reversed, pairs joined by `.`, separated by `-`. -/
def Path.render (p : Path) : String :=
  let rec fmt : List Nat → List String
    | [] => []
    | [n] => [toString n]
    | n1 :: n2 :: rest => (toString n1 ++ "." ++ toString n2) :: fmt rest
  String.intercalate "-" (fmt p.reverse)

inductive TraceEvent where
  | lookingFor (path : String) (goal : String) (backtrack : Bool)
  | applied (path : String) (hint : String) (goal : String) (nsub : Nat)
  | reentered (path : String) (hint : String) (goal : String) (nsub first : Nat)
  | subgoal (path : String) (goal : String)
  | noMatch (path : String) (goal : String) (n : Nat)
  /-- The search's end: the goal with its holes assigned, or `none` when exhausted. -/
  | result (path : String) (goal : Option String)
  deriving Inhabited, Repr, BEq

/-- The line as Coq prints it (without the `Debug: ` prefix). -/
def TraceEvent.render : TraceEvent → String
  | .lookingFor p g b => s!"{p}: looking for {g} {if b then "with" else "without"} backtracking"
  | .applied p h g n => s!"{p}: {h} on {g}, {n} subgoal(s)"
  | .reentered p h g n f => s!"{p}: {h} on {g}, {n} subgoal(s) in addition to the first {f}"
  | .subgoal p g => s!"{p} : {g}"
  | .noMatch p g n => s!"{p}: no match for {g}, {n} possibilities"
  | .result p (some g) => s!"{p}: result {g}"
  | .result p none => s!"{p}: no solution"

initialize engineTrace : IO.Ref (Array TraceEvent) ← IO.mkRef #[]

initialize registerTraceClass `RefinedC.Search.search

def traceEnabled : CoreM Bool := do
  return RefinedC.Search.trace.get (← getOptions) || (← isTracingEnabledFor `RefinedC.Search.search)

def traceEvent (e : TraceEvent) : CoreM Unit := do
  engineTrace.modify (·.push e)
  trace[RefinedC.Search.search] e.render

/-- The event built — its goal rendered — only when recording is on. -/
def traceEventM (mk : MetaM TraceEvent) : MetaM Unit := do
  if ← traceEnabled then traceEvent (← mk)

/-- The trace since the last reset, rendered — the search events alone (the results left out: the tests compare
these lines with Coq's, which has no result line). -/
def traceLines : IO (Array String) := do
  return ((← engineTrace.get).filter fun e => match e with | .result .. => false | _ => true).map (·.render)

/-- The trace with the results (the replay's drain, the differential's Lean side). -/
def traceLinesWithResults : IO (Array String) := do return (← engineTrace.get).map (·.render)

def resetTrace : IO Unit := engineTrace.set #[]

/-! ## The profile: a probe behind an option

Where a search's time goes, attributed once: a stack of frames — `loop` (the search loop itself), `cand` (the
candidate pass, `candidatesOf`), `apply` (a candidate's application, `applyHint`'s unification), `match` (an extern's
pattern matching), `extern` (an extern's body, the port's tactic), `cont` (a `searchEnum` continuation, the port's
tactic) — the elapsed wall nanoseconds and heartbeats charged to the frame on top at each switch, so a search nested
in an extern's body or a continuation is the engine's (`loop`, `cand`, `apply`, `match`) and never the extern's or the
continuation's, and nothing is counted twice. One record per outermost search: the deltas of every bucket over its
lifetime, its root goal's head, the candidates its root saw (`perClass`: the per-class list) against the number
Lean's instance index returns for the root goal itself (`dt`: an upper bound on what the net hands the search —
measured, not used) and the size of the entry sets the root's nets filtered (`entries`; `perClass` is
then the net's survivors), and the raw heartbeat counter at its entry and at its exit
(the gap from one record's exit to the next's entry is the front's own cost between two
searches, so the front's cost by position is read from the records as the engine's is). Method details:
the first outermost record's `loop` carries the one-time registration scan (`registrationOrder`, cached for the
process after it); `perClass` counts every candidate of the root — local hints and externs with the instances — where
`dt` counts the global instances the index returns; a root with leading products is queried on the forall itself,
which the index keys `.arrow` (0 by construction) where Coq looks up the product-stripped conclusion. Off by default:
nothing is timed or recorded. -/
inductive Frame where
  | loop | cand | apply | match_ | extern | cont
  deriving Inhabited, BEq, Repr

def Frame.idx : Frame → Nat
  | .loop => 0 | .cand => 1 | .apply => 2 | .match_ => 3 | .extern => 4 | .cont => 5

structure ProfileState where
  stack : List Frame := []
  last : Nat := 0
  lastHb : Nat := 0
  ns : Array Nat := #[0, 0, 0, 0, 0, 0]
  hb : Array Nat := #[0, 0, 0, 0, 0, 0]
  nCand : Nat := 0
  nApply : Nat := 0
  nMatch : Nat := 0
  nExtern : Nat := 0
  nSearch : Nat := 0
  deriving Inhabited

structure ProfileRecord where
  idx : Nat
  head : Name
  ns : Array Nat
  hb : Array Nat
  nCand : Nat
  nApply : Nat
  nMatch : Nat
  nExtern : Nat
  nSearch : Nat
  perClass : Nat
  dt : Nat
  /-- the raw heartbeat counter at the search's entry and at its exit -/
  hbIn : Nat
  hbOut : Nat
  /-- the size of the entry sets the root's nets filtered: `perClass` is the survivors -/
  entries : Nat
  deriving Inhabited

initialize profileState : IO.Ref ProfileState ← IO.mkRef {}
initialize profileRecords : IO.Ref (Array ProfileRecord) ← IO.mkRef #[]
initialize profileDepth : IO.Ref Nat ← IO.mkRef 0
initialize profileRoot : IO.Ref (Nat × Nat × Nat) ← IO.mkRef (0, 0, 0)   -- the root goal's (perClass, dt, entries) of the outermost search in flight

def profiling : CoreM Bool := return RefinedC.Search.profile.get (← getOptions)

/-- The elapsed time and heartbeats since the last switch charged to the frame on top. -/
private def charge (st : ProfileState) (now hb : Nat) : ProfileState :=
  match st.stack with
  | f :: _ => { st with ns := st.ns.modify f.idx (· + (now - st.last)), hb := st.hb.modify f.idx (· + (hb - st.lastHb)), last := now, lastHb := hb }
  | [] => { st with last := now, lastHb := hb }

def profileEnter (f : Frame) : IO Unit := do
  let now ← IO.monoNanosNow; let hb ← IO.getNumHeartbeats
  profileState.modify fun st => let st := charge st now hb; { st with stack := f :: st.stack }

def profileLeave : IO Unit := do
  let now ← IO.monoNanosNow; let hb ← IO.getNumHeartbeats
  profileState.modify fun st => let st := charge st now hb; { st with stack := st.stack.tail }

/-- `k` under the frame `f` when profiling; `k` as it is otherwise. -/
def withFrame {α : Type} (f : Frame) (k : TacticM α) : TacticM α := do
  if ← profiling then
    profileEnter f
    try k finally profileLeave
  else k

def profileCount (which : Nat) (n : Nat := 1) : IO Unit := profileState.modify fun st => match which with
  | 0 => { st with nCand := st.nCand + n } | 1 => { st with nApply := st.nApply + n } | 2 => { st with nMatch := st.nMatch + n }
  | 3 => { st with nExtern := st.nExtern + n } | _ => { st with nSearch := st.nSearch + n }

/-- The record of an outermost search: the buckets' deltas over `k`, the root's counts set by `solve` meanwhile. -/
def profileOutermost {α : Type} (head : Name) (k : TacticM α) : TacticM α := do
  unless ← profiling do return ← k
  let d ← profileDepth.modifyGet fun d => (d, d + 1)
  if d != 0 then
    try k finally profileDepth.modify (· - 1)
  else
    profileRoot.set (0, 0, 0)
    let st0 ← profileState.get
    let hbIn ← IO.getNumHeartbeats
    try k finally
      profileDepth.modify (· - 1)
      let now ← IO.monoNanosNow; let hbOut ← IO.getNumHeartbeats
      let st ← profileState.modifyGet fun st => let st := charge st now hbOut; (st, st)
      let (perClass, dt, entries) ← profileRoot.get
      let idx := (← profileRecords.get).size
      let ns := (Array.range 6).map (fun i => st.ns[i]! - st0.ns[i]!)
      let hb := (Array.range 6).map (fun i => st.hb[i]! - st0.hb[i]!)
      let r := ProfileRecord.mk idx head ns hb (st.nCand - st0.nCand) (st.nApply - st0.nApply) (st.nMatch - st0.nMatch)
        (st.nExtern - st0.nExtern) (st.nSearch - st0.nSearch) perClass dt hbIn hbOut entries
      profileRecords.modify (·.push r)

/-- The profile's lines: `PROFILE <idx> <head> loop=<ns> cand=<ns> apply=<ns> match=<ns> extern=<ns> cont=<ns> hb=<loop,cand,apply,match,extern,cont> nc=<candidates seen> na=<applications> nm=<matches> ne=<extern bodies> ns=<searches> perclass=<the root's survivors> dt=<n> hbin=<counter at entry> hbout=<counter at exit> entries=<the root's entry sets>`. -/
def profileLines : IO (Array String) := do
  return (← profileRecords.get).map fun r =>
    let nsTxt := String.intercalate " " ((#["loop", "cand", "apply", "match", "extern", "cont"].zip r.ns).toList.map fun (k, v) => k ++ "=" ++ toString v)
    let hbTxt := String.intercalate "," (r.hb.toList.map toString)
    s!"PROFILE {r.idx} {r.head} {nsTxt} hb={hbTxt} nc={r.nCand} na={r.nApply} nm={r.nMatch} ne={r.nExtern} ns={r.nSearch} perclass={r.perClass} dt={r.dt} hbin={r.hbIn} hbout={r.hbOut} entries={r.entries}"

def resetProfile : IO Unit := do profileRecords.set #[]; profileState.set {}; profileDepth.set 0

/-- A goal as Coq prints it in the trace: an application or a product in parentheses, an atom bare; the binders'
types printed (`pp.funBinderTypes`), as Coq prints them. -/
def renderGoal (e : Expr) : MetaM String := do
  let e ← instantiateMVars e
  let s := toString (← withOptions (pp.funBinderTypes.set · true) (ppExpr e))
  if e.consumeMData.isApp || e.consumeMData.isForall then return s!"({s})" else return s

end RefinedC.Search
