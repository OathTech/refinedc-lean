import RefinedC.Lithium.base
import RefinedC.Lithium.hooks
import Lean

/-!
# The counterparts' boundary: the trace of every tactic call

A counterpart realises one of Coq's primitive tactics as the ported Ltac calls it (`simpl`, `done`, `fast_done`, `split`,
`discriminate`, `lia`, …). Every call of a realisation goes
through `liTacticCall`, which has two jobs and no third: it names the counterpart in what escapes untagged (an
untagged exception is implementation error, class 3, by default — `liUncatchable`; the
wrapper makes the message say which counterpart), and, when the trace ref below is set by a harness, it records the goal in
and the goals out — the port's own `TACTIC-*` records, the port's side of a comparison against upstream's
Ltac-debugger stream.

The records: `TACTIC-IN <name> <goal>` before the call — the main goal's hypotheses in the context's order,
oldest first (the order upstream's debugger prints them), each `name : type` after `instantiateMVars`, a let-bound
hypothesis as `name := HIDDEN : type` (its value never compared: upstream's debugger shows the marked values —
`CODE_MARKER`, `RETURN_MARKER`, `LET_ID`, the proof-mode environment — as `HIDDEN`), separated by ` ⫶ `, then ` ⊢⫶ `
(a separator no term contains: Iris's `⊢` occurs inside conclusions) and the conclusion, on one line (`ppExpr`, the
metavariables as `?m.N`, the comparator canonicalising them); then `TACTIC-OUT <name> <k>` with `k` lines
`TACTIC-GOAL <goal>` (the goals the call left in place of the main goal, in order), or `TACTIC-FAIL <name> <class>`
on an exception (`1` by `liIsNoMatch`, `2` by `liIsUnsupported`/`liIsNoEngine`, else `3`). With the ref unset nothing
is recorded and the wrapper costs a `tryCatch`.

The extension points: one `IO.Ref` per primitive whose realisation has
rule content, created by `initialize` with the default that raises unsupported capability naming the primitive and
its upstream source (class 2, `liNoTactic`), read by a `def` of upstream's name. The tactic package sets each ref by `initialize li_<p>_ref.set <realisation>`
in its `Register.lean`; the hooks' two caveats hold (`hooks.lean`: an `initialize` is inert in the module that
declares it and runs in every importer; a registration holds for the process). The mechanism is `hooks.lean`'s own —
one `IO.Ref` per item with an `initialize`d default and a `def` reading it — with one difference: the
hooks' defaults are catchable (`liNoMatch`), the refs' defaults are class 2, uncatchable by every exported combinator.

The host-primitive mechanism the call sites carry: `liHost (p : LiHostPrim) t` with the port's closed table `LiHostPrim.heads` translates a host
primitive's ordinary failure to class 1 at its call site, and `liNoMatch` is the class-1 raise of the port's own
(`base.lean`'s `FailureClasses` section). A
translation the table lacks is the counterparts' own, on their side (`RefinedC/Tactics/HostPrims.lean`).
-/

namespace RefinedC.Lithium
open Lean Elab Meta Tactic

/-- The tactic trace: `none` (off, the default) or the records accumulated since the harness set it (`some #[]`); the
harness drains it. No harness in this repository sets it now. -/
initialize li_tactic_trace_ref : IO.Ref (Option (Array String)) ← IO.mkRef none

/-- A record appended when the trace is on. -/
def liTacticRecord (line : String) : IO Unit := do
  if let some ls ← li_tactic_trace_ref.get then li_tactic_trace_ref.set (some (ls.push line))

/-- A term on one line, as the engine's trace prints a goal (`ppExpr`): the pretty-printer's line breaks and their
indentation collapsed to one space. -/
def liTacticPp (e : Expr) : MetaM String := do
  let s := toString (← ppExpr (← instantiateMVars e))
  let lines := (s.splitOn "\n").map (fun l => String.ofList (l.toList.dropWhile (· == ' '))) |>.filter (· ≠ "")
  return " ".intercalate lines

/-- A goal as the record prints it: the hypotheses oldest first, implementation details skipped, then the
conclusion. -/
def liTacticGoal (g : MVarId) : MetaM String := g.withContext do
  let mut hs : Array String := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← liTacticPp d.type
    let n := d.userName.eraseMacroScopes
    hs := hs.push (if d.isLet then s!"{n} := HIDDEN : {ty}" else s!"{n} : {ty}")
  let concl ← liTacticPp (← g.getType)
  return (if hs.isEmpty then "⊢⫶ " ++ concl else " ⫶ ".intercalate hs.toList ++ " ⊢⫶ " ++ concl)

/-- The trace's own work left out of the heartbeat budget: the records' rendering (`ppExpr` of every hypothesis and
conclusion of every call) runs with the thread's heartbeat counter restored afterwards (`IO.setNumHeartbeats`, the
toolchain's means of not counting a diagnostic's allocations), so that a replay step traced costs the step what it
costs untraced — the replay harness runs upstream's steps under the command's budget, and the tutorial's two
largest functions (`looping_add`, `min`) exhausted it under the rendering's cost alone. No limit is raised. -/
def liTacticUncounted {α : Type} (x : TacticM α) : TacticM α := do
  let h ← IO.getNumHeartbeats
  tryFinally x (IO.setNumHeartbeats h)

/-- The failure class of an exception as the record prints it: `1` ordinary no-match, `2` unsupported capability (the
no-engine failure with it), `3` otherwise (implementation error, the host's runtime errors, an untagged exception). -/
def liTacticClass (e : Exception) : String :=
  if liIsNoMatch e then "1" else if liIsUnsupported e || liIsNoEngine e then "2" else "3"

/-- Every tactic call goes through this wrapper: the counterpart named in what escapes untagged — an `.error`
exception that is neither classified (`liIsClassified`: one of the port's tags, a level of `liFail`) nor an interrupt
or runtime error is re-thrown tagged `liImplErrorTag` with the counterpart's name (its class was 3 already by the
default; the message now says which counterpart) — and the call traced when the trace ref is set: the goal in, then the
goals out (the goals in the list after the call that are not goals that were in the list before, with the main goal
itself when it is still there) or the failure's class. A call with no goal in the list records `(no goal)`. -/
def liTacticCall {α : Type} (name : Name) (t : TacticM α) : TacticM α := do
  let tracing := (← li_tactic_trace_ref.get).isSome
  -- the goal list read as it is (`getGoals`; never `getUnsolvedGoals`, which prunes the solved goals from the list — a
  -- state change a body between its `apply` and its `replaceMainGoal` would see), the solved ones filtered here
  let unsolved (gs : List MVarId) : TacticM (List MVarId) := gs.filterM fun g => return !(← g.isAssigned)
  let before ← unsolved (← getGoals)
  if tracing then liTacticUncounted do
    let gin ← match before with
      | g :: _ => g.withContext (liTacticGoal g)
      | [] => pure "(no goal)"
    liTacticRecord s!"TACTIC-IN {name} {gin}"
  -- the raw catch (`tryCatchThe`, no state restore), as `liHost`'s: the enclosing combinator restores
  -- boundary: the wrapper's own catch; every class is re-thrown below (the untagged one tagged with the counterpart's name)
  match ← tryCatchThe Exception (do return .ok (← t)) (fun e => return (.error e : Except Exception α)) with
  | .ok a =>
    if tracing then liTacticUncounted do
      let after ← unsolved (← getGoals)
      let main? := before.head?
      let outs := after.filter fun g => some g == main? || !before.contains g
      let rendered ← outs.mapM fun g => g.withContext (liTacticGoal g)
      liTacticRecord s!"TACTIC-OUT {name} {outs.length}"
      for r in rendered do liTacticRecord s!"TACTIC-GOAL {r}"
    return a
  | .error e =>
    if tracing then liTacticRecord s!"TACTIC-FAIL {name} {liTacticClass e}"
    if e.isInterrupt || e.isRuntime || liIsClassified e then throw e
    match e with
    | .error ref msg => throw (Exception.error ref (.tagged liImplErrorTag m!"tactic {name}: {msg}"))
    | e => throw e

/-- The host's tactic abort (`abortTactic`, raised after an
elaboration error of a term was logged — a placeholder the elaborator cannot synthesize) is uncatchable but
message-less, and a backtrack reverts the log that holds its message; `liHost` translates it for its own primitives,
and where the port runs a host tactic outside `liHost` — a one-shot `evalTactic` step carrying a term, the
discharger's run inside `normalize_autorewrite` (which `Tactic.run` would absorb as "not closed", a silent
alternative) — this wrapper does the same: the abort becomes class 3 (`liImplErrorTag`) naming the site and
carrying the last logged error. Every other exception passes through. -/
def liAbortToImplError {m : Type → Type} [Monad m] [MonadExceptOf Exception m] [MonadLiftT CoreM m] {α : Type}
    (site : String) (t : m α) : m α :=
  tryCatchThe Exception t fun e => do
    match e with
    | .internal id _ =>
      if id == Elab.abortTacticExceptionId then
        let logged ← (Core.getMessageLog : CoreM MessageLog)
        let last := (logged.toList.filter (·.severity == .error)).getLast?.map (·.data)
        throwThe Exception (Exception.error .missing (.tagged liImplErrorTag
          m!"implementation error: the host aborted the tactic at {site} after logging an elaboration error: {last.getD m!"(nothing logged)"}"))
      else throwThe Exception e
    | _ => throwThe Exception e

/-! ### The extension points: one ref per primitive, each with its class-2 default -/

/-- The default of every extension point: unsupported capability (class 2), naming the primitive and its upstream
source (for every monad
a ref's signature uses — `MetaM`, `TermElabM`, `TacticM`). -/
def liNoTactic {m : Type → Type} [Monad m] [MonadExcept Exception m] [AddMessageContext m] {α : Type}
    (primitive source : String) : m α := do
  throw (Exception.error .missing (.tagged liUnsupportedTag
    (← addMessageContext m!"unsupported capability: {primitive} ({source}): no tactic registered")))

/-- Upstream's four `destruct` patterns: `[H1 H2]`/`[x Hx]` (`pair`), `[H1|H1]` (`disj`),
`destruct_clear H as [? [=]]` (`someEq`: the witness, its equation injected or discriminated, `H` cleared), the bare
`destruct H` (`none`). -/
inductive LiIntroPat where
  | pair | disj | someEq | none

/-- The forms of `rewrite`: `rewrite ->c in *` (`leibnizInAll`: the goal and every
hypothesis, each location independently, failing only when no location rewrites), `setoid_rewrite c in H`
(`setoidInHyp`, its `rep` for `?`: under binders through `Proper`), `setoid_rewrite c`/`rewrite ?c` (`setoidGoal`),
ssreflect's `rewrite /c` (`unfoldSlash`: the `unfold` ref). -/
inductive LiRewrite where
  | leibnizInAll (lemma : Expr)
  | setoidInHyp (lemma : Expr) (h : FVarId) (rep : Bool)
  | setoidGoal (lemma : Expr) (rep : Bool)
  | unfoldSlash (cs : Array Name)

/-- The occurrence searched by the case splits: `@bool_decide ?P ?dec` (`boolDecide`), `@decide ?P ?dec` or
`@decide_rel _ _ ?R ?x ?y ?dec` (`decide`), `match ?x with _ => _ end` — any `Case` node: the port's matcher
applications, `cond`, `ite`/`dite` (`anyMatch`). -/
inductive LiCaseSplitKind where
  | boolDecide | decide | anyMatch

/-- What the case-split search returns: the found node in the port's `decide` spelling —
`bool_decide P` (`decide P : Bool`) or `decide P` (an `ite`/`dite` on a proposition other than `b = true`/`b = false`)
— on which the fronts run `destruct_decide`; or Coq's `?x`, the scrutinee of the found `match`, on which `case_match`
runs `destruct x eqn:H` whatever the scrutinee's own shape (Coq takes the outer match and cases on its type:
`match (if decide (a = 1) then Some 1 else None) with …` cases on the option, never on the condition). The result
carries the route, so the front does not read it off the scrutinee's shape. -/
inductive LiCaseSplitFound where
  | decideNode (e : Expr) | scrutinee (x : Expr)

/-- `simpl` on a term (`tacred.ml:1147`); the port applies it to the goal (`liSimplTac`) and to each hypothesis
(`liSimplAll`, `cbn … in *|-`). -/
initialize li_simpl_ref : IO.Ref (Expr → MetaM Expr) ←
  IO.mkRef fun _ => liNoTactic "simpl" "tacred.ml:1147"
/-- `cbv [c₁ … cₙ]` (`cbv_norm_flags` with a δ set): the predicate selects the constants unfolded. -/
initialize li_cbv_ref : IO.Ref ((Name → Bool) → Expr → MetaM Expr) ←
  IO.mkRef fun _ _ => liNoTactic "cbv" "tacred.ml cbv_norm_flags"
/-- `unfold c₁ … cₙ` on a term (`tacred.ml:1296`; the `in *`/`in H` forms by the port's context discipline),
`rewrite /c`; the same ref realises `unfold W.to_stmt, W.to_expr`, Coq's one `unfold` computing through the
mutual structural recursion applied to constructors. -/
initialize li_unfold_ref : IO.Ref (Array Name → Expr → MetaM Expr) ←
  IO.mkRef fun _ _ => liNoTactic "unfold" "tacred.ml:1296"
/-- `eval vm_compute in x` on a closed term (`redexpr.ml:30`). -/
initialize li_reduce_closed_ref : IO.Ref (Expr → MetaM Expr) ←
  IO.mkRef fun _ => liNoTactic "reduce_closed" "redexpr.ml:30 cbv_vm"
/-- Stdpp's `is_closed_term` (`tactics.v:839`). -/
initialize li_is_closed_term_ref : IO.Ref (Expr → MetaM Bool) ←
  IO.mkRef fun _ => liNoTactic "is_closed_term" "stdpp tactics.v:839"
/-- The Lean-forced step of `compute_map_lookup` — a map literal to its insert chain with the proof. -/
initialize li_map_literal_ref : IO.Ref (Expr → MetaM (Option (Expr × Expr))) ←
  IO.mkRef fun _ => liNoTactic "map_literal" "lithium solvers.v:140 compute_map_lookup"
/-- The front: `unfold c₁ … cₙ` on a term — `li_unfold_ref` (`unfoldTactic`: the host's `Meta.unfold`
per plain constant, the `W` block's iteration for a structural fixpoint; every `unfold c` site of the port and the
typing calls it, the `in H`/`in *` forms by the context discipline around it). -/
def liUnfoldExpr (cs : Array Name) (e : Expr) : MetaM Expr := do (← li_unfold_ref.get) cs e
/-- The front: `eval vm_compute in x` on a closed term — `li_reduce_closed_ref` (`reduceClosedTactic`). -/
def liReduceClosedExpr (x : Expr) : MetaM Expr := do (← li_reduce_closed_ref.get) x
/-- The front: stdpp's `is_closed_term` — `li_is_closed_term_ref` (`isClosedTermTactic`). -/
def liIsClosedTerm (x : Expr) : MetaM Bool := do (← li_is_closed_term_ref.get) x
/-- The front: the map literal to its insert chain with the proof — `li_map_literal_ref` (`mapLiteralTactic`). -/
def liMapLiteral (t : Expr) : MetaM (Option (Expr × Expr)) := do (← li_map_literal_ref.get) t
/-- The front: Coq's `cbv [c₁ … cₙ]` on a term, the predicate selecting the constants unfolded — `li_cbv_ref`
(`cbvTactic`: `unfoldTactic` over the listed constants that occur, iterated as
they are exposed — `cbv_norm_flags` and `clos_norm_flags` share the flag set, `tacred.ml:1278–1298, 1344`). -/
def liCbv (unfold : Name → Bool) (e : Expr) : MetaM Expr := do (← li_cbv_ref.get) unfold e

/-- `fast_done` (stdpp `tactics.v:68`). -/
initialize li_fast_done_ref : IO.Ref (TacticM Unit) ←
  IO.mkRef (liNoTactic "fast_done" "stdpp tactics.v:68")
/-- `done` (stdpp `tactics.v:88`). -/
initialize li_done_ref : IO.Ref (TacticM Unit) ←
  IO.mkRef (liNoTactic "done" "stdpp tactics.v:88")
/-- `solve [trivial]` (`auto.ml:283 trivial_fail_db`). -/
initialize li_trivial_ref : IO.Ref (TacticM Unit) ←
  IO.mkRef (liNoTactic "trivial" "auto.ml:283")
/-- `reflexivity` (`tactics.ml:3259`). -/
initialize li_reflexivity_ref : IO.Ref (TacticM Unit) ←
  IO.mkRef (liNoTactic "reflexivity" "tactics.ml:3259")
/-- `symmetry` (`tactics.ml:3316`). -/
initialize li_symmetry_ref : IO.Ref (TacticM Unit) ←
  IO.mkRef (liNoTactic "symmetry" "tactics.ml:3316")
/-- `assumption` (`false`) / `eassumption` (`true`) (`tactics.ml`). -/
initialize li_assumption_ref : IO.Ref (Bool → TacticM Unit) ←
  IO.mkRef fun _ => liNoTactic "assumption" "tactics.ml assumption/eassumption"
/-- `discriminate` (`equality.ml:1095`). -/
initialize li_discriminate_ref : IO.Ref (TacticM Unit) ←
  IO.mkRef (liNoTactic "discriminate" "equality.ml:1095")
/-- `contradiction` (`contradiction.ml:138`). -/
initialize li_contradiction_ref : IO.Ref (TacticM Unit) ←
  IO.mkRef (liNoTactic "contradiction" "contradiction.ml:138")
/-- `split` (`tactics.ml:2396`). -/
initialize li_split_ref : IO.Ref (TacticM Unit) ←
  IO.mkRef (liNoTactic "split" "tactics.ml:2396")
/-- `constructor` / `constructor n` with the expected count (`tactics.ml:2359`; `left` = `some 2, some 1`). -/
initialize li_constructor_ref : IO.Ref (Option Nat → Option Nat → TacticM Unit) ←
  IO.mkRef fun _ _ => liNoTactic "constructor" "tactics.ml:2359"
/-- `eexists` (`constructor_tac true (Some 1) 1`). -/
initialize li_eexists_ref : IO.Ref (TacticM Unit) ←
  IO.mkRef (liNoTactic "eexists" "tactics.ml constructor_tac")
/-- `intro [H]` (`tactics.ml:1132`; the `Bool`: forced, the user-level form; unforced, `trivial`'s). -/
initialize li_intro_ref : IO.Ref (Option Name → Bool → TacticM FVarId) ←
  IO.mkRef fun _ _ => liNoTactic "intro" "tactics.ml:1132"
/-- `intros` (`tactics.ml:1255`). -/
initialize li_intros_ref : IO.Ref (TacticM (Array FVarId)) ←
  IO.mkRef (liNoTactic "intros" "tactics.ml:1255")
/-- `case` on the goal's leading binder (`tactics.ml:1700`). -/
initialize li_case_goal_ref : IO.Ref (TacticM (List MVarId)) ←
  IO.mkRef (liNoTactic "case" "tactics.ml:1700")
/-- `case_eq x` (`Init/Tactics.v:67`). -/
initialize li_case_eq_ref : IO.Ref (Expr → TacticM (List MVarId)) ←
  IO.mkRef fun _ => liNoTactic "case_eq" "Init/Tactics.v:67"
/-- `destruct H as pat` (`tactics.ml` `destruct`): the branches with their introduced fields. -/
initialize li_destruct_ref : IO.Ref (FVarId → LiIntroPat → TacticM (List (MVarId × Array FVarId))) ←
  IO.mkRef fun _ _ => liNoTactic "destruct" "tactics.ml destruct"
/-- `destruct x eqn:H`: the branches with their equation. -/
initialize li_destruct_eqn_ref : IO.Ref (Expr → TacticM (List (MVarId × FVarId))) ←
  IO.mkRef fun _ => liNoTactic "destruct_eqn" "tactics.ml destruct eqn"
/-- `destruct t as pat` on a term that is not a variable (`Tactics.destruct`: the term abstracted in the goal and in
every hypothesis mentioning it, the variable destructed): the branches with their introduced fields. -/
initialize li_destruct_term_ref : IO.Ref (Expr → LiIntroPat → TacticM (List (MVarId × Array FVarId))) ←
  IO.mkRef fun _ _ => liNoTactic "destruct_term" "tactics.ml destruct on a term"
/-- `destruct_decide dec as H` on `decide P` / `bool_decide_reflect P` (stdpp `decidable.v:35`): the two
branches with their `H`. -/
initialize li_destruct_decide_ref : IO.Ref (Expr → TacticM (MVarId × FVarId × MVarId × FVarId)) ←
  IO.mkRef fun _ => liNoTactic "destruct_decide" "stdpp decidable.v:35"
/-- `injection H` (`equality.ml:1342`): the goal with the injected equations introduced. -/
initialize li_injection_ref : IO.Ref (FVarId → TacticM (MVarId × Array FVarId)) ←
  IO.mkRef fun _ => liNoTactic "injection" "equality.ml:1342"
/-- `subst` (`equality.ml:1692`). -/
initialize li_subst_ref : IO.Ref (TacticM Unit) ←
  IO.mkRef (liNoTactic "subst" "equality.ml:1692")
/-- `specialize (H t)` (`tactics.ml` `specialize`): `H` replaced in place. -/
initialize li_specialize_ref : IO.Ref (FVarId → Expr → TacticM FVarId) ←
  IO.mkRef fun _ _ => liNoTactic "specialize" "tactics.ml specialize"
/-- The bare `clear` (`tactics.ml:370`). -/
initialize li_clear_all_ref : IO.Ref (TacticM Unit) ←
  IO.mkRef (liNoTactic "clear" "tactics.ml:370")
/-- `clear H` (`tactics.ml:349`, `clear_gen` → `evarutil.ml:600` `clear_hyps_in_evi`): the hypothesis erased, an
undefined evar of the conclusion or of a kept hypothesis whose context carries `H` restricted (`evarutil.ml:490–569`),
the syntactic dependences the level-0 failures. The host's `MVarId.clear` alone
refuses where Coq restricts — the host reads an unassigned
metavariable whose context holds `H` as a may-dependency (`MetavarContext.lean:707–712`). -/
initialize li_clear_ref : IO.Ref (FVarId → TacticM Unit) ←
  IO.mkRef fun _ => liNoTactic "clear H" "tactics.ml:349"
/-- `f_equal` (`plugins/cc/cctac.ml:552`, the congruence plugin's: on `f v₁ … vₙ = f' v'₁ … v'ₙ` of one arity each
argument pair `cut (vᵢ = v'ᵢ)` closed by `try apply eq_refl`, then `try congruence` on the main goal; any other goal
shape left as it is, `tclUNIT`) — the first use `typing/automation/loc_eq.v:33`'s `prepare_loc_eq`. -/
initialize li_f_equal_ref : IO.Ref (TacticM Unit) ←
  IO.mkRef (liNoTactic "f_equal" "plugins/cc/cctac.ml:552")
/-- `rewrite` in its four forms (`equality.ml:434`, `rewrite.ml`). -/
initialize li_rewrite_ref : IO.Ref (LiRewrite → TacticM Unit) ←
  IO.mkRef fun _ => liNoTactic "rewrite" "equality.ml:434"
/-- `autorewrite with db` with the entries' `using` tactics (`autorewrite.ml:366`). -/
initialize li_autorewrite_ref : IO.Ref (Name → TacticM Unit) ←
  IO.mkRef fun _ => liNoTactic "autorewrite" "autorewrite.ml:366"
/-- `lia` (`micromega/Lia.v:32`). -/
initialize li_lia_ref : IO.Ref (TacticM Unit) ←
  IO.mkRef (liNoTactic "lia" "micromega/Lia.v:32")
/-- `eauto` (`auto.ml`: depth 5 over the `core` database with evars; the bare `refined_solver`, stdpp's bare
`naive_solver`): realised within a stated domain by the counterparts (`RefinedC/Tactics/NaiveSolver.lean`);
unsupported where nothing is registered. -/
initialize li_eauto_ref : IO.Ref (TacticM Unit) ←
  IO.mkRef (liNoTactic "eauto" "auto.ml")
/-- `naive_solver tac` (stdpp `tactics.v:879`): the counterparts' (`NaiveSolver.lean`), the generated
tagged-union proofs' `naive_solver` (`Global Instance simpl_<id>_tag_<c> … Proof. split; destruct c; naive_solver. Qed.`). -/
initialize li_naive_solver_ref : IO.Ref (TacticM Unit → TacticM Unit) ←
  IO.mkRef fun _ => liNoTactic "naive_solver" "stdpp tactics.v:879"
/-- `set_unfold` (stdpp `sets.v`) — declared, no realisation: unsupported. -/
initialize li_set_unfold_ref : IO.Ref (TacticM Unit) ←
  IO.mkRef (liNoTactic "set_unfold" "stdpp sets.v: declared, no realisation")
/-- The occurrence search (stdpp `decidable.v:45, 188`, `tactics.v:200`): the first occurrence in a hypothesis,
newest first, else the goal. -/
initialize li_case_split_find_ref : IO.Ref (LiCaseSplitKind → TacticM (Option LiCaseSplitFound)) ←
  IO.mkRef fun _ => liNoTactic "case_split_find" "stdpp decidable.v:45/188 and tactics.v:200"
/-- The matcher of `change pat with repl` on a term (`tactics.ml:946`): every occurrence of `pat` replaced by
`repl`; the conversion check of the result stays the port's (`liChangeTarget`). -/
initialize li_change_pattern_ref : IO.Ref (Expr → TermElabM (Expr × Expr) → TacticM Expr) ←
  IO.mkRef fun _ _ => liNoTactic "change_pattern" "tactics.ml:946"

/-- The front: Coq's `change pat with repl` on a term, `pat` with pattern variables instantiated per occurrence — every
subterm of `t` matching `pat` replaced by `repl` under the same instantiation (`li_change_pattern_ref`,
`changePatternTactic`: the port's matching by reducible unification); no occurrence is no change,
as Coq's `change` (hence upstream's `progress change`). The result is convertible with `t` where each pair is (the
callers' `liChangeTarget` checks it). -/
def liChangePatternTerm (t : Expr) (mk : TermElabM (Expr × Expr)) : TacticM Expr :=
  liTacticCall `change_with do (← li_change_pattern_ref.get) t mk
/-- The front: `rewrite` in its four forms (`LiRewrite`) — `li_rewrite_ref` (`rewriteTactic`); the records'
names (`rewrite`, `setoid_rewrite`, `unfold`) are the callers' wrappers. -/
def liRewrite (r : LiRewrite) : TacticM Unit := do (← li_rewrite_ref.get) r
/-- The front: `autorewrite with db` with the entries' `using` tactics — `li_autorewrite_ref` (`autorewriteTactic`);
`normalize_autorewrite`'s `exact: eq_refl` stays the port's. -/
def liAutorewrite (db : Name) : TacticM Unit := do (← li_autorewrite_ref.get) db

/-! ### The ref-reading definitions of the counterparts (a `def` of upstream's name reading the ref, under the
wrapper; here rather than in `solvers.lean` so that every port module above `tactics.lean` — `lvar.lean`'s hint among
them — can call them) -/

/-- Coq's `reflexivity`: the extension point `li_reflexivity_ref` (the
realisation `RefinedC/Tactics/Closing.lean`'s `reflexivityTactic` — `rfl`, then `Std.Refl.refl` where the host
finds `Std.Refl R`, then the `True`/`unit` shim — registered from the counterparts' side; the default unsupported
capability, class 2), under the counterpart wrapper: one `reflexivity` record per call. -/
def liReflexivity : TacticM Unit := liTacticCall `reflexivity do (← li_reflexivity_ref.get)

/-- Coq's `f_equal`: the extension point `li_f_equal_ref` (the realisation
`RefinedC/Tactics/Structural.lean`'s `fEqualTactic`; the default unsupported capability, class 2), under the
counterpart wrapper. -/
def liFEqual : TacticM Unit := liTacticCall `f_equal do (← li_f_equal_ref.get)

/-- Coq's `trivial` as the tactic records it (upstream's `solve [trivial]` form): the extension point
`li_trivial_ref` (the realisation `RefinedC/Tactics/Closing.lean`'s
`trivialTactic` — `assumption`, `intro; trivial`, the local hints, the `core` hints of cost 0 for the goal's head, each
complete; the default unsupported capability, class 2), under the counterpart wrapper: one `trivial` record per call, the
`intro; trivial` recursion inside the realisation's own. -/
def liTrivial : TacticM Unit := liTacticCall `trivial do (← li_trivial_ref.get)

/-- Coq's `symmetry`: the extension point `li_symmetry_ref` (the realisation `symmetryTactic`, the host's
`symm` under `liHost .symm`), one `symmetry` record per call. -/
def liSymmetry : TacticM Unit := liTacticCall `symmetry do (← li_symmetry_ref.get)

/-- Coq's `eassumption`: the extension point `li_assumption_ref` in its unifying form (`true`; the realisation
`assumptionTactic`, the host's `assumption`, which unifies with the goal's metavariables as `eassumption` does — the
row), one `eassumption` record per call. -/
def liEassumption : TacticM Unit := liTacticCall `eassumption do (← li_assumption_ref.get) true

/-- Coq's `assumption`: the same extension point in its plain form (`false`), one `assumption` record per
call. -/
def liAssumption : TacticM Unit := liTacticCall `assumption do (← li_assumption_ref.get) false

/-- Coq's `discriminate`: the extension point `li_discriminate_ref` (the
realisation `RefinedC/Tactics/Closing.lean`'s `discriminateTactic` — `repeat intro`, a closed `Int` comparison
decided, then `cases` on each equation hypothesis, closing where a constructor pair disagrees; the default unsupported
capability, class 2), under the counterpart wrapper: one `discriminate` record per call. -/
def liDiscriminate : TacticM Unit := liTacticCall `discriminate do (← li_discriminate_ref.get)

/-- Coq's `contradiction`: the extension point `li_contradiction_ref` (the realisation
`contradictionTactic`, the host's `contradiction` under `liHost .contradiction`), one `contradiction` record per
call. -/
def liContradiction : TacticM Unit := liTacticCall `contradiction do (← li_contradiction_ref.get)

/-- Coq's `split`: the extension point `li_split_ref` (the realisation
`RefinedC/Tactics/Structural.lean`'s `splitTactic` — the strict-comparison rule, the goal reduced to its
quantified inductive, exactly one constructor, applied without evars; the default unsupported capability, class 2),
under the counterpart wrapper: one `split` record per call. -/
def liSplit : TacticM Unit := liTacticCall `split do (← li_split_ref.get)

/-- Coq's `constructor`: the extension point `li_constructor_ref` with no expected count and no index (the
realisation `constructorTactic`: the constructors tried in order, each without evars), one `constructor` record per
call. -/
def liConstructor : TacticM Unit := liTacticCall `constructor do (← li_constructor_ref.get) none none

/-- Coq's `constructor n` — `left` (`what = "left"`, `n = 1`) and `right` (`"right"`, `2`) with the expected
count 2, any other `what` with none: the same extension point with the count and the index, one record per call under
upstream's name. -/
def liConstructorNth (what : String) (n : Nat) : TacticM Unit := liTacticCall (.mkSimple what) do
  (← li_constructor_ref.get) (if what == "left" || what == "right" then some 2 else none) (some n)

/-- Coq's `eexists`: the extension point `li_eexists_ref` (the realisation `eexistsTactic`: the one constructor
applied with the undetermined arguments left as metavariables), one `eexists` record per call. -/
def liEexists : TacticM Unit := liTacticCall `eexists do (← li_eexists_ref.get)

/-- Coq's `intro x` (the name given) on the main goal: the extension point `li_intro_ref` in its forced form
(the user-level `intro`, which head-reduces the conclusion to find its binder; the
realisation `RefinedC/Tactics/Structural.lean`'s `introTactic`), one `intro` record per call. -/
def liIntro (n : Name) : TacticM FVarId := liTacticCall `intro do (← li_intro_ref.get) (some n) true

/-- Coq's `intro`/`let H := fresh "x" in intro H`: the name unused in the context, from `base`. -/
def liIntroFresh (base : Name) : TacticM FVarId := do
  liIntro ((← (← getMainGoal).withContext getLCtx).getUnusedName base)

/-- Coq's `move => _`: the leading binder introduced and cleared — the clear through the counterpart's realisation
(`li_clear_ref`, Coq's evar restriction) under this `intro` record and no `clear`
record of its own: ssreflect's `move => _` clears inside its intro step, so upstream's trace has no Ltac `clear` call
here for a record to align with. -/
def liIntroDrop : TacticM Unit := liTacticCall `intro do
  let fv ← liIntro `_x
  (← li_clear_ref.get) fv

/-- Coq's `intros` as the tactic records it: the extension point `li_intros_ref` (the realisation
`introsTactic`: every leading binder introduced, each through `liIntro`) under the counterpart wrapper — one `intros`
record per call, the introductions inside the realisation's own. -/
def liIntros : TacticM Unit := liTacticCall `intros do discard (← li_intros_ref.get)

/-- stdpp's `done`: the extension point `li_done_ref` (the realisation
`RefinedC/Tactics/Closing.lean`'s `doneTactic` — `solve [repeat first [ … ]]` over the arms in upstream's order,
each arm its counterpart; the default unsupported capability, class 2), under the counterpart wrapper: one `done` record per
call, the arms' records inside. -/
def done : TacticM Unit := liTacticCall `done do (← li_done_ref.get)

/-- Coq's `case` on the goal's leading binder: the extension point `li_case_goal_ref` (the
realisation `RefinedC/Tactics/CaseSplits.lean`'s `caseGoalTactic` — the binder introduced and
destructed, the fields reverted — setting the branch goals and returning them), one `case` record per call. -/
def liCaseGoal : TacticM Unit := liTacticCall `case do discard (← li_case_goal_ref.get)

/-- Coq's `case_eq x`: `li_case_eq_ref` (`caseEqTactic`: the occurrences generalised with the equation, the
variable destructed, the fields and the equation reverted), one `case_eq` record per call. -/
def liCaseEq (x : Expr) : TacticM Unit := liTacticCall `case_eq do discard ((← li_case_eq_ref.get) x)

/-- Coq's `destruct H as pat`: `li_destruct_ref` (`destructTactic`: the branches with their fields, the goals
set), one `destruct` record per call; the branches returned to the caller. -/
def liDestruct (h : FVarId) (pat : LiIntroPat) : TacticM (List (MVarId × Array FVarId)) :=
  liTacticCall `destruct do (← li_destruct_ref.get) h pat

/-- Coq's `destruct x eqn:H`: `li_destruct_eqn_ref` (`destructEqnTactic`: the branches with their
equation, the goals set), one `destruct` record per call (upstream's step). -/
def liDestructEqn (x : Expr) : TacticM (List (MVarId × FVarId)) := liTacticCall `destruct do (← li_destruct_eqn_ref.get) x

/-- Coq's `destruct t as pat` on a term that is not a variable (`Tactics.destruct`: the term abstracted — every
occurrence, as `pattern` does — in the goal and in every hypothesis mentioning it, which are reverted and re-introduced
behind the fresh variable, then destructed): `li_destruct_term_ref` (`destructTermTactic`, beside the `eqn:` counterpart:
the host's `generalizeHyp` over the goal and the mentioning hypotheses under the port's `generalize` host row — an
abstraction that is not type correct class 1, as Coq's `destruct t` fails ordinarily there — the variable destructed
under the pattern, the branches in upstream's order, β-ι-normalised, and placed so: the fields before
the first hypothesis mentioning the term, that one and every later one after them, a hypothesis mentioning nothing
left where it was — Coq's `f, n, n0, l, H1, K, H2` for `H1 : length (f n) = 1`, `K : n = n`, `H2 : f n <> nil`), one
`destruct` record per call as the variable form's; a variable goes straight to `liDestruct`. The counterpart's reading
of "mentioning" is the `eqn:` counterpart's: a let-bound hypothesis is not abstracted where Coq abstracts in its
body — a recorded departure. For the libxml2 Lean port's tails, which destruct list expressions in
contexts mentioning them (the
branches and the contexts as upstream's, the variable's name the host's). -/
def liDestructTerm (e : Expr) (pat : LiIntroPat) : TacticM (List (MVarId × Array FVarId)) := withMainContext do
  if e.isFVar then liDestruct e.fvarId! pat
  else liTacticCall `destruct do (← li_destruct_term_ref.get) e pat

/-- stdpp's `destruct_decide dec as H`: `li_destruct_decide_ref` (`destructDecideTactic`: the two branches
with their `H`, the occurrences rewritten, the goals set). No record of its own:
the records of `case_bool_decide`/`case_decide`/`case_match` enclose it. -/
def liDestructDecide (e : Expr) : TacticM (MVarId × FVarId × MVarId × FVarId) := do (← li_destruct_decide_ref.get) e

/-- The case splits' occurrence search: `li_case_split_find_ref` (`caseSplitFindTactic` of `CaseSplits.lean`
— the first occurrence of the kind in a hypothesis, newest first, else the goal: Coq's
`match goal` with the hypothesis arm before the goal's; the result a `decideNode` — the found node in the port's `decide`
spelling, `destruct_decide`'s argument — or a `scrutinee`, Coq's `?x`, `destruct x eqn:H`'s: the route travels with the
result). No record of its own: the fronts' wrappers record `case_bool_decide`, `case_decide`
and `case_match`. -/
def liCaseSplitFind (kind : LiCaseSplitKind) : TacticM (Option LiCaseSplitFound) := do (← li_case_split_find_ref.get) kind

/-- Coq's `injection H`: `li_injection_ref` (`injectionTactic`: the equations derived through the constructors,
reverted as premises in Coq's order, the goal set), one `injection` record per call; the goal and the equations as
derived returned. -/
def liInjection (h : FVarId) : TacticM (MVarId × Array FVarId) := liTacticCall `injection do (← li_injection_ref.get) h

/-- Coq's `subst`: `li_subst_ref` (`substTactic`, the host's `subst_vars`), one `subst` record per call. -/
def liSubst : TacticM Unit := liTacticCall `subst do (← li_subst_ref.get)

/-- Coq's `specialize (H t)`: `li_specialize_ref` (`specializeTactic`: `H` replaced by `H t`, the new
hypothesis returned), one `specialize` record per call. -/
def liSpecialize (h : FVarId) (t : Expr) : TacticM FVarId := liTacticCall `specialize do (← li_specialize_ref.get) h t

/-- Coq's bare `clear`: `li_clear_all_ref` (`clearAllTactic`), one `clear` record per call. -/
def liClearAll : TacticM Unit := liTacticCall `clear do (← li_clear_all_ref.get)

/-- Coq's `clear H`: `li_clear_ref` (`clearTactic`: the undefined metavariables carrying `H` restricted as
Coq's `clear_hyps_in_evi` restricts the evars, then the host's `clear`), one `clear` record per call — the record's
name the sites' (`liTacticCall `clear` around the host's `clear`), so a site's records are the same through this front. -/
def liClear (h : FVarId) : TacticM Unit := liTacticCall `clear do (← li_clear_ref.get) h

end RefinedC.Lithium
