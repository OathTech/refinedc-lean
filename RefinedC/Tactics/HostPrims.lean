import RefinedC.Lithium

/-!
# The counterparts' own host-primitive table and wrapper

The port's `LiHostPrim` is a closed inductive in the frozen `base.lean` with its table `LiHostPrim.heads`.
A counterpart the package realises by a host tactic or shape that table does not cover
translates that primitive's ordinary failures on its own side — here — so that a new primitive never edits the port:
`tacticHost` is `liHost`'s shape over `TacticHostPrim`, raising the port's class-1 tag (`liNoMatchTag`) on a
listed head and class 3 (`liImplErrorTag`) otherwise. The first row: `localHint` — Coq's `trivial` applies a cost-0 local hint by `simple apply` (`hints.ml:921–957`), whose
unification with the conclusion is the only ordinary failure; the counterpart checks that unification first
(`isDefEq` of the hypothesis's conclusion with the goal, class 1 when it fails) and runs the host's `apply` after it
under this row, whose head list is empty: a failure past the pre-check is an implementation error, never "the next
hint". The second row (the `core` hints carry their term):
`resolveHint` — a `core` `Hint Resolve` term (Coq's `Res_pf`, applied by `unify_resolve_nodelta`: the conclusion unified
with the goal, then `res_pf`) applied the same way after the same pre-check. The other three rows are
pre-checked too: `casesAfterPre`, `injectionAfterPre`, `specializeAfterPre`.
-/

namespace RefinedC.Tactics
open Lean Elab Tactic RefinedC.Lithium

/-- The host primitives the counterparts translate on their own side (the hints' `isDefEq`
pre-check — `localHint` —, the `cases`, `injection` and `specialize` pre-checks, `rewrite … in *`'s
per-location count, `setoid_rewrite … in H`'s "no progress"). -/
inductive TacticHostPrim : Type
  /-- `trivial`'s cost-0 local hint applied after its conclusion's pre-check: the host's `apply` with no ordinary
  failure left. -/
  | localHint
  /-- `trivial`'s `core` `Hint Resolve` term applied after its conclusion's pre-check: the host's `apply` with no
  ordinary failure left. Coq's `res_pf` has a second one — the resolution of the term's class premises
  (`with_classes`) — of which no registered term has any (the 15 rows carry no instance binder); a term with one lists
  the host's "failed to synthesize" head here. -/
  | resolveHint
  /-- `case`/`case_eq`/`destruct`'s `cases` after the binder's pre-check (the type `whnfD`'d an inductive application;
  a product refused, anything else class 1 "Not an inductive product"): no ordinary failure left. -/
  | casesAfterPre
  /-- `injection`'s descent after the root pre-check (both sides constructor applications of the same constructor;
  different ones class 1 "Not a projectable equality but a discriminable one", no constructor pair class 1 "Nothing to
  inject"): no ordinary failure left. -/
  | injectionAfterPre
  /-- `specialize (H t)`'s `assert` after the premise pre-check (`t`'s type converts to `H`'s premise; else class 1):
  no ordinary failure left. -/
  | specializeAfterPre

/-- The primitive's name in the translated message. -/
def TacticHostPrim.name : TacticHostPrim → String
  | .localHint => "trivial's local hint (apply after the conclusion's pre-check)"
  | .resolveHint => "trivial's core Hint Resolve term (apply after the conclusion's pre-check)"
  | .casesAfterPre => "case/destruct's cases after the binder's pre-check"
  | .injectionAfterPre => "injection's descent after the root pre-check"
  | .specializeAfterPre => "specialize's assert after the premise pre-check"

/-- The heads of the host's message for the primitive's ordinary failure (class 1) — at the start of the message or of
one of its lines, a nested error's line among them; anything else is class 3. `casesAfterPre`: the recursor's sort
restriction (`Tactic \`induction\` failed: recursor \`Exists.casesOn\` can only eliminate into \`Prop\``, nested under
`Tactic \`cases\` failed`) is Coq's "Case analysis on sort Set is not allowed" of `destruct H` with `H : ∃ x, …` on a
goal in `Type` — an ordinary failure a `first`/`match goal` arm passes (`eexists`'s
witness goal `nat` reaches `refined_solver`'s `destruct H` arm). The same head also covers `Induction.lean:219`'s
"recursor '…' does not support dependent elimination, but conclusion depends on major premise", which `cases` cannot
raise — a `casesOn` recursor is dependent — so nothing fails open under it. The line-wise
match (below) applies to every row; the other heads are empty. -/
def TacticHostPrim.heads : TacticHostPrim → List String
  | .localHint => []
  | .resolveHint => []
  | .casesAfterPre => ["Tactic `induction` failed: recursor"]
  | .injectionAfterPre => []
  | .specializeAfterPre => []

/-- Whether the host's tactic abort after a logged elaboration error is the primitive's ordinary failure (the
port's table says so for `exact` and `apply` only). -/
def TacticHostPrim.abortIsOrdinary : TacticHostPrim → Bool
  | .localHint => false
  | .resolveHint => false
  | .casesAfterPre => false
  | .injectionAfterPre => false
  | .specializeAfterPre => false

/-- `liHost`'s shape (`base.lean`) over the counterparts' table: the call's ordinary failure (a listed head) becomes
class 1 with the primitive named and the host's message inside; an exception already classified passes through;
any other exception of the call is class 3, tagged with the primitive and the host's message; the host's abort is
ordinary where the table says so, class 3 with the last logged message otherwise. The catch is the raw one
(`tryCatchThe`, no state restore): the enclosing combinator restores. -/
def tacticHost {m : Type → Type} [Monad m] [MonadExceptOf Exception m] [MonadLiftT CoreM m] {α : Type}
    (p : TacticHostPrim) (t : m α) : m α :=
  tryCatchThe Exception t fun e => do
    if e.isInterrupt || e.isRuntime || liIsClassified e then throwThe Exception e
    match e with
    | .error ref msg =>
      let text := liMessageText msg
      if p.heads.any (fun h => text.startsWith h || (text.splitOn "\n").any (·.trimAsciiStart.startsWith h)) then
        throwThe Exception (Exception.error ref (.tagged liNoMatchTag m!"{p.name}: {msg}"))
      else
        throwThe Exception (Exception.error ref (.tagged liImplErrorTag
          m!"implementation error: the host's `{p.name}` failed outside its ordinary failure ({p.heads}): {msg}"))
    | .internal id _ =>
      let logged ← (Core.getMessageLog : CoreM MessageLog)
      let last := (logged.toList.filter (·.severity == .error)).getLast?.map (·.data)
      let lastMsg : MessageData := last.getD m!"(nothing logged)"
      if id == Elab.abortTacticExceptionId && p.abortIsOrdinary then
        throwThe Exception (Exception.error .missing (.tagged liNoMatchTag
          m!"{p.name}: the host aborted the tactic after logging an elaboration error of its term: {lastMsg}"))
      else
        throwThe Exception (Exception.error .missing (.tagged liImplErrorTag
          m!"implementation error: the host's `{p.name}` threw the internal exception `{id.toString}` (the last logged error: {lastMsg})"))

end RefinedC.Tactics

