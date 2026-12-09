import RefinedC.Lithium.base
import Lean

/-!
# `lithium/hooks.v` — the Ltac hooks

Upstream's sixteen hooks are `Ltac` definitions with defaults that a client redefines (`Ltac h ::= …`; eight of them
in `typing/automation.v`, two more in `automation/`). The counterpart: each hook is an `IO.Ref` of its function type, created by
`initialize` with upstream's default and read by a `def` of the hook's name; a client overrides it with
`initialize h_ref.set …` in its own module (the automation's, with `automation.v`). Two caveats, recorded here: an
`initialize` does not run in the module that declares it (the hooks are inert in this file and live in every importer),
and an override holds for the process (every module elaborated after the overriding module's import sees it). The
signatures follow the Ltac dictionary (`proof_state.lean`): a hook taking a hypothesis takes an `FVarId`, one taking a
term an `Expr`, one returning a term returns in `MetaM`; `liExtensible_to_i2p_hook`'s two closures are
`liExtensible_to_i2p`'s (`interpreter.lean`).
-/

namespace RefinedC.Lithium
open Lean Elab Meta Tactic

/-- hooks.v:7: `can_solve_hook`, by default `fail "No can_solve_hook provided!"`: "expected to provide a general purpose
solver for pure sideconditions. It should try hard to solve the goal." -/
initialize can_solve_hook_ref : IO.Ref (TacticM Unit) ← IO.mkRef (liNoMatch m!"No can_solve_hook provided!")
def can_solve_hook : TacticM Unit := do (← can_solve_hook_ref.get)

/-- hooks.v:12: `normalize_hook`, by default `fail "No normalize_hook provided!"`: "a tactic that should be used for
rewriting based normalization of goals" (`normalize.v`). -/
initialize normalize_hook_ref : IO.Ref (TacticM Unit) ← IO.mkRef (liNoMatch m!"No normalize_hook provided!")
def normalize_hook : TacticM Unit := do (← normalize_hook_ref.get)

/-- hooks.v:17: `check_injection_hook`, by default `idtac`: "called before injection and allows the client to customize
this". -/
initialize check_injection_hook_ref : IO.Ref (TacticM Unit) ← IO.mkRef (pure ())
def check_injection_hook : TacticM Unit := do (← check_injection_hook_ref.get)

/-- hooks.v:21: `enrich_context_hook`, by default `idtac`: "additional facts to the context during `solve_goal`". -/
initialize enrich_context_hook_ref : IO.Ref (TacticM Unit) ← IO.mkRef (pure ())
def enrich_context_hook : TacticM Unit := do (← enrich_context_hook_ref.get)

/-- hooks.v:26: `solve_goal_prepare_hook`, by default `idtac`: called by `solve_goal` before
`normalize_and_simpl_goal`. -/
initialize solve_goal_prepare_hook_ref : IO.Ref (TacticM Unit) ← IO.mkRef (pure ())
def solve_goal_prepare_hook : TacticM Unit := do (← solve_goal_prepare_hook_ref.get)

/-- hooks.v:27: `solve_goal_normalized_prepare_hook`, by default `idtac`: called by `solve_goal` after
`normalize_and_simpl_goal`. -/
initialize solve_goal_normalized_prepare_hook_ref : IO.Ref (TacticM Unit) ← IO.mkRef (pure ())
def solve_goal_normalized_prepare_hook : TacticM Unit := do (← solve_goal_normalized_prepare_hook_ref.get)

/-- hooks.v:30: `reduce_closed_Z_hook`, by default `idtac`: "called by `solve_goal` to reduce constant expressions on
`Z`". -/
initialize reduce_closed_Z_hook_ref : IO.Ref (TacticM Unit) ← IO.mkRef (pure ())
def reduce_closed_Z_hook : TacticM Unit := do (← reduce_closed_Z_hook_ref.get)

/-- hooks.v:34: `li_pm_reduce_hook H`, by default `H`: "an extension point for custom reduction for IPM terms". -/
initialize li_pm_reduce_hook_ref : IO.Ref (Expr → MetaM Expr) ← IO.mkRef pure
def li_pm_reduce_hook (H : Expr) : MetaM Expr := do (← li_pm_reduce_hook_ref.get) H

/-- hooks.v:37: `unfold_instantiated_evar_hook H`, by default `idtac`: "called when evar `H` was instantiated". -/
initialize unfold_instantiated_evar_hook_ref : IO.Ref (FVarId → TacticM Unit) ← IO.mkRef (fun _ => pure ())
def unfold_instantiated_evar_hook (H : FVarId) : TacticM Unit := do (← unfold_instantiated_evar_hook_ref.get) H

/-- hooks.v:41: `solve_protected_eq_hook`, by default `idtac`: "can be used to unfold definitions before solving
equalities for instantiating evars". -/
initialize solve_protected_eq_hook_ref : IO.Ref (TacticM Unit) ← IO.mkRef (pure ())
def solve_protected_eq_hook : TacticM Unit := do (← solve_protected_eq_hook_ref.get)

/-- hooks.v:46: `generate_i2p_instance_to_tc_hook arg c`, by default `fail "No generate_i2p_instance_to_tc_hook
provided."`: "used to infer the typeclasses from the lemmas for the `[instance]` notation". -/
initialize generate_i2p_instance_to_tc_hook_ref : IO.Ref (Expr → Expr → MetaM Expr) ←
  IO.mkRef (fun _ _ => liNoMatch m!"No generate_i2p_instance_to_tc_hook provided.")
def generate_i2p_instance_to_tc_hook (arg c : Expr) : MetaM Expr := do
  (← generate_i2p_instance_to_tc_hook_ref.get) arg c

/-- hooks.v:51: `liUnfoldLetGoal_hook H`, by default `idtac`: "allows unfolding custom definitions when unfolding
let-bindings in the goal". Lean-forced: the hook hands the binding back — the host's `unfold c in H` on a let-bound
hypothesis reverts and re-introduces it (`liUnfoldInLet`), so `H`'s identity changes where Coq's `H` is mutated in
place; the default is the identity (the automation's override: `unfold RETURN_MARKER in H`). -/
initialize liUnfoldLetGoal_hook_ref : IO.Ref (FVarId → TacticM FVarId) ← IO.mkRef pure
def liUnfoldLetGoal_hook (H : FVarId) : TacticM FVarId := do (← liUnfoldLetGoal_hook_ref.get) H

/-- hooks.v:55: `liExtensible_to_i2p_hook P bind cont`, by default `fail "No liExtensible_to_i2p_hook provided!"`:
"can be used to add custom judgements to `liExtensible`". `bind T tac` let-binds the continuation `T` and rewrites the
goal through `tac` (the closure from the binding to the new judgement, an `Expr`); `cont converted` applies the
converted judgement (a `uconstr` with holes, a `Term` elaborated by the `refine` that consumes it). -/
initialize liExtensible_to_i2p_hook_ref :
    IO.Ref (Expr → (Expr → (Expr → TacticM Expr) → TacticM Unit) → (Term → TacticM Unit) → TacticM Unit) ←
  IO.mkRef (fun _ _ _ => liNoMatch m!"No liExtensible_to_i2p_hook provided!")
def liExtensible_to_i2p_hook (P : Expr) (bind : Expr → (Expr → TacticM Expr) → TacticM Unit)
    (cont : Term → TacticM Unit) : TacticM Unit := do
  (← liExtensible_to_i2p_hook_ref.get) P bind cont

/-- hooks.v:59: `liExtensible_hook`, by default `idtac`: "called after each successful `liExtensible`". -/
initialize liExtensible_hook_ref : IO.Ref (TacticM Unit) ← IO.mkRef (pure ())
def liExtensible_hook : TacticM Unit := do (← liExtensible_hook_ref.get)

/-- hooks.v:62: `liTrace_hook info`, by default `idtac`: "called on each liTrace". -/
initialize liTrace_hook_ref : IO.Ref (Expr → TacticM Unit) ← IO.mkRef (fun _ => pure ())
def liTrace_hook (info : Expr) : TacticM Unit := do (← liTrace_hook_ref.get) info

/-- hooks.v:67: `liToSyntax_hook`, by default `idtac`: "called by `liToSyntax` to (heuristically) convert the goal to
the Lithium syntax. If one overrides `liToSyntax_hook` with `fail`, conversion to the syntax is disabled." -/
initialize liToSyntax_hook_ref : IO.Ref (TacticM Unit) ← IO.mkRef (pure ())
def liToSyntax_hook : TacticM Unit := do (← liToSyntax_hook_ref.get)

/-! ## The search engine's extension points

The realisation of `typeclasses eauto` on Lithium classes — Rocq's resolution as Lithium relies on it — is not ported:
the port declares it at upstream's two call shapes as hooks in upstream's style, and
the engine package `RefinedC.Search` registers its realisation from its side. With nothing registered the hooks
fail closed and noisily: an unregistered engine is a configuration
error, not an exhausted search, so the default raises `liNoEngine`, an exception the dictionary's combinators
(`liFirst`, `liMatch`, `liTry`, `liTryIf`, `liRepeat`, `liSolve`) propagate as they propagate runtime errors — no
engine-independent arm is taken silently in its place (the other reading, a level-0 failure in upstream's hook-default
style under which `first` would pass over it as over an exhausted search, is on the ledger's row as the rejected one). The tables the engine reads are the port's
(`base.lean`: the databases with their opacity, the hint modes, the hint externs; Lean's instance table with the
upstream's costs). The trace is the engine's own, as `Typeclasses Debug` is Coq's. These are not upstream hooks. -/

/-! The tag of the no-engine failure, `liNoEngineTag`, is `base.lean`'s (the failure classes read it). -/

/-- The no-engine failure: an error tagged `liNoEngineTag`, which the dictionary's combinators never catch. -/
def liNoEngine {α : Type} : TacticM α :=
  throw (Exception.error .missing (.tagged liNoEngineTag
    m!"No search engine registered: `typeclasses eauto` on Lithium classes is realised by `RefinedC.Search`, and none is registered in this process"))

/-- Whether an exception is the no-engine failure. -/
def liIsNoEngine : Exception → Bool
  | .error _ msg => msg.hasTag (· == liNoEngineTag)
  | _ => false

/-- `typeclasses eauto with db` on the class goal `goal` — also `constr:(_ : C)`, `exact inhabitant` and a `refine`'s
class-typed hole: the first solution, `none` when the search is exhausted (the tactic's failure). The contract on the
context: `goal` is scoped to the main goal's local context — the port calls the hook under it (`withMainContext`),
the goal mentions the binding `let_bind_envs` poses and the engine elaborates under that context, creating every
metavariable there. -/
initialize li_search_first_ref : IO.Ref (Name → Expr → TacticM (Option Expr)) ←
  IO.mkRef (fun _ _ => liNoEngine)
def li_search_first (db : Name) (goal : Expr) : TacticM (Option Expr) := do (← li_search_first_ref.get) db goal

/-- The multi-success shape, `once (…; [… | typeclasses eauto | k])` (`liFindInContext`): the solutions of `goal` in
the search's order, each tried with `k` in a saved state until `k` succeeds — the first full success kept — failing
when none does. The same contract on the context: `goal` scoped to the main goal's, the call under it. -/
initialize li_search_enum_ref : IO.Ref (Name → Expr → (Expr → TacticM Unit) → TacticM Unit) ←
  IO.mkRef (fun _ _ _ => liNoEngine)
def li_search_enum (db : Name) (goal : Expr) (k : Expr → TacticM Unit) : TacticM Unit := do
  (← li_search_enum_ref.get) db goal k

end RefinedC.Lithium
