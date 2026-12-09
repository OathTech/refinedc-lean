import RefinedC.Search.Apply

/-!
# Hint externs

The pattern matched syntactically — shim S3, a first-order matcher: the pattern's metavariables bind to subterms,
its universe metavariables to levels, everything else structurally after `instantiateMVars` and `consumeMData`, no
reduction (Coq's `Constr_matching.matches`). On a match the port's `TacticM Unit` runs on the goal through the host's
`run_tac` (no `unsafe` here; `evalTerm` is unsafe at this toolchain), the goals it leaves are the subgoals, and the
metavariables of the goal's new assignment that it neither listed nor pre-existed (the goal's own evars and the goal)
and that are natural are its shelved holes — shim S4, the port's `liUnshelve` rule. The extern's tactic runs through
the host's interpreter (`run_tac` elaborates and evaluates the identifier each time, about 3 ms per application). An
extern's own further solutions are not modelled (D8): where Coq would ask for one — the extern succeeded and what
followed failed — the search refuses unless the extern is established single-success (`externSingleSuccess`: the
port's tag on the registration).
-/

namespace RefinedC.Search
open Lean Meta Elab Tactic RefinedC.Lithium

/-- The leading run `#(n-1) … #0` of `args`: the enclosing binders' variables, in order, that the elaborator applies
a hole under binders to (`?m x₁ … xₙ`, the Miller part); `0` when the first argument is not the outermost such
variable. The arguments after it are the pattern's own (Coq's `?f p₁ … pₖ`). -/
def millerPrefix (args : Array Expr) : Nat := Id.run do
  let n := match args[0]? with
    | some (Expr.bvar j) => j + 1
    | _ => 0
  if n == 0 || n > args.size then return 0
  for i in [0:n] do
    match args[i]! with
    | Expr.bvar j' => if j' != n - 1 - i then return 0
    | _ => return 0
  return n

/-- S3: `p` (its pattern metavariables in `pvars`) matched against the instantiated `t`. A pattern hole under binders
is the elaborator's metavariable applied to the enclosing bound variables (`?m #0`, the hole of `fun _ => _ ◁ₗ uninit
_`, as in `init_int`'s `uninit_mono_hint`): a Miller pattern, bound to the lambda over the subterm when
the subterm's loose variables are among them — Coq's `_` under a binder matches any subterm. A pattern hole applied
to anything beyond them — Coq's `?ty _`, the hole applied to another hole (`programs.v:1611`, the cost-50 extern on
`Subsume`: the setters of `t06_struct`), under binders the elaborator's `?f' #(n-1) … #0 p₁ … pₖ` —
is Coq's FIRST-ORDER application pattern `?f p₁ … pₖ`, matched as `constr_matching.ml`'s `matches` does (317–333):
against an application with at least k arguments, the pattern's own arguments match the term's last k and the hole
takes the term's head applied to the rest, when that prefix mentions no variable bound in the pattern (`merge_binding`
255–273, `allow_bound_rels = false`: a meta never captures a bound variable); fewer arguments, or a captured
variable, is no match. The Miller part is not among the first-order arguments: reading it as such gives the opposite
of Coq under a binder in both directions. -/
partial def matchSyntactic (pvars : Array MVarId) (p t : Expr) : MetaM Bool := do
  let p := p.consumeMData
  let t := t.consumeMData
  match p with
  | .mvar id =>
    if pvars.contains id then
      if ← id.isAssigned then return (← instantiateMVars p).consumeMData == t
      id.assign t
      return true
    else return p == t
  | .app f a =>
    let hd := p.getAppFn.consumeMData
    if let .mvar id := hd then
      if pvars.contains id then
        let args := p.getAppArgs
        let n := millerPrefix args
        if n < args.size then
          -- Coq's first-order application pattern `?f p₁ … pₖ` under the n enclosing binders: the term's last k
          -- arguments against p₁ … pₖ, the hole bound to the term's head applied to the rest, which must mention no
          -- bound variable (`matches`, constr_matching.ml:317–333; `merge_binding` 255–273)
          let k := args.size - n
          let targs := t.getAppArgs
          if targs.size < k then return false
          let hdApp := mkAppN t.getAppFn (targs.extract 0 (targs.size - k))
          if hdApp.hasLooseBVars then return false
          -- the hole takes `fun xs => prefix` over the enclosing binders (constant: the prefix is closed). The binder
          -- types are placeholders and the assignment is not type-checked (`?f' : (x : Nat) → Nat → Prop` takes
          -- `fun _ => wrap` with `wrap : Nat → Prop`): the pattern's holes are read by the match and discarded,
          -- never elaborated against
          let mut v := hdApp
          for _ in [0:n] do v := .lam `x (.sort .zero) v .default
          if ← id.isAssigned then
            unless ((← instantiateMVars (mkMVar id)).consumeMData == v) do return false
          else id.assign v
          for pa in args.extract n args.size, ta in targs.extract (targs.size - k) targs.size do
            unless ← matchSyntactic pvars pa ta do return false
          return true
        -- the Miller pattern alone, `?m #(n-1) … #0`: bound to the lambda over the subterm, which may mention only
        -- the enclosing binders' variables (the lambda binds them in turn); the same placeholder binder types
        if ← id.isAssigned then
          return ((← instantiateMVars p).headBeta).consumeMData == t
        if t.hasLooseBVars && (t.looseBVarRange > n) then return false
        let mut v := t
        for _ in [0:n] do v := .lam `x (.sort .zero) v .default
        id.assign v
        return true
    match t with
    | .app f' a' => do if ← matchSyntactic pvars f f' then matchSyntactic pvars a a' else return false
    | _ => return false
  | .const n ls =>
    match t with
    | .const n' ls' =>
      if n != n' || ls.length != ls'.length then return false
      for u in ls, v in ls' do
        unless ← isLevelDefEq u v do return false
      return true
    | _ => return false
  | .sort u =>
    match t with
    | .sort v => isLevelDefEq u v
    | _ => return false
  | .forallE _ d b _ =>
    match t with
    | .forallE _ d' b' _ => do if ← matchSyntactic pvars d d' then matchSyntactic pvars b b' else return false
    | _ => return false
  | .lam _ d b _ =>
    match t with
    | .lam _ d' b' _ => do if ← matchSyntactic pvars d d' then matchSyntactic pvars b b' else return false
    | _ => return false
  | .letE _ ty v b _ =>
    match t with
    | .letE _ ty' v' b' _ => do
      if ← matchSyntactic pvars ty ty' then
        if ← matchSyntactic pvars v v' then matchSyntactic pvars b b' else return false
      else return false
    | _ => return false
  | .proj s i e =>
    match t with
    | .proj s' i' e' => do if s == s' && i == i' then matchSyntactic pvars e e' else return false
    | _ => return false
  | _ => return p == t

/-- The extern's pattern reopened and matched against the goal's type. -/
def matchExtern (e : LiHintExtern) (goalTy : Expr) : MetaM Bool := do
  let (ms, _, pat) ← openAbstractMVarsResult e.pattern
  matchSyntactic (ms.map (·.mvarId!)) pat (← instantiateMVars goalTy)

/-- The port's `TacticM Unit` by name, through the host's `run_tac`. -/
def runExtern (decl : Name) : TacticM Unit := do
  let stx ← `(tactic| run_tac $(mkIdent (`_root_ ++ decl)):term)
  evalTactic stx

/-- Apply the extern to `g`: the syntactic match, the tactic, its leftover goals as subgoals and its shelved
holes (S4); `none` when the pattern does not match or the tactic fails (an uncatchable exception propagates). -/
def applyExtern (g : MVarId) (e : LiHintExtern) : TacticM (Option Applied) := do
  let goalTy ← g.withContext do instantiateMVars (← g.getType)
  if ← profiling then profileCount 2
  unless ← withFrame .match_ (g.withContext (matchExtern e goalTy)) do return none
  -- the pre-existing metavariables: the goal's own evars (those of its type) and the goal itself; an extern's shelf
  -- holds only what the extern shelved (Coq's `with_shelf tac`)
  let old := (← getMVarsNoDelayed goalTy).push g
  if ← profiling then profileCount 3
  let gs? ← withFrame .extern do try
      let gs ← Tactic.run g (runExtern e.decl)
      pure (some gs)
    catch ex => if liUncatchable ex then throw ex else pure none
  let some gs := gs? | return none
  let after ← getMVarsNoDelayed (mkMVar g)
  let shelf ← after.filterM fun m => do
    if gs.contains m || old.contains m then return false
    return match ← m.getKind with
      | .natural => true
      | _ => false
  for sg in gs do sg.setKind .syntheticOpaque
  return some ⟨gs, shelf.toList⟩

/-- D8: whether the extern `e` has at most one success on the current goal (its context): the port's tag
`li_extern_single_success` on its registration (`RefinedC.Lithium.liExternSingleSuccessAttr`, declared with the externs
— the one source, read here), and `check_own_in_context_hint`, untagged, whose `match goal` over `H := Envs _ _ _` (`proof_state.v:198`)
has one match when the context holds at most one let-bound environment. -/
def externSingleSuccess (e : LiHintExtern) : MetaM Bool := do
  if liExternSingleSuccessAttr.hasTag (← getEnv) e.decl then return true
  if e.decl == ``check_own_in_context_hint then return (← liEnvsBindings).length ≤ 1
  return false

end RefinedC.Search
