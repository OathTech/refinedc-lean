import RefinedC.Typing.TypeBase
import RefinedC.Typing.ProgramJudgements

/-!
# `typing/automation/proof_state.v`: the markers of the proof state

FOLLOWED: RefinedC 2e89846b, typing/automation/proof_state.v. The markers the automation keeps in the context (the
current location, the case-distinction information, the hints, the hidden code and return markers) with their
`simpl never` and `Typeclasses Opaque` directives, and the Ltac over them —
`unfold_code_marker_and_compute_map_lookup` here (`split_blocks` needs it); what is not ported fails
closed (`liNotPorted`). The ledger section is `RefinedC/Typing/CORRESPONDENCE.md`'s `automation/proof_state.v`.
-/
namespace RefinedC.Typing
open Lean Elab Meta Tactic RefinedC.Lithium RefinedC.Caesium RefinedC.Iris _root_.Iris Iris.BI Iris.ProofMode

/-- proof_state.v:6: `CURRENT_LOCATION (i : list location_info) (up_to_date : bool) : Set := unit`; `simpl never` (line 7). -/
def CURRENT_LOCATION (_i : List location_info) (_up_to_date : Bool) : Type := Unit

/-- proof_state.v:8: `CASE_DISTINCTION_INFO {B} (info : B) (i : list location_info) : Set := unit`; `simpl never` (line 9). -/
def CASE_DISTINCTION_INFO {B : Type} (_info : B) (_i : List location_info) : Type := Unit

/-- proof_state.v:11: `pop_location_info {A} (i : location_info) (a : A) : A := a`; `simpl never` (line 12),
`Typeclasses Opaque` (line 13). -/
def pop_location_info {A : Type} (_i : location_info) (a : A) : A := a

/-- proof_state.v:15. -/
inductive BLOCK_PRECOND_HINT where
  | BLOCK_PRECOND (bid : label)

/-- proof_state.v:16. -/
inductive ASSERT_COND_HINT where
  | ASSERT_COND (id : String)

variable {GF : BundledGFunctors} [TypeG GF]

/-- proof_state.v:19: `IPROP_HINT (a : A) (P : B → iProp Σ) : Prop := True`; `simpl never` (line 20); the two
`only printing` notations of lines 22–23 are printing-only sugar. -/
def IPROP_HINT {A B : Type} (_a : A) (_P : B → IProp GF) : Prop := True

/-- proof_state.v:25: `CODE_MARKER (bs : gmap label stmt) := bs`; `simpl never` (line 27); the `HIDDEN` printing
notation of line 26 is printing-only sugar. -/
def CODE_MARKER (bs : gmap label stmt) : gmap label stmt := bs

/-- proof_state.v:31: `RETURN_MARKER (R : val → type → iProp Σ) := R`; the `HIDDEN` printing notation of line 32 is
printing-only sugar. -/
def RETURN_MARKER (R : val → RefinedType GF → IProp GF) : val → RefinedType GF → IProp GF := R

/-- proof_state.v:28: `unfold_code_marker_and_compute_map_lookup := unfold CODE_MARKER in *; compute_map_lookup`.
Lean-forced order: a let-binding's value cannot be rewritten in place, so where upstream unfolds the marker in the
let-bound `Q` first and `compute_map_lookup` then unfolds `Q`, here the goal's let-bound map is unfolded first
(`compute_map_lookup`'s own step, done early), then `CODE_MARKER` in the goal and in the hypotheses' types, then
`compute_map_lookup` — the same goal. -/
def unfold_code_marker_and_compute_map_lookup : TacticM Unit := focus <| withMainContext do
  let g ← getMainGoal
  let g ← g.withContext do
    let t := (← instantiateMVars (← g.getType)).consumeMData
    -- the goal's `?Q !! _ = Some _` with `Q` let-bound: `Q` unfolded (upstream's `compute_map_lookup` step)
    let g ← match t.eq? with
      | some (_, lhs, _) =>
        let lhs := lhs.consumeMData
        let Q? := if lhs.isAppOfArity ``RefinedC.Caesium.Lookup.lookup 7 then some (lhs.getArg! 6)
          else if lhs.isAppOfArity ``GetElem?.getElem? 7 then some (lhs.getArg! 5) else none
        match Q? with
        | some Q =>
          -- (the two tests nested: a `(← …)` in a `&&` is lifted before the test, and `fvarId!` on a literal map
          -- panics, as `liRStmt` meets on a literal code map)
          let Q := Q.consumeMData
          if Q.isFVar then
            if (← Q.fvarId!.getDecl).isLet then liZetaDeltaTarget g Q.fvarId! else pure g
          else pure g
        | none => pure g
      | none => pure g
    pure g
  replaceMainGoal [g]
  -- unfold CODE_MARKER in *: the goal, then each hypothesis's type (a let's body is not changed: the side goal's
  -- `Q := CODE_MARKER …` keeps its marker, unobservable — the goal is solved and discarded):
  -- the hypotheses one at a time with the context re-read, on the instantiated types (`liChangeHypsWhere`)
  liTacticCall `unfold do
    let g ← getMainGoal
    let g ← g.withContext do
      let g ← liChangeTarget g (← liUnfoldExpr #[``CODE_MARKER] (← instantiateMVars (← g.getType)))
      liChangeHypsWhere g fun d ty => do
        if d.isLet then return none
        return some (← liUnfoldExpr #[``CODE_MARKER] ty)
    replaceMainGoal [g]
  compute_map_lookup

scoped elab (name := unfold_code_marker_and_compute_map_lookup_tactic) "unfold_code_marker_and_compute_map_lookup" : tactic => withoutRecover do
  unfold_code_marker_and_compute_map_lookup

/-! ## The location information (proof_state.v:36–78) -/

/-- The most recent hypothesis `H : CURRENT_LOCATION ?icur _` (upstream's `lazymatch reverse goal with`: Coq's
`reverse` iterates the context oldest first — the hypothesis the match finds is the *first* in that order; a single
such hypothesis is kept, so the two orders agree), with its `icur`. -/
def liCurrentLocation : TacticM (Option (FVarId × Expr)) := withMainContext do
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).consumeMData
    if ty.isAppOfArity ``CURRENT_LOCATION 2 then return some (d.fvarId, ty.getArg! 0)
  return none

private def liLocNil : MetaM Expr := mkAppOptM ``List.nil #[some (mkConst ``RefinedC.Caesium.location_info)]
private def liLocCons (x l : Expr) : MetaM Expr := mkAppOptM ``List.cons #[some (mkConst ``RefinedC.Caesium.location_info), some x, some l]
private def liCurrent (l : Expr) (b : Bool) : Expr := mkApp2 (mkConst ``CURRENT_LOCATION) l (toExpr b)

/-- proof_state.v:36: `get_loc_info cont := first [ lazymatch reverse goal with H : CURRENT_LOCATION ?icur _ |- _ =>
cont icur end | cont constr:(@nil location_info) ]`; `cont` upstream's Ltac closure, a Lean function here. -/
def get_loc_info (cont : Expr → TacticM Unit) : TacticM Unit := focus <| do
  liFirst #[do
    let some (_, icur) ← liCurrentLocation | liMatch #[] "get_loc_info"
    cont icur,
    do cont (← liLocNil)]

/-- proof_state.v:42: `update_loc_info i`: `i` upstream's term — `Some i2` (set), `[i2]` (push), `[i2; _]` (pop),
`None` (mark stale) — on the `CURRENT_LOCATION` hypothesis (`change … in H` ↦ `changeLocalDecl`, the marker's type
`Unit` whatever its indices), else a fresh `HCURLOC := (() : CURRENT_LOCATION [i2] true)` for `Some`/`[i2]`, nothing
for `None`, a pop with no hypothesis failing as upstream's second `lazymatch` has no arm for it. -/
def update_loc_info (i : Expr) : TacticM Unit := focus <| withMainContext do
  let i := (← instantiateMVars i).consumeMData
  let isSome := i.isAppOfArity ``Option.some 2
  let isNone := i.isAppOfArity ``Option.none 1
  let isCons := i.isAppOfArity ``List.cons 3
  let tl := if isCons then (i.getArg! 2).consumeMData else i
  let isPush := isCons && tl.isAppOfArity ``List.nil 1
  let isPop := isCons && tl.isAppOfArity ``List.cons 3 && (tl.getArg! 2).consumeMData.isAppOfArity ``List.nil 1
  let changeH (h : FVarId) (ty : Expr) : TacticM Unit := do
    replaceMainGoal [← liChangeLocalDecl (← getMainGoal) h ty]
  liFirst #[do
    let some (h, icur) ← liCurrentLocation | liMatch #[] "update_loc_info"
    if isSome then changeH h (liCurrent (← liLocCons (i.getArg! 1) (← liLocNil)) true)
    else if isPush then changeH h (liCurrent (← liLocCons (i.getArg! 1) icur) true)
    else if isPop then
      let i2 := i.getArg! 1
      let icur := (← instantiateMVars icur).consumeMData
      let headIs := icur.isAppOfArity ``List.cons 3 && (icur.getArg! 1).consumeMData == i2
      let rest := if headIs then (icur.getArg! 2).consumeMData else icur
      if headIs && rest.isAppOfArity ``List.cons 3 then changeH h (liCurrent rest true)
      else changeH h (liCurrent (← liLocCons i2 (← liLocNil)) false)  -- `[i2]`, and a mismatched pop alike
    else if isNone then changeH h (liCurrent icur false)
    else liMatch #[] "update_loc_info",
    do
    if isSome || isPush then
      let g ← getMainGoal
      let ty := liCurrent (← liLocCons (i.getArg! 1) (← liLocNil)) true
      let (_, g) ← (← g.assert ((← getLCtx).getUnusedName `HCURLOC) ty (mkConst ``Unit.unit)).intro1P
      replaceMainGoal [g]
    else if isNone then pure ()
    else liMatch #[] "update_loc_info"]

/-! The Ltac of proof_state.v:80–204 (the case-distinction information, the context cleaning, the `print_*`
reports); what is not ported is a stub that fails closed. -/
/-- proof_state.v:80: `add_case_distinction_info info := get_loc_info ltac:(fun icur => let Hcase := fresh "HCASE" in have
Hcase := (() : (CASE_DISTINCTION_INFO info icur)))` — the current location read (`[]` when none), a hypothesis
`HCASE : CASE_DISTINCTION_INFO info icur` with the value `()` asserted (the automation's `liTrace_hook`, automation.v:47). -/
def add_case_distinction_info (info : Expr) : TacticM Unit := get_loc_info fun icur => withMainContext do
  let g ← getMainGoal
  let ty ← mkAppM ``CASE_DISTINCTION_INFO #[info, icur]
  let (_, g) ← (← g.assert ((← getLCtx).getUnusedName `HCASE) ty (mkConst ``Unit.unit)).intro1P
  replaceMainGoal [g]
/-- proof_state.v:86: `clear_unused_vars`: `repeat match goal with H : ?T |- _ => (not a CURRENT_LOCATION, not a
CASE_DISTINCTION_INFO); let ty := type of T in match ty with Type => clear H | Set => clear H end end` — every
hypothesis whose type is a `Type` (a variable, a let-bound term; not a proposition), the location and case markers
kept, cleared where nothing depends on it (Coq's `clear` fails otherwise and the `match` takes the next hypothesis,
the most recent first), until none is left. -/
def clear_unused_vars : TacticM Unit := focus <| liRepeat <| withMainContext do
  let decls := (← getLCtx).foldl (fun acc d => if d.isImplementationDetail then acc else acc.push d) #[]
  let arms ← decls.reverse.filterMapM fun d => do
    let ty ← instantiateMVars d.type
    if ty.isAppOf ``CURRENT_LOCATION || ty.isAppOf ``CASE_DISTINCTION_INFO then return none
    let .sort u ← whnf (← inferType ty) | return none
    if u.normalize.isZero then return none
    return some (liClear d.fvarId)  -- upstream's `clear H` through the clear counterpart (`liClear`, Coq's evar restriction)
  liMatch arms "clear_unused_vars"

scoped elab (name := clear_unused_vars_tactic) "clear_unused_vars" : tactic => withoutRecover clear_unused_vars

/-- `repeat match goal with | H : … |- _ => clear H end` over the hypotheses `p` selects (the most recent first). -/
private def clearWhere (p : LocalDecl → Bool) : TacticM Unit := liRepeat <| withMainContext do
  let decls := (← getLCtx).foldl (fun acc d => if d.isImplementationDetail then acc else acc.push d) #[]
  liMatch (decls.reverse.filterMap fun d =>
    if p d then some (liClear d.fvarId) else none) "clear"  -- upstream's `clear H` through the clear counterpart (`liClear`, Coq's evar restriction)

/-- proof_state.v:99: `prepare_sideconditions := li_unfold_lets_in_context; repeat (clear an IPROP_HINT); repeat (clear
H := CODE_MARKER _); repeat (clear H := RETURN_MARKER _); clear_unused_vars`. -/
def prepare_sideconditions : TacticM Unit := focus do
  li_unfold_lets_in_context
  clearWhere fun d => d.type.consumeMData.isAppOf ``IPROP_HINT
  clearWhere fun d => d.isLet && (d.value?.map (·.consumeMData.isAppOf ``CODE_MARKER)).getD false
  clearWhere fun d => d.isLet && (d.value?.map (·.consumeMData.isAppOf ``RETURN_MARKER)).getD false
  clear_unused_vars

scoped elab (name := prepare_sideconditions_tactic) "prepare_sideconditions" : tactic => withoutRecover prepare_sideconditions

/-- proof_state.v:107: `Ltac solve_goal_prepare_hook ::= prepare_sideconditions; repeat match goal with | H :
CASE_DISTINCTION_INFO _ _ |- _ => clear H end`, registered on `solve_goal_prepare_hook_ref` (upstream's `::=`). -/
def solve_goal_prepare_hook_override : TacticM Unit := focus do
  prepare_sideconditions
  clearWhere fun d => d.type.consumeMData.isAppOf ``CASE_DISTINCTION_INFO

initialize solve_goal_prepare_hook_ref.set solve_goal_prepare_hook_override

/-! ### Tactics for showing failures to the user (proof_state.v:111–205)

Upstream's printers write with `idtac` (↦ `logInfo`, the dictionary; each printer takes its `say`, `logInfo` by
default) and end a stuck goal with `admit`, which gives it up so that the proof fails at `Qed` ("Attempt to save a
proof with given up goals"). The host has the same device (an admitted goal), which the project's trust rules forbid, so the
three `print_*_goal` tactics collect their lines and raise one uncatchable error carrying the printout
(`liPrintThenAdmit`): the message survives any state restore on the way out
(a backtrack reverts `logInfo`'s log), and an `all:` over several stuck goals reports every one, each goal's own
error, as upstream prints every one before `Qed` fails. -/

/-- Upstream's `print_loc_info` (proof_state.v:116–125): each element of the location list — a constant `loc_N`
unfolded (`eval unfold i in i` ↦ `Meta.delta?`) to `LocationInfo f ls cs le ce`, the file constant unfolded too —
printed as `Location: f [ ls : cs - le : ce ]`; another shape fails the `lazymatch`. -/
private partial def printLocInfo (say : MessageData → TacticM Unit) (l : Expr) : TacticM Unit := do
  let l := (← instantiateMVars l).consumeMData
  if l.isAppOfArity ``List.nil 1 then return
  unless l.isAppOfArity ``List.cons 3 do liNoMatch m!"print_loc_info: not a list of locations"
  let i := (l.getArg! 1).consumeMData
  let i := (← Meta.delta? i).getD i
  unless i.isAppOfArity ``RefinedC.Caesium.location_info.LocationInfo 5 do liNoMatch m!"print_loc_info: not a LocationInfo"
  let f := (i.getArg! 0).consumeMData
  let f := (← Meta.delta? f).getD f
  say m!"Location: {f} [ {i.getArg! 1} : {i.getArg! 2} - {i.getArg! 3} : {i.getArg! 4} ]"
  printLocInfo say (l.getArg! 2)

/-- proof_state.v:113: `print_current_location`: `try lazymatch reverse goal with H : CURRENT_LOCATION l up_to_date |- _
=> print_loc_info l; clear H end` — the locations, then `up to date: up_to_date`, the marker cleared. -/
def print_current_location (say : MessageData → TacticM Unit := logInfo) : TacticM Unit := liTry <| withMainContext do
  let some (h, icur) ← liCurrentLocation | liMatch #[] "print_current_location"
  let up := ((← instantiateMVars (← h.getType)).consumeMData).getArg! 1
  printLocInfo say icur
  say m!"up to date: {up}"
  liClear h  -- upstream's `clear H` through the clear counterpart (`liClear`, Coq's evar restriction)

/-- proof_state.v:131: `print_case_distinction_info`: `repeat lazymatch reverse goal with H : CASE_DISTINCTION_INFO i l
|- _ => …; clear H end` — `Case distinction a -> b` for a pair `i`, `Case distinction i` otherwise, `at f [ … ]` for the
list's first location (a list without one prints nothing), each marker cleared, the oldest first. -/
def print_case_distinction_info (say : MessageData → TacticM Unit := logInfo) : TacticM Unit := liRepeat <| withMainContext do
  let some d ← (← getLCtx).findDeclM? (fun d => do
      if d.isImplementationDetail then return none
      let ty := (← instantiateMVars d.type).consumeMData
      return if ty.isAppOfArity ``CASE_DISTINCTION_INFO 3 then some d else none)
    | liMatch #[] "print_case_distinction_info"
  let ty := (← instantiateMVars d.type).consumeMData
  let i := (ty.getArg! 1).consumeMData
  if i.isAppOfArity ``Prod.mk 4 then say m!"Case distinction {i.getArg! 2} -> {i.getArg! 3}"
  else say m!"Case distinction {i}"
  let l := (ty.getArg! 2).consumeMData
  if l.isAppOfArity ``List.cons 3 then
    let i0 := (l.getArg! 1).consumeMData
    let i0 := (← Meta.delta? i0).getD i0
    unless i0.isAppOfArity ``RefinedC.Caesium.location_info.LocationInfo 5 do
      liNoMatch m!"print_case_distinction_info: not a LocationInfo"
    let f := (i0.getArg! 0).consumeMData
    let f := (← Meta.delta? f).getD f
    say m!"at {f} [ {i0.getArg! 1} : {i0.getArg! 2} - {i0.getArg! 3} : {i0.getArg! 4} ]"
  liClear d.fvarId  -- upstream's `clear H` through the clear counterpart (`liClear`, Coq's evar restriction)

/-- proof_state.v:150: `print_coq_hyps`: `try match reverse goal with H : ?X |- _ => lazymatch X with IPROP_HINT _ _ =>
fail | gFunctors => fail | typeG _ => fail | globalG _ => fail | _ => idtac H ":" X; fail end end` — every hypothesis
(the `fail` after each print moves the match on), oldest first, but the hints and the `gFunctors`/`typeG`/`globalG`
instances (here `BundledGFunctors`, `TypeG`, `GlobalG`); never fails. -/
def print_coq_hyps (say : MessageData → TacticM Unit := logInfo) : TacticM Unit := liTry <| withMainContext do
  let skip : List Name := [``IPROP_HINT, `BundledGFunctors, `Iris.BundledGFunctors, `RefinedC.Iris.TypeG, `RefinedC.Typing.GlobalG]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).consumeMData
    if ty.getAppFn.constName?.any skip.contains then continue
    say m!"{d.userName.eraseMacroScopes} : {ty}"

/-- proof_state.v:162: `print_goal`. -/
def print_goal (say : MessageData → TacticM Unit := logInfo) : TacticM Unit := withMainContext do
  print_current_location say
  print_case_distinction_info say
  say "Goal:"
  print_coq_hyps say
  say "---------------------------------------"
  say m!"{← instantiateMVars (← getMainTarget)}"
  say ""
  say ""

/-- Upstream's `idtac headline; print_goal; admit` as one uncatchable error (the section's note): the headline and
`print_goal`'s lines collected, then thrown as the message — class 2, the capability of giving a goal up being what
the project's admitted-goal gate forbids. The tag stretches the class's meaning: class 2 names a capability the port lacks — a stub, an unported arm, a parked counterpart — where
this one is ported in full and withheld by a project rule; the tag is kept for what it does — uncatchable by every
combinator, so no alternative is ever taken from a stuck goal, as upstream's `admit` is final — and the behaviour up
to the throw is upstream's. The message ends with a sentence saying that the theorem is not proved, and, for a stuck
side condition (`boundsHint`), with `liGroundBoundsHint`'s sentence where it applies; neither is upstream's. -/
def liPrintThenAdmit (headline : MessageData) (boundsHint : Bool := false) : TacticM Unit := withMainContext do
  -- each piece carries the context it was printed in (`addMessageContextFull`: the goal's, as the printers run under
  -- `withMainContext`), so that the thrown message names the hypotheses as `print_goal` through `logInfo` does — the
  -- bare pieces render `_fvar.N` for `n`
  -- for a stuck side condition, the ground-bounds sentence where it applies (`liGroundBoundsHint`: text only), read
  -- off the goal before the printers clear their markers
  let hint ← if boundsHint then liGroundBoundsHint else pure .nil
  let acc ← IO.mkRef #[← addMessageContextFull headline]
  print_goal (say := fun m => do acc.modify (·.push (← addMessageContextFull m)))
  -- the printout first, as upstream prints it; the tag (class 2) on the message; the closing sentence tells the user
  -- what the printout means
  throw (Exception.error .missing (.tagged liUnsupportedTag (MessageData.joinSep (← acc.get).toList "\n" ++
    m!"\nThe automation could not close the goal above, so this theorem is not proved. (Upstream RefinedC admits such a goal, continues and fails at `Qed`; this port stops here.)" ++
    hint)))

/-- proof_state.v:174: `print_typesystem_goal fn block`: `Type system got stuck in function fn in block block !`,
`print_goal`, `admit` (`liPrintThenAdmit`). -/
def print_typesystem_goal (fn block : Expr) : TacticM Unit :=
  liPrintThenAdmit m!"Type system got stuck in function {fn} in block {block} !"

/-- proof_state.v:198: `print_sidecondition_goal fn`: `Cannot solve side condition in function fn !`, `print_goal`,
`admit`. -/
def print_sidecondition_goal (fn : Expr) : TacticM Unit :=
  liPrintThenAdmit m!"Cannot solve side condition in function {fn} !" (boundsHint := true)

/-- proof_state.v:202: `print_remaining_shelved_goal fn`: `Shelved goal remaining in fn !`, `print_goal`, `admit`. -/
def print_remaining_shelved_goal (fn : Expr) : TacticM Unit :=
  liPrintThenAdmit m!"Shelved goal remaining in {fn} !"

scoped elab (name := print_current_location_tactic) "print_current_location" : tactic => withoutRecover print_current_location
scoped elab (name := print_case_distinction_info_tactic) "print_case_distinction_info" : tactic => withoutRecover print_case_distinction_info
scoped elab (name := print_coq_hyps_tactic) "print_coq_hyps" : tactic => withoutRecover print_coq_hyps
scoped elab (name := print_goal_tactic) "print_goal" : tactic => withoutRecover print_goal
scoped elab (name := print_typesystem_goal_tactic) "print_typesystem_goal " fn:term:max block:term:max : tactic => withoutRecover do
  print_typesystem_goal (← Tactic.elabTerm fn (some (mkConst ``String))) (← Tactic.elabTerm block (some (mkConst ``String)))
scoped elab (name := print_sidecondition_goal_tactic) "print_sidecondition_goal " fn:term:max : tactic => withoutRecover do
  print_sidecondition_goal (← Tactic.elabTerm fn (some (mkConst ``String)))
scoped elab (name := print_remaining_shelved_goal_tactic) "print_remaining_shelved_goal " fn:term:max : tactic => withoutRecover do
  print_remaining_shelved_goal (← Tactic.elabTerm fn (some (mkConst ``String)))

end RefinedC.Typing
