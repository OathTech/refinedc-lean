import RefinedC.Typing
import RefinedC.Tactics
import RefinedC.Caesium.notation
import RefinedCTest.Regressions.AutomationFixture

/-!
# Tests of the automation's function-start section

COPY: cerberus-caesium b7c5a1fe3ae148e4f90c036a72b6045a85fde4bf,
CaesiumReadout/CaesiumReadout/AutomationTests.lean.
Only the fixture import changes the executable tests; the original generated
literal and its name are retained locally.
The quotation-equality integration check remains downstream.

On the tutorial's `init_int` (`Generated.quotedInitInt`, the retained expanded literal; its specification
`initIntSpec`): `start_function "init_int" (p) => arg_out; prepare_parameters (p); split_blocks ∅ []` as upstream's
generated proof runs them, with the stub engine of `interpreter_tests` where a search is met (`prepare_parameters`'
`liForall` asks `SimplForall`, finds nothing and introduces; `split_blocks`' `liWand` asks `SimplifyHyp` and
`IntroPersistent`), to the goal upstream leaves before `liRStep`. The saved-state assertions are tests; the explicit kernel witness is a theorem.
The derivations root imports this module for the build, axiom census and replay.
-/
namespace RefinedC.Typing.Tests
open Lean Elab Meta Tactic RefinedC.Lithium RefinedC.Caesium RefinedC.Iris _root_.Iris Iris.BI Iris.ProofMode RefinedC.Typing

/-- The stub engine of `RefinedC.Lithium.Tests.withStubEngine`, restated (that module is not imported). -/
def withStubEngine (seen : IO.Ref (Array Name)) (k : TacticM Unit) : TacticM Unit := do
  let old ← li_search_first_ref.get
  li_search_first_ref.set fun _ ty => do
    seen.modify (·.push ty.getAppFn.constName!)
    Meta.synthInstance? ty
  try k finally li_search_first_ref.set old

variable {GF : BundledGFunctors} [TypeG GF]

-- the three tactics run and their states asserted inside a saved state, restored before the goal is closed by the
-- fixture's own derivation (the local equality is `Corpus.init_int_fixture_agrees`)
example : ⊢ typed_function Generated.quotedInitInt (Corpus.initIntSpec (GF := GF)) := by
  run_tac do
    let s ← saveState
    try
      start_function "init_int" (← `(rcasesPat| $(mkIdent `p):ident)) #[`arg_out]
      -- the argument location introduced, the vectors gone, the goal the wand of the function's body
      let d ← withMainContext do getLocalDeclFromUserName `arg_out
      unless (← instantiateMVars d.type).isConstOf ``RefinedC.Caesium.loc do throwError "arg_out : loc expected, got {d.type}"
      let t ← withMainContext do instantiateMVars (← getMainTarget)
      unless t.isAppOfArity ``Entails' 4 do throwError "a proof-mode goal expected: {t}"
      unless (t.getArg! 3).consumeMData.isAppOfArity ``BIBase.wand 4 do throwError "the body's wand expected: {t}"
      let seen ← IO.mkRef #[]
      withStubEngine seen (prepare_parameters #[`p])
      unless (← seen.get) == #[``SimplForall] do throwError "prepare_parameters should ask SimplForall once: {← seen.get}"
      let d ← withMainContext do getLocalDeclFromUserName `p
      unless (← instantiateMVars d.type).isConstOf ``RefinedC.Caesium.loc do throwError "p : loc expected again, got {d.type}"
      -- split_blocks ∅ [] (upstream's generated proof's third step) to its end: the block-intro loop (`liWand` on
      -- the argument's ownership asks `SimplifyHyp` and `IntroPersistent`, the big-ops on the literal lists reduced
      -- by `liSimpl`, `emp` and the `True →` premise dropped), `liRIntroduceTypedStmt`, `typed_block_rec` on the
      -- empty block map, the continuation's `iIntros "_"`: one goal, the argument's ownership its one hypothesis,
      -- the `typed_stmt (Goto "#0")` on the marked code and return, as upstream leaves it before `liRStep`
      let seen ← IO.mkRef #[]
      withStubEngine seen (withMainContext do
        split_blocks (← Tactic.elabTerm (← `((∅ : gmap label (IProp GF)))) none)
          (← Tactic.elabTerm (← `(([] : List Prop))) none))
      unless (← seen.get) == #[``SimplifyHyp, ``IntroPersistent] do
        throwError "split_blocks should ask SimplifyHyp then IntroPersistent once each: {← seen.get}"
      unless (← getUnsolvedGoals).length == 1 do throwError "split_blocks should leave one goal"
      -- after `liRIntroduceTypedStmt`'s `iEval (rewrite
      -- /introduce_typed_stmt !fmap_insert fmap_empty; simpl_subst)` upstream's goal carries the code map as the insert
      -- chain with the substitution pushed into each block — `add1`'s record: `typed_stmt (Goto (f_init impl_add1))
      -- impl_add1 [arg_a] (λ v ty, …) (<["#0" := subst_stmt (zip …) (locinfo: loc_21; Return …)]> ∅)`, then computed —
      -- and `pose HQ := CODE_MARKER Q`: here the let-bound map is `CODE_MARKER (Std.ExtTreeMap.insert ∅ "#0" …)`, the
      -- host's spelling of `<["#0" := …]> ∅`, with no `<$>`, no `ofList` literal and no `subst_stmt` left (the
      -- substitution computed), as upstream's after its `simpl_subst`
      withMainContext do
        -- the marked map in the goal (`li_unfold_lets_in_context` has unfolded the `pose`d `Q` by now) or, before that,
        -- let-bound in the context
        let t ← instantiateMVars (← getMainTarget)
        let inCtx := (← getLCtx).decls.toList.findSome? fun d? => do
          let d ← d?
          let v ← d.value?
          guard (v.isAppOfArity ``CODE_MARKER 1)
          pure (v.getArg! 0)
        let some q := (t.find? (·.isAppOfArity ``CODE_MARKER 1)).map (·.getArg! 0) <|> inCtx
          | throwError "the marked code map `CODE_MARKER …` expected in the goal or let-bound in the context: {t}"
        let q ← instantiateMVars q
        unless q.isAppOf ``Std.ExtTreeMap.insert do throwError "the code map should be the insert chain: {q}"
        if let some bad := q.find? fun e => e.isAppOf ``Functor.map || e.isAppOf ``Std.ExtTreeMap.ofList || e.isAppOf ``RefinedC.Caesium.subst_stmt then
          throwError "the code map should carry no `<$>`, `ofList` or `subst_stmt` after the iEval: {bad}"
      let t ← withMainContext do instantiateMVars (← getMainTarget)
      let some ig := parseIrisGoal? t | throwError "a proof-mode goal expected: {t}"
      let hs := liHypsOf ig.hyps  -- (name, ivar, p, ty), most recent first
      unless hs.length == 1 do throwError "one hypothesis expected, got {hs.length}"
      let (_, _, _, hty) := hs[0]!
      let argOut ← withMainContext do pure (← getLocalDeclFromUserName `arg_out).fvarId
      unless hty.consumeMData.isAppOf ``RefinedC.Iris.RefinedType.ty_own
          && (hty.consumeMData.getAppArgs.any fun a => a.consumeMData.isFVarOf argOut) do
        throwError "the hypothesis should be arg_out's ownership: {hty}"
      let body := ig.goal.consumeMData
      unless body.isAppOfArity ``typed_stmt 7 do throwError "typed_stmt expected: {body}"
      unless (body.getArg! 2).consumeMData.isAppOfArity ``RefinedC.Caesium.stmt.Goto 1 do throwError "the Goto expected: {body}"
      let hq := (body.getArg! 6).consumeMData
      let hr := (body.getArg! 5).consumeMData
      unless hq.isFVar && hr.isFVar do throwError "the code and return markers should be let-bound: {body}"
      let vq ← withMainContext do pure ((← hq.fvarId!.getDecl).value?.map (·.isAppOf ``CODE_MARKER))
      let vr ← withMainContext do pure ((← hr.fvarId!.getDecl).value?.map (·.isAppOf ``RETURN_MARKER))
      unless vq == some true && vr == some true do throwError "the markers' values expected"
      -- the code map's lookup on the posed, marked map, `unfold_code_marker_and_compute_map_lookup` (solvers.v's
      -- `compute_map_lookup`, ported for `split_blocks`), as `split_blocks` runs it on each block
      let g ← getMainGoal
      let lookupGoal ← g.withContext do
        let lhs ← mkAppM ``RefinedC.Caesium.Lookup.lookup #[← Tactic.elabTerm (← `(("#0" : label))) none, hq]
        let rhs ← mkAppM ``Option.some #[← mkFreshExprMVar (some (mkConst ``RefinedC.Caesium.stmt))]  -- upstream's `Some ?res`
        mkEq lhs rhs
      let g' ← g.withContext do mkFreshExprSyntheticOpaqueMVar lookupGoal
      setGoals [g'.mvarId!]
      unfold_code_marker_and_compute_map_lookup
      unless (← getUnsolvedGoals).isEmpty do throwError "the block's lookup should be closed"
      setGoals [g]
      -- liRStep (automation.v:257) from the goal split_blocks leaves, three steps as upstream's: the
      -- block's `type_goto` with the lookup computed (its statement substituted already — upstream's `simpl_subst`
      -- in `liRIntroduceTypedStmt`),
      -- `type_assign`, then the continuation let-bound by `liRIntroduceLetInGoal` and `type_val` — no search on the way
      let s2 ← saveState
      let rhsHead : TacticM Name := withMainContext do
        let t := (← instantiateMVars (← getMainTarget)).consumeMData
        let some (_, P) := liModal? (t.getArg! 3) | throwError "no modality"
        return P.consumeMData.getAppFn.constName!
      let stmtHead : TacticM Name := withMainContext do
        let t := (← instantiateMVars (← getMainTarget)).consumeMData
        let some (_, P) := liModal? (t.getArg! 3) | throwError "no modality"
        return (P.consumeMData.getArg! 2).consumeMData.getAppFn.constName!
      let seen ← IO.mkRef #[]
      withStubEngine seen liRStep
      unless (← rhsHead) == ``typed_stmt && (← stmtHead) == ``RefinedC.Caesium.stmt.Assign do
        throwError "step 1: typed_stmt (Assign …) expected"
      withStubEngine seen liRStep
      unless (← rhsHead) == ``typed_val_expr do throwError "step 2: typed_val_expr expected"
      withStubEngine seen liRStep
      unless (← rhsHead) == ``typed_value do throwError "step 3: typed_value expected"
      let hasLet : TacticM Bool := withMainContext do
        pure ((← getLCtx).any fun d => d.isLet && d.userName.eraseMacroScopes == `LET_GOAL)
      unless ← hasLet do throwError "the continuation should be let-bound (LET_GOAL)"
      unless (← seen.get).isEmpty do throwError "no search expected on the way: {← seen.get}"
      -- liRStepUntil (automation.v:269): the same steps until `typed_value _ _`, the pattern's holes matching, then
      -- `liShow` (the let unfolded)
      s2.restore
      let seen ← IO.mkRef #[]
      withStubEngine seen (evalTactic (← `(tactic| liRStepUntil (typed_value _ _))))
      unless (← rhsHead) == ``typed_value do throwError "liRStepUntil should stop at typed_value"
      unless (← seen.get).isEmpty do throwError "no search expected on the way: {← seen.get}"
      if ← hasLet then throwError "liShow should unfold the let"
      -- a block hint for "#0": liRStmt's `tac_typed_single_block_rec P` arm (after `type_goto_precond` finds no
      -- `typed_block` hypothesis), its lookup closed, the goal `P ∗ accu …`
      s2.restore
      withMainContext do
        let g ← getMainGoal
        let ty ← Tactic.elabTerm (← `(IPROP_HINT (BLOCK_PRECOND_HINT.BLOCK_PRECOND "#0")
          (fun _ : Unit => (iprop(True) : IProp GF)))) none
        let (_, g) ← (← g.assert `Hhint ty (mkConst ``True.intro)).intro1P
        replaceMainGoal [g]
      withStubEngine seen liRStep
      unless (← rhsHead) == ``BIBase.sep && (← getUnsolvedGoals).length == 1 do
        throwError "tac_typed_single_block_rec: one goal `True ∗ accu …` expected"
      -- liRStep with a second goal present: the focus rule
      s2.restore
      let g2 ← mkFreshExprSyntheticOpaqueMVar (mkConst ``True)
      setGoals ((← getGoals) ++ [g2.mvarId!])
      withStubEngine seen liRStep
      unless (← getGoals).getLast? == some g2.mvarId! && (← getGoals).length == 2 do
        throwError "the second goal should survive, last"
      g2.mvarId!.assign (mkConst ``True.intro)
      setGoals (← getGoals).dropLast
      unless (← rhsHead) == ``typed_stmt && (← stmtHead) == ``RefinedC.Caesium.stmt.Assign do throwError "the same step"
    finally s.restore
  exact Corpus.typed_init_int_function

/-- `split_blocks` with a non-empty block map in the printer's spelling (`<["#0" := True]> ∅`): the big-conjunction loop fires on the port's `<[k := v]> m` through `bigSepM_mapinsert`,
the empty rest is closed on the last goal, each block's lookup is computed, and the tail runs on every goal — the
continuation first with the block's `typed_block` hypothesis introduced and the empty rest dropped, then the block
with its own `typed_block` hypothesis and the precondition's wand left for `liRStep`. -/
example : ⊢ typed_function Generated.quotedInitInt (Corpus.initIntSpec (GF := GF)) := by
  run_tac do
    let s ← saveState
    try
      start_function "init_int" (← `(rcasesPat| $(mkIdent `p):ident)) #[`arg_out]
      let seen ← IO.mkRef #[]
      withStubEngine seen (prepare_parameters #[`p])
      withStubEngine seen (withMainContext do
        split_blocks (← Tactic.elabTerm (← `((<["#0" := (iprop(True) : IProp GF)]> (∅ : gmap label (IProp GF))))) none)
          (← Tactic.elabTerm (← `(([] : List Prop))) none))
      let [gcont, gblock] ← getUnsolvedGoals | throwError "two goals expected: the continuation and the block"
      let hypsOf (g : MVarId) : TacticM (List Name) := g.withContext do
        let some ig := parseIrisGoal? (← instantiateMVars (← g.getType)) | throwError "a proof-mode goal expected"
        return (liHypsOf ig.hyps).map fun (_, _, _, ty) => ty.consumeMData.getAppFn.constName!
      let goalOf (g : MVarId) : TacticM Expr := g.withContext do
        let some ig := parseIrisGoal? (← instantiateMVars (← g.getType)) | throwError "a proof-mode goal expected"
        return ig.goal.consumeMData
      -- the continuation: the argument's ownership and the block's `typed_block`, the goal `typed_stmt (Goto "#0")`
      let hs ← hypsOf gcont
      unless hs.length == 2 && hs.contains ``typed_block && hs.contains ``RefinedC.Iris.RefinedType.ty_own do
        throwError "the continuation's hypotheses: {hs}"
      let gc ← goalOf gcont
      unless gc.isAppOfArity ``typed_stmt 7 && (gc.getArg! 2).consumeMData.isAppOfArity ``RefinedC.Caesium.stmt.Goto 1 do
        throwError "the continuation's goal: {gc}"
      -- the block: its `typed_block` hypothesis (the big-sep intro), the goal `True -∗ typed_stmt s …` with `s` the
      -- lookup's statement, substituted (upstream's `simpl_subst` in `liRIntroduceTypedStmt`)
      let hs ← hypsOf gblock
      unless hs == [``typed_block] do throwError "the block's hypotheses: {hs}"
      let gb ← goalOf gblock
      unless gb.isAppOfArity ``BIBase.wand 4 && (gb.getArg! 3).consumeMData.isAppOfArity ``typed_stmt 7
          && ((gb.getArg! 3).consumeMData.getArg! 2).consumeMData.isAppOf ``RefinedC.Caesium.stmt.Assign do
        throwError "the block's goal: {gb}"
    finally s.restore
  exact Corpus.typed_init_int_function

/-! ## The location information (automation/proof_state.v:36–78): set, push, pop, a pop to the last element, a
mismatched pop, the stale mark; `get_loc_info` with and without a hypothesis -/
example (_i1 _i2 : location_info) : True := by
  run_tac do
    let i1 := mkFVar (← getLocalDeclFromUserName `_i1).fvarId
    let i2 := mkFVar (← getLocalDeclFromUserName `_i2).fvarId
    let nil ← mkAppOptM ``List.nil #[some (mkConst ``RefinedC.Caesium.location_info)]
    let cur : TacticM (Option Expr) := do return (← liCurrentLocation).map (·.2)
    let expect (what : String) (l : List Expr) : TacticM Unit := do
      let some icur ← cur | throwError "{what}: no CURRENT_LOCATION"
      let expected ← l.foldrM (fun x acc => mkAppM ``List.cons #[x, acc]) nil
      unless (← instantiateMVars icur) == expected do throwError "{what}: {icur} ≠ {expected}"
    get_loc_info fun l => do unless l == nil do throwError "get_loc_info without a hypothesis: []"
    update_loc_info (← mkAppOptM ``Option.none #[some (mkConst ``RefinedC.Caesium.location_info)])
    unless (← cur).isNone do throwError "None without a hypothesis: nothing"
    update_loc_info (← mkAppM ``Option.some #[i1]); expect "set" [i1]
    update_loc_info (← mkAppM ``List.cons #[i2, nil]); expect "push" [i2, i1]
    update_loc_info (← mkAppM ``List.cons #[i2, ← mkAppM ``List.cons #[i2, nil]]); expect "pop" [i1]
    update_loc_info (← mkAppM ``List.cons #[i1, ← mkAppM ``List.cons #[i1, nil]]); expect "pop to the last" [i1]
    update_loc_info (← mkAppM ``List.cons #[i2, ← mkAppM ``List.cons #[i2, nil]]); expect "mismatched pop" [i2]
    update_loc_info (← mkAppOptM ``Option.none #[some (mkConst ``RefinedC.Caesium.location_info)]); expect "stale" [i2]
    get_loc_info fun l => do unless l == (← mkAppM ``List.cons #[i2, nil]) do throwError "get_loc_info: [i2]"
    let n : Nat ← withMainContext do
      pure ((← getLCtx).foldl (fun (n : Nat) d => if !d.isImplementationDetail && d.type.isAppOf ``CURRENT_LOCATION then n + 1 else n) 0)
    unless n == 1 do throwError "one CURRENT_LOCATION hypothesis, never a second: {n}"
  trivial

/-! ## `liRPopLocationInfo`, `liRIntroduceLetInGoal`, `liRStmt`'s and `liRExpr`'s location arms, `liRJudgement` -/
example (i1 : location_info) (T : Nat → Nat → IProp GF) (h : ⊢ ‖-‖ T 1 2) : ⊢ ‖-‖ pop_location_info i1 T 1 2 := by
  istart
  run_tac do
    let i1 := mkFVar (← getLocalDeclFromUserName `i1).fvarId
    update_loc_info (← mkAppM ``List.cons #[i1, ← mkAppOptM ``List.nil #[some (mkConst ``RefinedC.Caesium.location_info)]])
    liRPopLocationInfo
    let some (_, icur) ← liCurrentLocation | throwError "a CURRENT_LOCATION expected"
    unless (← instantiateMVars icur).isAppOfArity ``List.cons 3 do throwError "the pop leaves [i1]"
  exact h
example (e : expr) (T : val → RefinedType GF → IProp GF) (h : ⊢ ‖-‖ typed_val_expr e T) :
    ⊢ ‖-‖ typed_val_expr e T := by
  istart
  run_tac do
    liRIntroduceLetInGoal
    let t := (← instantiateMVars (← getMainTarget)).consumeMData
    let some (_, P) := liModal? (t.getArg! 3) | throwError "no modality"
    unless P.consumeMData.appArg!.consumeMData.isFVar do throwError "the continuation should be the let-bound LET_GOAL"
  li_unfold_lets_in_context
  exact h
example (h : ⊢ ‖-‖ (iprop(True) : IProp GF)) : ⊢ ‖-‖ (iprop(True) : IProp GF) := by
  istart
  run_tac do
    for (what, t) in [("liRIntroduceLetInGoal", liRIntroduceLetInGoal), ("liRJudgement", liRJudgement),
        ("liRPopLocationInfo", liRPopLocationInfo)] do
      match ← tryCatch (do t; pure none) (fun e => return some (← e.toMessageData.toString)) with
      | none => throwError "{what} should refuse the goal"
      | some m => unless (m.splitOn "No matching clauses for match.").length > 1 do throwError "{what}: unexpected failure: {m}"
  exact h
example (info : location_info) (s : stmt) (fn : function) (ls : List loc) (R : val → RefinedType GF → IProp GF)
    (h : ⊢ ‖-‖ typed_stmt s fn ls R (Std.ExtTreeMap.ofList [("b", s)] compare)) :
    ⊢ ‖-‖ typed_stmt (LocInfo info (Goto "b")) fn ls R (Std.ExtTreeMap.ofList [("b", s)] compare) := by
  istart
  run_tac do
    liRStep  -- liRStmt: the location set, the `Goto` typed through `type_goto` with the lookup computed
    let some (_, icur) ← liCurrentLocation | throwError "a CURRENT_LOCATION expected"
    unless (← instantiateMVars icur).isAppOfArity ``List.cons 3 do throwError "the location set to [info]"
    unless (← getUnsolvedGoals).length == 1 do throwError "the lookup closed"
  li_unfold_lets_in_context
  exact h
example (info : location_info) (v : val) (T : val → RefinedType GF → IProp GF)
    (h : ⊢ ‖-‖ typed_value v (pop_location_info info T v)) :
    ⊢ ‖-‖ typed_val_expr (LocInfoE info (Val v)) T := by
  istart
  run_tac do
    liRStep  -- liRExpr: the location pushed, the continuation wrapped in `pop_location_info`, `type_val`
    let some (_, icur) ← liCurrentLocation | throwError "a CURRENT_LOCATION expected"
    unless (← instantiateMVars icur).isAppOfArity ``List.cons 3 do throwError "the location pushed"
  li_unfold_lets_in_context
  exact h
example (l : loc) (v : val) (ty : RefinedType GF) (T : IProp GF)
    (h : ⊢ ‖-‖ typed_write false (!{PtrOp} (Val (val_of_loc l))) (IntOp i32) v ty T) :
    ⊢ ‖-‖ typed_write false (!{PtrOp} (Val (val_of_loc l))) (IntOp i32) v ty T := by
  istart
  run_tac do
    -- `type_write`'s `IntoPlaceCtx` hole is the search's: the stub engine finds no instance (the port's are the
    -- hint externs of `typing/programs.v`'s `solve_into_place_ctx`, the engine package's), so the arm fails
    let seen ← IO.mkRef #[]
    match ← tryCatch (do withStubEngine seen liRJudgement; pure none) (fun e => return some (← e.toMessageData.toString)) with
    | none => throwError "liRJudgement should fail without the IntoPlaceCtx search"
    | some m => unless (m.splitOn "No applicable tactic.").length > 1 do throwError "unexpected failure: {m}"
    unless (← seen.get) == #[``IntoPlaceCtx] do throwError "IntoPlaceCtx asked once: {← seen.get}"
  exact h

/-! ## The typing externs, each run as the engine runs it (the tactic on the class goal): `IntoPlaceCtx`
(programs.v:339), `uninit_mono` (bytes.v:248, the guard and the refinement), `subtype_var` (programs.v:1611, the
`is_var` guard); and the hook override routing `liExtensible` to the judgement's class -/
section externs
variable (l : loc) (ty : Nat → RefinedType GF)  -- section variables: the quotations below resolve them
variable (arg_i arg_ar : loc) (loc_40 loc_41 : location_info)  -- the index read's
example : True := by
  run_tac withMainContext do
    let goal ← Tactic.elabTerm (← `(IntoPlaceCtx (GF := GF) (!{PtrOp} (Val (val_of_loc l))) _)) none
    let g ← mkFreshExprSyntheticOpaqueMVar goal
    let s ← saveState
    setGoals [g.mvarId!]
    into_place_ctx_hint
    unless (← getUnsolvedGoals).isEmpty do throwError "the place context should be solved"
    unless !(← instantiateMVars goal).hasExprMVar do throwError "the context `T` should be instantiated"
    s.restore
  trivial
/-- On `ar[i]`'s place
expression — the index read inside the pointer offset — the extern instantiates `T` as upstream's
`rewrite/=/W.to_expr/=; done` does: the continuation `W.to_expr`-free (`typed_val_expr (LocInfoE loc_40 (use{IntOp i32}
(LocInfoE loc_41 arg_i))) …`), where a plain `rfl` would leave `W.to_expr (W.expr.LocInfoE …)` unreduced. -/
example : True := by
  run_tac withMainContext do
    let goal ← Tactic.elabTerm (← `(IntoPlaceCtx (GF := GF)
      (!{PtrOp} (BinOp (PtrOffsetOp (it_layout i32)) (IntOp i32) PtrOp
        (LocInfoE $(mkIdent `loc_40) (use{IntOp i32} (LocInfoE $(mkIdent `loc_41) (Val (val_of_loc $(mkIdent `arg_i)))))) (Val (val_of_loc $(mkIdent `arg_ar))))) _)) none
    let g ← mkFreshExprSyntheticOpaqueMVar goal
    let s ← saveState
    setGoals [g.mvarId!]
    into_place_ctx_hint
    unless (← getUnsolvedGoals).isEmpty do throwError "the place context should be solved"
    let t ← instantiateMVars goal
    unless !t.hasExprMVar do throwError "the context `T` should be instantiated"
    if let some w := t.find? (·.isConstOf ``RefinedC.Iris.W.to_expr) then
      throwError "the continuation should carry no `W.to_expr`: {w} in{indentExpr t}"
    unless (t.find? (·.isAppOf ``typed_val_expr)).isSome do throwError "the continuation should type the index read: {t}"
    s.restore
  trivial
example : True := by
  run_tac withMainContext do
    let run (goalStx : Term) (what : String) : TacticM (Option String × Nat) := do
      let goal ← Tactic.elabTerm goalStx none
      let g ← mkFreshExprSyntheticOpaqueMVar goal
      let s ← saveState
      setGoals [g.mvarId!]
      let r ← tryCatch (do uninit_mono_hint; pure none) (fun e => return some (← e.toMessageData.toString))
      let n := (← getUnsolvedGoals).length
      let heads ← (← getUnsolvedGoals).mapM fun g => do pure (← instantiateMVars (← g.getType)).consumeMData.getAppFn.constName?
      s.restore
      if what == "zeroed" then
        unless heads == [some ``TCDone] do throwError "the TCDone premise should be the one goal left: {heads}"
      return (r, n)
    let (r1, _) ← run (← `(RefinedC.Lithium.Subsume (GF := GF) ((uninit (it_layout i32)).ty_own .Own l) lm_id
      (fun _ : Unit => (uninit (it_layout i32)).ty_own .Own l))) "uninit"
    unless r1.isSome do throwError "the guard should refuse an `uninit` source"
    let (r2, n2) ← run (← `(RefinedC.Lithium.Subsume (GF := GF) ((zeroed (it_layout i32)).ty_own .Own l) lm_id
      (fun _ : Unit => (uninit (it_layout i32)).ty_own .Own l))) "zeroed"
    unless r2.isNone && n2 == 1 do throwError "the refinement should leave the TCDone premise: {r2}"
  trivial
example : True := by
  run_tac withMainContext do
    let goal ← Tactic.elabTerm (← `(RefinedC.Lithium.Subsume (GF := GF) ((ty 1).ty_own .Own l) lm_id
      (fun z : Nat => (ty z).ty_own .Own l))) none
    let g ← mkFreshExprSyntheticOpaqueMVar goal
    let s ← saveState
    setGoals [g.mvarId!]
    subtype_var_hint
    unless (← getUnsolvedGoals).isEmpty do throwError "subtype_var should close the goal: {← getUnsolvedGoals}"
    s.restore
    let goal ← Tactic.elabTerm (← `(RefinedC.Lithium.Subsume (GF := GF) (((1 : Int) @@ int i32).ty_own .Own l) lm_id
      (fun z : Int => (z @@ int i32).ty_own .Own l))) none
    let g ← mkFreshExprSyntheticOpaqueMVar goal
    let s ← saveState
    setGoals [g.mvarId!]
    match ← tryCatch (do subtype_var_hint; pure none) (fun e => return some (← e.toMessageData.toString)) with
    | none => throwError "`is_var` should refuse a constant type function"
    | some m => unless (m.splitOn "is_var").length > 1 do throwError "unexpected failure: {m}"
    s.restore
  trivial
end externs
example (v : val) (T : RefinedType GF → IProp GF) (h : ⊢ ‖-‖ typed_value v T) : ⊢ ‖-‖ typed_value v T := by
  istart
  run_tac do
    -- the override routes `typed_value v T` to `TypedValue v`: the search asked once; with the stub engine on a
    -- variable `v` it finds no instance, so `liExtensible` fails after the search (the engine's territory beyond)
    let seen ← IO.mkRef #[]
    match ← tryCatch (do withStubEngine seen liExtensible; pure none) (fun e => return some (← e.toMessageData.toString)) with
    | none => pure ()
    | some _ => pure ()
    unless (← seen.get) == #[``TypedValue] do throwError "TypedValue asked once: {← seen.get}"
  exact h

/-! ## The typing classes' hint modes: upstream's vectors in the table the engine reads -/
example : True := by
  run_tac do
    let m := liHintModeExt.getState (← getEnv)
    unless m.find? ``SimpleSubsumePlace == some #[#[.plus, .plus, .plus, .bang, .minus]] do throwError "SimpleSubsumePlace's vector"
    unless m.find? ``TypedValue == some #[#[.plus, .plus, .plus]] do throwError "TypedValue's vector"
    unless m.find? ``LearnAlignment == some #[#[.plus, .plus, .plus, .plus, .minus]] do throwError "LearnAlignment's vector"
    unless m.find? ``AllocAlive == some #[#[.plus, .plus, .plus, .plus, .minus]] do throwError "AllocAlive's vector"
    unless m.find? ``TypedPlace == some #[#[.plus, .plus, .plus, .plus, .plus, .plus]] do throwError "TypedPlace's vector"
    -- the `!` on `SimpleSubsumePlace`'s target: a known head with unknown arguments passes, a bare unknown does not
    let ty ← mkFreshExprMVar none
    unless !(← LiHintMode.bang.allows ty) do throwError "a bare unknown target should be refused by `!`"
  trivial

/-! ## The `simpl` counterpart's `match` rule on the typing fixtures: upstream's
`simpl` computes `is_int_ot (IntOp i32) i32` to `i32 = i32` and `ot_layout (IntOp i32)` to `it_layout i32`, and leaves
`is_int_ot ot i32` -/
example : is_int_ot (IntOp i32) i32 := by
  run_tac liSimplTac
  run_tac do
    let t ← instantiateMVars (← getMainTarget)
    unless t.isAppOfArity ``Eq 3 && !(t.find? (·.isConstOf ``is_int_ot)).isSome do
      throwError "`is_int_ot (IntOp i32) i32` should compute to `i32 = i32`:{indentExpr t}"
  rfl
example (ly : layout) (h : ly = it_layout i32) : is_int_ot (UntypedOp ly) i32 := by
  run_tac liSimplTac
  run_tac do
    let t ← instantiateMVars (← getMainTarget)
    unless t.isAppOfArity ``Eq 3 do throwError "`is_int_ot (UntypedOp ly) i32` should compute to `ly = it_layout i32`:{indentExpr t}"
  exact h
example (ot : op_type) (h : is_int_ot ot i32) : is_int_ot ot i32 := by
  run_tac liSimplTac  -- the matcher stuck on `ot`: upstream's `simpl` leaves the application folded
  run_tac do
    let t ← instantiateMVars (← getMainTarget)
    unless t.isAppOfArity ``is_int_ot 2 do throwError "`is_int_ot ot i32` should stay:{indentExpr t}"
  exact h
example : ot_layout (IntOp i32) = it_layout i32 := by
  run_tac liSimplTac
  run_tac do
    let t ← instantiateMVars (← getMainTarget)
    if (t.find? (·.isConstOf ``ot_layout)).isSome then throwError "`ot_layout (IntOp i32)` should compute:{indentExpr t}"
  rfl

/-! ## The registrations through the `[instance …]` elaborator: the
premises in upstream's order — `Print type_write_own_copy_inst` under the switch gives `(b : TCDone …) (b0 : Copyable ty)`,
the `where` premises reversed by `generate_i2p_instance` — and the statement evaluated (`i2p_P` the `∗`/`-∗` form, no
`li.*` combinator left) -/
example : True := by
  run_tac do
    let ci ← getConstInfo ``type_write_own_copy_inst
    let heads ← forallTelescope ci.type fun xs _ => xs.filterMapM fun x => do
      let d ← x.fvarId!.getDecl
      if d.binderInfo.isInstImplicit then return (← instantiateMVars d.type).getAppFn.constName? else return none
    unless heads == #[``TypeG, ``TCDone, ``Copyable] do throwError "the premises should be TCDone then Copyable: {heads}"
    -- the evaluated statement: the conclusion's class and, under the binders, no `li.*` combinator in the proof's `i2p_P`
    let body ← forallTelescope ci.type fun xs concl => do
      unless concl.isAppOf ``TypedWriteEnd do throwError "the conclusion should be `TypedWriteEnd …`: {concl}"
      let v ← instantiateMVars (← whnfR (mkAppN (← mkConstWithFreshMVarLevels ``type_write_own_copy_inst) xs))
      return v
    if (body.find? fun e => e.isConstOf ``li.exhale || e.isConstOf ``li.bind0).isSome then
      throwError "the registration's statement should be evaluated, no `li.*` left:{indentExpr body}"
  trivial

/-! ## The return frame's shape: upstream's `simpl` computes
`fold_right … (R VOID void) (zip [arg_out] ([("out", void*)] ++ []).*2)` to `(own arg_out ∶ uninit<void*>) ∗ R VOID void` -/
example (arg_out : loc) (R : val → RefinedType GF → IProp GF) :
    (List.foldr (fun (p : loc × layout) (acc : IProp GF) => iprop((uninit p.snd).ty_own .Own p.fst ∗ acc)) (R VOID void)
      ([arg_out].zip ([("out", void*)] ++ []).*2)) ⊢ iprop((uninit void*).ty_own .Own arg_out ∗ R VOID void) := by
  run_tac liSimplTac
  run_tac do
    let t ← instantiateMVars (← getMainTarget)
    if (t.find? fun e => e.isConstOf ``List.foldr || e.isConstOf ``List.zip || e.isConstOf ``HAppend.hAppend).isSome then
      throwError "the frame should be computed:{indentExpr t}"
  rfl
example (l : List (loc × layout)) (R : IProp GF) (f : loc × layout → IProp GF → IProp GF) (h : List.foldr f R l ⊢ R) :
    List.foldr f R l ⊢ R := by  -- a variable list: upstream's `simpl` leaves the fold
  run_tac liSimplTac
  run_tac do
    let t ← instantiateMVars (← getMainTarget)
    unless (t.find? (·.isConstOf ``List.foldr)).isSome do throwError "the fold on a variable list should stay:{indentExpr t}"
  exact h

/-! ## The automation's hook overrides (automation.v:18–47, 88–105): each registered as upstream's `::=` -/
/-- `assert_fails_with` of the Lithium tests, restated. -/
elab "assert_fails_with' " msg:str t:tactic : tactic => do
  match ← tryCatch (do evalTactic t; pure none) (fun e => return some (← e.toMessageData.toString)) with
  | none => throwError "assert_fails_with': the tactic succeeded"
  | some s => unless (s.splitOn msg.getString).length > 1 do throwError "assert_fails_with': unexpected failure: {s}"
example (fr : Unit → FnRet GF) : True := by  -- `liUnfoldLetGoal_hook ::= unfold RETURN_MARKER in H` (automation.v:42)
  run_tac do
    let frE := (← getLocalDeclFromUserName `fr).toExpr
    let v ← mkAppM ``RETURN_MARKER #[← mkAppM ``fn_ret_prop #[frE]]
    let (h, g) ← (← (← getMainGoal).define `R (← inferType v) v).intro1P
    replaceMainGoal [g]
    let h' ← liUnfoldLetGoal_hook h
    withMainContext do
      let some val := (← h'.getDecl).value? | throwError "the binding should stay let-bound"
      if (val.find? (·.isConstOf ``RETURN_MARKER)).isSome then throwError "the marker should be unfolded:{indentExpr val}"
      unless val.isAppOf ``fn_ret_prop do throwError "the value should be `fn_ret_prop fr`:{indentExpr val}"
  trivial
example (h : Corpus.initIntSpec (GF := GF) = fun u => Corpus.initIntSpec (GF := GF) u) :
    Corpus.initIntSpec (GF := GF) = fun u => Corpus.initIntSpec (GF := GF) u := by
  -- `solve_protected_eq_hook ::=` (automation.v:25): the left side's head constant unfolded, then `liSimpl`
  run_tac do
    solve_protected_eq_hook
    let t ← instantiateMVars (← getMainTarget)
    let some (_, a, _) := t.eq? | throwError "an equation expected"
    if a.consumeMData.isAppOf ``Corpus.initIntSpec then throwError "`initIntSpec` should be unfolded on the left:{indentExpr t}"
  exact h
example (x : Nat) (h : x = x) : x = x := by  -- no function type into `FnParams`: nothing happens
  run_tac do
    let before ← instantiateMVars (← getMainTarget)
    solve_protected_eq_hook
    unless (← instantiateMVars (← getMainTarget)) == before do throwError "the hook should not touch this goal"
  exact h
example : True := by  -- `liTrace_hook ::= add_case_distinction_info info` (automation.v:47): `HCASE` with no current location
  run_tac do
    liTrace_hook (mkConst ``Unit.unit)
    withMainContext do
      let d ← getLocalDeclFromUserName `HCASE
      let ty ← instantiateMVars d.type
      unless ty.isAppOfArity ``CASE_DISTINCTION_INFO 3 && (ty.getArg! 2).consumeMData.isAppOfArity ``List.nil 1 do
        throwError "HCASE : CASE_DISTINCTION_INFO () [] expected, got {ty}"
  trivial
example : True := by run_tac can_solve_hook  -- `can_solve_hook ::= solve_goal` (automation.v:45)
example : ((2 : Nat) + 0 = 2) = (2 = 2) := by run_tac normalize_hook  -- `normalize_hook ::= normalize_autorewrite` (:18)
example (v1 v2 : val) (P1 P2 : IProp GF) (o : bin_op) (ot1 ot2 : op_type) (T : val → RefinedType GF → IProp GF)
    (h : typed_bin_op v1 P1 v2 P2 o ot1 ot2 T ⊢ True) : typed_bin_op v1 P1 v2 P2 o ot1 ot2 T ⊢ True := by
  -- `liToSyntax_hook ::=` (automation.v:88): the judgement wrapped in its `li.bindN`
  run_tac do
    liToSyntax_hook
    let t ← instantiateMVars (← getMainTarget)
    unless (t.find? fun e => e.isAppOf ``li.bind2 && (e.getAppArgs.any fun a => a.isAppOf ``typed_bin_op)).isSome do
      throwError "`li.bind2 (typed_bin_op …) T` expected:{indentExpr t}"
  exact h
example (v : val) (T : RefinedType GF → IProp GF) (h : typed_value v T ⊢ True) : typed_value v T ⊢ True := by
  -- upstream's over-applied `typed_value` arm fails there and here
  assert_fails_with' "automation.v:90" (run_tac liToSyntax_hook)
  exact h

/-! ## `Arguments fn_ret_prop _ _ _ /` under the `simpl` counterpart (the shape `fn_ret_prop
(fun x => mk_FR void (p ◁ₗ 1 @@ int i32)) VOID void`): applied to its three arguments (`GF`, the instance, `B`) and more it
unfolds; to two it stays -/
example (fr : Unit → FnRet GF) (v : val) (ty : RefinedType GF) (h : fn_ret_prop fr v ty ⊢ True) : fn_ret_prop fr v ty ⊢ True := by
  run_tac liSimplTac
  run_tac do
    let t ← instantiateMVars (← getMainTarget)
    if (t.find? (·.isConstOf ``fn_ret_prop)).isSome then throwError "`fn_ret_prop fr v ty` should unfold:{indentExpr t}"
  exact h
example (h : @fn_ret_prop GF _ = @fn_ret_prop GF _) : @fn_ret_prop GF _ = @fn_ret_prop GF _ := by
  run_tac do
    let before ← instantiateMVars (← getMainTarget)
    liSimplTac
    unless (← instantiateMVars (← getMainTarget)) == before do throwError "`fn_ret_prop` at two arguments should stay"
  exact h

/-! ## The `Arguments c … /` directive under the `simpl` counterpart: caesium's
`Arguments sizeof _ /` — `sizeof ly` unfolds to `ly.ly_size`; unapplied it stays -/
example (ly : layout) (h : ly.ly_size = ly.ly_size) : sizeof ly = ly.ly_size := by
  run_tac liSimplTac
  run_tac do
    let t ← instantiateMVars (← getMainTarget)
    if (t.find? (·.isConstOf ``sizeof)).isSome then throwError "`sizeof ly` should unfold:{indentExpr t}"
  exact h
example (h : sizeof = sizeof) : sizeof = sizeof := by
  run_tac do
    let before ← instantiateMVars (← getMainTarget)
    liSimplTac
    unless (← instantiateMVars (← getMainTarget)) == before do throwError "`sizeof` applied to nothing should stay"
  exact h


/-! ## `start_function`'s intro patterns: upstream's `([])` and
`([[p xs] ys])` on specifications over a unit and over a nested pair, the generated proofs' shapes (`safe_exit`,
`append`), through the front's grammar and through the body; the tactic runs on a fresh goal of the hypothesis's
type that nothing closes, the test's own goal `True` -/

/-- A specification of `init_int`'s shape over a unit argument (the generated `fn(∀ () : (); …)`). -/
def unitSpec : Unit → FnParams GF := fun (() : Unit) =>
  { fp_atys := [uninit void_ptr], fp_Pa := iprop(True), fp_rtype := Unit,
    fp_fr := fun _ => ⟨uninit void_layout, iprop(True)⟩ }
/-- A specification of `init_int`'s shape over a parameter tuple (the generated `fn(∀ (p, n, m) : loc × Nat × Nat; …)`,
the printer's right-nested tuple, whose generated intro pattern is the frontend's left-nested `[[p n] m]`; the left-nested type
`(loc × Nat) × Nat` is the wrong reading, as the corpus's `getblue`, `rgb` and `xmlCharInRange` show). -/
def nestedSpec : loc × Nat × Nat → FnParams GF := fun ((p, n, m) : loc × Nat × Nat) =>
  { fp_atys := [p @@ frac_ptr .Own (uninit (it_layout i32))], fp_Pa := iprop(⌜n = m⌝), fp_rtype := Unit,
    fp_fr := fun _ => ⟨uninit void_layout, iprop(True)⟩ }

/-- The tactic run on a fresh goal of the given type, the test's own goal untouched. -/
def onGoal (ty : Expr) (k : TacticM Unit) : TacticM Unit := do
  let main ← getMainGoal
  let g ← mkFreshExprSyntheticOpaqueMVar ty
  setGoals [g.mvarId!]
  k
  setGoals [main]

/-- After `start_function`: the named variables (the pattern's and the `=> names`) at their types, no hypothesis of
type `Unit`, the goal the body's wand. -/
def checkStarted (vars : List (Name × Name)) : TacticM Unit := withMainContext do
  if (← getLCtx).any (fun d => !d.isImplementationDetail && d.type.isConstOf ``Unit) then
    throwError "the unit argument should be destructed"
  for (x, ty) in vars do
    let d ← getLocalDeclFromUserName x
    unless (← instantiateMVars d.type).isConstOf ty do throwError "{x} : {ty} expected, got {d.type}"
  let t ← instantiateMVars (← getMainTarget)
  unless t.isAppOfArity ``Entails' 4 && (t.getArg! 3).consumeMData.isAppOfArity ``BIBase.wand 4 do
    throwError "the body's wand expected: {t}"

example (_hty : ⊢ typed_function Generated.quotedInitInt (unitSpec (GF := GF))) : True := by
  run_tac do
    let ty ← withMainContext do pure (← getLocalDeclFromUserName `_hty).type
    onGoal ty do  -- the body, the pattern `⟨⟩`
      start_function "init_int" (← `(rcasesPat| ⟨⟩)) #[`arg_out]
      checkStarted [(`arg_out, ``RefinedC.Caesium.loc)]
    onGoal ty do  -- the front, `([])`
      evalTactic (← `(tactic| start_function "init_int" ([]) => $(mkIdent `arg_out):ident))
      checkStarted [(`arg_out, ``RefinedC.Caesium.loc)]
  trivial

example (_hty : ⊢ typed_function Generated.quotedInitInt (nestedSpec (GF := GF))) : True := by
  run_tac do
    let ty ← withMainContext do pure (← getLocalDeclFromUserName `_hty).type
    onGoal ty do  -- the body, the pattern `⟨p, n, m⟩` (the spine of the generated `[[p n] m]`)
      start_function "init_int"
        (← `(rcasesPat| ⟨$(mkIdent `p):ident, $(mkIdent `n):ident, $(mkIdent `m):ident⟩)) #[`arg_out]
      checkStarted [(`p, ``RefinedC.Caesium.loc), (`n, ``Nat), (`m, ``Nat), (`arg_out, ``RefinedC.Caesium.loc)]
    onGoal ty do  -- the front, `([[p n] m])`
      evalTactic (← `(tactic| start_function "init_int"
        ([[$(mkIdent `p):ident $(mkIdent `n):ident] $(mkIdent `m):ident]) => $(mkIdent `arg_out):ident))
      checkStarted [(`p, ``RefinedC.Caesium.loc), (`n, ``Nat), (`m, ``Nat), (`arg_out, ``RefinedC.Caesium.loc)]
      -- the tuple's `match` computed on the constructor: the precondition `n = m` reaches the wand's premise
      let t ← withMainContext do instantiateMVars (← getMainTarget)
      let some n := (← withMainContext do pure (← getLocalDeclFromUserName `n).toExpr) |>.fvarId? | throwError "n"
      unless (t.find? fun e => e.isFVarOf n).isSome do throwError "the precondition on `n` expected in the goal: {t}"
    onGoal ty do  -- the front, an identifier
      evalTactic (← `(tactic| start_function "init_int" ($(mkIdent `x):ident) => $(mkIdent `arg_out):ident))
      withMainContext do discard <| getLocalDeclFromUserName `x
  trivial


/-! ## The printed `looping_add` as the fixture — its code, locations and
specification verbatim from the frontend's printed `tutorial/t01_basic` -/
namespace Printed
open RefinedC.Typing
  def file_0 : String := "tutorial/t01_basic.c"
  def loc_62 : location_info := LocationInfo file_0 463 4 468 5
  def loc_63 : location_info := LocationInfo file_0 469 4 469 13
  def loc_64 : location_info := LocationInfo file_0 469 11 469 12
  def loc_65 : location_info := LocationInfo file_0 469 11 469 12
  def loc_66 : location_info := LocationInfo file_0 463 17 468 5
  def loc_67 : location_info := LocationInfo file_0 464 8 464 12
  def loc_68 : location_info := LocationInfo file_0 467 8 467 12
  def loc_69 : location_info := LocationInfo file_0 467 8 467 9
  def loc_70 : location_info := LocationInfo file_0 464 8 464 9
  def loc_71 : location_info := LocationInfo file_0 463 10 463 15
  def loc_72 : location_info := LocationInfo file_0 463 10 463 11
  def loc_73 : location_info := LocationInfo file_0 463 10 463 11
  def loc_74 : location_info := LocationInfo file_0 463 14 463 15
  def impl_looping_add : function := {
    f_args := [
      ("a", it_layout i32),
      ("b", it_layout i32)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_62 ;
        Goto "#1"
      ]> (
      <[ "#1" :=
        locinfo: loc_71 ;
        if{IntOp i32, none}: LocInfoE loc_71 ((LocInfoE loc_72 (use{IntOp i32} (LocInfoE loc_73 ("a")))) >{IntOp i32, IntOp i32, i32} (LocInfoE loc_74 (i2v 0 i32)))
        then
        locinfo: loc_67 ;
          Goto "#2"
        else
        locinfo: loc_63 ;
          Goto "#3"
      ]> (
      <[ "#2" :=
        locinfo: loc_67 ;
        LocInfoE loc_70 ("b") <-{ IntOp i32 }
          LocInfoE loc_67 ((LocInfoE loc_67 (use{IntOp i32} (LocInfoE loc_70 ("b")))) +{IntOp i32, IntOp i32} (LocInfoE loc_67 (i2v 1 i32))) ;
        locinfo: loc_68 ;
        LocInfoE loc_69 ("a") <-{ IntOp i32 }
          LocInfoE loc_68 ((LocInfoE loc_68 (use{IntOp i32} (LocInfoE loc_69 ("a")))) -{IntOp i32, IntOp i32} (LocInfoE loc_68 (i2v 1 i32))) ;
        locinfo: loc_62 ;
        Goto "#1"
      ]> (
      <[ "#3" :=
        locinfo: loc_63 ;
        Return (LocInfoE loc_64 (use{IntOp i32} (LocInfoE loc_65 ("b"))))
      ]> ∅)))
    )
  }
  def type_of_looping_add : Int × Int → FnParams GF :=
    fn(∀ (va, vb) : Int × Int; (va @@ (int (i32))), (vb @@ (int (i32))); ⌜va + vb ≤ max_int i32⌝ ∗ ⌜0 <= va⌝)
      → ∃ () : Unit, ((va + vb) @@ (int (i32))); True
  def struct_basic : struct_layout := {
    sl_members := [
      (some "a", it_layout i32),
      (some "b", it_layout i32)
    ],
    sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide
  }
end Printed

/-- The layout check of `start_function` on `ty_of_rty (int i32)` arguments (`done`'s `split` reaches the
inductive through `ty_of_rty`'s `∀ x, …`; `int_id`'s shape): a specification of `looping_add`'s shape over a unit
argument with the two `ty_of_rty (int i32)` argument types. -/
def tyOfRtySpec : Unit → FnParams GF := fun (() : Unit) =>
  { fp_atys := [ty_of_rty (int i32), ty_of_rty (int i32)], fp_Pa := iprop(True), fp_rtype := Unit,
    fp_fr := fun _ => ⟨uninit void_layout, iprop(True)⟩ }

example (_hty : ⊢ typed_function Printed.impl_looping_add (tyOfRtySpec (GF := GF))) : True := by
  run_tac do
    let ty ← withMainContext do pure (← getLocalDeclFromUserName `_hty).type
    onGoal ty do
      evalTactic (← `(tactic| start_function "looping_add" ([]) => $(mkIdent `arg_a):ident $(mkIdent `arg_b):ident))
      checkStarted [(`arg_a, ``RefinedC.Caesium.loc), (`arg_b, ``RefinedC.Caesium.loc)]
  trivial

/-- `done` on the goal itself (probed under the switch: Coq's `done` closes it by `split`). -/
example (ly : layout) (h : ly = it_layout i32) : (ty_of_rty (int i32) : RefinedType GF).ty_has_op_type (UntypedOp ly) .MCNone := by
  subst h; done

/-- The `||` message of the layout check: a specification whose argument types do not match. -/
example (_hty : ⊢ typed_function Printed.impl_looping_add (unitSpec (GF := GF))) : True := by
  run_tac do
    let ty ← withMainContext do pure (← getLocalDeclFromUserName `_hty).type
    onGoal ty do
      match ← tryCatch (do evalTactic (← `(tactic| start_function "looping_add" ([]) => $(mkIdent `arg_a):ident)); pure none)
          (fun e => return some (← e.toMessageData.toString)) with
      | none => throwError "the layout check should fail"
      | some m => unless (m.splitOn "argument types don't match layout of arguments").length > 1 do
          throwError "the `fail`'s message expected, got: {m}"
  trivial

/-! `looping_add`'s loop head — after `split_blocks`, the block's statement is a constructor (the lookup
computed, the substitution pushed in: no `Functor.map`, no lookup, no `subst_stmt` left), and a `liRStep` on it
progresses -/
example (_hty : ⊢ typed_function Printed.impl_looping_add (Printed.type_of_looping_add (GF := GF))) : True := by
  run_tac do
    let ty ← withMainContext do pure (← getLocalDeclFromUserName `_hty).type
    onGoal ty do
      let seen ← IO.mkRef #[]
      withStubEngine seen do
        evalTactic (← `(tactic| start_function "looping_add" ([$(mkIdent `va):ident $(mkIdent `vb):ident]) => $(mkIdent `arg_a):ident $(mkIdent `arg_b):ident))
        evalTactic (← `(tactic| prepare_parameters ($(mkIdent `va):ident $(mkIdent `vb):ident)))
        withMainContext do
          let arg_a := mkIdent `arg_a; let arg_b := mkIdent `arg_b; let va := mkIdent `va; let vb := mkIdent `vb
          split_blocks (← Tactic.elabTerm (← `((<["#1" := iprop(∃ acc : Int, $arg_a ◁ₗ (acc @@ (int (i32))) ∗
              $arg_b ◁ₗ (($va + $vb - acc) @@ (int (i32))) ∗ ⌜0 <= acc⌝)]> ∅ : gmap label (IProp GF)))) none)
            (← Tactic.elabTerm (← `(([] : List Prop))) none)
        let [_, gblock] ← getUnsolvedGoals | throwError "two goals expected"
        setGoals [gblock]
        let t ← withMainContext do instantiateMVars (← getMainTarget)
        for (c, what) in [(``Functor.map, "fmap"), (``RefinedC.Caesium.Lookup.lookup, "lookup"), (``GetElem.getElem, "getElem"),
            (``GetElem?.getElem?, "getElem?"), (``RefinedC.Caesium.subst_stmt, "subst_stmt"), (``Std.ExtTreeMap.ofList, "ofList")] do
          if (t.find? (·.isConstOf c)).isSome then throwError "the loop head's goal still has {what}:{indentExpr t}"
        let some ig := parseIrisGoal? t | throwError "a proof-mode goal expected"
        let body := ig.goal.consumeMData
        unless body.isAppOfArity ``BIBase.wand 4 do throwError "the precondition's wand expected: {body}"
        let st := ((body.getArg! 3).consumeMData.getArg! 2).consumeMData
        unless st.isAppOfArity ``RefinedC.Caesium.LocInfo 3 do throwError "the block's statement should be its constructor: {st}"
        -- one step progresses (`liRStmt` on the `if`)
        let before ← liGoalStatement gblock
        liRStep
        if let [g] ← getUnsolvedGoals then
          if (← liGoalStatement g) == before then throwError "liRStep should progress"
  trivial

/-- The cycle shape on a stuck substitution, as upstream has it: on a
`subst_stmt` of a statement that is no constructor, `liRStep` succeeds and leaves the goal as it was (`W.of_stmt`
embeds the statement, `simpl_subst` is a no-op), twice over, and `repeat liRStep` — Coq's `tclREPEAT0 (tclPROGRESS
…)` — stops with the goal open. -/
example (s : stmt) (fn : function) (ls : List loc) (R : val → RefinedType GF → IProp GF) (Q : gmap label stmt)
    (h : ⊢ typed_stmt (subst_stmt [] s) fn ls R Q) : ⊢ typed_stmt (subst_stmt [] s) fn ls R Q := by
  istart
  run_tac do
    liRStep  -- the first step binds the environments (`let_bind_envs`): progress in the context
    let before ← liGoalStatement (← getMainGoal)
    liRStep
    unless (← liGoalStatement (← getMainGoal)) == before do throwError "the second step should leave the goal as it was"
    liRepeat liRStep
    unless (← getUnsolvedGoals).length == 1 do throwError "repeat should stop with the goal open"
    unless (← liGoalStatement (← getMainGoal)) == before do throwError "repeat should leave the goal as it was"
  exact h

/-! The `Unshelve` tail of the generated proofs on `add1`'s shelved side condition — `unshelve_sidecond;
sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook` closes
`SHELVED_SIDECOND (n + 1 ∈ i32)` with `n + 1 ≤ max_int i32`, `min_int i32 ≤ n`, `n ≤ max_int i32` in context (the stub
engine answering `normalize_and_simpl_goal`'s `SimplAndUnsafe` search with `simpl_it_elem_of`) -/
example (n : Int) (h1 : n + 1 ≤ max_int i32) (h2 : min_int i32 ≤ n) (_h3 : n ≤ max_int i32) :
    SHELVED_SIDECOND (n + 1 ∈ i32) := by
  run_tac do
    let seen ← IO.mkRef #[]
    withStubEngine seen (evalTactic (← `(tactic| unshelve_sidecond; sidecond_hook; prepare_sideconditions;
      normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook)))
    unless (← getUnsolvedGoals).isEmpty do throwError "the side condition should be solved"
    unless (← seen.get).contains ``SimplAndImpl do throwError "the SimplAndUnsafe search expected: {← seen.get}"

/-- `prepare_sideconditions` (automation/proof_state.v:99) and `clear_unused_vars` (:86): the hints, the markers and
the unused variables cleared, the location marker and the goal's variables kept. -/
example (n : Int) (_x : Nat) (h : 0 ≤ n) : 0 ≤ n + 1 := by
  run_tac do
    let g ← getMainGoal
    let (_, g) ← (← g.assert `Hhint (← Tactic.elabTerm (← `(IPROP_HINT (BLOCK_PRECOND_HINT.BLOCK_PRECOND "#0")
      (fun _ : Unit => (iprop(True) : IProp GF)))) none) (mkConst ``True.intro)).intro1P
    let (_, g) ← (← g.define `Q (← Tactic.elabTerm (← `(gmap label stmt)) none)
      (← Tactic.elabTerm (← `(CODE_MARKER (∅ : gmap label stmt))) none)).intro1P
    let (_, g) ← (← g.assert `HCURLOC (← Tactic.elabTerm (← `(CURRENT_LOCATION [] true)) none) (mkConst ``Unit.unit)).intro1P
    replaceMainGoal [g]
    prepare_sideconditions
    withMainContext do
      let names := (← getLCtx).foldl (fun acc d => if d.isImplementationDetail then acc else acc.push d.userName) #[]
      unless names.contains `n && names.contains `h && names.contains `HCURLOC do throwError "kept: {names}"
      if names.contains `_x || names.contains `Hhint || names.contains `Q then throwError "cleared: {names}"
  omega

/-- `solve_goal_normalized_prepare_hook` (automation/solvers.v:26): the integer bounds unfolded and computed. -/
example (n : Int) (h : min_int i32 ≤ n) : min_int i32 ≤ n + 1 := by
  run_tac do
    solve_goal_normalized_prepare_hook
    withMainContext do
      let t ← instantiateMVars (← getMainTarget)
      if (t.find? (·.isConstOf ``RefinedC.Caesium.min_int)).isSome then throwError "min_int should be unfolded:{indentExpr t}"
      let h ← getLocalDeclFromUserName `h
      if ((← instantiateMVars h.type).find? (·.isConstOf ``RefinedC.Caesium.min_int)).isSome then throwError "in the hypothesis too"
  omega


/-! ## The kernel witness — the automation's steps on `init_int` to the block's statement (the typed
statement introduced with the code map's substitution pushed in by proof), the goal then closed by the corpus's own
derivation of the body: a `theorem`, so the kernel checks the whole term (a `fmap` rewrite put in place as an unchecked conversion would pass
the elaborator and be refused here) -/
theorem kernel_witness_init_int : ⊢ typed_function Generated.quotedInitInt (Corpus.initIntSpec (GF := GF)) := by
  run_tac do
    let old ← li_search_first_ref.get
    li_search_first_ref.set fun _ ty => Meta.synthInstance? ty
    try
      evalTactic (← `(tactic| start_function "init_int" ($(mkIdent `p):ident) => $(mkIdent `arg_out):ident))
      evalTactic (← `(tactic| prepare_parameters ($(mkIdent `p):ident)))
      split_blocks (← Tactic.elabTerm (← `((∅ : gmap label (IProp GF)))) none) (← Tactic.elabTerm (← `(([] : List Prop))) none)
      liRStep
      liShow
    finally li_search_first_ref.set old
  exact Corpus.typed_init_int_body arg_out p _

/-- The `simpl never` of caesium/tactics.v:699–703: `subst_l` stays under the `simpl`
counterpart, as Coq's `simpl` leaves it. -/
example (v : val) : subst_l [("a", v)] (Var "a") = subst_l [("a", v)] (Var "a") := by
  run_tac liSimplTac
  run_tac do
    let t ← instantiateMVars (← getMainTarget)
    unless (t.find? (·.isConstOf ``RefinedC.Caesium.subst_l)).isSome do throwError "subst_l should stay:{indentExpr t}"
  rfl

/-- `normalize_autorewrite` leaves a `let`: `progress normalize_goal` fails on it as upstream's does. -/
example (Q : Nat → Prop) (h : Q 1) : let x := 1; Q x := by
  assert_fails_with' "progress" (run_tac liProgress normalize_goal)
  exact h

/-- `normalize_and_simpl_impl` on a premise `1 ∈ i32` asks `SimplAndImpl`
(`simpl_it_elem_of` answers under the stub engine) before introducing it — `assert_is_trivial` does not close the
premise through `split` on the host's `Int.le`. -/
example (hq : True) : (1 : Int) ∈ i32 → True := by
  run_tac do
    let seen ← IO.mkRef #[]
    withStubEngine seen (normalize_and_simpl_impl true)
    unless (← seen.get).contains ``SimplAndImpl do throwError "the SimplAndImpl search expected: {← seen.get}"
  all_goals intros; exact hq

/-- `min`'s side condition through the tail. -/
example (a b : Int) (H_4 : ¬ a < b) : SHELVED_SIDECOND (b = min a b) := by
  run_tac do
    let seen ← IO.mkRef #[]
    withStubEngine seen (evalTactic (← `(tactic| unshelve_sidecond; sidecond_hook; prepare_sideconditions;
      normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook)))
    unless (← getUnsolvedGoals).isEmpty do throwError "the side condition should be solved"

/-- The struct write's `TCDone` under `type_write_own` is false at `MCId`
(`is_struct_ot`'s `mt ≠ MCId`, upstream's definition too), so `done` fails here as upstream's does (probed under the
switch: `done: fails`); the write becomes a move on both sides. -/
example : (struct Printed.struct_basic [((1 : Int) @@ int i32 : RefinedType GF), ((0 : Int) @@ int i32)]).ty_has_op_type
    (StructOp Printed.struct_basic [IntOp i32, IntOp i32]) .MCId → True := by
  intro _
  run_tac do
    let g ← mkFreshExprSyntheticOpaqueMVar (← Tactic.elabTerm (← `((struct Printed.struct_basic [((1 : Int) @@ int i32 : RefinedType GF), ((0 : Int) @@ int i32)]).ty_has_op_type (StructOp Printed.struct_basic [IntOp i32, IntOp i32]) .MCId)) none)
    let main ← getMainGoal
    setGoals [g.mvarId!]
    match ← tryCatch (do RefinedC.Lithium.done; pure none) (fun e => return some (← e.toMessageData.toString)) with
    | none => throwError "done should fail on the false op-type goal, as upstream's does"
    | some _ => pure ()
    setGoals [main]
  trivial

/-! ## The substitution counterpart on a `Call`'s arguments and a
`StructInit`'s fields — the printed `init_int_test`, `struct_test` and `call_int_ptrs` (their code and locations
verbatim from the frontend's printed `tutorial/t01_basic`), through `start_function`, `prepare_parameters` and
`split_blocks` as their generated proofs run them: the block's goal carries the plain statement — no `W.to_expr`/
`W.to_stmt` wrapper, none of the mutual blocks' auxiliaries, no `subst_stmt` — with the `AddrOf` of a local, the
initialiser's field list and the function's value substituted, and the steps under the stub engine never meet the
wrapper (no rule types `typed_val_expr (W.to_expr (W.expr.…))`) -/
namespace Printed
  def loc_111 : location_info := LocationInfo file_0 605 2 605 21
  def loc_112 : location_info := LocationInfo file_0 605 2 605 10
  def loc_113 : location_info := LocationInfo file_0 605 2 605 10
  def loc_114 : location_info := LocationInfo file_0 605 11 605 14
  def loc_115 : location_info := LocationInfo file_0 605 12 605 14
  def loc_116 : location_info := LocationInfo file_0 605 16 605 19
  def loc_117 : location_info := LocationInfo file_0 605 17 605 19
  def loc_118 : location_info := LocationInfo file_0 603 19 603 20
  def loc_121 : location_info := LocationInfo file_0 603 11 603 12
  def loc_133 : location_info := LocationInfo file_0 706 2 706 8
  def loc_134 : location_info := LocationInfo file_0 707 2 707 15
  def loc_135 : location_info := LocationInfo file_0 708 2 708 15
  def loc_136 : location_info := LocationInfo file_0 708 2 708 10
  def loc_137 : location_info := LocationInfo file_0 708 2 708 10
  def loc_138 : location_info := LocationInfo file_0 708 11 708 13
  def loc_139 : location_info := LocationInfo file_0 708 12 708 13
  def loc_140 : location_info := LocationInfo file_0 707 2 707 10
  def loc_141 : location_info := LocationInfo file_0 707 2 707 10
  def loc_142 : location_info := LocationInfo file_0 707 11 707 13
  def loc_143 : location_info := LocationInfo file_0 707 12 707 13
  def loc_146 : location_info := LocationInfo file_0 728 4 728 34
  def loc_147 : location_info := LocationInfo file_0 729 4 729 13
  def loc_148 : location_info := LocationInfo file_0 729 4 729 10
  def loc_149 : location_info := LocationInfo file_0 729 4 729 7
  def loc_150 : location_info := LocationInfo file_0 729 4 729 7
  def loc_151 : location_info := LocationInfo file_0 728 4 728 8
  def loc_152 : location_info := LocationInfo file_0 728 5 728 8
  def loc_153 : location_info := LocationInfo file_0 728 5 728 8
  def loc_154 : location_info := LocationInfo file_0 728 11 728 33
  def loc_155 : location_info := LocationInfo file_0 728 11 728 33
  def loc_157 : location_info := LocationInfo file_0 728 31 728 32
  def impl_init_int_test (global_init_int : loc): function := {
    f_args := [
      ("out", void*)
    ],
    f_local_vars := [
      ("i", it_layout i32)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_134 ;
        expr: (LocInfoE loc_134 (Call (LocInfoE loc_141 (global_init_int)) [ LocInfoE loc_142 (&(LocInfoE loc_143 ("i"))) ])) ;
        locinfo: loc_135 ;
        expr: (LocInfoE loc_135 (Call (LocInfoE loc_137 (global_init_int)) [ LocInfoE loc_138 (&(LocInfoE loc_139 ("i"))) ])) ;
        Return (VOID)
      ]> ∅
    )
  }
  def impl_struct_test : function := {
    f_args := [
      ("out", void*)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_146 ;
        LocInfoE loc_152 (!{PtrOp} (LocInfoE loc_153 ("out"))) <-{ StructOp struct_basic ([ IntOp i32 , IntOp i32 ]) }
          StructInit struct_basic [
            ("a", (LocInfoE loc_157 (i2v 1 i32) : expr)) ,
            ("b", (i2v 0 i32 : expr))
          ] ;
        locinfo: loc_147 ;
        LocInfoE loc_148 ((LocInfoE loc_149 (!{PtrOp} (LocInfoE loc_150 ("out")))) at{struct_basic} "a") <-{ IntOp i32 }
          LocInfoE loc_147 ((LocInfoE loc_147 (use{IntOp i32} (LocInfoE loc_148 ((LocInfoE loc_149 (!{PtrOp} (LocInfoE loc_150 ("out")))) at{struct_basic} "a")))) +{IntOp i32, IntOp i32} (LocInfoE loc_147 (i2v 1 i32))) ;
        Return (VOID)
      ]> ∅
    )
  }
  def impl_call_int_ptrs (global_int_ptrs : loc): function := {
    f_args := [
    ],
    f_local_vars := [
      ("p1", it_layout i32),
      ("p2", it_layout i32)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "p1" <-{ IntOp i32 } LocInfoE loc_121 (i2v 0 i32) ;
        "p2" <-{ IntOp i32 } LocInfoE loc_118 (i2v 0 i32) ;
        locinfo: loc_111 ;
        expr: (LocInfoE loc_111 (Call (LocInfoE loc_113 (global_int_ptrs)) [ LocInfoE loc_114 (&(LocInfoE loc_115 ("p1"))) ,
        LocInfoE loc_116 (&(LocInfoE loc_117 ("p2"))) ])) ;
        Return (VOID)
      ]> ∅
    )
  }
end Printed

/-- `struct_test`'s specification shape: `p @ &own (uninit struct_basic)` (the return part is not reached here). -/
def structTestSpec (p : loc) : FnParams GF where
  fp_atys := [p @@ frac_ptr .Own (uninit (layout_of Printed.struct_basic))]
  fp_Pa := iprop(True)
  fp_rtype := Unit
  fp_fr _ := ⟨uninit void_layout, iprop(True)⟩
/-- `call_int_ptrs`'s: no argument (`fn(∀ () : (); True) → ∃ () : (), (void); ⌜True⌝`). -/
def noArgSpec : Unit → FnParams GF := fun (() : Unit) =>
  { fp_atys := [], fp_Pa := iprop(True), fp_rtype := Unit, fp_fr := fun _ => ⟨uninit void_layout, iprop(True)⟩ }

/-- No `W` constant and no `subst_stmt` in any goal's target or context. -/
def checkNoW (at_ : String) : TacticM Unit := do
  let bad := [``W.to_expr, ``W.to_stmt, ``W.to_expr_list, ``W.to_expr_fields, ``W.to_stmt_list, ``RefinedC.Caesium.subst_stmt]
  let check (e : Expr) (what : String) : TacticM Unit := do
    for c in bad do
      if (e.find? (·.isConstOf c)).isSome then throwError "{at_}: {what} still has `{c}`:{indentExpr e}"
  for g in ← getUnsolvedGoals do
    g.withContext do
      check (← instantiateMVars (← g.getType)) "the goal"
      (← getLCtx).forM fun d => do
        unless d.isImplementationDetail do
          check (← instantiateMVars d.type) s!"the hypothesis {d.userName}"
          if let some v := d.value? then check (← instantiateMVars v) s!"the let-binding {d.userName}"

/-- The substituted code — the let-bound code map under `CODE_MARKER` and the `typed_stmt` statement of each goal —
mentions the constant `c` and no `Var` (every variable substituted; the `fn` argument keeps the source's `Var`s). -/
def checkBlockStmt (at_ : String) (c : Name) : TacticM Unit := do
  let mut found := false
  for g in ← getUnsolvedGoals do
    found := found || (← g.withContext do
      let mut found := false
      let mut code : List Expr := []
      let t ← instantiateMVars (← g.getType)
      if let some app := t.find? (·.isAppOfArity ``typed_stmt 7) then code := app.getArg! 2 :: code
      for d in (← getLCtx).decls.toList.filterMap id do
        if let some v := d.value? then
          let v ← instantiateMVars v
          if v.isAppOf ``CODE_MARKER then code := v.appArg! :: code
      for e in code do
        if (e.find? (·.isConstOf ``RefinedC.Caesium.expr.Var)).isSome then throwError "{at_}: a `Var` left in the substituted code:{indentExpr e}"
        if (e.find? (·.isConstOf c)).isSome then found := true
      pure found)
  unless found do throwError "{at_}: no substituted code mentions `{c}`"

/-- `liRStep` on every goal until a step fails (the stub engine's limit: a search it cannot answer, an enumeration it
does not carry), at most `n` steps per goal; the goals left are the stop's. -/
def stepsUntilStop (n : Nat) : TacticM Unit := do
  let gs ← getUnsolvedGoals
  let mut acc : List MVarId := []
  for g in gs do
    setGoals [g]
    for _ in [0:n] do
      if (← getUnsolvedGoals).isEmpty then break
      match ← tryCatch (do liRStep; pure true) (fun _ => pure false) with
      | true => pure ()
      | false => break
    acc := acc ++ (← getUnsolvedGoals)
  setGoals acc

example (global_init_int : loc)
    (_hty : ⊢ typed_function (Printed.impl_init_int_test global_init_int) (Corpus.initIntSpec (GF := GF))) : True := by
  run_tac do
    let ty ← withMainContext do pure (← getLocalDeclFromUserName `_hty).type
    onGoal ty do
      let seen ← IO.mkRef #[]
      withStubEngine seen do
        evalTactic (← `(tactic| start_function "init_int_test" ($(mkIdent `p):ident) => $(mkIdent `arg_out):ident $(mkIdent `local_i):ident))
        evalTactic (← `(tactic| prepare_parameters ($(mkIdent `p):ident)))
        withMainContext do
          split_blocks (← Tactic.elabTerm (← `((∅ : gmap label (IProp GF)))) none) (← Tactic.elabTerm (← `(([] : List Prop))) none)
        checkNoW "init_int_test after split_blocks"
        checkBlockStmt "init_int_test" ``RefinedC.Caesium.AddrOf  -- the call's argument `&i`, `i` the local's location
        stepsUntilStop 200
        checkNoW "init_int_test after the steps"
  trivial

example (_hty : ⊢ typed_function Printed.impl_struct_test (structTestSpec (GF := GF))) : True := by
  run_tac do
    let ty ← withMainContext do pure (← getLocalDeclFromUserName `_hty).type
    onGoal ty do
      let seen ← IO.mkRef #[]
      withStubEngine seen do
        evalTactic (← `(tactic| start_function "struct_test" ($(mkIdent `p):ident) => $(mkIdent `arg_out):ident))
        evalTactic (← `(tactic| prepare_parameters ($(mkIdent `p):ident)))
        withMainContext do
          split_blocks (← Tactic.elabTerm (← `((∅ : gmap label (IProp GF)))) none) (← Tactic.elabTerm (← `(([] : List Prop))) none)
        checkNoW "struct_test after split_blocks"
        checkBlockStmt "struct_test" ``RefinedC.Caesium.StructInit  -- the initialiser's field list
        stepsUntilStop 200
        checkNoW "struct_test after the steps"
  trivial

example (global_int_ptrs : loc)
    (_hty : ⊢ typed_function (Printed.impl_call_int_ptrs global_int_ptrs) (noArgSpec (GF := GF))) : True := by
  run_tac do
    let ty ← withMainContext do pure (← getLocalDeclFromUserName `_hty).type
    onGoal ty do
      let seen ← IO.mkRef #[]
      withStubEngine seen do
        evalTactic (← `(tactic| start_function "call_int_ptrs" ([]) => $(mkIdent `local_p1):ident $(mkIdent `local_p2):ident))
        withMainContext do
          split_blocks (← Tactic.elabTerm (← `((∅ : gmap label (IProp GF)))) none) (← Tactic.elabTerm (← `(([] : List Prop))) none)
        checkNoW "call_int_ptrs after split_blocks"
        checkBlockStmt "call_int_ptrs" ``RefinedC.Caesium.expr.Call  -- the call of the function's value with `&p1`, `&p2`
        stepsUntilStop 200
        checkNoW "call_int_ptrs after the steps"
  trivial

/-! ## `looping_add`'s `Goto "#2"` out of the loop head's `then` branch — the goal
reconstructed from the printed fixture: the block "#1" goal of `split_blocks` with its statement replaced by
`LocInfo loc_67 (Goto "#2")` (the `if`'s `then` branch, as the case distinction leaves it), the invariant's parts
introduced by the steps, the `if`'s `HCURLOC : CURRENT_LOCATION [loc_71] true` and a `v : val` in context as the
engine's goal has them. `liRStmt`'s `Goto` chain on it: `type_goto_precond` finds no `typed_block … "#2"`, no
`BLOCK_PRECOND "#2"` hint, so `type_goto` with the lookup computed through the let-bound `CODE_MARKER` map — into block
"#2", whose first statement's `typed_read` on `arg_b` is reached, as upstream's search continues -/
example (_hty : ⊢ typed_function Printed.impl_looping_add (Printed.type_of_looping_add (GF := GF))) : True := by
  run_tac do
    let ty ← withMainContext do pure (← getLocalDeclFromUserName `_hty).type
    onGoal ty do
      let seen ← IO.mkRef #[]
      withStubEngine seen do
        evalTactic (← `(tactic| start_function "looping_add" ([$(mkIdent `va):ident $(mkIdent `vb):ident]) => $(mkIdent `arg_a):ident $(mkIdent `arg_b):ident))
        evalTactic (← `(tactic| prepare_parameters ($(mkIdent `va):ident $(mkIdent `vb):ident)))
        withMainContext do
          let arg_a := mkIdent `arg_a; let arg_b := mkIdent `arg_b; let va := mkIdent `va; let vb := mkIdent `vb
          split_blocks (← Tactic.elabTerm (← `((<["#1" := iprop(∃ acc : Int, $arg_a ◁ₗ (acc @@ (int (i32))) ∗
              $arg_b ◁ₗ (($va + $vb - acc) @@ (int (i32))) ∗ ⌜0 <= acc⌝)]> ∅ : gmap label (IProp GF)))) none)
            (← Tactic.elabTerm (← `(([] : List Prop))) none)
        let [_, gblock] ← getUnsolvedGoals | throwError "two goals expected"
        setGoals [gblock]
        let stmtOf (t : Expr) : Option Expr := (t.find? (·.isAppOfArity ``typed_stmt 7)).map (·.getArg! 2)
        -- the block's statement replaced by the `then` branch's `Goto`
        withMainContext do
          let t ← instantiateMVars (← getMainTarget)
          let goto ← Tactic.elabTerm (← `((LocInfo Printed.loc_67 (Goto "#2") : stmt))) none
          let t' := t.replace fun e => if e.isAppOfArity ``typed_stmt 7 then some (mkAppN e.getAppFn (e.getAppArgs.set! 2 goto)) else none
          setGoals [(← mkFreshExprSyntheticOpaqueMVar t').mvarId!]
        -- the invariant's wand and its parts introduced (`LET_GOAL` posed and unfolded), to the `typed_stmt` itself
        for _ in [0:8] do liRStep
        withMainContext do
          let some s := stmtOf (← instantiateMVars (← getMainTarget)) | throwError "the Goto goal expected after eight steps"
          unless s.isAppOfArity ``RefinedC.Caesium.LocInfo 3 && (s.getArg! 2).consumeMData.isAppOfArity ``RefinedC.Caesium.stmt.Goto 1 do
            throwError "the statement should be the Goto: {s}"
          let g ← getMainGoal
          let (_, g) ← (← g.assert `HCURLOC (← Tactic.elabTerm (← `(CURRENT_LOCATION [Printed.loc_71] true)) none) (mkConst ``Unit.unit)).intro1P
          let (_, g) ← (← g.assert `v (mkConst ``RefinedC.Caesium.val) (← Tactic.elabTerm (← `(([] : val))) none)).intro1P
          setGoals [g]
        -- the Goto step: into block "#2" (its first statement, the increment of `b`)
        liRStep
        withMainContext do
          let some s := stmtOf (← instantiateMVars (← getMainTarget)) | throwError "block #2's statement expected after the Goto"
          unless s.isAppOfArity ``RefinedC.Caesium.LocInfo 3 && (s.getArg! 2).consumeMData.isAppOfArity ``RefinedC.Caesium.stmt.Assign 5 do
            throwError "block #2's first statement (the assignment) expected: {s}"
          let some (_, icur) ← liCurrentLocation | throwError "the location marker expected"
          unless (← instantiateMVars icur).consumeMData.isAppOfArity ``List.cons 3 &&
              ((← instantiateMVars icur).consumeMData.getArg! 1).consumeMData.isConstOf ``Printed.loc_67 do
            throwError "the location should be the Goto's: {icur}"
        -- three steps more: the assignment, the expression, the read of `arg_b` (upstream's `typed_read … arg_b`)
        for _ in [0:3] do liRStep
        withMainContext do
          let t ← instantiateMVars (← getMainTarget)
          unless (t.find? (·.isAppOf ``typed_read)).isSome do throwError "block #2's `typed_read` expected: {t}"
  trivial

/-! `normalize_and_simpl_impl` drops a trivial strict premise as upstream's does — `assert_is_trivial`
through `split` on Coq's `(1 ?= 2) = Lt` — with no `SimplAndImpl` search (the `1 ∈ i32` premise above keeps it) -/
example (hq : True) : (1 : Int) < 2 → True := by
  run_tac do
    let seen ← IO.mkRef #[]
    withStubEngine seen (normalize_and_simpl_impl true)
    if (← seen.get).contains ``SimplAndImpl then
      throwError "the strict premise should be dropped as trivial, no SimplAndImpl search: {← seen.get}"
  all_goals intros; exact hq
/-! `unfold W.to_stmt` on `W.to_stmt x`, `x` a variable, stops with a noisy failure rather than running without
bound — through the port's front `liUnfoldExpr`, the stop a class-2 refusal (`liUnsupportedTag`) -/
example (x : W.stmt) : x = x := by
  run_tac do
    let e := mkApp (mkConst ``W.to_stmt) (← getFVarFromUserName `x)
    match ← tryCatch (do discard <| liUnfoldExpr #[``W.to_stmt] e; pure none) (fun e => pure (some e)) with
    | some e =>
      unless liIsUnsupported e do throwError "unexpected failure: {e.toMessageData}"
    | none => throwError "`unfold W.to_stmt` should fail on a variable argument"
  rfl

/-! ## `unfold CODE_MARKER in *` over hypotheses whose
types carry an assigned metavariable — the comparison on the instantiated type, the context re-read after each
change (`liChangeHypsWhere`). A fold that compares the unfolded type with the uninstantiated one and iterates
the context captured beforehand goes wrong in `looping_add`: the `acc : Int` and `H_7 : acc > 0` left by the case
distinction count as changed, the first change re-creates the hypotheses after it, and the second is handed a stale
free variable (`unknown free variable`). A hand-made goal has no such hypothesis, so the shape is built here: after the
let-bound marked code map, `acc` whose declared type is a metavariable assigned to `Int` afterwards, `H_7 : acc > 0`
depending on it (the dependent the first change re-creates), and another hypothesis over an assigned metavariable -/
example (s : stmt) : True := by
  run_tac do
    let sIdent := mkIdent `s
    let g ← getMainGoal
    let (q, g) ← (← g.define `Q (← Tactic.elabTerm (← `(gmap label stmt)) none)
      (← Tactic.elabTerm (← `(CODE_MARKER (Std.ExtTreeMap.insert (∅ : gmap label stmt) "#0" $sIdent))) none)).intro1P  -- the insert spelling the code maps carry
    -- `acc : ?α` with `?α` assigned to `Int` afterwards (its declared type carries the assigned metavariable, as
    -- `looping_add`'s `acc` does), `H_7 : acc > 0` depending on it, `H_8` another such hypothesis
    let α ← mkFreshExprMVar (mkSort Level.one)
    let v ← mkFreshExprMVar α
    let (acc, g) ← (← g.assert `acc α v).intro1P
    α.mvarId!.assign (mkConst ``Int)
    v.mvarId!.assign (toExpr (1 : Int))
    let h7ty ← g.withContext do Tactic.elabTerm (← `(($(← Term.exprToSyntax (mkFVar acc)) : Int) > 0)) none
    let (_, g) ← (← g.assert `H_7 h7ty (← g.withContext do mkFreshExprSyntheticOpaqueMVar h7ty)).intro1P
    let m ← mkFreshExprMVar (mkConst ``Int)
    let h8ty ← g.withContext do Tactic.elabTerm (← `(($(← Term.exprToSyntax m) : Int) = $(← Term.exprToSyntax m))) none
    let (_, g) ← (← g.assert `H_8 h8ty (← g.withContext do mkFreshExprSyntheticOpaqueMVar h8ty)).intro1P
    m.mvarId!.assign (toExpr (1 : Int))
    let res ← g.withContext do mkFreshExprMVar (mkConst ``RefinedC.Caesium.stmt)
    let target ← g.withContext do
      let qStx ← Term.exprToSyntax (mkFVar q)
      let resStx ← Term.exprToSyntax res
      Tactic.elabTerm (← `(($qStx : gmap label stmt) !! "#0" = some $resStx)) none
    let g' ← g.withContext do mkFreshExprSyntheticOpaqueMVar target
    setGoals [g'.mvarId!]
    unfold_code_marker_and_compute_map_lookup
    unless (← getUnsolvedGoals).isEmpty do throwError "the lookup should be computed"
    unless (← instantiateMVars res).isFVar do throwError "the statement should be the block's: {← instantiateMVars res}"
    setGoals [g]
  trivial

/-! ## The generated intro pattern's left spine is the parameter list (`liSimpleIntropattern`): Coq's
left-nested `[[r g] b]` on the printer's right-nested `Nat × Nat × Nat` is `⟨r, g, b⟩` — `⟨⟨r, g⟩, b⟩` would case the first
`Nat` into two goals (`getblue`, `rgb`, `xmlCharInRange`); a right-nested pair pattern stays nested; `[]` is `⟨⟩` -/
/-- `intro x; rcases x with <the pattern translated>`, then the names in context, one goal. -/
elab "intro_pattern_probe " p:li_simple_intropattern " => " "(" names:ident* ")" : tactic => do
  let pat ← liSimpleIntropattern p
  evalTactic (← `(tactic| intro x))
  evalTactic (← `(tactic| rcases x with $pat))
  unless (← getUnsolvedGoals).length == 1 do throwError "one goal expected, {(← getUnsolvedGoals).length} found"
  withMainContext do
    for n in names do discard <| getLocalDeclFromUserName n.getId
example : ∀ _ : Nat × Nat × Nat, True := by
  intro_pattern_probe [[r g] b] => (r g b)
  run_tac withMainContext do
    unless (← inferType (← getLocalDeclFromUserName `b).toExpr).isConstOf ``Nat do throwError "b : Nat"
  trivial
example : ∀ _ : Int × loc × (List (Int × Int)) × (List (Int × Int)), True := by
  intro_pattern_probe [[[c g] srs] lrs] => (c g srs lrs)
  trivial
example : ∀ _ : loc × (Nat × Nat × Nat) × Nat, True := by
  intro_pattern_probe [[p c] b] => (p c b)
  run_tac withMainContext do
    unless (← inferType (← getLocalDeclFromUserName `c).toExpr).isAppOf ``Prod do throwError "c the triple, not spread"
    unless (← inferType (← getLocalDeclFromUserName `p).toExpr).isConstOf ``RefinedC.Caesium.loc do throwError "p : loc"
  trivial
example : ∀ _ : Nat × (Nat × Nat), True := by
  intro_pattern_probe [a [b c]] => (a b c)
  trivial
example : ∀ _ : Unit, True := by
  intro_pattern_probe [] => ()
  trivial

/-! ## The manual proof's `iMod alloc_lock_token as (γ) "?"` (`spinlock_proof.v:12`) on the block
goal `split_blocks` leaves — `typed_stmt …`, a wand into the statement weakest precondition — through the ported
`elim_modal_bupd_typed_stmt` (upstream's registration, programs.v:1068, over `elim_modal_bupd_wps`, lifting.v:1030):
the update eliminated, the lock id and its token in the context; the proof need not close, the step must. -/
example (_hty : ⊢ typed_function Generated.quotedInitInt (unitSpec (GF := GF))) [LockG GF] : True := by
  run_tac do
    let ty ← withMainContext do pure (← getLocalDeclFromUserName `_hty).type
    onGoal ty do
      evalTactic (← `(tactic| start_function "init_int" ([]) => $(mkIdent `arg_out):ident))
      let seen ← IO.mkRef #[]
      withStubEngine seen (withMainContext do
        split_blocks (← Tactic.elabTerm (← `((∅ : gmap label (IProp GF)))) none)
          (← Tactic.elabTerm (← `(([] : List Prop))) none))
      unless (← getUnsolvedGoals).length == 1 do throwError "split_blocks should leave the one block goal"
      -- upstream's step: `iMod alloc_lock_token as (γ) "?"`
      evalTactic (← `(tactic| imod alloc_lock_token with ⟨%γ, Htok⟩))
      withMainContext do
        -- the lock id in the context (its name hygienic here: found by its type)
        -- the lock id `γ` in the context (its name hygienic here: found by the name's base), of the type the lemma
        -- states (`lock_id`, an abbreviation of `GName`)
        let some d := (← getLCtx).decls.toList.findSome? (fun d? => d?.bind fun d =>
            if !d.isImplementationDetail && d.userName.eraseMacroScopes == `γ then some d else none)
          | throwError "the lock id `γ` expected in the context after the elimination"
        let dty := (← instantiateMVars d.type).consumeMData
        unless dty.isConstOf ``lock_id || dty.isConstOf ``GName do throwError "γ : lock_id expected, got {dty}"
        let t ← instantiateMVars (← getMainTarget)
        unless t.isAppOfArity ``Entails' 4 do throwError "the block goal stays a proof-mode goal: {t}"
        -- the token in the proof-mode context: the goal's hypotheses term mentions `lock_token` (the conclusion does not)
        unless ((t.getArg! 2).find? fun e => e.isConstOf ``lock_token).isSome do
          throwError "the token hypothesis `lock_token γ []` expected in the context: {t}"
  trivial

/-! ## `solve_type_proper` through `f_equiv'`'s `Proper` arm — upstream's `simple apply (_ :
Proper (…) f)` finds the registered monotonicity instance; here the theorem registered for the head (`@[li_proper f]`),
applied. The witness, `tutorial/t04_alloc.c`'s `alloc_entry_t_rec` (`optionalO` over a `padded` constrained struct
with the recursive `_self`), is not in this module; the shapes below are its constructors' arms: `optionalO_type`,
`padded`, `struct` with the pointwise hypothesis, their composition. -/
section o41e
/-- The shapes as the printer writes a typedef: a constant over `self` (`solve_proper_unfold` opens it). -/
def t39_optionalO : (Nat → RefinedType GF) → Option Nat → RefinedType GF := fun self b => optionalO_type self null b
def t39_padded (lyty ly : layout) : (Nat → RefinedType GF) → Nat → RefinedType GF := fun self n => padded (self n) lyty ly
def t39_struct (sl : struct_layout) : (Nat → RefinedType GF) → Nat → RefinedType GF :=
  fun self n => struct sl [(0 : Int) @@ int size_t, self n]
def t39_alloc (sl : struct_layout) (lyty ly : layout) : (Nat → RefinedType GF) → Nat → RefinedType GF :=
  fun self n => optionalO_type (fun m => padded (struct sl [(0 : Int) @@ int size_t, self m]) lyty ly) null (some n)
@[li_instance] instance : TypeMono (GF := GF) t39_optionalO := by solve_type_proper
@[li_instance] instance (lyty ly : layout) : TypeMono (GF := GF) (t39_padded lyty ly) := by solve_type_proper
@[li_instance] instance (sl : struct_layout) : TypeMono (GF := GF) (t39_struct sl) := by solve_type_proper
@[li_instance] instance (sl : struct_layout) (lyty ly : layout) : TypeMono (GF := GF) (t39_alloc sl lyty ly) := by solve_type_proper
/-- A constant head with no `Proper` instance carried (`unregistered_type`, `opaque` so that `solve_proper_unfold` has
nothing to unfold): the `Proper` arm refuses — unsupported capability, class 2 (upstream's
resolution may hold an instance the table lacks, so an absence is not its ordinary failure; read as one it would
let `solve_proper_core`'s `first` take the no-unfold branch upstream never takes). -/
opaque unregistered_type (ty : RefinedType GF) : RefinedType GF
def t39_unregistered : (Nat → RefinedType GF) → Nat → RefinedType GF := fun self n => unregistered_type (self n)
example : True := by
  run_tac do
    let main ← getMainGoal
    let g ← mkFreshExprSyntheticOpaqueMVar (← Tactic.elabTerm (← `(TypeMono (GF := GF) t39_unregistered)) none)
    setGoals [g.mvarId!]
    match ← tryCatch (do solve_type_proper; pure (none : Option Exception)) (fun e => pure (some e)) with
    | some e => unless liIsUnsupported e do throwError "a constant head with no `Proper` instance carried refuses (class 2), got {e.toMessageData}"
    | none => throwError "an unregistered head cannot close"
    setGoals [main]
  trivial
/-- A typedef through `constrained` — upstream's notation for
`own_constrained (persistent_own_constraint P) ty` (`constrained.v:141`), the port's `abbrev` — whose `Proper`
instance `own_constrained_rty_le` the table carries under `own_constrained`: `f_equiv'` reads the head through the
notation-abbrev (`liNotationExpansion`), as Coq's `match goal` sees the expansion, where the bare head
`constrained` is unregistered (the witness `tutorial/t04_alloc.c`'s `alloc_entry_t_rec`, its `generated_spec.lean:37`, and
`t05_main.c`'s spec behind it). The second shape is the witness's constructor arm with the constraint in place. -/
def t40_constrained : (Nat → RefinedType GF) → Nat → RefinedType GF := fun self n => constrained (self n) iprop(⌜n = n⌝)
def t40_alloc (sl : struct_layout) (lyty ly : layout) : (Nat → RefinedType GF) → Nat → RefinedType GF :=
  fun self n => optionalO_type (fun m => constrained (padded (struct sl [(0 : Int) @@ int size_t, self m]) lyty ly) iprop(⌜8 ∣ m⌝)) null (some n)
@[li_instance] instance : TypeMono (GF := GF) t40_constrained := by solve_type_proper
@[li_instance] instance (sl : struct_layout) (lyty ly : layout) : TypeMono (GF := GF) (t40_alloc sl lyty ly) := by solve_type_proper
/-- `liNotationExpansion` reads the dictionary's thirteen notation-abbrev
rows and nothing else — `constrained` expands to upstream's `own_constrained`; the counterpart abbrevs of upstream
definitions (`RefinedC.Caesium.sum_list`, `take`, `Forall`), which Coq's `match goal` sees by name, stay as they are. -/
example : True := by
  run_tac do
    let check (stx : Term) (expands : Bool) (head : Name) : TacticM Unit := withMainContext do
      let e ← Tactic.elabTerm stx none
      let e' ← liNotationExpansion e
      let ok := if expands then e'.getAppFn.constName? == some head else e' == e
      unless ok do throwError "liNotationExpansion: {e} ↦ {e'}, expected {if expands then m!"the head {head}" else m!"the term unchanged"}"
    check (← `(constrained (GF := GF) ((0 : Int) @@ int size_t) iprop(True))) true ``RefinedC.Typing.own_constrained
    check (← `(RefinedC.Caesium.sum_list [1, 2])) false .anonymous
    check (← `(RefinedC.Caesium.take 1 ([] : List Nat))) false .anonymous
    check (← `(RefinedC.Caesium.Forall (fun n : Nat => n = n) [])) false .anonymous
  trivial
end o41e

/-! ## `typing/automation/loc_eq.v` — upstream's `Section test` (lines 80–123, twelve `Goal … solve_loc_eq.
Qed.` fixtures) at the port's spellings (`+ₗ` for `+ₗ`, `≪` for `≪`, the `nat` casts explicit; the section's
`Context (PAGE_SIZE : Z := 4096)`, a let-bound context entry, as a variable with its equation in the context), and the
two `FindHypEqual FICLocSemantic` externs on a shifted location -/
section loc_eq_tests
variable (l : loc) (id : prov) (a : addr) (n n1 n2 n3 : Int) (i j : Nat)
example : l = l := by solve_loc_eq
example : ((id, a) : loc) = (id, a) := by solve_loc_eq
example : ((l.1, l.2) : loc) = l := by solve_loc_eq
example : ((l.1, l.2 + n) : loc) = l +ₗ n := by solve_loc_eq
example : (l +ₗ n1 +ₗ n2) = (l +ₗ (n1 + n2)) := by solve_loc_eq
example : (l +ₗ ((0 : Nat) : Int) * n) = l := by solve_loc_eq
example : ((id, a + n1 + n2) : loc) = (id, a + (n1 + n2)) := by solve_loc_eq
example : (l +ₗ (n + ((i + j : Nat) : Int))) = (l +ₗ (n + i + j)) := by solve_loc_eq
example (PAGE_SIZE : Int) (_hP : PAGE_SIZE = 4096) : (l +ₗ (n * PAGE_SIZE + (i : Int) ≪ 12)) = (l +ₗ (n + i) * PAGE_SIZE) := by solve_loc_eq
example : (l +ₗ (n1 + ((0 : Nat) : Int)) * n2) = (l +ₗ (n1 * n2)) := by solve_loc_eq
/-- Upstream's eleventh fixture, `(l +ₗ (n1 + (i + j)%nat) * n2) = (l +ₗ (n1 + i + j) * n2)`: a product of a sum on
each side, which Coq's `lia` proves after micromega's polynomial normalisation (both sides the one polynomial
`n1·n2 + i·n2 + j·n2` before the linear reasoning). Up to Lean 4.32.2 the counterpart — core's `lia` then `omega` —
read the two products as different nonlinear atoms and failed. Since Lean 4.35.0 core's `lia` (`grind only [lia]`)
closes the prepared goal and the bare `Int` core alike, so the port's `solve_loc_eq` closes the fixture as upstream's
does; the shape is asserted to close. -/
example : (l +ₗ (n1 + ((i + j : Nat) : Int)) * n2) = (l +ₗ (n1 + i + j) * n2) := by solve_loc_eq
example : l = ((l.1, l.2 * 1) : loc) := by solve_loc_eq
/-- `prepare_loc_eq`'s failures: not an equality; an equality not over locations (the unification's failure, the
upstream's dead third arm never reached). -/
example : True := by
  assert_fails_with' "goal not an equality" prepare_loc_eq
  trivial
example : (1 : Nat) = 1 := by
  assert_fails_with' "do not unify" prepare_loc_eq
  rfl
/-- The two externs' bodies on their goal shapes (`l +ₗ 0` against `l`: `reflexivity` fails, `prepare_loc_eq; lia`
closes the refinement's `l +ₗ 0 = l`). -/
example (ty ty' : RefinedType GF) :
    FindHypEqual (GF := GF) FICLocSemantic ((l +ₗ 0) ◁ₗ ty) (l ◁ₗ{.Shr} ty') ((l +ₗ 0) ◁ₗ{.Shr} ty') := by
  run_tac solve_loc_eq_hint
example :
    FindHypEqual (GF := GF) FICLocSemantic (loc_in_bounds (l +ₗ 0) 4) (loc_in_bounds l 8) (loc_in_bounds (l +ₗ 0) 8) := by
  run_tac loc_in_bounds_solve_loc_eq_hint
end loc_eq_tests

/-! ## The `print_*` tactics (automation/proof_state.v:113–205) as `idtac`-printers over `logInfo` -/
/-- The messages a tactic logs, the log restored (the test prints nothing itself). -/
def messagesOf (k : TacticM Unit) : TacticM (List String) := do
  let saved := (← getThe Core.State).messages
  modifyThe Core.State fun s => { s with messages := {} }
  try
    k
    let msgs := (← getThe Core.State).messages
    msgs.toList.mapM fun m => do pure (← m.data.toString)
  finally modifyThe Core.State fun s => { s with messages := saved }
example (x : Nat) (h : 0 < x) : 0 < x + 1 := by
  run_tac do
    let g ← getMainGoal
    let (_, g) ← (← g.assert `HCURLOC (← Tactic.elabTerm (← `(CURRENT_LOCATION [Printed.loc_67, Printed.loc_71] true)) none) (mkConst ``Unit.unit)).intro1P
    let (_, g) ← (← g.assert `HCASE (← Tactic.elabTerm (← `(CASE_DISTINCTION_INFO ((1 : Nat), (2 : Nat)) [Printed.loc_71])) none) (mkConst ``Unit.unit)).intro1P
    replaceMainGoal [g]
    let msgs ← messagesOf print_goal
    unless msgs[0]? == some "Location: \"tutorial/t01_basic.c\" [ 464 : 8 - 464 : 12 ]" do throwError "the first location: {msgs}"
    for expected in ["Location: \"tutorial/t01_basic.c\" [ 463 : 10 - 463 : 15 ]", "up to date: true", "Case distinction 1 -> 2",
        "at \"tutorial/t01_basic.c\" [ 463 : 10 - 463 : 15 ]", "Goal:", "x : Nat", "h : 0 < x", "---------------------------------------", "0 < x + 1"] do
      unless msgs.contains expected do throwError "print_goal: `{expected}` expected among {msgs}"
    if msgs.any (·.startsWith "HCURLOC") || msgs.any (·.startsWith "HCASE") then throwError "the markers are cleared before the hypotheses print: {msgs}"
    withMainContext do
      if (← liCurrentLocation).isSome then throwError "HCURLOC should be cleared"
    -- the stuck-goal printers: the headline, the printing, then the failure (upstream's `admit`)
    match ← tryCatch (do discard <| messagesOf (print_typesystem_goal (mkStrLit "f") (mkStrLit "#0")); pure none) (fun e => pure (some e)) with
    | some e =>
      let s ← e.toMessageData.toString
      unless s.startsWith "Type system got stuck in function \"f\" in block \"#0\" !" do throwError "the headline: {e.toMessageData}"
      -- the printout names the variables (the goal's context on each piece): `h : 0 < x`
      -- and the goal `0 < x + 1`, never a raw `_fvar`
      for expected in ["x : Nat", "h : 0 < x", "0 < x + 1"] do
        unless (s.splitOn expected).length > 1 do throwError "the thrown printout: `{expected}` expected in {s}"
      if (s.splitOn "_fvar").length > 1 then throwError "the thrown printout names a variable by its raw identifier: {s}"
    | none => throwError "print_typesystem_goal should raise after printing"
    match ← tryCatch (do discard <| messagesOf (print_sidecondition_goal (mkStrLit "f")); pure none) (fun e => pure (some e)) with
    | some e => unless (← e.toMessageData.toString).startsWith "Cannot solve side condition in function \"f\" !" do throwError "the headline: {e.toMessageData}"
    | none => throwError "print_sidecondition_goal should raise after printing"
  omega

/-! ## `looping_add`'s two side-condition obligations, with the full
context the tail receives — the markers, the case distinction's `H_7`, the invariant's and the literals' bounds —
close under `solve_goal` with the stub engine (the normalisation reaching one spelling of `max_int i32` in every
hypothesis) -/
example (va vb : Int) (_H : va + vb ≤ max_int i32) (_H_1 : 0 ≤ va) (acc : Int) (_H_2 : 0 ≤ acc) (_H_3 : min_int i32 ≤ acc)
    (_H_4 : acc ≤ max_int i32) (_H_5 : min_int i32 ≤ 0) (_H_6 : 0 ≤ max_int i32) (_H_7 : acc > 0)
    (_HCASE : CASE_DISTINCTION_INFO (trace_if_bool.TraceIfBool (decide (acc > 0)), true) [Printed.loc_71])
    (_HCURLOC : CURRENT_LOCATION [Printed.loc_67, Printed.loc_67] true)
    (_H_8 : min_int i32 ≤ va + vb - acc) (_H_9 : va + vb - acc ≤ max_int i32) (_H_10 : min_int i32 ≤ 1) (_H_11 : 1 ≤ max_int i32) :
    va + vb - acc + 1 ≤ max_int i32 := by
  run_tac do
    let seen ← IO.mkRef #[]
    withStubEngine seen (evalTactic (← `(tactic| solve_goal)))
    unless (← getUnsolvedGoals).isEmpty do throwError "solve_goal should close looping_add's first obligation"
example (va vb : Int) (_H : va + vb ≤ max_int i32) (_H_1 : 0 ≤ va) (acc : Int) (_H_2 : 0 ≤ acc) (_H_3 : min_int i32 ≤ acc)
    (_H_4 : acc ≤ max_int i32) (_H_5 : min_int i32 ≤ 0) (_H_6 : 0 ≤ max_int i32) (_H_7 : acc > 0)
    (_HCASE : CASE_DISTINCTION_INFO (trace_if_bool.TraceIfBool (decide (acc > 0)), true) [Printed.loc_71])
    (_HCURLOC : CURRENT_LOCATION [Printed.loc_68, Printed.loc_68] true)
    (_H_8 : min_int i32 ≤ va + vb - acc) (_H_9 : va + vb - acc ≤ max_int i32) (_H_10 : min_int i32 ≤ 1) (_H_11 : 1 ≤ max_int i32) :
    acc - 1 ≤ max_int i32 := by
  run_tac do
    let seen ← IO.mkRef #[]
    withStubEngine seen (evalTactic (← `(tactic| solve_goal)))
    unless (← getUnsolvedGoals).isEmpty do throwError "solve_goal should close looping_add's second obligation"

/-! The `CoPsetFact` hint (typing/base.v:8) refused as unsupported capability where its goal is posed -/
example : True := by
  run_tac do
    let main ← getMainGoal
    let g ← mkFreshExprSyntheticOpaqueMVar (← Tactic.elabTerm (← `(CoPsetFact True)) none)
    setGoals [g.mvarId!]
    match ← tryCatch (do coPsetFact_hint; pure none) (fun e => pure (some e)) with
    | some e => unless liIsUnsupported e do throwError "CoPsetFact: not unsupported capability: {e.toMessageData}"
    | none => throwError "the CoPsetFact hint should refuse"
    setGoals [main]
  trivial

/-! `solve_type_proper` on the generated interface's `TypeMono` obligations — a
non-recursive type's instance closed as upstream's (`solve_proper_prepare` opens the class, unfolds the head,
`fast_reflexivity` closes the identical sides), a recursive one refused at `f_equiv'`'s `Proper` search (the closure
condition on the row); the components on their own goals -/
section M3
def t36_rec : (Int → RefinedType GF) → (Int → RefinedType GF) := fun _self n =>
  let m := n
  m @@ int i32
@[li_instance] instance t36_rec_le : TypeMono (GF := GF) t36_rec := by solve_type_proper
example (f g : Int → RefinedType GF) (h : ∀ x, TypeLe (f x) (g x)) (l : loc) :
    TypeLe (frac_ptr_type .Own (f 0) l) (frac_ptr_type .Own (g 0) l) := by
  -- upstream's route: the head unfolded first (`solve_proper_unfold`), the literals split (`unfold_type_equiv`),
  -- then the entailment's `∗` reaches the `Proper` search — `bi_sep`'s `sep_mono'`, carried as `BI.sep_mono`
  -- — and the two goals close by the hypothesis arm and reflexivity
  solve_type_proper
/-- `(P ∗ Q) ⊢ (P' ∗ Q')` under `f_equiv'` is upstream's `sep_mono'` — two goals, `P ⊢ P'`
and `Q ⊢ Q'`. -/
example (P P' Q Q' : IProp GF) (h1 : P ⊢ P') (h2 : Q ⊢ Q') : iprop(P ∗ Q) ⊢ iprop(P' ∗ Q') := by
  f_equiv'
  · exact h1
  · exact h2
example (f g : Int → RefinedType GF) (h : ∀ x, TypeLe (f x) (g x)) : TypeLe (f 1) (g 1) := by
  f_equiv'  -- the hypothesis arm, after the `Proper` arm's ordinary failure on a variable head
example (a : RefinedType GF) : TypeLe a a := by fast_reflexivity
-- `fast_done`'s `True`/`unit` shim is part of `liReflexivity` (one `reflexivity` for upstream's one step);
-- `solve_type_proper`'s last arm is `liReflexivity`, so it closes `True` and `Unit` as Coq's `reflexivity` does
example : True := by solve_type_proper
example : Unit := by solve_type_proper
example (a b : RefinedType GF) (h : TypeLe a b) : TypeLe a b := by
  assert_fails_with' "fast_reflexivity: a is not b" fast_reflexivity
  exact h
example (a : RefinedType GF) : TypeLe a a := by done  -- `reflexivity` through `Std.Refl` (the `done` counterpart)
example (r1 r2 : RType GF Int) (h : ∀ x, TypeLe (x @@ r1) (x @@ r2)) : TypeLe (ty_of_rty r1) (ty_of_rty r2) := by
  unfold_type_equiv
  exact h _
example (a : RefinedType GF) : TypeEquiv a a := by
  assert_fails_with' "unfold_type_equiv: No matching clauses for match." unfold_type_equiv
  exact type_equiv_refl a
end M3

/-! ## The `liSplit` front — Coq's `split` on a tagged union's
`SimplBoth` instance, upstream's generated proof `split; destruct c; naive_solver` (`examples/mutable_map`'s
`generated_spec.v`): the front is the counterparts' `split` (`reduce_to_quantified_ind; intros; constructor 1`), so on
`SimplBoth P Q`, the `∀ b, SimplAndImpl b true true P Q`, it introduces the bound variable as Coq's `intros` names it,
`b`, and applies the class's constructor, leaving Coq's goal `P ↔ Q` — the field's `if true then (P ↔ Q) else …`
β-ι-reduced as `Clenv.mk_refgoals` leaves every new goal of `apply` (unreduced it would be
`bif true then (P ↔ Q) else …`, a different goal standalone); the rest of upstream's proof is closed here by the host's means (no `naive_solver`
front in this tree). -/
section liSplit_front
inductive Item where
  | Empty
  | Entry (key : Int) (ty : Nat)
def item_tag : Item → Int
  | .Empty => 0
  | .Entry _ _ => 1
example (c : Item) : SimplBoth (item_tag c = 1) (∃ key ty, c = .Entry key ty) := by
  liSplit
  run_tac withMainContext do
    unless (← getLCtx).any (fun d => !d.isImplementationDetail && d.userName == `b) do
      throwError "Coq's `intros` names the bound variable `b`; the context has no `b`"
    -- Coq's goal: `item_tag c = 1 ↔ ∃ key ty, c = Item.Entry key ty`, `b` in the context
    let t ← instantiateMVars (← getMainTarget)
    unless t.isAppOfArity ``Iff 2 && (t.getArg! 0).isAppOfArity ``Eq 3 && (t.getArg! 1).isAppOfArity ``Exists 2 do
      throwError "Coq's `split` leaves `item_tag c = 1 ↔ ∃ key ty, c = Item.Entry key ty`; got {t}"
  cases c <;> simp [item_tag]
/-- Lean's own `split` holds the token: on the class goal it fails. -/
example (c : Item) : SimplBoth (item_tag c = 1) (∃ key ty, c = .Entry key ty) := by
  fail_if_success split
  liSplit
  cases c <;> simp [item_tag]
end liSplit_front


/-! `typing/naive_simpl.v` ported (`RefinedC/Typing/NaiveSimpl.lean`),
`naive_simpl` and `naive_solve` on the goal shapes `naive_simpl_go`'s arms take — a conjunction split with `fast_done` on
its first conjunct, an existential shelved and brought back by the `unshelve` as the marker's `change`, the
`(∃ x, P x) ∧ R` re-association (`tac_exist_assoc`), the implication through `normalize_and_simpl_impl`, `True`, a
non-dependent product — under the stub engine (this module imports no engine: the `simpl_and_unsafe_and` searches ask
the hook, which the stub answers by the host's synthesis, finding nothing on a variable conjunct as upstream's
`typeclasses eauto` finds nothing); and the one known limit of the frozen counterparts the port hits, recorded in
`RefinedC/Tactics/STATUS.md`: on `∃ x : unit, P` with `x` not occurring in `P` the `eexists` counterpart lists the
witness as a goal (its reading of `clenv_dependent` after instantiation), so `exists tt` finds no witness
(class 1) and `naive_simpl_go`'s `first` takes the shelve arm where upstream closes the existential. -/
section naive_simpl_port
elab "naive_simpl_stub" : tactic => do withStubEngine (← IO.mkRef #[]) naive_simpl
elab "naive_solve_stub" : tactic => do withStubEngine (← IO.mkRef #[]) naive_solve
example : True := by naive_simpl_stub
example (P Q : Prop) (hp : P) (hq : Q) : P ∧ Q := by naive_simpl_stub
example (P Q R : Prop) (hp : P) (hq : Q) (hr : R) : (P ∧ Q) ∧ R := by naive_simpl_stub
example (P Q : Prop) (hq : Q) : P → P ∧ Q := by naive_simpl_stub
example : ∀ n : Nat, n + 0 = n := by naive_solve_stub
/-- An existential is shelved by `naive_simpl_go` (`change (shelve_marker _); shelve`) and comes back through the
`unshelve` as the marker's `change`: the goal `∃ x, x = 1` is left for the caller. -/
example : ∃ x : Nat, x = 1 := by
  naive_simpl_stub
  exact ⟨1, rfl⟩
/-- `(∃ x, P x) ∧ R` is re-associated by `tac_exist_assoc` to `∃ x, P x ∧ R`, then shelved and brought back. -/
example (P : Prop) (hp : P) : (∃ x : Nat, x = 1) ∧ P := by
  naive_simpl_stub
  exact ⟨1, rfl, hp⟩
/-- Upstream's `lazymatch A with unit => exists tt end` arm closes `∃ x : unit, True` to `True`; here the frozen
`eexists` counterpart lists the non-occurring witness as a goal, so `exists ()` fails at level 0 and the `first` takes the
shelve arm — the goal comes back as `∃ x, True` (the limit's witness). -/
example : ∃ _ : Unit, True := by
  naive_simpl_stub
  exact ⟨(), trivial⟩
example : ∃ _ : Unit, True := by
  assert_fails_with' "exists: the constructor took no witness" liExists ()
  exact ⟨(), trivial⟩
end naive_simpl_port


/-! `caesium/bitfield.v:285`'s `normalize_bitfield` (`autorewrite with
bitfield_rewrite; exact: eq_refl`) on the set's unconditional entries (`bf_lor_nil_l`, `bf_land_nil`, `bf_slice_nil`)
and a `using lia` entry (`bf_lor_update`, its side conditions `0 ≤ a`, `0 ≤ k`, `x = 0` by the `lia` counterpart); the
right side of the equation assigned the normal form, as upstream's `exact: eq_refl` assigns it. -/
section bitfield_normalisation
open RefinedC.Caesium
example : ∃ n, Z.lor bf_nil 5 = n := ⟨_, by normalize_bitfield⟩
example (bv : Int) : ∃ n, Z.land bv bf_nil = n := ⟨_, by normalize_bitfield⟩
example : ∃ n, bf_slice 3 4 bf_nil = n := ⟨_, by normalize_bitfield⟩
example (x' : Int) : Z.lor (bf_cons 0 8 0 bf_nil) (bf_cons 0 8 x' bf_nil) = bf_cons 0 8 x' bf_nil := by
  normalize_bitfield
example : ∃ n, Z.lor (bf_cons 0 8 0 bf_nil) (bf_cons 0 8 7 bf_nil) = n := ⟨_, by normalize_bitfield⟩
end bitfield_normalisation


/-! `solve_type_proper` on a recursive typedef of `examples/btree`'s shape —
the recursion under `tyexists`, `constrained`, `optional`, `ty_of_rty (&own …)`, `struct`, the field list, `array`,
`++` and `at_type` — closed once the `Proper` theorems of `tyexists_type`, `frac_ptr_type`, `optional_type` and
`optionalO_type` are stated over those heads (as upstream's instances are) and the `++` counterpart is keyed on
`HAppend.hAppend`; the acceptance case is `btree`'s printed spec module in the consumer. -/
section recursive_typedef_r5
def t_r5_rec (sl : struct_layout) : (Nat → RefinedType GF) → (Nat → RefinedType GF) := fun _self n =>
  (∃ₜ cs : List Nat,
    constrained (True @@ optional (ty_of_rty (&own (struct sl [(n : Int) @@ int i32,
      array void* ((cs at_type tyexists (fun m => _self m)) ++ List.replicate (5 - n) (uninit void*))]))) null)
      iprop(⌜cs.length = n⌝))
@[li_instance] instance (sl : struct_layout) : TypeMono (GF := GF) (t_r5_rec sl) := by solve_type_proper
end recursive_typedef_r5

/-! The `∃ₜ` notation
over several binders — every level wrapped in `ty_of_rty`, as exist.v:55's notation writes it (`RefinedC/Typing/Exist.lean`,
`tyexists_notation`). A macro that wraps the outermost level alone leaves the inner one an `RType`, and
the printed `∃ₜ (y : Int) (ys : List Int), constrained (struct …) iprop(⌜xs = y :: ys⌝)` of `examples/talk_demo3.c`'s
`list_t_rec` (and `tutorial/VerifyThis/t03_ownership_and_refinements.c`'s, `t04_loops.c`'s, the inner struct of
`examples/lock.c`'s) does not elaborate: `Type mismatch … has type RType ?m (List Int) but is expected to have type
RefinedType GF`. The three binder forms of core's `∃`, and the expansion's shape by `rfl`. -/
section tyexists_notation
example (xs : List Int) (sl : struct_layout) : RefinedType GF :=
  ∃ₜ (y : Int) (ys : List Int), constrained (struct sl [y @@ int i32, (ys.length : Int) @@ int i32]) iprop(⌜xs = y :: ys⌝)
example : RefinedType GF := ∃ₜ a b : Int, (a + b) @@ int i32
example : RefinedType GF := ∃ₜ a b, ((a : Int) + b) @@ int i32
example :
    (∃ₜ (a : Int) (b : Int), (a + b) @@ int (GF := GF) i32)
      = ty_of_rty (tyexists fun a : Int => ty_of_rty (tyexists fun b : Int => (a + b) @@ int i32)) := rfl
end tyexists_notation

/-! `liRIntroduceTypedStmt`'s `!fmap_insert` touches the code map's spine under `<$>` alone, as upstream's does — a `Switch`
statement's own case map keeps upstream's `<[k := v]>` spelling, which the interpreter's `liAnd` reads
(`tac_big_andM_mapinsert`). A goal-wide `?mapinsert_eq_insert` would respell every `<[k := v]>` of the function
to the host's `Std.ExtTreeMap.insert`, and `tutorial/t09_switch.c`'s four theorems would stop at their case conjunction. A
function of the printed shape with a `Switch` in its entry block; after `split_blocks` the marked code map's spine is the
host's insert chain and the `Switch` inside it still carries `<[0 := 0]> …`. -/
section switch_case_map
def t_switch_fn : function := {
  f_args := [("i", it_layout i32)],
  f_local_vars := [("o", it_layout i32)],
  f_init := "#0",
  f_code := (
    <[ "#0" :=
      "o" <-{ IntOp i32 } use{IntOp i32} ("i") ;
      Switch i32 (use{IntOp i32} ("i")) (<[ 0 := 0 ]> (<[ 1 := 1 ]> ∅)) ((Goto "#1") :: (Goto "#1") :: []) (Goto "#1")
    ]> (
    <[ "#1" :=
      Return (use{IntOp i32} ("o"))
    ]> ∅))
}
def t_switch_spec : Int → FnParams GF :=
  fn(∀ i : Int; (i @@ (int (i32))); True) → ∃ () : Unit, (ty_of_rty (int (i32))); True
-- the probe runs on the left disjunct inside a saved state (the module's pattern), the right one closes the example:
-- this function has no corpus derivation to close the typing goal with
example : (⊢ typed_function t_switch_fn (t_switch_spec (GF := GF))) ∨ True := by
  run_tac do
    let s ← saveState
    try
      evalTactic (← `(tactic| refine Or.inl ?_))
      start_function "t_switch" (← `(rcasesPat| $(mkIdent `i):ident)) #[`arg_i]
      let seen ← IO.mkRef #[]
      withStubEngine seen (prepare_parameters #[`i])
      withStubEngine seen (withMainContext do
        split_blocks (← Tactic.elabTerm (← `((∅ : gmap label (IProp GF)))) none)
          (← Tactic.elabTerm (← `(([] : List Prop))) none))
      withMainContext do
        let t ← instantiateMVars (← getMainTarget)
        let inCtx := (← getLCtx).decls.toList.findSome? fun d? => do
          let d ← d?
          let v ← d.value?
          guard (v.isAppOfArity ``CODE_MARKER 1)
          pure (v.getArg! 0)
        let some q := (t.find? (·.isAppOfArity ``CODE_MARKER 1)).map (·.getArg! 0) <|> inCtx
          | throwError "the marked code map `CODE_MARKER …` expected in the goal or let-bound in the context: {t}"
        let q ← instantiateMVars q
        unless q.isAppOf ``Std.ExtTreeMap.insert do throwError "the code map's spine should be the host's insert chain as before: {q}"
        let some sw := q.find? (·.isAppOfArity ``RefinedC.Caesium.stmt.Switch 5)
          | throwError "the Switch statement expected in the marked code: {q}"
        let cases := (sw.getArg! 2).consumeMData
        unless cases.isAppOfArity ``RefinedC.Caesium.MapInsert.insert 7 do
          throwError "the Switch's case map should keep upstream's `<[k := v]>` spelling for `liAnd`, got {cases}"
    finally s.restore
  exact Or.inr trivial
end switch_case_map

/-! ## The `case` counterpart keeps the proof mode

`prepare_parameters` over a pair-typed parameter runs `liForall`'s product arm — Coq's `case` on `∀ r : A × B, …`, the
counterparts' `caseGoalTactic` — on a proof-mode goal. If the counterpart's post-`cases` normalisation (`liBetaIotaGoalOn`) dropped the
host's metadata, which iris-lean's proof mode uses to annotate the hypotheses, then under a persistent premise the environment
would degrade to a bare `iprop(…)`: `let_bind_envs` would find no `Envs` to bind and `liWand`'s intro arms would fail at level 0
(`examples/tagged_ptr.c`'s `tag`, `untag`, `untag2`: `r : loc × Int` with a function-pointer premise). The counterpart
keeps the metadata (`RefinedC/Tactics/CaseSplits.lean`, `liBetaIotaGoalOn`); this witness runs the shape and asserts that `liEnsureInvariant` binds the environment after the
`case`. -/
section case_goal_keeps_proof_mode
def t_pair_fn : function := {
  f_args := [("i", it_layout i32)],
  f_local_vars := [],
  f_init := "#0",
  f_code := (
    <[ "#0" :=
      Return (use{IntOp i32} ("i"))
    ]> ∅)
}
def t_pair_spec : Int × Int → FnParams GF :=
  fn(∀ r : Int × Int; (r.1 @@ (int (i32))); True) → ∃ () : Unit, (ty_of_rty (int (i32))); True
-- the probe runs on the left disjunct inside a saved state (the module's pattern), the right one closes the example
example : (⊢ iprop(⌜True⌝ -∗ typed_function t_pair_fn (t_pair_spec (GF := GF)))) ∨ True := by
  run_tac do
    let s ← saveState
    try
      evalTactic (← `(tactic| refine Or.inl ?_))
      start_function "t_pair" (← `(rcasesPat| $(mkIdent `r):ident)) #[`arg_i]
      let seen ← IO.mkRef #[]
      withStubEngine seen (prepare_parameters #[`r])
      withStubEngine seen liEnsureInvariant
      withMainContext do
        let bs ← liEnvsBindings
        unless bs.length ≥ 1 do
          throwError "the proof-mode environment should be let-bound after the pair's `case` (the counterpart dropped the hypotheses' metadata before the fix): {← getMainTarget}"
    finally s.restore
  exact Or.inr trivial
end case_goal_keeps_proof_mode

/-! ## Two normalisation shapes of the Lithium port

`examples/quick_sort.c`'s two theorems need two details of the `solvers.v`/`normalize.v` ports: (1) upstream's
`unfold iff, not in *` in `refined_solver` also opens Coq's `≠` — the notation `not (a = b)` — so the port must open
`≠` too (Lean's `Ne`, a definition over `Not`), or `solve_goal` leaves `es ≠ []` under `hi < es.length`, `lo < hi`,
`lo ≥ 0` where upstream's closes it; (2) `normalize.v:38`'s `list_insert_insert_eq` must be registered over the
spelling the goals' `<[i:=x]>` carries (core's `List.set_set` over `List.set` never matches it, as with
`length_insert`), so that the doubled insert `<[lo:=y]><[lo:=y]>es` collapses as under upstream's
`normalize_and_simpl_goal`. The two examples below are the regression witnesses. -/
section quick_sort_normalisation
-- the solvers' `SimplAndUnsafe` searches run under the module's stub engine (the unfolding and the rewrite set are the test)
example (es : List Int) (lo hi : Int) (h1 : lo ≥ 0) (h2 : hi < es.length) (h3 : lo < hi) : es ≠ [] := by
  run_tac do
    let seen ← IO.mkRef #[]
    withStubEngine seen (evalTactic (← `(tactic| solve_goal)))
example (es : List Int) (lo : Nat) (y : Int) : <[lo:=y]> (<[lo:=y]> es) = <[lo:=y]> es := by
  run_tac do
    let seen ← IO.mkRef #[]
    withStubEngine seen (evalTactic (← `(tactic| normalize_and_simpl_goal)))
end quick_sort_normalisation

end RefinedC.Typing.Tests
