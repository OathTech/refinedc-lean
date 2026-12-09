import RefinedC.Lithium.proof_state
import RefinedC.Lithium.instances
import RefinedC.Lithium.interpreter
import RefinedC.Lithium.opacity -- the generated opaque set, checked below

/-!
# Tests of the Ltac dictionary's counterparts

Tests (never proofs): a failing `example` fails the build. A separate module, built by
the library's glob and imported by no module but `interpreter_tests` (nothing here may reach an importer of the package),
because
`proof_state.lean`'s `initialize`s (the failure exception, the hooks) are inert in their declaring module. The fixtures
are section variables over `IProp GF`, as upstream's `liSep_tests` fixtures are (interpreter.v:769–794).
-/

namespace RefinedC.Lithium.Tests
open Lean Elab Meta Tactic RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode

/-- `t` must fail (any level); the test fails if it succeeds. -/
elab "assert_fails " t:tactic : tactic => do
  match ← tryCatch (do evalTactic t; pure true) (fun _ => pure false) with
  | true => throwError "assert_fails: the tactic succeeded"
  | false => pure ()

/-- The main goal must be an `Entails'` (the invariant). -/
elab "assert_iris_goal" : tactic => do
  unless isIrisGoal (← getMainTarget) do throwError "not an Entails' goal: {← getMainTarget}"

/-- `t` must fail with a message containing `msg`. -/
elab "assert_fails_with " msg:str t:tactic : tactic => do
  match ← tryCatch (do evalTactic t; pure none) (fun e => return some (← e.toMessageData.toString)) with
  | none => throwError "assert_fails_with: the tactic succeeded"
  | some s => unless (s.splitOn msg.getString).length > 1 do throwError "assert_fails_with: unexpected failure: {s}"

/-- `t` with a second goal (`True`) present after the main one (the focus rule): `t` must see its own
goal alone, and the second goal must survive, last; it is closed here. -/
def withSecondGoal (t : TacticM Unit) : TacticM Unit := do
  let g2 ← mkFreshExprSyntheticOpaqueMVar (mkConst ``True)
  setGoals ((← getGoals) ++ [g2.mvarId!])
  t
  let gs ← getGoals
  unless gs.getLast? == some g2.mvarId! do throwError "withSecondGoal: the second goal should survive, last"
  g2.mvarId!.assign (mkConst ``True.intro)
  setGoals gs.dropLast

/-! ## Failure levels, against the `coqc` table, `tryif` included -/

example : True := by
  assert_fails (run_tac liFirst #[(match (0 : Nat) with | _ => liFail 1 "L"), pure ()])  -- lazymatch passes level 1
  run_tac liMatch #[liFirst #[liFail 1 "M"], pure ()]                            -- match decrements
  assert_fails (run_tac liMatch #[liFirst #[liFail 2 "M"], pure ()])            -- level 2 escapes both
  assert_fails (run_tac liTry (liFail 1 "x"))                                           -- try catches level 0 only
  assert_fails (run_tac liMatch #[liFail 1 "", pure ()])                        -- level 1 escapes match
  run_tac liMatch #[liFail 0 "", pure ()]                                        -- fail 0: the next arm
  run_tac liFirst #[liFirst #[liFail 1 "", pure ()], pure ()]                            -- the inner first decrements
  assert_fails (run_tac liFirst #[(do pure (); liFail 1 ""), pure ()])                    -- ; keeps the level
  run_tac liFirst #[liSolve (liFail 1 ""), pure ()]                                       -- solve decrements
  assert_fails (run_tac liRepeat (liFail 1 ""))                                           -- repeat passes level 1 on
  assert_fails (run_tac liFirst #[liProgress (liFail 1 ""), pure ()])                     -- || passes level 1 on
  -- tryif: level 0 caught, level n passed on as n − 1
  run_tac liTryIf (liFail 0 "") (throwError "then") (pure ())
  assert_fails (run_tac liTryIf (liFail 1 "") (pure ()) (pure ()))
  run_tac liTry (liTryIf (liFail 1 "") (pure ()) (pure ()))
  assert_fails (run_tac liTry (liTryIf (liFail 2 "") (pure ()) (pure ())))
  run_tac liTry (liTry (liTryIf (liFail 2 "") (pure ()) (pure ())))
  trivial

/-! ## The failures Coq reports when the alternatives are exhausted (probed under upstream's `coqc`): `first` and
`solve` say `No applicable tactic.`, `match` reports its last arm's failure, a `match` with no arm `No matching clauses
for match.` -/

example : True := by
  assert_fails_with "No applicable tactic." (run_tac liFirst (#[liFail 0 "a", liFail 0 "b"] : Array (TacticM Unit)))
  assert_fails_with "No applicable tactic." (run_tac liSolve (liFail 0 "a" : TacticM Unit))
  assert_fails_with "b" (run_tac liMatch (#[liFail 0 "a", liFail 0 "b"] : Array (TacticM Unit)))
  assert_fails_with "No matching clauses for match." (run_tac liMatch (#[] : Array (TacticM Unit)))
  trivial

/-! ## `liAllGoals` visits every unsolved goal once and skips a goal an earlier iteration assigned (without the skip,
the second iteration would focus an assigned goal and fail) -/

example : (∃ n : Nat, n = 1) ∧ (1 : Nat) = 1 := by
  refine ⟨⟨?w, ?h⟩, ?c⟩
  run_tac do
    let [w, h, _] ← getUnsolvedGoals | throwError "three goals expected"
    liAllGoals (do
      let g ← getMainGoal
      if g == w then
        w.assign (mkNatLit 1)
        h.assign (← mkEqRefl (mkNatLit 1)))
  rfl

/-! ## Reflexivity determines protected witnesses on either side, as RefinedC's evars do. -/

example : ∃ n : Nat, n = 5 := by
  refine ⟨?_, ?_⟩
  case refine_2 => run_tac liExactEqRefl

example : ∃ n : Nat, 5 = n := by
  refine ⟨?_, ?_⟩
  case refine_2 => run_tac liExactEqRefl

-- A failed equality must remain an ordinary mismatch. Its speculative witness
-- assignment is rolled back by liTry, and successful inference leaves other holes alone.
example : True := by
  run_tac do
    let original ← getGoals
    let n ← mkFreshExprMVar (mkConst ``Nat) (kind := .syntheticOpaque)
    let unrelated ← mkFreshExprMVar (mkConst ``Nat) (kind := .syntheticOpaque)
    let lhs ← mkAppM ``Prod.mk #[n, mkNatLit 0]
    let rhs ← mkAppM ``Prod.mk #[mkNatLit 5, mkNatLit 1]
    let bad ← mkFreshExprMVar (← mkEq lhs rhs) (kind := .syntheticOpaque)
    setGoals [bad.mvarId!]
    liTry liExactEqRefl
    unless (← getUnsolvedGoals) == [bad.mvarId!] do
      throwError "reflexivity accepted an incompatible equality"
    if (← n.mvarId!.isAssigned) || (← unrelated.mvarId!.isAssigned) then
      throwError "failed reflexivity leaked a witness assignment"
    let good ← mkFreshExprMVar (← mkEq n (mkNatLit 5)) (kind := .syntheticOpaque)
    setGoals [good.mvarId!]
    liExactEqRefl
    unless (← getUnsolvedGoals).isEmpty && (← instantiateMVars n) == mkNatLit 5 do
      throwError "reflexivity did not determine the witness"
    if ← unrelated.mvarId!.isAssigned then
      throwError "reflexivity assigned an unrelated hole"
    setGoals original
  trivial

/-! ## The search engine's extension points fail closed and noisily with no engine registered (the port alone):
the two hooks, the counterparts over them, and the failure propagated by every combinator — never an alternative taken in
its place -/

example {GF : BundledGFunctors} (P : IProp GF) : P ⊢ iprop(True) := by
  istart
  iintro HP
  assert_fails_with "No search engine registered"
    (run_tac discard <| liSynthInstance (← Tactic.elabTerm (← `(CheckOwnInContext P)) none))
  assert_fails_with "No search engine registered"
    (run_tac li_search_enum `typeclass_instances (mkConst ``True) (fun _ => pure ()))
  assert_fails_with "No search engine registered" (run_tac liFirst #[discard <| liSynthInstance (mkConst ``True), pure ()])
  assert_fails_with "No search engine registered" (run_tac liTry (discard <| liSynthInstance (mkConst ``True)))
  assert_fails_with "No search engine registered" (run_tac liRepeat (discard <| liSynthInstance (mkConst ``True)))
  assert_fails_with "No search engine registered"
    (run_tac liTryIf (discard <| liSynthInstance (mkConst ``True)) (pure ()) (pure ()))
  assert_fails_with "No search engine registered" (run_tac liSolve (discard <| liSynthInstance (mkConst ``True)))
  assert_fails_with "No search engine registered" (run_tac liMatch #[discard <| liSynthInstance (mkConst ``True), pure ()])
  ipureintro
  trivial

/-! The section `let_bind_envs` — its two examples' `li_unfold_lets_in_context` reaches `li_unfold_ref` through
`liZetaDeltaTarget` (the let-bound form's side flags) — is in `RefinedCTest/Tactics/Interpreter.lean`. -/

/-! ## The hint tables (`base.lean`): the databases with their opacity, the modes, the externs; `unify … with db` at
the database's opacity -/

example : True := by
  run_tac do
    let env ← getEnv
    let some db := (liHintDbExt.getState env).find? `li_entails | throwError "li_entails missing"
    unless db.constantsOpaque && db.variablesOpaque && db.projectionsOpaque && db.discriminated do
      throwError "li_entails: the opacity"
    let some tc := (liHintDbExt.getState env).find? `typeclass_instances | throwError "typeclass_instances missing"
    unless !tc.constantsOpaque && !(← tc.canUnfold (← getConstInfo ``LiEntails)) do throwError "Typeclasses Opaque LiEntails (a class, by rule)"
    let some sp := (liHintDbExt.getState env).find? `solve_protected_eq_db | throwError "solve_protected_eq_db missing"
    unless sp.constantsOpaque do throwError "solve_protected_eq_db: Hint Constants Opaque"
    unless (liHintModeExt.getState env).find? ``Subsume == some #[#[.plus, .plus, .plus, .plus, .bang]] do
      throwError "Subsume's modes"
    unless (liHintModeExt.getState env).find? ``SimplAndImpl == some #[#[.plus, .minus, .minus, .bang, .minus]] do
      throwError "SimplAndImpl's modes"
    let exts := liHintExternExt.getState env
    unless exts.any (fun e => e.decl == ``check_own_in_context_hint && e.cost == 1 && e.db == `typeclass_instances) do
      throwError "CheckOwnInContext's extern"
    let some e := exts.find? (·.decl == ``simpl_exist_prod_hint) | throwError "simpl_exist_prod's extern"
    let (_, _, pat) ← openAbstractMVarsResult e.pattern
    unless tc.opaqueConsts.contains ``list_Forall && tc.opaqueConsts.contains ``RefinedC.Caesium.Z_lunot do
      throwError "base.v's Typeclasses Opaque"
    unless tc.opaqueConsts.contains ``Iris.BI.BIBase.affinely && tc.opaqueConsts.contains ``Int.le && tc.opaqueConsts.contains ``Not do
      throwError "the dependencies' opaque set"
    -- the classes are opaque by rule, a plain definition is not
    unless !(← tc.canUnfold (← getConstInfo ``Inhabited)) && (← tc.canUnfold (← getConstInfo ``id)) do
      throwError "the class rule"
    unless pat.isAppOfArity ``SimplExist 3 && (pat.getArg! 1).isAppOfArity ``Prod 2 do
      throwError "simpl_exist_prod's pattern: {pat}"
    -- stdpp's `TCIf` extern: cost 0 in `typeclass_instances`, single-success, no mode
    let some e := exts.find? (·.decl == ``tc_if_hint) | throwError "TCIf's extern"
    unless e.cost == 0 && e.db == `typeclass_instances do throwError "TCIf's extern: cost 0 in typeclass_instances"
    let (_, _, pat) ← openAbstractMVarsResult e.pattern
    unless pat.isAppOfArity ``TCIf 3 do throwError "TCIf's extern's pattern: {pat}"
    unless (liHintModeExt.getState env).find? ``TCIf == none do throwError "TCIf has no hint mode in the upstream"
  trivial

-- stdpp's `TCTrue`, `TCFalse`, `TCUnless`: the shapes — `TCTrue_intro` an instance, `TCFalse`
-- empty, `TCUnless P` the notation for `TCIf P TCFalse TCTrue`; the search's behaviour (the extern committing on `P`)
-- needs the engine and is not tested here
example : TCTrue := inferInstance
example : ¬ TCFalse := fun h => nomatch h
example (P : Prop) : (TCUnless P) = TCIf P TCFalse TCTrue := rfl
example (P : Prop) : TCUnless P := TCIf.TCIf_false TCTrue.TCTrue_intro  -- the proposition itself: the false branch always; the search is another matter

example : True := by
  run_tac do
    let one := mkApp2 (mkConst ``id [.succ .zero]) (mkConst ``Nat) (mkNatLit 1)
    unless ← tryCatch (do liUnify one (mkNatLit 1) `solve_protected_eq_db; pure false) (fun _ => pure true) do
      throwError "unify with solve_protected_eq_db should keep `id` opaque"
    liUnify one (mkNatLit 1) `typeclass_instances
    unless ← tryCatch (do liUnify (mkConst ``True) (mkConst ``False) `no_such_db; pure false) (fun _ => pure true) do
      throwError "an unknown database should fail closed"
  trivial
-- Lean's `@[irreducible]` seal never unfolds under a database (otherwise `Op (locked 1)` would be
-- solved by `Op 1` where Coq has no match): `locked 1` and `1` do not unify in `typeclass_instances`
example : True := by
  run_tac do
    let one := mkNatLit 1
    let l ← mkAppM ``locked #[one]
    if ← liUnifyCore l one `typeclass_instances then throwError "`locked 1` must not unify with `1`"
    unless ← liUnifyCore l l `typeclass_instances do throwError "`locked 1` must unify with itself"
  trivial

/-! ## `unify … with db`'s two delta flags: the terms under the database's state, the types of a
metavariable and its instance with full delta. The shape of `liExInst`'s side condition on `test_thread_safe_alloc`
(`lid = ?c EX` at `lock_id := GName`, every constant opaque in `solve_protected_eq_db`): the stand-in alias
`UnifyProbeAlias := Nat`. -/
abbrev UnifyProbeAlias := Nat
/-- a constant the database keeps opaque: the negative control -/
def unifyProbeOpaque : Nat := 7

example : True := by
  run_tac do
    -- `?c : Unit → UnifyProbeAlias` (created outside the binder, as `liExInst`'s components are: `?c EX` a pattern)
    -- applied to `EX` against `7 : Nat`: the pattern assignment's type check compares `Unit → UnifyProbeAlias` with
    -- `Unit → Nat` — full delta, as Coq's `modulo_delta_types`
    let c ← mkFreshExprMVar (← mkArrow (mkConst ``Unit) (mkConst ``UnifyProbeAlias))
    withLocalDecl `EX .default (mkConst ``Unit) fun ex => do
      unless ← liUnifyCore (mkNatLit 7) (mkApp c ex) `solve_protected_eq_db do
        throwError "the types' conversion is full: `7 =?= ?c EX` at the alias must unify"
      unless (← instantiateMVars c).isLambda do throwError "`?c` assigned `fun EX => 7`"
    -- the negative control: a term's constant under the database stays opaque (`modulo_delta = state`)
    if ← liUnifyCore (mkNatLit 7) (mkConst ``unifyProbeOpaque) `solve_protected_eq_db then
      throwError "`unifyProbeOpaque` must stay opaque under solve_protected_eq_db"
    unless ← liUnifyCore (mkNatLit 7) (mkConst ``unifyProbeOpaque) `typeclass_instances do
      throwError "`unifyProbeOpaque` unfolds under typeclass_instances"
    -- the recorded difference (the dictionary row): an implicit argument is compared under the host's reset, full
    -- delta, where Coq's `modulo_delta` would refuse `@id UnifyProbeAlias 7 =?= @id Nat 7`
    let idAlias := mkApp2 (mkConst ``id [.succ .zero]) (mkConst ``UnifyProbeAlias) (mkNatLit 7)
    let idNat := mkApp2 (mkConst ``id [.succ .zero]) (mkConst ``Nat) (mkNatLit 7)
    unless ← liUnifyCore idAlias idNat `solve_protected_eq_db do
      throwError "the recorded difference: the implicit argument under the host's reset (full delta)"
  trivial

/-- A transparent constant that exposes a nondependent let only after delta reduction. -/
def unifyProbeHave : Nat := have x : Nat := 7; x
/-- U2's shape: a class, two instances, the second through an opaque constant -/
class UnifyProbeClass (α : Type) where
  f : α
instance unifyProbeI1 : UnifyProbeClass Nat := ⟨7⟩
def unifyProbeOpaqueU : Nat := 7
instance unifyProbeI2 : UnifyProbeClass Nat := ⟨unifyProbeOpaqueU⟩

/-! The database governs constants and local definitions during term comparison.
Expression lets reduce both in the input and after an allowed delta step. -/
example : True := by
  run_tac do
    -- U1: `have x : Nat := 7; x` against the raw literal `7` — Coq's `unify (let x := 7 in x) 7 with db` ok (c1)
    let hv := mkLet `x (mkConst ``Nat) (mkNatLit 7) (.bvar 0) (nondep := true)
    unless ← liUnifyCore hv (mkNatLit 7) `solve_protected_eq_db do throwError "U1: the input's have-let substituted (solve_protected_eq_db)"
    unless ← liUnifyCore hv (mkNatLit 7) `typeclass_instances do throwError "U1: the input's have-let substituted (typeclass_instances)"
    -- the control: a dependent let the host reduces under the mark
    let lv := mkLet `x (mkConst ``Nat) (mkNatLit 7) (.bvar 0) (nondep := false)
    unless ← liUnifyCore lv (mkNatLit 7) `solve_protected_eq_db do throwError "the dependent let reduces under the mark"
    unless ← liUnifyCore (mkConst ``unifyProbeHave) (mkNatLit 7) `typeclass_instances do
      throwError "zeta reduction must continue inside a transparent constant"
    if ← liUnifyCore (mkConst ``unifyProbeHave) (mkNatLit 7) `solve_protected_eq_db then
      throwError "a body containing a let does not make its constant transparent"
    withLetDecl `x (mkConst ``Nat) (mkNatLit 7) fun x => do
      unless ← liUnifyCore x (mkNatLit 7) `typeclass_instances do
        throwError "a transparent local definition must unfold"
      if ← liUnifyCore x (mkNatLit 7) `li_entails then
        throwError "Hint Variables Opaque must keep the local definition folded"
      withConfig (fun cfg => { cfg with zetaDelta := false }) do
        if ← liUnifyCore x (mkNatLit 7) `typeclass_instances then
          throwError "the caller disabled local unfolding"
        withZetaDeltaSet ({x.fvarId!} : FVarIdSet) do
          unless ← liUnifyCore x (mkNatLit 7) `typeclass_instances do
            throwError "the caller selected this let for unfolding"
          if ← liUnifyCore x (mkNatLit 7) `li_entails then
            throwError "Hint Variables Opaque must hide even a selected let"
          unless ← liUnifyCore x (mkNatLit 7) `typeclass_instances do
            throwError "the database must restore the caller's selection"
    -- U2 (a recorded difference): the class's `.proj` on the two instances unifies under the all-opaque database — the host's
    -- `isDefEqProj` bump resets the mark on the struct arguments — where Coq's `unify … with solve_protected_eq_db`
    -- fails (c2); the controls: the instances themselves and the opaque constant stay refused
    let p1 := Expr.proj ``UnifyProbeClass 0 (mkConst ``unifyProbeI1)
    let p2 := Expr.proj ``UnifyProbeClass 0 (mkConst ``unifyProbeI2)
    unless ← liUnifyCore p1 p2 `solve_protected_eq_db do throwError "U2 (the recorded difference): the class projections unify"
    if ← liUnifyCore (mkConst ``unifyProbeI1) (mkConst ``unifyProbeI2) `solve_protected_eq_db then throwError "U2's control: the instances stay refused"
    if ← liUnifyCore (mkConst ``unifyProbeOpaqueU) (mkNatLit 7) `solve_protected_eq_db then throwError "U2's control: the opaque constant stays refused"
  trivial

/-! ## The `apply` front for a printed script (`liApply`), as probed under upstream's
`coqc`: ssreflect's `apply: inhabitant` on a `Prop` leaves the instance as the goal (a1), closes `nat` (a2);
a non-unifying lemma fails at level 0 (a3); an unknown identifier is the host's exception, class 3, which `liTry` does
not absorb (Coq's `try` absorbs it, a4 — the recorded departure); a compound term's pending instance problem class 1. -/
example : ∃ n : Nat, n = 0 := by
  liApply default
  -- the goal is now `Inhabited (∃ n, n = 0)`
  run_tac do
    let t ← getMainTarget
    unless t.isAppOfArity ``Inhabited 1 do throwError "apply: inhabitant leaves the instance as the goal, got {t}"
  exact ⟨⟨0, rfl⟩⟩
example : Nat := by liApply default
/-- the dependent arguments are evars the premises determine, not goals: `Exists.intro`'s witness
from the premise's proof; the premises alone are the goals (one here) -/
example : ∃ n : Nat, n = 0 := by
  liApply Exists.intro
  run_tac do unless (← getUnsolvedGoals).length == 1 do throwError "one goal (the premise), the witness an evar"
  liExact rfl
example : 1 < 3 := by
  liTry liApply Nat.le_refl  -- `2 ≤ 3` against `?n ≤ ?n`: the host's "Tactic `apply` failed", class 1, absorbed
  decide
example : True := by
  assert_fails liTry liApply nonexistent_identifier_xyz  -- the unknown identifier: class 3 through `liTry`
  run_tac do
    match ← tryCatch (do evalTactic (← `(tactic| liApply nonexistent_identifier_xyz)); pure none) (fun e => pure (some e)) with
    | some e =>
      unless liUncatchable e && liIsImplError e do throwError "an unknown identifier is uncatchable (class 3)"
      -- the message names the elaboration, not instance synthesis
      let text := liMessageText e.toMessageData
      unless text.startsWith "implementation error: the host's `elaboration` failed outside its ordinary failure" do
        throwError "the `.elab` row's head expected, got: {text}"
    | none => throwError "liApply of an unknown identifier must fail"
  trivial
/-- the printed `rc::lemmas` sugar on the port's fronts with a
lemma the port lacks — the stop a printed script with such a name reports, class 3 through `liTry` and
`liAllGoals`, its message naming the elaboration -/
example : 1 < 3 := by
  run_tac do
    match ← tryCatch (do evalTactic (← `(tactic| liAllGoals (liTry (liApply nonexistent_lemma_xyz <;> solve_goal <;> done)))); pure none) (fun e => pure (some e)) with
    | some e =>
      unless liIsImplError e do throwError "class 3 expected"
      unless (liMessageText e.toMessageData).startsWith "implementation error: the host's `elaboration` failed outside its ordinary failure" do
        throwError "the message names the elaboration, got: {liMessageText e.toMessageData}"
    | none => throwError "the probe must stop"
  decide
example : ∃ n : Nat, n = 0 := by
  liTry liApply (default : ∃ n : Nat, n = 0)  -- the compound term's pending `Inhabited` problem: class 1, absorbed
  exact ⟨0, rfl⟩

/-! ## `class_apply c` (`liClassApply`): the conclusion unified, the premise a goal, the dependent hole shelved; the
registered extern tactic of `normalize_app_nil_r` closing its goal; a non-unifying lemma refused -/

example (l : List Nat) : Normalize true (l ++ []) l := by
  run_tac normalize_app_nil_r_hint
example (f : Nat → Nat) (l : List Nat) (r : Nat) (h : ∀ p, Normalize p l.length r) :
    Normalize true (List.map f l).length r := by
  run_tac liClassApply ``normalize_fmap_length
  run_tac do
    let [g] ← getUnsolvedGoals | throwError "one goal (the premise) expected"
    let t ← instantiateMVars (← g.getType)
    unless t.isAppOfArity ``Normalize 4 && (t.getArg! 1).isMVar do throwError "the level should be a shelved hole: {t}"
  exact h true  -- the shelved level instantiated by the premise's proof, as the search would
example (l : List Nat) (h : Normalize true l l) : Normalize true l l := by
  assert_fails_with "class_apply: unable to unify" (run_tac liClassApply ``normalize_app_nil_r)
  exact h

/-! ## The `simpl` counterpart's fixpoint: the projection rule exposes a literal redex the simprocs then compute (a
counterpart class of the port's namespace) — tested in `RefinedCTest/Tactics/Reduction.lean` (the examples reach `li_simpl_ref`); the fixtures stay here under the counterpart namespace the rules read -/
class LiBox (n : Nat) where
  val : Nat
@[reducible] def liBoxInst : LiBox 0 := ⟨(1 : Nat) + 1⟩

/-! The three failure classes under each exported combinator: class 1 (an
ordinary level-0 failure) is caught — the next alternative, the else branch, the no-op — and the combinators report
their own failure when every alternative fails; classes 2 (unsupported capability: a stub, a refused shape) and 3
(implementation error: the port's own, or any host exception the port has not
translated) pass through every one of them, untouched; a host primitive's ordinary failure is class 1 only through
`liHost`'s table, its other failures class 3. -/
/-- `t` raises an exception satisfying `p` (a raw catch, outside the dictionary's combinators). -/
def raises (what : String) (p : Lean.Exception → Bool) (t : TacticM Unit) : TacticM Unit := do
  match ← tryCatch (do t; pure none) (fun e => pure (some e)) with
  | none => throwError "{what}: should raise"
  | some e => unless p e do throwError "{what}: the wrong class: {e.toMessageData}"
example : True := by
  run_tac do
    let noMatch : TacticM Unit := liNoMatch m!"no match"
    -- a host primitive's ordinary failure through the table (the host's own message head for `assumption`)
    let translated : TacticM Unit := liHost .assumption (throwError "Tactic `assumption` failed")
    let stub : TacticM Unit := liNotPorted "a stub"
    let refused : TacticM Unit := liUnsupported "a parked counterpart"
    let implErr : TacticM Unit := liImplError "a cycle bound"
    let hostErr : TacticM Unit := throwError "unknown free variable `_fvar.1`"
    -- the default: an elaboration error the port has not translated, and a primitive
    -- failing outside its table (`exact` on a mistyped name is not `assumption`'s ordinary failure)
    let untranslated : TacticM Unit := throwError "Unknown identifier `foo`"
    let outside : TacticM Unit := liHost .assumption (throwError "Unknown identifier `foo`")
    -- class 1: caught by every combinator
    for noMatch in [noMatch, translated] do
      liTry noMatch
      liFirst #[noMatch, pure ()]
      liMatch #[noMatch, pure ()]
      liTryIf noMatch (throwError "the then branch") (pure ())
      liRepeat noMatch
      liOrElse noMatch (pure ())
      raises "solve on no match" (fun e => liFailLevel e == 0 && !liUncatchable e) (liSolve noMatch)
      raises "first with every alternative failing" (fun e => !liUncatchable e) (liFirst #[noMatch, noMatch])
    -- a translated failure keeps the host's message inside, under the primitive's name
    raises "translated: the host's message kept" (fun e => liIsNoMatch e && (liMessageText e.toMessageData).startsWith "assumption: Tactic `assumption` failed") translated
    -- classes 2 and 3: uncatchable by every combinator
    let notClass1 (e : Lean.Exception) : Bool := liUncatchable e && !liIsNoMatch e
    for (name, t, isClass) in [("a stub", stub, liIsUnsupported), ("a refused shape", refused, liIsUnsupported),
        ("an implementation error", implErr, liIsImplError), ("a host internal error", hostErr, notClass1),
        ("an untranslated elaboration error", untranslated, notClass1),
        ("a host primitive failing outside its table", outside, liIsImplError)] do
      raises s!"{name} under try" isClass (liTry t)
      raises s!"{name} under first" isClass (liFirst #[t, pure ()])
      raises s!"{name} under match" isClass (liMatch #[t, pure ()])
      raises s!"{name} under tryif" isClass (liTryIf t (pure ()) (pure ()))
      raises s!"{name} under solve" isClass (liSolve t)
      raises s!"{name} under repeat" isClass (liRepeat t)
      raises s!"{name} under ||" isClass (liOrElse t (pure ()))
      raises s!"{name} under progress" isClass (liProgress t)
      raises s!"{name} under ;" isClass (liAllGoals t)
      unless liUncatchable (← tryCatch (do t; throwError "unreachable") (fun e => pure e)) do throwError "{name}: not uncatchable"
    -- a level-1 failure is neither: it escapes `first` as level 0, as upstream's does
    raises "fail 1 under first" (fun e => liFailLevel e == 0 && !liUncatchable e) (liFirst #[liFail 1 "one", pure ()])
  trivial

/-! ## The `[instance …]` notations in upstream's spelling, beside the core syntax they must not shadow -/

section
variable {GF : BundledGFunctors}

-- the core syntax: `attribute [instance …]`, `@[instance]`, a list literal — local: a global `Inhabited Nat` fixture
-- would make `(default : Nat)` `1` in every importer and the engine's `Inhabited` search would pick it;
-- the package root imports no test module either
@[reducible] def instDemo : Inhabited Nat := ⟨0⟩
attribute [local instance] instDemo
attribute [local instance 100] instDemo
@[reducible, local instance] def instDemo2 : Inhabited Nat := ⟨1⟩
example : List Nat := [1, 2]

-- upstream's fixtures (interpreter.v:771–774): a section variable, `[instance HA2 with 0%N]`
variable (A2 : Int → IProp GF)
variable (HA2 : ∀ (n : Int) (M : LiModal GF) (G : IProp GF), iprop(⌜n = 1⌝ ∗ G) ⊢ simplify_goal M (A2 n) G)
@[reducible] def HA2_inst := [instance HA2 with 0]
example : ∀ (n : Int) (M : LiModal GF), SimplifyGoal M (A2 n) (some 0) := HA2_inst A2 HA2
@[reducible] def HA2_inst' := [instance? HA2 with 0]

-- the `simpl` counterpart's examples on these fixtures (the projection rule, the connectives' `simpl never`, the Lean-only
-- class criterion, the silenced simprocs, nat `1 + 1`, `lookup`/`insert`) are in `RefinedCTest/Tactics/Reduction.lean`
-- (they reach `li_simpl_ref`)

-- a global constant (instances.v:35, `[instance @subsume_id]`) and the `as` form (instances.v:20)
@[reducible] def subsume_id_inst_test := [instance subsume_id]
example {A : Type} (P : IProp GF) (M : LiModal GF) : Subsume P M (fun _ : A => P) := subsume_id_inst_test P M
variable (M : LiModal GF) (P : IProp GF)
@[reducible] def simplify_hyp_id_inst_test := [instance simplify_hyp_id M P as SimplifyHyp P M none]
example : SimplifyHyp P M none := simplify_hyp_id_inst_test M P
@[reducible] def simplify_hyp_id_inst_test' := [instance? simplify_hyp_id M P as SimplifyHyp P M none]
end

/-! ## The `simpl` counterpart's fixpoint rule: a recursive definition of a
counterpart namespace applied to a constructor reduces as upstream's `simpl` reduces a `Fixpoint`, and stays applied
where the match is stuck; `bigSepL` (an abbreviation over `bigOpL`, upstream's notation) reduces through it; the
`simpl never` set stays, as do core's other recursive definitions (`Nat.add`, recursing on the other argument than
Coq's); the stdlib's list fixpoints at their host spellings compute on a constructor list — tested in `RefinedCTest/Tactics/Reduction.lean` (the examples reach `li_simpl_ref`) -/

/-! ## Two class holes of a `refine` sharing an unresolved
metavariable are refused before any is resolved — the `twoHoles` probe, where Coq's `refine` backtracks
from `C 2` to `C 1` to satisfy `D 1`; the refusal is not caught by `try` -/
section stop_b
class ProbeC (n : Nat) : Prop where ok : True
class ProbeD (n : Nat) : Prop where ok : True
instance probeC1 : ProbeC 1 := ⟨trivial⟩
instance probeC2 : ProbeC 2 := ⟨trivial⟩
instance probeD1 : ProbeD 1 := ⟨trivial⟩
theorem twoHoles (n : Nat) (_ : ProbeC n) (_ : ProbeD n) : True := trivial
example : True := by
  assert_fails_with "share the unresolved metavariable" (run_tac discard <| liRefine (← mkConstWithFreshMVarLevels ``twoHoles))
  assert_fails_with "share the unresolved metavariable" (run_tac liTry (discard <| liRefine (← mkConstWithFreshMVarLevels ``twoHoles)))
  trivial
theorem oneHole (n : Nat) (_ : ProbeC n) : n = n := rfl
example : (1 : Nat) = 1 := by  -- one class hole, its argument determined by the goal: no refusal, the search's hole
  assert_fails_with "No search engine registered" (run_tac discard <| liRefine (← mkConstWithFreshMVarLevels ``oneHole))
  rfl
end stop_b

/-! ## Coq's hint modes: `+` a ground argument, `!` a known head, `-`
anything — a bare unknown, a known head with unknown arguments, a fully known term -/
example : True := by
  run_tac do
    let unknown ← mkFreshExprMVar (mkConst ``Nat)
    let headKnown := mkApp (mkConst ``Nat.succ) (← mkFreshExprMVar (mkConst ``Nat))
    let known := mkApp (mkConst ``Nat.succ) (mkNatLit 1)
    let check (m : LiHintMode) (e : Expr) (expected : Bool) (what : String) : TacticM Unit := do
      unless (← m.allows e) == expected do throwError "{what}: {repr m} should {if expected then "allow" else "refuse"}"
    check .plus unknown false "a bare unknown"; check .bang unknown false "a bare unknown"; check .minus unknown true "a bare unknown"
    check .plus headKnown false "a known head with an unknown argument"; check .bang headKnown true "a known head with an unknown argument"
    check .minus headKnown true "a known head with an unknown argument"
    check .plus known true "a fully known term"; check .bang known true "a fully known term"; check .minus known true "a fully known term"
    -- the registered vectors: upstream's, read from the table (two of the typing classes, one of Lithium's)
    let m := liHintModeExt.getState (← getEnv)
    unless m.find? ``SimplifyGoal == some #[#[.plus, .plus, .bang, .minus]] do throwError "SimplifyGoal's vector"
    -- cumulative modes: stdpp's two vectors on `TCForall2`, a goal passing under either
    unless m.find? ``TCForall2 == some #[#[.bang, .bang, .bang, .bang, .minus], #[.bang, .bang, .bang, .minus, .bang]] do
      throwError "TCForall2's vectors"
    unless m.find? ``TCExists == some #[#[.bang, .bang, .bang]] do throwError "TCExists's vector"
    unless m.find? ``Decidable == some #[#[.bang]] do throwError "Decidable's vector (Decision !)"
    unless m.find? ``Iris.BI.Persistent == some #[#[.plus, .minus, .bang]] do throwError "Persistent's vector at the counterpart's layout"
    let unknown ← mkFreshExprMVar (some (mkConst ``Nat))
    let known := mkConst ``Nat.zero
    let vs := (m.find? ``TCForall2).get!
    unless ← liHintModesAllow vs #[known, known, known, unknown, known] do throwError "the first list unknown should pass under the second vector"
    unless ← liHintModesAllow vs #[known, known, known, known, unknown] do throwError "the second list unknown should pass under the first vector"
    unless !(← liHintModesAllow vs #[known, known, known, unknown, unknown]) do throwError "both lists unknown should be refused by both vectors"
    unless ← liHintModesAllow #[] #[unknown] do throwError "a class with no vector is unconstrained"
  trivial

/-! ## The `simpl` counterpart's `match` rule: a non-recursive definition whose
`match` is on a constructor computes to the branch; on a variable it stays (the typing fixtures `is_int_ot`, `ot_layout`
are `AutomationTests`', this package not importing them) — tested in `RefinedCTest/Tactics/Reduction.lean` (the examples reach `li_simpl_ref`); the fixtures stay here under the counterpart namespace the rules read -/
/-- A fixture under a counterpart namespace: a non-recursive definition by `match` (upstream's `is_int_ot` shape). -/
def matchFixture : Option Nat → Nat
  | some n => n + 1
  | none => 0

/-! ## The `simpl` counterpart on the stdlib's list fixpoints: Coq's `simpl`
computes `[a] ++ [b]`, `length [a; b]`, `map S [a]`, `zip [a] [b]`, `fold_right`/`fold_left` on literal lists and
`(zip [a] [b]).*2`, and leaves `l ++ []`, `l2.*2`, `length l`, `n + 1` (probed under upstream's `coqc`); `S n + 1` stays here where
Coq's `simpl` gives `S (n + 1)` — the `Nat.add` counterpart difference on another shape,
recorded on the `simpl` row — tested in `RefinedCTest/Tactics/Reduction.lean` (the examples reach `li_simpl_ref`) -/

/-! ## No error recovery anywhere: an error raised inside term elaboration
under `liMatch`, `liRepeat`, `liProgress` (and `liFirst`) fails the arm, never closes the goal by `sorryAx` -/
example : (1 : Nat) = 1 := by
  assert_fails_with "Unknown identifier" (run_tac liMatch #[evalTactic (← `(tactic| exact this_name_does_not_exist))])
  assert_fails_with "Unknown identifier" (run_tac liProgress (evalTactic (← `(tactic| exact this_name_does_not_exist))))
  assert_fails_with "Insufficient number of fields" (run_tac liMatch #[evalTactic (← `(tactic| exact ⟨_, _⟩))])
  -- an untranslated elaboration error is class 3: `repeat` raises it, never absorbs it
  assert_fails_with "Unknown identifier" (run_tac liRepeat (evalTactic (← `(tactic| exact this_name_does_not_exist))))
  run_tac do unless (← getUnsolvedGoals).length == 1 do throwError "the goal should stay open"
  rfl

/-! ## βζ before ι in the `simpl` counterpart's `match` rule: a `let`-bodied
definition computes on a constructor as upstream's `simpl` (`simpl underLet (Some 1)` gives `2 = 2` there) — tested in `RefinedCTest/Tactics/Reduction.lean` (the examples reach `li_simpl_ref`); the fixtures stay here under the counterpart namespace the rules read -/
def underLet (o : Option Nat) : Nat :=
  let z := 1
  match o with
  | some n => n + z
  | none => z

/-! ## The `simpl` counterpart leaves a `match` on a variable of a structure type folded:
Coq's `simpl` has no η for `prod` or `unit`, so the passes run with the host's structure η off; on a
constructor the `match` computes. The field-less pattern `fun (() : Unit) => e` is the host elaborator's business,
not the counterpart's: it drops the `match` (`isMatchUnit?`) when the discriminant's type is known, as the spec notation's
ascription makes it, so `∃ () : unit, …` reaches `liExist` as `∃ x : Unit, e` with `x` unused — recorded on the `simpl`
row; the shape probed here — tested in `RefinedCTest/Tactics/Reduction.lean` (the examples reach `li_simpl_ref`); the fixtures stay here under the counterpart namespace the rules read -/
def pairMatch (P : Nat × Nat → Prop) : Nat × Nat → Prop := fun ((a, b) : Nat × Nat) => P (a, b)
def unitMatch (P : Unit → Prop) : Unit → Prop := fun (() : Unit) => P ()

/-! ## The `simpl` counterpart computes a lookup in a literal map: upstream's
`simpl` reduces `list_to_map [("a", v); ("b", 2)] !! "a"` on the literal (as `struct_test` needs); here the host's
`whnf` of the closed lookup on the port's map counterpart, kept when it is `some`/`none` — the value a variable; a variable
map or a variable key stays — tested in `RefinedCTest/Tactics/Reduction.lean` (the examples reach `li_simpl_ref`) -/


/-! The section "`constructor`/`split` through the quantified inductive" is in
`RefinedCTest/Tactics/Structural.lean`: its `done` example reaches the `fast_done` extension point. -/
/-! `t₁ || t₂` reports `t₂`'s failure (`liOrElse`) -/
elab "orelse_probe" : tactic => liOrElse (liFail 0 "first") (liFail 0 "second")
example : True := by
  assert_fails_with "second" orelse_probe
  trivial
/-! `progress` sees a change confined to the context — its example (`reduce_closed`) is in
`RefinedCTest/Tactics/Reduction.lean` -/

/-! ## The `simpl` counterpart on a decided `if`: `ite`/`dite`/`decide`
whose `Decidable` instance computes reduce (Coq's `simpl` on `if bool_decide (true = true) then … else …`, probed);
on a variable they stay — tested in `RefinedCTest/Tactics/Reduction.lean` (the examples reach `li_simpl_ref`) -/

/-! ## The shelf and Coq's `Unshelve` (the dictionary's "Shelving"
entry): the shelved goals come back in shelving order — not creation order — at the end of the goal list, synthetic-opaque,
the shelf then empty; a shelved goal solved meanwhile stays solved, one aliased by `clear` comes back as its alias
(Coq's `advance`); a hole no site shelved follows the shelf, in creation order; `unshelve tac` reads its own frame. Each
example starts from an empty shelf (the extension's state is the elaboration branch's). -/
/-- The goal list's targets as the numerals of their left sides (`n = n`), for the order checks. -/
def goalNumerals : TacticM (List (Option Nat)) := do
  (← getUnsolvedGoals).mapM fun g => do return ((← instantiateMVars (← g.getType)).getArg! 1).nat?
/-- The main goal split by `And.intro` into its two conjuncts, in creation order. -/
def splitAnd : TacticM (MVarId × MVarId) := do
  let [a, b] ← liSimpleNotypeclassesRefine (← mkConstWithFreshMVarLevels ``And.intro) | throwError "two goals expected"
  return (a, b)
/-- Shelving order, not creation order: the second conjunct shelved first comes back first; synthetic-opaque; the shelf
emptied. -/
example : (1 = 1) ∧ (2 = 2) := by
  run_tac do
    liShelfClear
    let (a, b) ← splitAnd
    setGoals [b]; liShelve
    setGoals [a]; liShelve
    unless (← getUnsolvedGoals).isEmpty do throwError "both shelved"
  Unshelve
  run_tac do
    unless (← goalNumerals) == [some 2, some 1] do throwError "the shelving order: {← goalNumerals}"
    for g in ← getUnsolvedGoals do unless (← g.getKind) matches .syntheticOpaque do throwError "a goal brought back is synthetic-opaque"
    unless (← liShelfAll).isEmpty do throwError "the shelf is emptied by Unshelve"
  all_goals rfl
/-- At the end of the focused goals (`comb @ l`): the shelf's goals after the list's; a second `Unshelve` on the empty
shelf changes nothing. -/
example : (1 = 1) ∧ (2 = 2) ∧ (3 = 3) := by
  run_tac do
    liShelfClear
    let (a, bc) ← splitAnd
    setGoals [bc]
    let (b, c) ← splitAnd
    setGoals [b]; liShelve
    setGoals [a, c]
  Unshelve
  run_tac do unless (← goalNumerals) == [some 1, some 3, some 2] do throwError "the order: {← goalNumerals}"
  Unshelve
  run_tac do unless (← goalNumerals) == [some 1, some 3, some 2] do throwError "a second Unshelve: {← goalNumerals}"
  all_goals rfl
/-- A shelved goal solved meanwhile does not come back; one aliased by `clear` comes back as the alias. -/
example (_h : True) : (1 = 1) ∧ (2 = 2) ∧ (3 = 3) := by
  run_tac do
    liShelfClear
    let (a, bc) ← splitAnd
    setGoals [bc]
    let (b, c) ← splitAnd
    setGoals [b]; liShelve
    setGoals [c]; liShelve
    b.assign (← mkEqRefl (mkNatLit 2))
    let c' ← c.clear (← c.withContext do return (← getLocalDeclFromUserName `_h).fvarId)
    setGoals [a]
    unless (← liShelfAll) == #[b, c] do throwError "the shelf holds the two as shelved"
    unless (← liAdvance c) == some c' do throwError "advance follows the alias"
    unless (← liAdvance b) == none do throwError "advance drops a solved goal"
  Unshelve
  run_tac do
    let [_, g] ← getUnsolvedGoals | throwError "the alias alone comes back: {← goalNumerals}"
    unless (← goalNumerals) == [some 1, some 3] do throwError "the alias's statement: {← goalNumerals}"
    if ← g.withContext do return (← getLCtx).any fun d => d.userName == `_h then throwError "the alias has `_h` cleared"
  all_goals rfl
/-- A hole no site shelved (a host tactic's own, dropped from the list) follows the shelf; several, in creation order. -/
example : (1 = 1) ∧ (2 = 2) ∧ (3 = 3) := by
  run_tac do
    liShelfClear
    let (a, bc) ← splitAnd
    setGoals [bc]
    let (_b, c) ← splitAnd
    setGoals [c]; liShelve
    setGoals [a]  -- `b` dropped, never shelved
  Unshelve
  run_tac do unless (← goalNumerals) == [some 1, some 3, some 2] do throwError "the shelf, then the rest: {← goalNumerals}"
  all_goals rfl
example : (1 = 1) ∧ (2 = 2) ∧ (3 = 3) := by
  run_tac do
    liShelfClear
    let (a, bc) ← splitAnd
    setGoals [bc]
    let (_b, _c) ← splitAnd
    setGoals [a]  -- `b` and `c` dropped, never shelved: creation order
  Unshelve
  run_tac do unless (← goalNumerals) == [some 1, some 2, some 3] do throwError "creation order: {← goalNumerals}"
  all_goals rfl
/-- `unshelve tac` reads the frame `tac` shelved into, at the front of the list; the outer shelf is untouched. -/
example : (1 = 1) ∧ (2 = 2) ∧ (3 = 3) := by
  run_tac do
    liShelfClear
    let (a, bc) ← splitAnd
    setGoals [bc]
    let (b, c) ← splitAnd
    setGoals [a]; liShelve
    setGoals [b, c]
    liUnshelve liShelve  -- `b` shelved into the frame and brought back at once
    unless (← goalNumerals) == [some 2, some 3] do throwError "the frame's goal at the front: {← goalNumerals}"
    unless (← liShelfAll) == #[a] do throwError "the outer shelf untouched: {(← liShelfAll).size}"
  Unshelve
  run_tac do unless (← goalNumerals) == [some 2, some 3, some 1] do throwError "then the outer shelf: {← goalNumerals}"
  all_goals rfl
/-- A refine's dependent hole is on the shelf (Coq's `shelve_unifiable`) and comes back when nothing instantiates it. -/
example : ∃ n : Nat, n = 2 := by
  run_tac do
    liShelfClear
    let [g] ← liNotypeclassesRefine (← mkConstWithFreshMVarLevels ``Exists.intro) | throwError "the one goal `?w = 2`"
    unless (← liShelfAll).size == 1 do throwError "the witness on the shelf: {(← liShelfAll).size}"
    -- the goal closed by a bare assignment (no unification: the witness stays open), then dropped from the list
    g.assign (← mkEqRefl (mkNatLit 2))
    setGoals []
  Unshelve
  run_tac do
    let [w] ← getUnsolvedGoals | throwError "the witness comes back: {(← getUnsolvedGoals).length}"
    unless (← instantiateMVars (← w.getType)).isConstOf ``Nat do throwError "the witness's type: {← w.getType}"
  exact 2

/-! ## The shelf keyed
by the proof root — a nested block's `Unshelve` clears its own entries alone (E5); an aliased goal's last occurrence
kept, Coq's `undefined` (E2); `unshelve tac` reading its frame against every listed goal (E6) -/
/-- E2: the shelf `[a, b, a']` with `a := a'` (an alias by `clear`): Coq's fold from the right keeps the last occurrence,
so `b` comes before `a'`. -/
example (_h : True) : (1 = 1) ∧ (2 = 2) := by
  run_tac do
    liShelfClear
    let (a, b) ← splitAnd
    setGoals [a]; liShelve
    setGoals [b]; liShelve
    let a' ← a.clear (← a.withContext do return (← getLocalDeclFromUserName `_h).fvarId)
    liShelfAdd #[a']
    setGoals []
    unless (← liShelfAll).size == 3 do throwError "three entries: {(← liShelfAll).size}"
  Unshelve
  run_tac do unless (← goalNumerals) == [some 2, some 1] do throwError "the last occurrence kept: {← goalNumerals}"
  all_goals rfl
/-- E5: an inner block (`refine (by …)`) shelving its witness and running `Unshelve` brings back its own entry and leaves
the outer proof's entry on the outer proof's shelf. -/
example : (1 = 1) ∧ (∃ n : Nat, n = 2) := by
  run_tac do
    liShelfClear
    let (a, b) ← splitAnd
    setGoals [a]; liShelve
    setGoals [b]
  refine (by
    run_tac do
      let [g] ← liNotypeclassesRefine (← mkConstWithFreshMVarLevels ``Exists.intro) | throwError "the one goal"
      unless (← liShelfAll).size == 1 do throwError "the inner proof's shelf holds its witness alone: {(← liShelfAll).size}"
      g.assign (← mkEqRefl (mkNatLit 2))
      setGoals []
    Unshelve
    run_tac do
      unless (← getUnsolvedGoals).length == 1 do throwError "the inner Unshelve brings back the witness alone"
    exact 2)
  run_tac do
    unless (← liShelfAll).size == 1 do throwError "the outer entry survives the inner Unshelve: {(← liShelfAll).size}"
    unless (← getUnsolvedGoals).isEmpty do throwError "the outer list is empty before Unshelve"
  Unshelve
  run_tac do unless (← goalNumerals) == [some 1] do throwError "the outer goal back from the outer shelf: {← goalNumerals}"
  rfl
/-- E6: `unshelve tac` with two listed goals, `tac` shelving the second: the frame's goal comes back at the front
(Coq's `with_shelf` over the whole list). -/
example : (1 = 1) ∧ (2 = 2) := by
  run_tac do
    liShelfClear
    let (a, b) ← splitAnd
    setGoals [a, b]
    liUnshelve (do setGoals [b]; liShelve; setGoals [a])
    unless (← goalNumerals) == [some 2, some 1] do throwError "the second listed goal's shelved term read: {← goalNumerals}"
    unless (← liShelfAll).isEmpty do throwError "the frame popped: {(← liShelfAll).size}"
  all_goals rfl

/-! ## The combinators' fronts: `liRepeat t`, `liTry t`, `liAllGoals t` — a class-2 and a class-3
exception through each, uncatchable; a level-0 failure handled as Ltac's `repeat` and `try` handle it (`repeat` stops,
`try` succeeds) and as Coq's `all: t` propagates it -/
elab "raise_class2" : tactic => liUnsupported m!"a stub"
elab "raise_class3" : tactic => liImplError m!"a defect"
elab "fail_level0" : tactic => liNoMatch m!"no match"
/-- `t` must raise with class 2, through whatever wraps it. -/
elab "assert_class2 " t:tactic : tactic => do
  match ← tryCatch (do evalTactic t; pure (none : Option Exception)) (fun e => pure (some e)) with
  | some e => unless liIsUnsupported e do throwError "class 2 expected through the front, got {e.toMessageData}"
  | none => throwError "class 2 expected through the front: the tactic succeeded"
/-- `t` must raise with class 3. -/
elab "assert_class3 " t:tactic : tactic => do
  match ← tryCatch (do evalTactic t; pure (none : Option Exception)) (fun e => pure (some e)) with
  | some e => unless liIsImplError e do throwError "class 3 expected through the front, got {e.toMessageData}"
  | none => throwError "class 3 expected through the front: the tactic succeeded"
/-- `t` must raise with class 1 (a level-0 failure propagated). -/
elab "assert_class1 " t:tactic : tactic => do
  match ← tryCatch (do evalTactic t; pure (none : Option Exception)) (fun e => pure (some e)) with
  | some e => unless liIsNoMatch e do throwError "class 1 expected, got {e.toMessageData}"
  | none => throwError "class 1 expected: the tactic succeeded"
example : True ∧ True := by
  assert_class2 liRepeat raise_class2
  assert_class3 liRepeat raise_class3
  liRepeat fail_level0  -- Ltac's `repeat`: a level-0 failure ends the loop, zero iterations
  assert_class2 liTry raise_class2
  assert_class3 liTry raise_class3
  liTry fail_level0  -- Ltac's `try`: the failure absorbed, the goal as it was
  -- Coq's `fail` in a transcribed script is the front `liFail`: level 0
  -- caught by `try` and `repeat`, a level-1 `fail` passing through `first` as level 0 and caught outside; the host's
  -- own `fail` is no counterpart of Coq's — it is not a level-0 failure, so `liTry` lets it through
  liTry liFail 0 "a level-0 failure"
  liRepeat liFail 0 "a level-0 failure"
  assert_class1 liFail 0 "a level-0 failure"
  run_tac liTry (liFirst #[liFail 1 "level one", liFail 0 "never reached: the level-1 failure escapes `first`"])
  run_tac do
    match ← tryCatch (do evalTactic (← `(tactic| liTry fail)); pure (none : Option Exception)) (fun e => pure (some e)) with
    | some e => if liIsNoMatch e then throwError "the host's `fail` must not be a level-0 failure"
    | none => throwError "the host's `fail` must propagate through `liTry`"
  assert_class2 liAllGoals raise_class2
  assert_class3 liAllGoals raise_class3
  assert_class1 liAllGoals fail_level0  -- Coq's `all: t` fails when `t` fails on a goal
  run_tac do unless (← getUnsolvedGoals).length == 1 do throwError "the goal untouched by the probes"
  liAllGoals constructor
  run_tac do unless (← getUnsolvedGoals).length == 2 do throwError "`liAllGoals constructor` splits the conjunction: {(← getUnsolvedGoals).length}"
  liAllGoals trivial
/-- `liRepeat` with progress: `constructor` on a nested conjunction, three steps, then its no-match ends the loop. -/
example : True ∧ (True ∧ True) := by
  liRepeat constructor
  run_tac do unless (← getUnsolvedGoals).length == 0 do throwError "liRepeat constructor closes the conjunction of `True`s: {(← getUnsolvedGoals).length}"
/-- A `<;>` chain is one tactic for the front: the chain's second step runs on every goal the first left. -/
example : True ∧ True := by
  liAllGoals constructor <;> trivial

/-! ## `change_no_check`: no conversion check at the step, the kernel's at the
declaration — a convertible change closes as it should; an unconvertible one is refused where Coq's is refused at
`Qed`, at the declaration, noisily -/
section change_no_check
example : 2 + 2 = 4 := by
  run_tac do liChangeNoCheck (← mkEq (mkNatLit 4) (mkNatLit 4))
  rfl
/--
error: (kernel) application type mismatch
  id (Eq.refl 3)
argument has type
  3 = 3
but function has type
  2 = 3 → 2 = 3
-/
#guard_msgs in
theorem change_no_check_refused : 2 = 3 := by
  run_tac do liChangeNoCheck (← mkEq (mkNatLit 3) (mkNatLit 3))
  rfl
end change_no_check

/-! ## A pattern's named hole carries its type: the untyped
`?f _ ∧ ?f _` is refused at registration — its applications would reopen as two bare holes, matching
`wrap 1 ∧ wrap2 1 2` where Coq's pattern refuses — and the typed `(?g : Nat → Prop) _ ∧ ?g _` keeps the sharing -/
section pattern_holes
class FOF (P : Prop) : Prop where
def wrap (_n : Nat) : Prop := True
def wrap2 (_a _b : Nat) : Prop := True
/--
error: li_hint_extern: the pattern of `RefinedC.Lithium.Tests.fof_untyped_hint` leaves 2 postponed hole(s) (`?f _`, `?f _`): a named hole in a pattern must carry its type (`(?f : A → Prop) _`), or its applications lose their sharing
-/
#guard_msgs in
@[li_hint_extern 1 (FOF (?f _ ∧ ?f _))]
def fof_untyped_hint : TacticM Unit := pure ()
@[li_hint_extern 1 (FOF ((?g : Nat → Prop) _ ∧ ?g _))]
def fof_typed_hint : TacticM Unit := pure ()
example : True := by
  run_tac do
    let some e := (liHintExternExt.getState (← getEnv)).find? (·.decl == ``fof_typed_hint)
      | throwError "the typed pattern should be registered"
    let (_, _, pat) ← openAbstractMVarsResult e.pattern
    let_expr FOF body := pat.consumeMData | throwError "the pattern should be `FOF _`: {pat}"
    let some (l, r) := (if body.consumeMData.isAppOfArity ``And 2 then some (body.getArg! 0, body.getArg! 1) else none)
      | throwError "the pattern's body should be a conjunction: {body}"
    unless l.getAppFn.isMVar && l.getAppFn == r.getAppFn do
      throwError "the two conjuncts should share their head hole: {l} and {r}"
  trivial
end pattern_holes

/-! ## Type inference under the all-opaque database: a witness and two shapes. Under the
all-opaque database the host's own type inference — `isDefEqProofIrrel`'s `inferForallType`, `getLevel`'s `whnfD` on
`HMul.hMul`'s codomain binder `γ : outParam (Type w)` — runs inside `inferTypeImp`'s `withInferTypeConfig`, where
`liWithHintDbUnify`'s mark is reset and Lean's rule unfolds `outParam`: `2 * 3 =?= ↑6` over `Int` is false with no
exception under `solve_protected_eq_db`, true under
`typeclass_instances`. -/
example : True := by
  run_tac do
    let lhs ← mkAppM ``HMul.hMul #[mkIntLit 2, mkIntLit 3]
    let rhs ← mkAppOptM ``Nat.cast #[some (mkConst ``Int), none, some (mkNatLit 6)]
    if ← liUnifyCore lhs rhs `solve_protected_eq_db then throwError "the witness: false under the all-opaque database (no exception)"
    unless ← liUnifyCore lhs rhs `typeclass_instances do throwError "the control: true under typeclass_instances"
  trivial
/-- a sort-level abbreviation: `getLevel` sees through it on the type check's path (the gate's reset) -/
abbrev UnifyProbeUniv := Type
/-- `hyp_early_alloc_contig`'s shape at the `memset` call: a
location `l : loc` — `loc` the abbreviation of the pair `prov × addr` (`RefinedC/Caesium/loc.lean:61`) — against
`?c EX : prov × addr` unifies under the all-opaque database, the types' conversion being full (Lean's rule on the type
check); the shape on a stand-in here (`UnifyProbeLoc := Nat × Nat`, the module not importing the semantics) -/
abbrev UnifyProbeLoc := Nat × Nat
example (l : UnifyProbeLoc) : True := by
  have hl := l
  run_tac withMainContext do
    let c ← mkFreshExprMVar (← mkArrow (mkConst ``Unit) (← mkAppM ``Prod #[mkConst ``Nat, mkConst ``Nat]))
    withLocalDecl `EX .default (mkConst ``Unit) fun ex => do
      unless ← liUnifyCore (← getLocalDeclFromUserName `hl).toExpr (mkApp c ex) `solve_protected_eq_db do
        throwError "contig's shape: `l : loc` against `?c EX : prov × addr` must unify (the types' conversion full)"
    -- a sort-level abbreviation on the type check's path: the pattern assignment's type check sees the sort
    let f ← mkFreshExprMVar (← mkArrow (mkConst ``UnifyProbeUniv) (mkConst ``Nat))
    withLocalDecl `A .default (mkConst ``UnifyProbeUniv) fun a => do
      unless ← liUnifyCore (mkNatLit 1) (mkApp f a) `solve_protected_eq_db do
        throwError "a sort-level abbreviation on the type check's path"
  trivial

/-! ## The fronts over the host's primitives a hole calls: each runs the
host's tactic as the hole spells it, its ordinary failure class 1 (absorbed by `liTry`), anything else class 3
(uncatchable by `liTry`); `liFirst` the port's combinator over the host's `first` syntax. -/
section hole_fronts

/-- `t` must fail with a class-1 (level 0) failure: `liTry` absorbs it; the state restored as the combinators restore it
(the message log included: the host's abort logs its error before throwing) -/
elab "assert_level0 " t:tactic : tactic => do
  let s ← saveState
  let r ← tryCatch (do withoutRecover (evalTactic t); pure none) (fun e => pure (some e))
  s.restore
  match r with
  | some e => unless liIsNoMatch e do throwError "assert_level0: not class 1: {e.toMessageData}"
  | none => throwError "assert_level0: the tactic succeeded"
/-- `t` must fail uncatchably (class 2 or 3); the state restored -/
elab "assert_uncatchable " t:tactic : tactic => do
  let s ← saveState
  let r ← tryCatch (do withoutRecover (evalTactic t); pure none) (fun e => pure (some e))
  s.restore
  match r with
  | some e => unless liUncatchable e do throwError "assert_uncatchable: catchable: {e.toMessageData}"
  | none => throwError "assert_uncatchable: the tactic succeeded"

def holeProbeConst : Nat := 7

-- liRw: the host's `rw` with its rule list and location; no occurrence class 1; an unknown lemma class 3
example (n : Nat) (h : n + 0 = 1) : n = 1 := by
  liRw [Nat.add_zero] at h
  assert_level0 liRw [Nat.mul_zero]
  liTry liRw [Nat.mul_zero]
  assert_uncatchable liRw [nonexistent_rw_lemma_xyz]
  exact h
-- liSimp: the host's `simp` with `only`, a lemma list and a location; no progress class 1
example (n : Nat) (h : n + 0 = 1) : n * 1 = 1 := by
  liSimp only [Nat.add_zero] at h
  assert_level0 liSimp only [Nat.add_zero] at h
  liTry liSimp only [Nat.add_zero] at h
  liSimp only [Nat.mul_one]
  exact h
-- liOmega: the host's `omega`; a goal it cannot prove class 1 (a non-arithmetic goal: "omega could not prove the goal")
example (n : Nat) (h : n < 3) : n ≤ 2 := by
  liOmega
example (P : Prop) : P ∨ ¬ P := by
  assert_level0 liOmega
  liTry liOmega
  exact Classical.em P
-- liExact: the host's `exact`; a mismatch class 1, the host's abort on a placeholder class 1 (as Coq's `exact (c _)`)
example (n : Nat) (h : n = 1) : n = 1 := by
  assert_level0 liExact (0 : Nat)
  liTry liExact (0 : Nat)
  assert_level0 liExact (Nat.le_refl _)
  liExact h
-- liRefine: the host's `refine` with `?_` holes; a mismatch class 1, an unsynthesizable placeholder class 1
example : ∃ n : Nat, n = 3 := by
  assert_level0 liRefine (⟨_, _⟩ : Nat × Nat)
  assert_level0 liRefine (fun x => x) _
  liRefine ⟨3, ?_⟩
  rfl
-- liUnfold: the host's `unfold`; nothing to unfold class 1 (Coq's `unfold` would do nothing: recorded)
example : holeProbeConst = 7 := by
  assert_level0 liUnfold Nat.add
  liUnfold holeProbeConst
  rfl
-- liConstructor: the host's `constructor`; no applicable constructor class 1
example (n : Nat) (h : n = 1) : n = 1 := by
  assert_level0 liConstructor
  liTry liConstructor
  exact h
example (n : Nat) (h : n = 1) : n = 1 ∧ True := by
  liConstructor
  liAllGoals (liFirst | liExact h | liConstructor)
-- liCongr: the host's `congr`, with and without a depth (the host closes the subgoals it can — `a = b` from the
-- context here — so nothing is left)
example (f : Nat → Nat) (a b : Nat) (h : a + 0 = b) : f a = f b := by
  liCongr 1
example (f : Nat → Nat) (a b : Nat) (h : a + 0 = b) : f a = f b := by
  liCongr
-- liFirst: the port's combinator over the host's `first` syntax — the first alternative not failing at level 0; a
-- class 3 inside an alternative escapes (the host's `first` would try the next)
example (n : Nat) (h : n = 1) : n = 1 := by
  liFirst | liExact (0 : Nat) | liExact h
example (n : Nat) (h : n = 1) : n = 1 := by
  -- The fallback is intentionally unevaluated: the preceding error must escape.
  run_tac do
    evalTactic (← `(tactic| assert_uncatchable liFirst | liRw [nonexistent_rw_lemma_xyz] | liExact h))
  exact h
-- the holes' `eexists _`/`exists 5` spelled `liRefine ⟨…⟩`/`liExact ⟨…⟩` on a side condition that is no existential:
-- the host's anonymous-constructor refusal is class 1 — Coq's
-- `refine (ex_intro _ _ _)`/`exact (ex_intro _ 5 _)` fail at level 0 there
-- and `try` absorbs it
example (a : Int) : a < a + 1 := by
  assert_level0 liRefine ⟨_, ?_⟩
  assert_level0 liExact ⟨5, Eq.refl (5 : Int)⟩
  liTry (liRefine ⟨_, ?_⟩)
  liTry (liExact ⟨5, Eq.refl (5 : Int)⟩)
  omega
-- liEexists / liExists t: the port's `eexists` counterpart behind tactic fronts (Coq's `eexists`/`exists t`); with no
-- counterpart registered (this module: the port alone) each fails closed as unsupported, class 2
example : ∃ n : Nat, n = 5 := by
  assert_uncatchable liEexists
  assert_uncatchable liExists 5
  exact ⟨5, rfl⟩
-- liDestructTerm on a term that is not a variable: the counterpart's;
-- with none registered it fails closed, class 2
example (f : Nat → List Nat) (n : Nat) : (f n).length = 0 ∨ 0 < (f n).length := by
  assert_uncatchable (run_tac withMainContext do
    discard <| liDestructTerm (mkApp (mkFVar (← getLocalDeclFromUserName `f).fvarId) (mkFVar (← getLocalDeclFromUserName `n).fvarId)) .pair)
  omega

end hole_fronts

/-! ### stdpp's `Z` `simpl never` registrations (`numbers.v:512–536`)

The table's entries for stdpp's `Z` directives, at the dictionary's spellings (`proof_state.lean`'s block): the
registration asserted for each, failing closed on one the table does not hold. The `simpl` counterpart's reading of the
table is the counterparts'. -/
section z_simpl_never

open Command in
/-- Each constant registered `simpl never`, or an error naming the first that is not. -/
elab "assert_simpl_never " cs:ident* : command => do
  for c in cs do
    let n ← resolveGlobalConstNoOverload c
    unless liSimplNever (← getEnv) n do throwErrorAt c "simpl never: {n} is not registered"

assert_simpl_never RefinedC.Caesium.Z.pred RefinedC.Caesium.Z.succ RefinedC.Caesium.Z.of_nat RefinedC.Caesium.Z.to_nat Int.toNat RefinedC.Caesium.Z.pow Int.pow
  RefinedC.Caesium.Z.div Int.fdiv RefinedC.Caesium.Z.modulo Int.fmod RefinedC.Caesium.Z.quot Int.tdiv RefinedC.Caesium.Z.rem Int.tmod
  RefinedC.Caesium.Z.shiftl RefinedC.Caesium.Z.shiftr RefinedC.Caesium.Z.lor FromMathlib.Int.lor RefinedC.Caesium.Z.land FromMathlib.Int.land
  RefinedC.Caesium.Z.lxor FromMathlib.Int.xor RefinedC.Caesium.Z.lnot Int.not RefinedC.Caesium.Z.testbit

/-- error: simpl never: Int.add is not registered -/
#guard_msgs in
assert_simpl_never RefinedC.Caesium.Z.quot Int.add

end z_simpl_never

end RefinedC.Lithium.Tests
