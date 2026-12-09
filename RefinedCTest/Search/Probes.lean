import RefinedC.Search.Register

set_option RefinedC.Search.trace true   -- the trace recorded for the tests (off by default, as Coq's debug is)

/-!
# The search engine's probes as Lean tests: Coq's `typeclasses eauto` debug traces of small probes
on local classes, the engine's trace compared line by line (metavariable names and the test namespace normalised).
Tests, never proofs: a failing `example` fails the build. The net hands the search Coq's
candidates, so every "N possibilities" is upstream's figure.
-/

namespace RefinedC.Search.Tests
open Lean Meta Elab Tactic RefinedC.Lithium RefinedC.Search

/-! This module's registrations are at their declarations (every `attribute [instance]` right after its definition,
every extern at its own): declared, so the probes' cross-kind ties within this module read the one registration
sequence (`RefinedCTest/Search/RegistrationShapes.lean` is the module without the declaration, where such a tie refuses). -/
li_engine_registrations_at_declaration

/-- Every `?name` (`?m.123`, `?n`, `?m`) → `?_`. -/
def normMVars (s : String) : String :=
  match s.splitOn "?" with
  | [] => s
  | first :: rest => first ++ String.join (rest.map fun piece =>
      "?_" ++ String.ofList (piece.toList.dropWhile fun c => c.isAlphanum || c == '.' || c == '_'))

def normalise (ns : String) (l : String) : String := normMVars (l.replace ns "")

/-- The engine on the class goal `goal`: the result (solved or not) and the trace as expected. -/
def checkSearch (ns : String) (goal : Expr) (expected : Array String) (solved : Bool := true)
    (db : Name := `typeclass_instances) : TacticM Unit := withMainContext do  -- the hooks' contract
  resetTrace
  let r ← searchFirst db goal
  let got := (← traceLines).map (normalise ns)
  unless r.isSome == solved do
    throwError "solved: {r.isSome}, expected {solved}; trace:\n{String.intercalate "\n" got.toList}"
  unless got == expected do
    throwError "trace:\n{String.intercalate "\n" got.toList}\nexpected:\n{String.intercalate "\n" expected.toList}"

/-- The loop with an explicit context (the depth limit); the registration sequence filled in. -/
def checkSolve (ns : String) (ctx : Ctx) (goal : Expr) (expected : Array String) (solved : Bool := true) :
    TacticM Unit := withMainContext do
  let ctx := { ctx with regOrder := ← registrationOrder }
  resetTrace
  let s ← saveState
  let g ← mkFreshExprMVar goal (kind := .syntheticOpaque)
  let ok ← solve ctx g.mvarId! 1 [1] (pure true)
  s.restore
  let got := (← traceLines).map (normalise ns)
  unless ok == solved do throwError "solved: {ok}, expected {solved}; trace:\n{String.intercalate "\n" got.toList}"
  unless got == expected do
    throwError "trace:\n{String.intercalate "\n" got.toList}\nexpected:\n{String.intercalate "\n" expected.toList}"

/-- The hint kind and unstated cost of a constant's type. -/
def checkKind (n : Name) (kind : HintKind) (cost : Nat) : TacticM Unit := do
  let (k, c) ← kindOfType (← getConstInfo n).type
  unless k == kind && c == cost do throwError "{n}: kind {repr k} cost {c}, expected {repr kind} {cost}"

/-! ## The kinds, the unstated cost, the order by cost then recency -/
namespace P01
class C (n : Nat) : Type where c : Unit
class D (n : semiOutParam Nat) : Prop where d : True  -- `semiOutParam`: a premise `D ?m` is posed with a hole and the search assigns it (the Coq shape of `i4`); so below
@[li_instance] instance (priority := 1001 - 0) i1 : C 0 := ⟨()⟩
@[li_instance] instance (priority := 1001 - 0) i2 (n : Nat) : C n := ⟨()⟩
@[li_instance] instance (priority := 1001 - 1) i3 (n : Nat) [D n] : C n := ⟨()⟩
@[li_instance] instance (priority := 1001 - 2) i4 (n m : Nat) [D m] : C n := ⟨()⟩
/-- `i5`: an unmentioned binder is a premise (cost 1); a plain definition, since Lean refuses it as an instance. -/
@[reducible] def i5 (n _m : Nat) : C n := ⟨()⟩
@[li_instance] instance (priority := 1001 - 7) i6 : C 0 := ⟨()⟩
@[li_instance] instance (priority := 1001 - 0) j1 : C 3 := ⟨()⟩
@[li_instance] instance (priority := 1001 - 0) j2 : C 3 := ⟨()⟩
-- a binder determined through another's type is not missing
@[li_instance] instance (priority := 1001 - 0) iFin (n : Nat) (v : Fin n) : C v.val := ⟨()⟩
example : True := by
  run_tac do
    checkKind ``i1 .exact 0; checkKind ``i2 (.apply false) 0; checkKind ``i3 (.apply false) 1
    checkKind ``i4 (.apply true) 2; checkKind ``i5 (.apply false) 1; checkKind ``iFin (.apply false) 0
    checkSearch "RefinedC.Search.Tests.P01." (mkApp (mkConst ``C) (mkNatLit 3))
      #["1: looking for (C 3) with backtracking", "1.1: exact j2 on (C 3), 0 subgoal(s)"]
  trivial
end P01

/-! ## The modes, a stuck subgoal failing its hint, a stuck product introduced -/
namespace P02
class M (n : Nat) : Type where m : Unit
@[li_instance] instance (priority := 1001 - 0) mi (n : Nat) : M n := ⟨()⟩
attribute [li_hint_mode +] M
class M2 (n : Nat) : Type where m2 : Unit
@[li_instance] instance (priority := 1001 - 0) m2i (n : Nat) : M2 n := ⟨()⟩
attribute [li_hint_mode !] M2
class N (n : Nat) : Type where nn : Unit
set_option synthInstance.checkSynthOrder false in  -- a Coq-shaped fixture Lean refuses: the premise `M ?n` is posed with a hole against `M`'s mode `+`, which is what the test below reads
@[li_instance] instance (priority := 1001 - 2) n_via_m (n : Nat) [M n] : N 0 := ⟨()⟩
@[li_instance] instance (priority := 1001 - 5) n_direct : N 0 := ⟨()⟩
example : True := by
  run_tac do
    let ns := "RefinedC.Search.Tests.P02."
    let n ← mkFreshExprMVar (mkConst ``Nat)
    checkSearch ns (mkApp (mkConst ``M) n) #["1: looking for (M ?_) with backtracking"] (solved := false)
    checkSearch ns (mkApp (mkConst ``M) (mkApp (mkConst ``Nat.succ) n))
      #["1: looking for (M (Nat.succ ?_)) with backtracking"] (solved := false)
    checkSearch ns (mkApp (mkConst ``M) (mkNatLit 1))
      #["1: looking for (M 1) with backtracking", "1.1: simple apply mi on (M 1), 0 subgoal(s)"]
    checkSearch ns (mkApp (mkConst ``M2) (mkApp (mkConst ``Nat.succ) n))
      #["1: looking for (M2 (Nat.succ ?_)) with backtracking", "1.1: simple apply m2i on (M2 (Nat.succ ?_)), 0 subgoal(s)"]
    checkSearch ns (mkApp (mkConst ``M2) n) #["1: looking for (M2 ?_) with backtracking"] (solved := false)
    checkSearch ns (mkApp (mkConst ``N) (mkNatLit 0))
      #["1: looking for (N 0) with backtracking", "1.1: simple eapply n_via_m on (N 0), 1 subgoal(s)",
        "1.1-1 : (M ?_)", "1.1-1: looking for (M ?_) with backtracking",
        "1.2: exact n_direct on (N 0), 0 subgoal(s)"]
    -- the stuck product is introduced, its body stuck again
    checkSearch ns (mkForall `h .default (mkConst ``True) (mkApp (mkConst ``M) n))
      #["1: looking for (True → M ?_) with backtracking", "1.1-1: looking for (M ?_) with backtracking"] (solved := false)
  trivial
-- the modes per database: `mdb` has none for `M`, so under `with mdb` the goal is not stuck and the local
-- database (its modes the union of the consulted ones) keeps its hypothesis; `with typeclass_instances` is stuck; with
-- both, `typeclass_instances` and the local database are dropped and `mdb`'s extern stands alone
create_hint_db mdb discriminated
/-- Coq's `exact tt` on `M ?n`: the goal assigned with its own hole, nothing new. -/
@[li_hint_extern 1 (M _) : mdb, li_extern_single_success] def m_ext : TacticM Unit := do
  let g ← getMainGoal
  g.assign (mkApp2 (mkConst ``M.mk) (← instantiateMVars (← g.getType)).appArg! (mkConst ``Unit.unit))
  replaceMainGoal []
example : ∀ (_ : M 3), True := by
  intro H
  run_tac do
    let ns := "RefinedC.Search.Tests.P02."
    let goal : TacticM Expr := do return mkApp (mkConst ``M) (← mkFreshExprMVar (mkConst ``Nat))
    checkSearch ns (← goal) (db := `mdb)
      #["1: looking for (M ?_) with backtracking", "1.1: exact H on (M ?_), 0 subgoal(s)"]
    checkSearch ns (← goal) #["1: looking for (M ?_) with backtracking"] (solved := false)
    checkSolve ns { dbs := [`mdb, `typeclass_instances], onlyClasses := false } (← goal)
      #["1: looking for (M ?_) with backtracking", "1.1: (*external*) m_ext on (M ?_), 0 subgoal(s)"]
  exact (fun (_ : M 3) => trivial) H
example : True := by
  run_tac do
    let n ← mkFreshExprMVar (mkConst ``Nat)
    checkSearch "RefinedC.Search.Tests.P02." (mkApp (mkConst ``M) n) (db := `mdb)
      #["1: looking for (M ?_) with backtracking", "1.1: (*external*) m_ext on (M ?_), 0 subgoal(s)"]
  trivial
/-- The kind and cost of every fixture, so that the hand-set priorities stay Coq-shaped. -/
example : True := by
  run_tac do
    checkKind ``mi (.apply false) 0
    checkKind ``m2i (.apply false) 0
    checkKind ``n_via_m (.apply true) 2
    checkKind ``n_direct (.exact) 0
  trivial
end P02

/-! ## A flag the engine does not realise refuses the search -/
namespace Flags
class U (n : Nat) : Type where u : Unit
@[li_instance] instance (priority := 1001 - 0) u0 : U 0 := ⟨()⟩
set_option RefinedC.Search.uniqueInstances true in
example : True := by
  run_tac do
    let refused ← try discard <| searchFirst `typeclass_instances (mkApp (mkConst ``U) (mkNatLit 0)); pure false
      catch e => pure (liIsUnsupported e)
    unless refused do throwError "`Typeclasses Unique Instances` set: the search should refuse"
  trivial
example : True := by
  run_tac do
    unless (← searchFirst `typeclass_instances (mkApp (mkConst ``U) (mkNatLit 0))).isSome do throwError "U 0: not found"
  trivial
end Flags

/-! ## The backtracking flag by sort and metavariables, the sibling backtracking -/
namespace P03
class T (n : Nat) : Type where t : Unit
class P (n : Nat) : Prop where p : True
@[li_instance] instance (priority := 1001 - 0) t0 : T 0 := ⟨()⟩
@[li_instance] instance (priority := 1001 - 0) p0 : P 0 := ⟨trivial⟩
class G (n : semiOutParam Nat) : Type where g : Unit
class E (n : semiOutParam Nat) : Type where e : Unit
class H : Type where h : Unit
@[li_instance] instance (priority := 1001 - 0) e1 : E 1 := ⟨()⟩
@[li_instance] instance (priority := 1001 - 0) g1 : G 1 := ⟨()⟩
@[li_instance] instance (priority := 1001 - 0) g2 : G 2 := ⟨()⟩
@[li_instance] instance (priority := 1001 - 3) hge (n : Nat) [G n] [E n] : H := ⟨()⟩
example : True := by
  run_tac do
    let ns := "RefinedC.Search.Tests.P03."
    checkSearch ns (mkApp (mkConst ``T) (mkNatLit 0))
      #["1: looking for (T 0) with backtracking", "1.1: exact t0 on (T 0), 0 subgoal(s)"]
    checkSearch ns (mkApp (mkConst ``P) (mkNatLit 0))
      #["1: looking for (P 0) without backtracking", "1.1: exact p0 on (P 0), 0 subgoal(s)"]
    let n ← mkFreshExprMVar (mkConst ``Nat)
    checkSearch ns (mkApp (mkConst ``P) n)
      #["1: looking for (P ?_) with backtracking", "1.1: exact p0 on (P ?_), 0 subgoal(s)"]
    checkSearch ns (mkConst ``H)
      #["1: looking for H with backtracking", "1.1: simple eapply hge on H, 2 subgoal(s)",
        "1.1-1 : (G ?_)", "1.1-1: looking for (G ?_) with backtracking", "1.1-1.1: exact g2 on (G ?_), 0 subgoal(s)",
        "1.1-2 : (E 2)", "1.1-2: looking for (E 2) with backtracking", "1.1-2: no match for (E 2), 0 possibilities",
        "1.1-1.2: exact g1 on (G ?_), 0 subgoal(s)",
        "1.1-2 : (E 1)", "1.1-2: looking for (E 1) with backtracking", "1.1-2.1: exact e1 on (E 1), 0 subgoal(s)"]
  trivial
/-- The kind and cost of every fixture, so that the hand-set priorities stay Coq-shaped. -/
example : True := by
  run_tac do
    checkKind ``t0 (.exact) 0
    checkKind ``p0 (.exact) 0
    checkKind ``e1 (.exact) 0
    checkKind ``g1 (.exact) 0
    checkKind ``g2 (.exact) 0
    checkKind ``hge (.apply true) 3
  trivial
end P03

/-! ## Externs interleaved by cost, a failing one passed over, the syntactic pattern, the leftover goals
searched, a non-class goal under entries (a) and (b) -/
namespace P05
class X (n : Nat) : Type where x : Unit
@[li_instance] instance (priority := 1001 - 3) x5 : X 5 := ⟨()⟩
@[li_hint_extern 1 (X _) : typeclass_instances, li_extern_single_success] def x_fail : TacticM Unit := liNoMatch "extern 1 fails"
@[li_hint_extern 5 (X _) : typeclass_instances, li_extern_single_success] def x_exact : TacticM Unit := do evalTactic (← `(tactic| exact ⟨()⟩))
class Y (n : Nat) : Type where y : Unit
@[li_hint_extern 0 (Y (id 0)) : typeclass_instances, li_extern_single_success] def y_ext : TacticM Unit := do evalTactic (← `(tactic| exact ⟨()⟩))
class Z (n : Nat) : Type where z : Unit
@[li_hint_extern 0 (Z 0) : typeclass_instances, li_extern_single_success] def z_ext : TacticM Unit := do evalTactic (← `(tactic| exact ⟨()⟩))
class W (n : Nat) : Type where w : Unit
class V (n : Nat) : Type where v : Unit
@[li_instance] instance (priority := 1001 - 0) v0 : V 0 := ⟨()⟩
@[reducible] def w_of_v (n : Nat) (_ : V n) : W n := ⟨()⟩
@[reducible] def w_of_eq (n : Nat) (_ : n = 0) : W n := ⟨()⟩
@[li_hint_extern 2 (W _) : typeclass_instances, li_extern_single_success] def w_ext : TacticM Unit := do
  discard <| liSimpleNotypeclassesRefine (← mkConstWithFreshMVarLevels ``w_of_v)
@[li_hint_extern 1 (W _) : typeclass_instances, li_extern_single_success] def w_eq_ext : TacticM Unit := do
  discard <| liSimpleNotypeclassesRefine (← mkConstWithFreshMVarLevels ``w_of_eq)
create_hint_db mydb discriminated
@[li_hint_extern 1 (W _) : mydb, li_extern_single_success] def w_eq_ext_db : TacticM Unit := do
  discard <| liSimpleNotypeclassesRefine (← mkConstWithFreshMVarLevels ``w_of_eq)
@[li_hint_extern 0 (_ = _) : mydb, li_extern_single_success] def eq_refl_ext : TacticM Unit := do evalTactic (← `(tactic| rfl))
example : True := by
  run_tac do
    let ns := "RefinedC.Search.Tests.P05."
    checkSearch ns (mkApp (mkConst ``X) (mkNatLit 5))
      #["1: looking for (X 5) with backtracking", "1.1: exact x5 on (X 5), 0 subgoal(s)"]
    checkSearch ns (mkApp (mkConst ``X) (mkNatLit 6))
      #["1: looking for (X 6) with backtracking", "1.1: (*external*) x_exact on (X 6), 0 subgoal(s)"]
    -- the pattern `Y (id 0)` does not match `Y 0`: the net prunes it (`id` a syntactic label on the pattern side, the goal's
    -- numeral a constructor label; Coq's 0 possibilities)
    checkSearch ns (mkApp (mkConst ``Y) (mkNatLit 0))
      #["1: looking for (Y 0) with backtracking", "1: no match for (Y 0), 0 possibilities"] (solved := false)
    checkSearch ns (mkApp (mkConst ``Y) (mkApp2 (mkConst ``id [1]) (mkConst ``Nat) (mkNatLit 0)))
      #["1: looking for (Y (id 0)) with backtracking", "1.1: (*external*) y_ext on (Y (id 0)), 0 subgoal(s)"]
    checkSearch ns (mkApp (mkConst ``Z) (mkApp2 (mkConst ``id [1]) (mkConst ``Nat) (mkNatLit 0)))
      #["1: looking for (Z (id 0)) with backtracking", "1: no match for (Z (id 0)), 1 possibilities"] (solved := false)
    -- the cost-1 extern leaves `0 = 0`, which nothing in typeclass_instances solves; the cost-2 one leaves `V 0`
    checkSearch ns (mkApp (mkConst ``W) (mkNatLit 0))
      #["1: looking for (W 0) with backtracking", "1.1: (*external*) w_eq_ext on (W 0), 1 subgoal(s)",
        "1.1-1 : (0 = 0)", "1.1-1: looking for (0 = 0) without backtracking", "1.1-1: no match for (0 = 0), 0 possibilities",
        "1.2: (*external*) w_ext on (W 0), 1 subgoal(s)",
        "1.2-1 : (V 0)", "1.2-1: looking for (V 0) with backtracking", "1.2-1.1: exact v0 on (V 0), 0 subgoal(s)"]
    checkSearch ns (mkApp (mkConst ``W) (mkNatLit 0)) (db := `mydb)
      #["1: looking for (W 0) with backtracking", "1.1: (*external*) w_eq_ext_db on (W 0), 1 subgoal(s)",
        "1.1-1 : (0 = 0)", "1.1-1: looking for (0 = 0) without backtracking",
        "1.1-1.1: (*external*) eq_refl_ext on (0 = 0), 0 subgoal(s)"]
  trivial
/-- The kind and cost of every fixture, so that the hand-set priorities stay Coq-shaped. -/
example : True := by
  run_tac do
    checkKind ``x5 (.exact) 0
    checkKind ``v0 (.exact) 0
  trivial
end P05

/-! ## An extern asked for a further success: where Coq would ask an extern for a further success — its success followed by a failure — the search
refuses, unless the extern is established single-success (the port's tag `li_extern_single_success`) -/
namespace D08
class E (n : Nat) : Type where e : Unit
@[li_hint_extern 0 (E _) : typeclass_instances] def e_ext : TacticM Unit := do evalTactic (← `(tactic| exact ⟨()⟩))
/-- `searchEnum` under a refusing continuation: the engine's refusal (`refuses`), or the exhausted search's own
level-0 failure. -/
def checkRefusal (goal : Expr) (refuses : Bool) : TacticM Unit := withMainContext do
  resetTrace
  let r ← try searchEnum `typeclass_instances goal (fun _ => liNoMatch "refused"); pure "solved"
    catch e => pure (if liIsUnsupported e then "refused" else if liIsNoMatch e then "exhausted" else "class 3")
  let expected := if refuses then "refused" else "exhausted"
  unless r == expected do
    throwError "{r}, expected {expected}; trace:\n{String.intercalate "\n" (← traceLines).toList}"
example : True := by
  run_tac do
    -- a test extern is not established: refused
    checkRefusal (mkApp (mkConst ``E) (mkNatLit 0)) true
  trivial
universe u in
example {GF : Iris.BundledGFunctors.{u, u, u}} : True := by
  run_tac do
    -- the port's `simpl_exist_prod_hint` is single-success: the search moves on and is exhausted
    let gf ← Tactic.elabTerm (mkIdent `GF) none
    let A := mkApp2 (mkConst ``Prod [Level.one, Level.one]) (mkConst ``Nat) (mkConst ``Nat)
    let c ← mkConstWithFreshMVarLevels ``SimplExist
    let (ms, _, _) ← forallMetaTelescope (← inferType c)
    unless (← isDefEq ms[0]! gf) && (← isDefEq ms[1]! A) do throwError "SimplExist: the fixture does not fit"
    checkRefusal (← instantiateMVars (mkAppN c ms)) false
  exact (fun (_ : Iris.BundledGFunctors.{u, u, u}) => trivial) GF
end D08

/-! ## The first-order application pattern: an extern whose pattern applies a hole to a hole — Coq's
`?ty _`, the cost-50 extern on `Subsume` (`programs.v:1611`) — matches an application the way Coq's `matches` does:
the hole takes the head applied to all but the last argument, the last argument matches the pattern's; a non-application
or a captured bound variable is no match, never a refusal. -/
namespace S3Fo
class FO (P : Prop) : Prop where fo : True
def wrap (n : Nat) : Prop := n = n
@[li_hint_extern 1 (FO ((_ : Nat → Prop) _)) : typeclass_instances, li_extern_single_success] def fo_ext : TacticM Unit := do
  evalTactic (← `(tactic| exact ⟨trivial⟩))
example : True := by
  run_tac do
    -- `wrap 3` is an application: the hole takes `wrap`, `_` takes `3`; the extern applies
    checkSearch "RefinedC.Search.Tests.S3Fo." (mkApp (mkConst ``FO) (mkApp (mkConst ``wrap) (mkNatLit 3)))
      #["1: looking for (FO (wrap 3)) without backtracking", "1.1: (*external*) fo_ext on (FO (wrap 3)), 0 subgoal(s)"]
    -- `True` is no application: no match, not a refusal
    checkSearch "RefinedC.Search.Tests.S3Fo." (mkApp (mkConst ``FO) (mkConst ``True))
      #["1: looking for (FO True) without backtracking", "1: no match for (FO True), 1 possibilities"] (solved := false)
  trivial
end S3Fo

/-! ## The first-order application pattern UNDER A BINDER — the elaborator's `?f' #0 (?a' #0)`
for `(_ : Nat → Prop) _` under `∀ _ : Nat`: the Miller part stripped, the term's last argument against the pattern's,
the prefix closed. The probes A–D against Coq's `matches` (constr_matching.ml:317–333, `merge_binding`
255–273): A `∀ x, wrap 3` and B `∀ x, wrap x` match (the prefix `wrap` closed, the argument `3` / the bound `x` taken
by `_`), C `∀ x, wrap2 x 3` does not (the prefix `wrap2 x` captures the bound variable), D `∀ x, wrap2 1 3` matches
(the prefix `wrap2 1` closed) -/
namespace S3Fb
class FOB (P : Prop) : Prop where fob : True
def wrap (n : Nat) : Prop := n = n
def wrap2 (m n : Nat) : Prop := m = n
@[li_hint_extern 1 (FOB (∀ _ : Nat, (_ : Nat → Prop) _)) : typeclass_instances, li_extern_single_success] def fob_ext : TacticM Unit := do
  evalTactic (← `(tactic| exact ⟨trivial⟩))
example : True := by
  run_tac do
    let ns := "RefinedC.Search.Tests.S3Fb."
    let fob (body : Expr) := mkApp (mkConst ``FOB) (.forallE `x (mkConst ``Nat) body .default)
    let applied (g : String) := #[s!"1: looking for {g} without backtracking", s!"1.1: (*external*) fob_ext on {g}, 0 subgoal(s)"]
    checkSearch ns (fob (mkApp (mkConst ``wrap) (mkNatLit 3))) (applied "(FOB (∀ (x : Nat), wrap 3))")                      -- A
    checkSearch ns (fob (mkApp (mkConst ``wrap) (.bvar 0))) (applied "(FOB (∀ (x : Nat), wrap x))")                         -- B
    checkSearch ns (fob (mkApp2 (mkConst ``wrap2) (.bvar 0) (mkNatLit 3)))                                                  -- C
      #["1: looking for (FOB (∀ (x : Nat), wrap2 x 3)) without backtracking", "1: no match for (FOB (∀ (x : Nat), wrap2 x 3)), 1 possibilities"] (solved := false)
    checkSearch ns (fob (mkApp2 (mkConst ``wrap2) (mkNatLit 1) (mkNatLit 3))) (applied "(FOB (∀ (x : Nat), wrap2 1 3))")   -- D
  trivial
end S3Fb

/-! ## The hook contract at the exported boundary: `li_search_enum` — the port's
hook with the engine registered — inside `liFirst #[…, fallback]`, Ltac's `first [typeclasses eauto | fallback]`.
Exhaustion is the ordinary no-match (class 1), so the fallback runs as Rocq's does on `NoApplicableHint`: with no
candidates, with every candidate's premises failing, with every solution's continuation refusing; a later solution's
success is kept, its effects with it; a class-2 (unsupported capability) and a class-3 (implementation error; a bare
`throwError`, class 3 by the inverted default) failure of the continuation propagate uncatchable and the fallback does
not run. Across every failing call the state is as before it (the goals, the metavariable context). -/
namespace F2Hook
class NoCand : Prop where impossible : False
class Prem : Prop where p : True
class AllFail : Prop where a : True
@[li_instance] instance (priority := 1001 - 0) allfail_i [Prem] : AllFail := ⟨trivial⟩
class Two : Type where n : Nat
@[li_instance] instance (priority := 1001 - 0) two_a : Two := ⟨1⟩
@[li_instance] instance (priority := 1001 - 0) two_b : Two := ⟨2⟩

/-- `liFirst #[li_search_enum typeclass_instances goal k, fallback]`: the outcome — `fallback`, `solved`, `class 2`,
`class 3` (the continuation's exception propagated) or `level 0 escaped` — then the goals as before the call, and the
metavariable context as before where the search failed (`restored`) and grown where its solution was kept. -/
def viaFirst (goal : Expr) (k : Expr → TacticM Unit) (expected : String) (restored : Bool := true) : TacticM Unit :=
  withMainContext do
    resetTrace
    let goalsBefore ← getGoals
    let declsBefore := (← getMCtx).decls.foldl (fun (n : Nat) _ _ => n + 1) (0 : Nat)
    let fallback ← IO.mkRef false
    let outcome ← tryCatch
      (do liFirst #[li_search_enum `typeclass_instances goal k, fallback.set true]
          pure (if ← fallback.get then "fallback" else "solved"))
      (fun e => pure (if liIsUnsupported e then "class 2" else if liUncatchable e then "class 3" else "level 0 escaped"))
    unless outcome == expected do
      throwError "{outcome}, expected {expected}; trace:\n{String.intercalate "\n" (← traceLines).toList}"
    unless (← getGoals) == goalsBefore do throwError "the goals changed across the call"
    let declsAfter := (← getMCtx).decls.foldl (fun (n : Nat) _ _ => n + 1) (0 : Nat)
    if restored then
      unless declsAfter == declsBefore do
        throwError "the metavariable context was not restored ({declsBefore} → {declsAfter} declarations)"
    else
      unless declsAfter > declsBefore do throwError "the solution's effects were not kept"

example : True := by
  run_tac do
    -- no candidates: exhausted at once, the fallback runs
    viaFirst (mkConst ``NoCand) (fun _ => pure ()) "fallback"
    -- every candidate's premises fail (`allfail_i` needs `Prem`, which nothing provides): the fallback runs
    viaFirst (mkConst ``AllFail) (fun _ => pure ()) "fallback"
    -- every solution's continuation refuses (level 0): both solutions tried, exhausted, the fallback runs
    viaFirst (mkConst ``Two) (fun _ => liNoMatch "refused") "fallback"
    -- a later solution succeeds: `two_b` (the most recent registration, tried first) refused, `two_a` accepted and kept
    let accepted ← IO.mkRef (none : Option Name)
    viaFirst (mkConst ``Two) (fun e => do
        unless e.isConstOf ``two_a do liNoMatch "not this one"
        accepted.set e.constName?) "solved" (restored := false)
    unless (← accepted.get) == some ``two_a do throwError "the accepted solution is {← accepted.get}, expected two_a"
    -- class 2 (unsupported capability) from the continuation propagates; the fallback does not run
    viaFirst (mkConst ``Two) (fun _ => liUnsupported m!"a parked counterpart") "class 2"
    -- class 3: the port's implementation error, and a bare `throwError` (class 3 by the inverted default)
    viaFirst (mkConst ``Two) (fun _ => liImplError m!"a cycle bound") "class 3"
    viaFirst (mkConst ``Two) (fun _ => throwError "a host exception the port has not translated") "class 3"
    -- `li_search_first` on the same exhaustion: `none`, no exception
    unless (← li_search_first `typeclass_instances (mkConst ``NoCand)).isNone do
      throwError "li_search_first: a solution of NoCand?"
  trivial
end F2Hook

/-! ## A missing hole shelved and left; an extern's shelved class goal re-entering under entry (a)
with the re-entry line, left shelved under entry (b) -/
namespace P06
class S0 (m : Nat) : Type where s0 : Unit
@[li_instance] instance (priority := 1001 - 0) s0i (m : Nat) : S0 m := ⟨()⟩
class S1 (n : Nat) : Type where s1 : Unit
set_option synthInstance.checkSynthOrder false in  -- a Coq-shaped fixture Lean refuses: the premise `S0 ?m` is posed with a hole that `s0i` leaves unassigned
@[li_instance] instance (priority := 1001 - 2) s1i (n m : Nat) [S0 m] : S1 n := ⟨()⟩
class Inner : Prop where inner : True
@[li_instance] instance (priority := 1001 - 0) inner_i : Inner := ⟨trivial⟩
class Sh2 (P : Prop) : Prop where sh2 : True
theorem sh2_of (P : Prop) (_ : Inner) : Sh2 P := ⟨trivial⟩
@[li_hint_extern 1 (Sh2 _) : typeclass_instances] def sh2_ext : TacticM Unit := do
  discard <| liSimpleNotypeclassesRefine (← mkConstWithFreshMVarLevels ``sh2_of); liShelve
create_hint_db shdb2 discriminated
@[li_hint_extern 1 (Sh2 _) : shdb2] def sh2_ext_db : TacticM Unit := do
  discard <| liSimpleNotypeclassesRefine (← mkConstWithFreshMVarLevels ``sh2_of); liShelve
example : True := by
  run_tac do
    let ns := "RefinedC.Search.Tests.P06."
    checkSearch ns (mkApp (mkConst ``S1) (mkNatLit 0))
      #["1: looking for (S1 0) with backtracking", "1.1: simple eapply s1i on (S1 0), 1 subgoal(s)",
        "1.1-1 : (S0 ?_)", "1.1-1: looking for (S0 ?_) with backtracking", "1.1-1.1: simple apply s0i on (S0 ?_), 0 subgoal(s)"]
    checkSearch ns (mkApp (mkConst ``Sh2) (mkConst ``True))
      #["1: looking for (Sh2 True) without backtracking", "1.1: (*external*) sh2_ext on (Sh2 True), 0 subgoal(s)",
        "1.1: (*external*) sh2_ext on (Sh2 True), 1 subgoal(s) in addition to the first 0",
        "1.1-1 : Inner", "1.1-1: looking for Inner without backtracking", "1.1-1.1: exact inner_i on Inner, 0 subgoal(s)"]
    checkSearch ns (mkApp (mkConst ``Sh2) (mkConst ``True)) (db := `shdb2)
      #["1: looking for (Sh2 True) without backtracking", "1.1: (*external*) sh2_ext_db on (Sh2 True), 0 subgoal(s)"]
  trivial
/-- The kind and cost of every fixture, so that the hand-set priorities stay Coq-shaped. -/
example : True := by
  run_tac do
    checkKind ``s0i (.apply false) 0
    checkKind ``s1i (.apply true) 2
    checkKind ``inner_i (.exact) 0
  trivial
/-! ## An extern whose refinement unifies its hole with the goal's own
evar leaves no subgoal, and the goal's evar — class-typed — is not re-entered by `finish`: the shelf holds only what
the extern shelved -/
class Sh3 (i : Inner) : Prop where sh3 : True
theorem sh3_of (i : Inner) : Sh3 i := ⟨trivial⟩
@[li_hint_extern 1 (Sh3 _) : typeclass_instances] def sh3_ext : TacticM Unit := do
  discard <| liSimpleNotypeclassesRefine (← mkConstWithFreshMVarLevels ``sh3_of)
example : True := by
  run_tac withMainContext do
    let i ← mkFreshExprMVar (mkConst ``Inner)
    checkSearch "RefinedC.Search.Tests.P06." (mkApp (mkConst ``Sh3) i)
      #["1: looking for (Sh3 ?_) with backtracking", "1.1: (*external*) sh3_ext on (Sh3 ?_), 0 subgoal(s)"]
    if ← i.mvarId!.isAssigned then throwError "the goal's own evar was assigned by the search"
  trivial
end P06

/-! ## The depth limit, an application and an intro each counting -/
namespace P07
class Dp (n : Nat) : Type where dp : Unit
@[li_instance] instance (priority := 1001 - 0) dp0 : Dp 0 := ⟨()⟩
@[li_instance] instance (priority := 1001 - 1) dpS (n : Nat) [Dp n] : Dp (n + 1) := ⟨()⟩
class Dq : Type where dq : Unit
example : True := by
  run_tac do
    let ns := "RefinedC.Search.Tests.P07."
    let ctx (l : Nat) : Ctx := { dbs := [`typeclass_instances], onlyClasses := true, limit := some l }
    let three := mkApp (mkConst ``Dp) (mkNatLit 3)
    checkSolve ns (ctx 3) three
      #["1: looking for (Dp 3) with backtracking", "1.1: simple apply dpS on (Dp 3), 1 subgoal(s)",
        "1.1-1 : (Dp 2)", "1.1-1: looking for (Dp 2) with backtracking", "1.1-1.1: simple apply dpS on (Dp 2), 1 subgoal(s)",
        "1.1-1.1-1 : (Dp 1)", "1.1-1.1-1: looking for (Dp 1) with backtracking", "1.1-1.1-1.1: simple apply dpS on (Dp 1), 1 subgoal(s)",
        "1.1-1.1-1.1-1 : (Dp 0)"] (solved := false)
    checkSolve ns (ctx 4) three
      #["1: looking for (Dp 3) with backtracking", "1.1: simple apply dpS on (Dp 3), 1 subgoal(s)",
        "1.1-1 : (Dp 2)", "1.1-1: looking for (Dp 2) with backtracking", "1.1-1.1: simple apply dpS on (Dp 2), 1 subgoal(s)",
        "1.1-1.1-1 : (Dp 1)", "1.1-1.1-1: looking for (Dp 1) with backtracking", "1.1-1.1-1.1: simple apply dpS on (Dp 1), 1 subgoal(s)",
        "1.1-1.1-1.1-1 : (Dp 0)", "1.1-1.1-1.1-1: looking for (Dp 0) with backtracking", "1.1-1.1-1.1-1.1: exact dp0 on (Dp 0), 0 subgoal(s)"]
    let imp := mkForall `H .default (mkConst ``Dq) (mkConst ``Dq)
    checkSolve ns (ctx 1) imp
      #["1: looking for (Dq → Dq) with backtracking", "1: no match for (Dq → Dq), 0 possibilities"] (solved := false)
    checkSolve ns (ctx 2) imp
      #["1: looking for (Dq → Dq) with backtracking", "1: no match for (Dq → Dq), 0 possibilities",
        "1.1-1: looking for Dq with backtracking", "1.1-1.1: exact H on Dq, 0 subgoal(s)"]
  trivial
/-- The kind and cost of every fixture, so that the hand-set priorities stay Coq-shaped. -/
example : True := by
  run_tac do
    checkKind ``dp0 (.exact) 0
    checkKind ``dpS (.apply false) 1
  trivial
end P07

/-! ## A product goal applied directly, else introduced; local hypotheses, un-normalised, most
recent first, class-typed only under entry (a) -/
namespace P08
class Pr (n : Nat) : Type where pr : Unit
@[li_instance] instance (priority := 1001 - 0) pr_all (n : Nat) : Pr n := ⟨()⟩
class Pq (n : Nat) : Type where pq : Unit
@[li_instance] instance (priority := 1001 - 0) pq0 : Pq 0 := ⟨()⟩
def PqAll := ∀ n, Pq n
create_hint_db emptydb discriminated
example : True := by
  run_tac do
    let ns := "RefinedC.Search.Tests.P08."
    checkSearch ns (mkForall `n .default (mkConst ``Nat) (mkApp (mkConst ``Pr) (.bvar 0)))
      #["1: looking for ((n : Nat) → Pr n) with backtracking", "1.1: simple apply pr_all on ((n : Nat) → Pr n), 0 subgoal(s)"]
    checkSearch ns (mkForall `H .default (mkApp (mkConst ``Pq) (mkNatLit 1)) (mkApp (mkConst ``Pq) (mkNatLit 1)))
      #["1: looking for (Pq 1 → Pq 1) with backtracking", "1: no match for (Pq 1 → Pq 1), 0 possibilities",
        "1.1-1: looking for (Pq 1) with backtracking", "1.1-1.1: exact H on (Pq 1), 0 subgoal(s)"]
  trivial
example : ∀ (_ : Pq 0), True := by
  intro H
  run_tac do
    checkSearch "RefinedC.Search.Tests.P08." (mkApp (mkConst ``Pq) (mkNatLit 0))
      #["1: looking for (Pq 0) with backtracking", "1.1: exact H on (Pq 0), 0 subgoal(s)"]
  exact (fun (_ : Pq 0) => trivial) H
example : ∀ (_ : ∀ n, Pq (n + 1) → Pq n), True := by
  intro H
  run_tac do
    checkSearch "RefinedC.Search.Tests.P08." (mkApp (mkConst ``Pq) (mkNatLit 0))
      #["1: looking for (Pq 0) with backtracking", "1.1: exact pq0 on (Pq 0), 0 subgoal(s)"]
  exact (fun (_ : ∀ n, Pq (n + 1) → Pq n) => trivial) H
example : ∀ (_ : 1 = 1), True := by
  intro H
  run_tac do
    let ns := "RefinedC.Search.Tests.P08."
    let g ← mkEq (mkNatLit 1) (mkNatLit 1)
    checkSearch ns g #["1: looking for (1 = 1) without backtracking", "1: no match for (1 = 1), 0 possibilities"] (solved := false)
    checkSearch ns g (db := `emptydb) #["1: looking for (1 = 1) without backtracking", "1.1: exact H on (1 = 1), 0 subgoal(s)"]
  exact (fun (_ : 1 = 1) => trivial) H
-- a hypothesis is not head-normalised (the goal `Pq 7` has no instance; `pq0 : Pq 0` is under the head `Pq` and the
-- net prunes it against `7` — upstream's `S` against `O`, 0 possibilities — and entry (b) consults the named
-- database and the context only)
example : ∀ (_ : PqAll), True := by
  intro H
  run_tac do
    let ns := "RefinedC.Search.Tests.P08."
    let g := mkApp (mkConst ``Pq) (mkNatLit 7)
    checkSearch ns g #["1: looking for (Pq 7) with backtracking", "1: no match for (Pq 7), 0 possibilities"] (solved := false)
    checkSearch ns g (db := `emptydb) #["1: looking for (Pq 7) with backtracking", "1: no match for (Pq 7), 0 possibilities"] (solved := false)
  exact (fun (_ : PqAll) => trivial) H
example : ∀ (_ : ∀ n, Pq n), True := by
  intro H
  run_tac do
    checkSearch "RefinedC.Search.Tests.P08." (mkApp (mkConst ``Pq) (mkNatLit 7))
      #["1: looking for (Pq 7) with backtracking", "1.1: simple apply H on (Pq 7), 0 subgoal(s)"]
  exact (fun (_ : ∀ n, Pq n) => trivial) H
-- the most recent hypothesis first among equal costs
example : ∀ (_ _ : Pq 0), True := by
  intro H1 H2
  run_tac do
    let ns := "RefinedC.Search.Tests.P08."
    let g := mkApp (mkConst ``Pq) (mkNatLit 0)
    checkSearch ns g #["1: looking for (Pq 0) with backtracking", "1.1: exact H2 on (Pq 0), 0 subgoal(s)"]
    checkSearch ns g (db := `emptydb) #["1: looking for (Pq 0) with backtracking", "1.1: exact H2 on (Pq 0), 0 subgoal(s)"]
  exact (fun (_ _ : Pq 0) => trivial) H1 H2
/-- The kind and cost of every fixture, so that the hand-set priorities stay Coq-shaped. -/
example : True := by
  run_tac do
    checkKind ``pr_all (.apply false) 0
    checkKind ``pq0 (.exact) 0
  trivial
end P08

/-! ## The database's opacity in unification: under entry (a) `zero` unfolds; under `opdb` with Constants
Opaque a hypothesis `H : Op 0` does not unify with `Op zero` until `Hint Transparent zero : opdb`; `Typeclasses
Opaque zero` then blocks the instance too (the port has no `Hint Resolve` counterpart, so the database's own hint is a
hypothesis here) -/
namespace P09
class Op (n : Nat) : Type where op : Unit
@[li_instance] instance (priority := 1001 - 0) op0 : Op 0 := ⟨()⟩
def zero : Nat := 0
create_hint_db opdb discriminated
hint_constants_opaque opdb
example : ∀ (_ : Op 0), True := by
  intro H
  run_tac do
    let ns := "RefinedC.Search.Tests.P09."
    let g := mkApp (mkConst ``Op) (mkConst ``zero)
    checkSearch ns g #["1: looking for (Op zero) with backtracking", "1.1: exact H on (Op zero), 0 subgoal(s)"]
    checkSearch ns g (db := `opdb) #["1: looking for (Op zero) with backtracking", "1: no match for (Op zero), 0 possibilities"] (solved := false)
  exact (fun (_ : Op 0) => trivial) H
hint_transparent zero : opdb
example : ∀ (_ : Op 0), True := by
  intro H
  run_tac do
    checkSearch "RefinedC.Search.Tests.P09." (mkApp (mkConst ``Op) (mkConst ``zero)) (db := `opdb)
      #["1: looking for (Op zero) with backtracking", "1.1: exact H on (Op zero), 0 subgoal(s)"]
  exact (fun (_ : Op 0) => trivial) H
hint_opaque zero : typeclass_instances
example : True := by
  run_tac do
    checkSearch "RefinedC.Search.Tests.P09." (mkApp (mkConst ``Op) (mkConst ``zero))
      #["1: looking for (Op zero) with backtracking", "1: no match for (Op zero), 0 possibilities"] (solved := false)
  trivial
/-- The kind and cost of every fixture, so that the hand-set priorities stay Coq-shaped. -/
example : True := by
  run_tac do
    checkKind ``op0 (.exact) 0
  trivial
end P09

/-! ## The enumeration under a continuation; the sealed subtree and the intro alternative
through `searchEnum` -/
namespace P10
class Fi (n : Nat) : Type where fi : Unit
@[li_instance] instance (priority := 1001 - 0) fi1 : Fi 1 := ⟨()⟩
@[li_instance] instance (priority := 1001 - 0) fi2 : Fi 2 := ⟨()⟩
class Cc (n : Nat) : Prop where cc : True
class Dd : Prop where dd : True
@[li_instance] instance (priority := 1001 - 0) cc1 : Cc 1 := ⟨trivial⟩
@[li_instance] instance (priority := 1001 - 1) cc_imp [Dd] : Cc 1 := ⟨trivial⟩
class Tc (n : Nat) : Type where tc : Unit
class Td : Type where td : Unit
@[li_instance] instance (priority := 1001 - 0) tc1 : Tc 1 := ⟨()⟩
@[li_instance] instance (priority := 1001 - 1) tc_imp [Td] : Tc 1 := ⟨()⟩
/-- `searchEnum` with a continuation accepting only a solution whose type is `accept`; the trace as expected. -/
def checkEnum (ns : String) (goal : Expr) (accept : Option Expr) (expected : Array String) : TacticM Unit := withMainContext do
  resetTrace
  let ok ← try
      searchEnum `typeclass_instances goal fun inst => do
        let some a := accept | liNoMatch "refused"
        unless ← isDefEq (← inferType inst) a do liNoMatch "refused"
      pure true
    catch _ => pure false
  let got := (← traceLines).map (normalise ns)
  unless ok == accept.isSome do throwError "enum: {ok}; trace:\n{String.intercalate "\n" got.toList}"
  unless got == expected do
    throwError "trace:\n{String.intercalate "\n" got.toList}\nexpected:\n{String.intercalate "\n" expected.toList}"
example : True := by
  run_tac do
    let ns := "RefinedC.Search.Tests.P10."
    let n ← mkFreshExprMVar (mkConst ``Nat)
    checkEnum ns (mkApp (mkConst ``Fi) n) (some (mkApp (mkConst ``Fi) (mkNatLit 1)))
      #["1: looking for (Fi ?_) with backtracking", "1.1: exact fi2 on (Fi ?_), 0 subgoal(s)", "1.2: exact fi1 on (Fi ?_), 0 subgoal(s)"]
    unless (← instantiateMVars n) == mkNatLit 1 do throwError "the goal's metavariable should be 1"
    let n ← mkFreshExprMVar (mkConst ``Nat)
    checkEnum ns (mkApp (mkConst ``Fi) n) none
      #["1: looking for (Fi ?_) with backtracking", "1.1: exact fi2 on (Fi ?_), 0 subgoal(s)", "1.2: exact fi1 on (Fi ?_), 0 subgoal(s)"]
    -- the sealed Prop goal yields one solution, then the intro alternative, under a refusing continuation
    checkEnum ns (mkForall `H .default (mkConst ``Dd) (mkApp (mkConst ``Cc) (mkNatLit 1))) none
      #["1: looking for (Dd → Cc 1) without backtracking", "1.1: simple apply cc_imp on (Dd → Cc 1), 0 subgoal(s)",
        "1.1-1: looking for (Cc 1) without backtracking", "1.1-1.1: exact cc1 on (Cc 1), 0 subgoal(s)"]
    checkEnum ns (mkForall `H .default (mkConst ``Td) (mkApp (mkConst ``Tc) (mkNatLit 1))) none
      #["1: looking for (Td → Tc 1) with backtracking", "1.1: simple apply tc_imp on (Td → Tc 1), 0 subgoal(s)",
        "1.1-1: looking for (Tc 1) with backtracking", "1.1-1.1: exact tc1 on (Tc 1), 0 subgoal(s)",
        "1.1-1.2: simple apply tc_imp on (Tc 1), 1 subgoal(s)",
        "1.1-1.2-1 : Td", "1.1-1.2-1: looking for Td with backtracking", "1.1-1.2-1.1: exact H on Td, 0 subgoal(s)"]
  trivial
/-- The kind and cost of every fixture, so that the hand-set priorities stay Coq-shaped. -/
example : True := by
  run_tac do
    checkKind ``fi1 (.exact) 0
    checkKind ``fi2 (.exact) 0
    checkKind ``cc1 (.exact) 0
    checkKind ``cc_imp (.apply false) 1
    checkKind ``tc1 (.exact) 0
    checkKind ``tc_imp (.apply false) 1
  trivial
end P10

/-! ## A non-backtracking goal's subtree is sealed -/
namespace R01
class G (n : semiOutParam Nat) : Type where g : Unit
class Pg : Prop where pg : True
class Q : Type where q : Unit
class R : Type where r : Unit
@[li_instance] instance (priority := 1001 - 0) g2 : G 2 := ⟨()⟩
@[li_instance] instance (priority := 1001 - 0) g1 : G 1 := ⟨()⟩
@[li_instance] instance (priority := 1001 - 2) pg_via (n : Nat) [G n] : Pg := ⟨trivial⟩
@[li_instance] instance (priority := 1001 - 2) r_i [Pg] [Q] : R := ⟨()⟩
example : True := by
  run_tac do
    checkSearch "RefinedC.Search.Tests.R01." (mkConst ``R)
      #["1: looking for R with backtracking", "1.1: simple apply r_i on R, 2 subgoal(s)",
      "1.1-1 : Pg", "1.1-1: looking for Pg without backtracking", "1.1-1.1: simple eapply pg_via on Pg, 1 subgoal(s)",
      "1.1-1.1-1 : (G ?_)", "1.1-1.1-1: looking for (G ?_) with backtracking", "1.1-1.1-1.1: exact g1 on (G ?_), 0 subgoal(s)",
      "1.1-2 : Q", "1.1-2: looking for Q with backtracking", "1.1-2: no match for Q, 0 possibilities"] (solved := false)
  trivial
/-- The kind and cost of every fixture, so that the hand-set priorities stay Coq-shaped. -/
example : True := by
  run_tac do
    checkKind ``g2 (.exact) 0
    checkKind ``g1 (.exact) 0
    checkKind ``pg_via (.apply true) 2
    checkKind ``r_i (.apply false) 2
  trivial
end R01

/-! ## The dynamic dependent-hole rule -/
namespace Q04
class F (b : Bool) : Type where f : Unit
def g (_ : Nat) : Bool := true
@[li_instance] instance (priority := 1001 - 0) f_g (n : Nat) : F (g n) := ⟨()⟩
class C (m : Nat) : Type where c : Unit
@[li_instance] instance (priority := 1001 - 0) ci (m : Nat) : C m := ⟨()⟩
class F3 (b : Bool) : Type where f3 : Unit
set_option synthInstance.checkSynthOrder false in  -- a Coq-shaped fixture Lean refuses: the premise `C ?m` is posed with a hole that `ci` leaves unassigned
@[li_instance] instance (priority := 1001 - 2) f_g3 (n m : Nat) [C m] : F3 (g n) := ⟨()⟩
def Hide (_ : Nat) : Type := Nat
class C4 {A : Type} (x : A) : Type where c4 : Unit
@[li_instance] instance (priority := 1001 - 0) i4 (n : Nat) (v : Hide n) : @C4 Nat v := ⟨()⟩
class K : Type where k : Unit
@[li_instance] instance (priority := 1001 - 0) k0 : K := ⟨()⟩
def Hide2 (_ : K) : Type := Nat
class C5 {A : Type} (x : A) : Type where c5 : Unit
@[li_instance] instance (priority := 1001 - 0) i5 (k : K) (v : Hide2 k) : @C5 Nat v := ⟨()⟩
class C7 {A : Type} (x : A) : Type where c7 : Unit
@[li_instance] instance (priority := 1001 - 0) i7 (n : Nat) (v : Hide n) : C7 v := ⟨()⟩
example : True := by
  run_tac do
    let ns := "RefinedC.Search.Tests.Q04."
    checkSearch ns (mkApp (mkConst ``F) (mkConst ``true))
      #["1: looking for (F true) with backtracking", "1: no match for (F true), 1 possibilities"] (solved := false)
    checkSearch ns (mkApp (mkConst ``F3) (mkConst ``true))
      #["1: looking for (F3 true) with backtracking", "1.1: simple eapply f_g3 on (F3 true), 1 subgoal(s)",
        "1.1-1 : (C ?_)", "1.1-1: looking for (C ?_) with backtracking", "1.1-1.1: simple apply ci on (C ?_), 0 subgoal(s)"]
    checkSearch ns (mkApp2 (mkConst ``C4) (mkConst ``Nat) (mkNatLit 3))
      #["1: looking for (C4 3) with backtracking", "1.1: simple apply i4 on (C4 3), 1 subgoal(s)",
        "1.1-1 : Nat", "1.1-1: looking for Nat with backtracking", "1.1-1: no match for Nat, 0 possibilities"] (solved := false)
    checkSearch ns (mkApp2 (mkConst ``C5) (mkConst ``Nat) (mkNatLit 3))
      #["1: looking for (C5 3) with backtracking", "1.1: simple apply i5 on (C5 3), 1 subgoal(s)",
        "1.1-1 : K", "1.1-1: looking for K with backtracking", "1.1-1.1: exact k0 on K, 0 subgoal(s)"]
    checkSearch ns (mkApp2 (mkConst ``C7) (mkConst ``Nat) (mkNatLit 3))
      #["1: looking for (C7 3) with backtracking", "1: no match for (C7 3), 1 possibilities"] (solved := false)
  trivial
/-- The kind and cost of every fixture, so that the hand-set priorities stay Coq-shaped. -/
example : True := by
  run_tac do
    checkKind ``f_g (.apply false) 0
    checkKind ``ci (.apply false) 0
    checkKind ``f_g3 (.apply true) 2
    checkKind ``i4 (.apply false) 0
    checkKind ``k0 (.exact) 0
    checkKind ``i5 (.apply false) 0
    checkKind ``i7 (.apply false) 0
  trivial
end Q04


/-! ## The trace gate: with the option off and the trace class off nothing is rendered or
recorded — Coq formats its debug lines only under `Set Typeclasses Debug`; the search's result is the same -/
namespace TraceGate
class G (n : Nat) : Prop where g : True
@[li_instance] instance (priority := 1001 - 0) g0 : G 0 := ⟨trivial⟩
example : True := by
  run_tac do
    resetTrace
    let r ← withOptions (fun o => o.setBool `RefinedC.Search.trace false) (searchFirst `typeclass_instances (mkApp (mkConst ``G) (mkNatLit 0)))
    unless r.isSome do throwError "the search should succeed with the trace off"
    unless (← traceLinesWithResults).isEmpty do throwError "the trace recorded with the option off:\n{String.intercalate "\n" (← traceLinesWithResults).toList}"
    checkSearch "RefinedC.Search.Tests.TraceGate." (mkApp (mkConst ``G) (mkNatLit 0))
      #["1: looking for (G 0) without backtracking", "1.1: exact g0 on (G 0), 0 subgoal(s)"]
  trivial
end TraceGate

/-! ## The posed hole — a hint's hole that unification passes into one of the goal's own evars.
Coq's `w_merge` turns the metas of an evar's instance into evars (`unification.ml:1845`), so the hole is
neither dependent nor a subgoal: a `simple apply` candidate succeeds with it shelved ("shelving dependent subgoals"),
a class premise mentioning it is a subgoal whose search assigns it — upstream's `simpl_Some` on
`SimplAndImpl true _ _ (global_locs !! "param" = Some l) ?Ps` at `test_thread_safe_alloc`'s global, the premise
`TCFastDone (global_locs !! "param" = Some ?x)` closed from the context, the result `?Ps := (global_param = l)`; the
same hole against a concrete goal term stays the dependent failure (`Q04`'s `i7`, the control above). The probe's four
shapes: (a) the `simpl_Some` shape, (b) `cj (n) : D (S n)` on `D ?m` (0 subgoals, the hole shelved), (c) `Q04`'s
`i7`, (d) the hole in the output and in an instance premise closed by an `exact` -/
namespace Q07
class TCFD (P : semiOutParam Prop) : Prop where tcfd : P
@[li_hint_extern 1 (TCFD _) : typeclass_instances, li_extern_single_success] def tcfd_ext : TacticM Unit := do
  evalTactic (← `(tactic| exact ⟨by assumption⟩))  -- stdpp's `(change P; fast_done)`: `eassumption` assigns the hole
class C (P : Prop) (Q : outParam Prop) : Prop where c : True
@[li_instance] instance (priority := 1001 - 1) ci (o : Option Nat) (x x' : Nat) [TCFD (o = some x)] : C (o = some x') (x = x') := ⟨trivial⟩
class D (n : Nat) : Prop where d : True
@[li_instance] instance (priority := 1001 - 0) cj (n : Nat) : D (n + 1) := ⟨trivial⟩
class G (n : semiOutParam Nat) : Prop where g : True
@[li_instance] instance (priority := 1001 - 0) g3 : G 3 := ⟨trivial⟩
class F (P : Prop) (Q : outParam Prop) : Prop where f : True
@[li_instance] instance (priority := 1001 - 0) cf (x x' : Nat) [G x] : F (x' = x') (x = x') := ⟨trivial⟩
def HideT (_ : Nat) : Type := Nat
def eqq (k : Nat) : Prop := k = k
class HT (P : Prop) (Q : outParam Prop) : Prop where ht : True
set_option synthInstance.checkSynthOrder false in  -- (e), a Coq-shaped fixture Lean refuses: `n` lives in the posed `v`'s type alone, and `v` in the out-parameter alone
@[li_instance] instance (priority := 1001 - 0) ch (n : Nat) (v : HideT n) : HT True (eqq v) := ⟨trivial⟩
example (f : Option Nat) (l : Nat) (H : f = some 7) : f = some 7 ∧ l = l := by
  run_tac do
    let ns := "RefinedC.Search.Tests.Q07."
    let some_ (e : Expr) := mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``Nat) e
    let f := (← getLocalDeclFromUserName `f).toExpr
    let l := (← getLocalDeclFromUserName `l).toExpr
    -- (a): `?x` posed into `?Q`, the premise a subgoal the extern closes from `H`, `?Q := (7 = l)`
    let q ← mkFreshExprMVar (mkSort Level.zero)
    checkSearch ns (mkApp2 (mkConst ``C) (← mkEq f (some_ l)) q)
      #["1: looking for (C (f = some l) ?_) with backtracking", "1.1: simple apply ci on (C (f = some l) ?_), 1 subgoal(s)",
        "1.1-1 : (TCFD (f = some ?_))", "1.1-1: looking for (TCFD (f = some ?_)) with backtracking",
        "1.1-1.1: (*external*) tcfd_ext on (TCFD (f = some ?_)), 0 subgoal(s)"]
    let qv ← instantiateMVars q
    unless ← isDefEq qv (← mkEq (mkNatLit 7) l) do throwError "(a): ?Q := {qv}, expected 7 = l"
    -- (b): the hole posed into the goal's `?m`, no subgoal, the search a success with `?m := ?n + 1`
    let m ← mkFreshExprMVar (mkConst ``Nat)
    checkSearch ns (mkApp (mkConst ``D) m)
      #["1: looking for (D ?_) with backtracking", "1.1: simple apply cj on (D ?_), 0 subgoal(s)"]
    unless (← instantiateMVars m).isAppOfArity ``HAdd.hAdd 6 do throwError "(b): ?m := {← instantiateMVars m}, expected ?n + 1"
    -- (d): the hole posed into `?Q` and in the premise `G ?x`, closed by `exact g3`, `?Q := (3 = 2)`
    let q2 ← mkFreshExprMVar (mkSort Level.zero)
    checkSearch ns (mkApp2 (mkConst ``F) (← mkEq (mkNatLit 2) (mkNatLit 2)) q2)
      #["1: looking for (F (2 = 2) ?_) with backtracking", "1.1: simple apply cf on (F (2 = 2) ?_), 1 subgoal(s)",
        "1.1-1 : (G ?_)", "1.1-1: looking for (G ?_) with backtracking", "1.1-1.1: exact g3 on (G ?_), 0 subgoal(s)"]
    let q2v ← instantiateMVars q2
    unless ← isDefEq q2v (← mkEq (mkNatLit 3) (mkNatLit 2)) do throwError "(d): ?Q := {q2v}, expected 3 = 2"
    -- (e): `v` posed into `?Q`, and `n`, living in `v`'s type alone, posed with it (`pose_all_metas_as_evars`,
    -- unification.ml:486; the switch: "simple apply ch on (H True ?Q), 0 subgoal(s)") — not a `Nat` subgoal
    let q3 ← mkFreshExprMVar (mkSort Level.zero)
    checkSearch ns (mkApp2 (mkConst ``HT) (mkConst ``True) q3)
      #["1: looking for (HT True ?_) with backtracking", "1.1: simple apply ch on (HT True ?_), 0 subgoal(s)"]
    unless (← instantiateMVars q3).isAppOfArity ``eqq 1 do throwError "(e): ?Q := {← instantiateMVars q3}, expected eqq ?v"
  exact ⟨H, rfl⟩
/-- The kind and cost of every fixture: each a `simple apply` (no missing binder), as upstream prints them. -/
example : True := by
  run_tac do
    checkKind ``ci (.apply false) 1
    checkKind ``cj (.apply false) 0
    checkKind ``g3 (.exact) 0
    checkKind ``cf (.apply false) 1
    checkKind ``ch (.apply false) 0
  trivial
end Q07

/-! ## A posed hole the host abstracted (`Q07`'s sixth shape). The goal under a binder an intro alternative
introduces, its output evar applied to the variable (`?P2 x`): the instance's `[h : Inh A]` hole, created in the
introduced context, lands in `?P2`'s lambda, and Lean's `elimMVar` replaces it by a fresh `?new x` — the hole read as
assigned and was neither posed nor a subgoal, pending in the output ever after (`simpl_and_lookup_ex`'s `[Inhabited A]`
on `use_permute`), where Coq's evar, living in the introduced context, re-enters at `finish`: `1.1-1.2: simple apply
@simpl_and_lookup_ex …, 1 subgoal(s) in addition to the first 1`, `1.1-1.2-2 : (Inhabited Z)`, `exact Z.inhabited`.
The hole is followed through the abstraction and re-introduced in its own context (`applyHint`): the re-entry line,
the class goal searched in the context with `x`, `?P2`'s value closed. -/
namespace Q07b
class Inh (A : Type) where x : A
@[li_instance] instance instInhNat : Inh Nat := ⟨0⟩
class SA (P Q : Prop) : Prop
opaque f : Nat → Nat
@[li_instance] instance sa_ex {A : Type} (v : A) [h : Inh A] : SA (v = v) (v = h.x) := ⟨⟩
example : True := by
  run_tac do
    let p2 ← mkFreshExprMVar (mkForall `x .default (mkConst ``Nat) (mkSort .zero))
    let fx := mkApp (mkConst ``f) (.bvar 0)
    let goal := mkForall `x .default (mkConst ``Nat)
      (mkApp2 (mkConst ``SA) (mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Nat) fx fx) (mkApp p2 (.bvar 0)))
    checkSearch "RefinedC.Search.Tests.Q07b." goal
      #["1: looking for (∀ (x : Nat), SA (f x = f x) (?_ x)) with backtracking",
        "1: no match for (∀ (x : Nat), SA (f x = f x) (?_ x)), 1 possibilities",
        "1.1-1: looking for (SA (f x = f x) (?_ x)) with backtracking",
        "1.1-1.1: simple apply sa_ex on (SA (f x = f x) (?_ x)), 0 subgoal(s)",
        "1.1-1.1: simple apply sa_ex on (SA (f x = f x) (?_ x)), 1 subgoal(s) in addition to the first 0",
        "1.1-1.1-1 : (Inh Nat)",
        "1.1-1.1-1: looking for (Inh Nat) with backtracking",
        "1.1-1.1-1.1: exact instInhNat on (Inh Nat), 0 subgoal(s)"]
    -- the output closed: no hole left in `?P2`'s value (before: `?new : Nat → Inh Nat`, pending)
    let pv ← instantiateMVars p2
    unless (← getMVars pv).isEmpty do throwError "a hole left in the output: {pv}"
  trivial
end Q07b

/-! ## The posed rule through a delayed head: a non-class hole posed into an introduced variable's abstraction, then a sibling's unification assigning through
the delayed head. The first step applies `sa_ex (v y : Nat) : SA (v = v) (v = y)` under the introduced `x`: its hole `?y`
lands in `?P2 := fun x => f x = ?new x` with the delayed `?new [x] := ?y`, shelved and — not a class — never re-entered;
the second step's goal `SB (f x = ?new x)` applies `sb1 (y) [k : Inh Nat] : SB (f y = k.x)`, and the unification
`?new x =?= Inh.x ?k` assigns `?y := Inh.x ?k` through the delayed head (`expandDelayedAssigned?`), so `?k` — passed
into the pending `?y`, an evar of this goal read through `getMVars` — is posed, shelved, re-entered at `finish` as the
class goal and closed: Coq's trace line for line (`coqc` on the same declarations), `?P2 := fun x => f x
= Inh.x instInhNat` with no hole left. A class hole in the first step would not exercise the shape: Coq and the port
alike re-enter it at the inner search's own `finish`, before the second subgoal runs. -/
namespace Q07c
class Inh (A : Type) where x : A
@[li_instance] instance instInhNat : Inh Nat := ⟨0⟩
class SA (P Q : Prop) : Prop
class SB (P : Prop) : Prop
class And2 (P Q : Prop) : Prop
opaque f : Nat → Nat
@[li_instance] instance sa_ex (v y : Nat) : SA (v = v) (v = y) := ⟨⟩
@[li_instance] instance sb1 (y : Nat) [k : Inh Nat] : SB (f y = k.x) := ⟨⟩
@[li_instance] instance and2 (P Q : Prop) [SA P Q] [SB Q] : And2 (SA P Q) (SB Q) := ⟨⟩
example : True := by
  run_tac do
    let p2 ← mkFreshExprMVar (mkForall `x .default (mkConst ``Nat) (mkSort .zero))
    let fx := mkApp (mkConst ``f) (.bvar 0)
    let sa := mkApp2 (mkConst ``SA) (mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Nat) fx fx) (mkApp p2 (.bvar 0))
    let goal := mkForall `x .default (mkConst ``Nat) (mkApp2 (mkConst ``And2) sa (mkApp (mkConst ``SB) (mkApp p2 (.bvar 0))))
    checkSearch "RefinedC.Search.Tests.Q07c." goal
      #["1: looking for (∀ (x : Nat), And2 (SA (f x = f x) (?_ x)) (SB (?_ x))) with backtracking",
        "1: no match for (∀ (x : Nat), And2 (SA (f x = f x) (?_ x)) (SB (?_ x))), 1 possibilities",
        "1.1-1: looking for (And2 (SA (f x = f x) (?_ x)) (SB (?_ x))) with backtracking",
        "1.1-1.1: simple apply and2 on (And2 (SA (f x = f x) (?_ x)) (SB (?_ x))), 2 subgoal(s)",
        "1.1-1.1-1 : (SA (f x = f x) (?_ x))",
        "1.1-1.1-1: looking for (SA (f x = f x) (?_ x)) with backtracking",
        "1.1-1.1-1.1: simple apply sa_ex on (SA (f x = f x) (?_ x)), 0 subgoal(s)",
        "1.1-1.1-2 : (SB (f x = ?_))",
        "1.1-1.1-2: looking for (SB (f x = ?_)) with backtracking",
        "1.1-1.1-2.1: simple apply sb1 on (SB (f x = ?_)), 0 subgoal(s)",
        "1.1-1.1-2.1: simple apply sb1 on (SB (f x = ?_)), 1 subgoal(s) in addition to the first 0",
        "1.1-1.1-2.1-1 : (Inh Nat)",
        "1.1-1.1-2.1-1: looking for (Inh Nat) with backtracking",
        "1.1-1.1-2.1-1.1: exact instInhNat on (Inh Nat), 0 subgoal(s)"]
    let pv ← instantiateMVars p2
    unless (← getMVars pv).isEmpty do throwError "a hole left in the output: {pv}"
    let expected := mkLambda `x .default (mkConst ``Nat) (mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Nat) fx
      (mkApp2 (mkConst ``Inh.x) (mkConst ``Nat) (mkConst ``instInhNat)))
    unless pv == expected do throwError "the output: {pv}, expected fun x => f x = Inh.x instInhNat"
  trivial
end Q07c

/-! ## The `core` database — Coq's `trivial`'s, held beside `typeclass_instances` —
is never consulted by a search that does not name it: a cost-0 `core` extern on a class is no candidate under
`typeclass_instances` (no match, the class's one instance-less goal). A search naming `core` itself
is refused (class 2): `core` is created without `discriminated` here as
in Coq (`Init/Logic.v:47`), and the undiscriminated net is not modelled; no search of
the port names it (the `trivial` counterpart reads `core` through `base.lean`'s accessors, never through the engine) -/
namespace P14
class K (n : Nat) : Prop where k : True
@[li_hint_extern 0 (K _) : core, li_extern_single_success] def k_core_ext : TacticM Unit := do
  evalTactic (← `(tactic| exact ⟨trivial⟩))
example : True := by
  run_tac do
    let ns := "RefinedC.Search.Tests.P14."
    checkSearch ns (mkApp (mkConst ``K) (mkNatLit 0)) #["1: looking for (K 0) without backtracking", "1: no match for (K 0), 0 possibilities"] (solved := false)
    match ← tryCatch (do discard <| searchFirst `core (mkApp (mkConst ``K) (mkNatLit 0)); pure (none : Option Exception))
        (fun e => pure (some e)) with
    | none => throwError "a search naming `core`, created without `discriminated`, must be refused"
    | some e =>
      unless liIsUnsupported e do throwError "the refusal must be class 2 (unsupported capability); got: {e.toMessageData}"
      unless ((← e.toMessageData.toString).splitOn "`core`").length > 1 do throwError "the refusal must name the database; got: {e.toMessageData}"
  trivial
end P14

/-! ## The cross-kind tie: an instance and an extern of one class at one cost in one module, each
registered at its declaration — the later declared is the more recent registration and is tried first, as the
upstream orders `subsume_bytewise_eq_inst` (bytes.v:109) after the `uninit_mono` extern (bytes.v:248) on `init_int`'s
`Subsume`; the reverse declaration order gives the reverse choice -/
namespace R21
class Tie (n : Nat) : Type where t : Unit
@[reducible] def tie_inst_a : Tie 0 := ⟨()⟩
attribute [instance 1001 - 5, li_instance] tie_inst_a
@[li_hint_extern 5 (Tie 0) : typeclass_instances, li_extern_single_success] def tie_ext_a : TacticM Unit := do
  evalTactic (← `(tactic| exact ⟨()⟩))
class Tie2 (n : Nat) : Type where t : Unit
@[li_hint_extern 5 (Tie2 0) : typeclass_instances, li_extern_single_success] def tie_ext_b : TacticM Unit := do
  evalTactic (← `(tactic| exact ⟨()⟩))
@[reducible] def tie_inst_b : Tie2 0 := ⟨()⟩
attribute [instance 1001 - 5, li_instance] tie_inst_b
example : True := by
  run_tac do
    let ns := "RefinedC.Search.Tests.R21."
    checkSearch ns (mkApp (mkConst ``Tie) (mkNatLit 0))
      #["1: looking for (Tie 0) with backtracking", "1.1: (*external*) tie_ext_a on (Tie 0), 0 subgoal(s)"]
    checkSearch ns (mkApp (mkConst ``Tie2) (mkNatLit 0))
      #["1: looking for (Tie2 0) with backtracking", "1.1: exact tie_inst_b on (Tie2 0), 0 subgoal(s)"]
  trivial
end R21

/-! ## An instance stated through a reducible abbreviation of a product — the dictionary's
rendering of upstream's `Notation SimplBoth P Ps := (∀ b, SimplAndImpl b true true P Ps)` — is indexed, classified
and applied as Coq applies the notation's expansion: `simple apply` with the abbreviation's binder a hole, on the
class goal; the same instance stated without the abbreviation is the control -/
namespace P16
class C (b : Bool) (n : Nat) : Type where c : Unit
abbrev CB (n : Nat) : Type := ∀ b, C b n
@[reducible] def cb_inst : CB 0 := fun _ => ⟨()⟩
attribute [instance 1001, li_instance] cb_inst
@[reducible] def c_inst : ∀ b, C b 1 := fun _ => ⟨()⟩
attribute [instance 1001, li_instance] c_inst
example : True := by
  run_tac do
    let ns := "RefinedC.Search.Tests.P16."
    checkSearch ns (mkApp2 (mkConst ``C) (mkConst ``Bool.true) (mkNatLit 0))
      #["1: looking for (C true 0) with backtracking", "1.1: simple apply cb_inst on (C true 0), 0 subgoal(s)"]
    checkSearch ns (mkApp2 (mkConst ``C) (mkConst ``Bool.true) (mkNatLit 1))
      #["1: looking for (C true 1) with backtracking", "1.1: simple apply c_inst on (C true 1), 0 subgoal(s)"]
  trivial
end P16

/-! ## A pattern hole under a binder — `fun _ => F _ _` elaborates its holes as metavariables applied
to the bound variable — matches any subterm, as Coq's `_` does: the extern applies on `fun x => Nat.add x 1` (the
holes bound to `fun x => x` and `fun x => 1`) and on `fun x => Nat.add 2 3`; a pattern whose hole is not under the
binder is unchanged (P05) -/
namespace P15
class Q (f : Nat → Nat) : Type where q : Unit
@[li_hint_extern 0 (Q (fun _ => Nat.add _ _)) : typeclass_instances, li_extern_single_success] def q_ext : TacticM Unit := do
  evalTactic (← `(tactic| exact ⟨()⟩))
example : True := by
  run_tac do
    let ns := "RefinedC.Search.Tests.P15."
    let g1 ← Tactic.elabTerm (← `(Q (fun x => Nat.add x 1))) none
    checkSearch ns g1 #["1: looking for (Q fun (x : Nat) => x.add 1) with backtracking", "1.1: (*external*) q_ext on (Q fun (x : Nat) => x.add 1), 0 subgoal(s)"]
    let g2 ← Tactic.elabTerm (← `(Q (fun _ => Nat.add 2 3))) none
    checkSearch ns g2 #["1: looking for (Q fun (x : Nat) => Nat.add 2 3) with backtracking", "1.1: (*external*) q_ext on (Q fun (x : Nat) => Nat.add 2 3), 0 subgoal(s)"]
    let g3 ← Tactic.elabTerm (← `(Q (fun x => Nat.mul x 1))) none
    checkSearch ns g3 #["1: looking for (Q fun (x : Nat) => x.mul 1) with backtracking", "1: no match for (Q fun (x : Nat) => x.mul 1), 1 possibilities"] (solved := false)
  trivial
end P15

/-! ## The net: the labels one by one, every spelling of a numeral and of a projection labelled alike
(a metavariable-headed projection of a one-field structure a wildcard, Lean's singleton rule), the local hints netted,
the depth bound — on the net's own functions (`pathOf`, `Trie.lookup`) and through the search -/
namespace Net
class Pq (n : Nat) : Type where pq : Unit
class Pr (n : Nat) : Type where pr : Unit
class C (α : Type) : Type where c : Unit
class D (f : Nat → Nat) : Type where d : Unit
opaque f : Nat → Nat   -- opaque, so that its label is rigid (a definition would be a wildcard, as Coq's transparent constant)
opaque g : Nat → Nat
create_hint_db netdb discriminated
hint_projections_opaque netdb
create_hint_db vardb discriminated
hint_variables_opaque vardb
create_hint_db cdb discriminated
hint_constants_opaque cdb
/-- A structure with a parameter its field does not mention: `S.a Nat x` and `S.a Int y` are both `Nat`, so the
projection constant's parameter is the one position that tells them apart; one field and no class, so Lean's
singleton rule (`isDefEqSingleton`) assigns through `?m.1`. -/
structure S (α : Type) where
  a : Nat
/-- Two fields: outside the singleton rule, the control. -/
structure S2 (α : Type) where
  a : Nat
  b : Nat

/-- The survivors (entry indices) of the patterns for the goal under the database's opacity. -/
def survivors (db : Name) (pats : Array Expr) (goal : Expr) : MetaM (Array Nat) := do
  let d ← getLiHintDb (m := MetaM) db
  let mut t := Trie.empty
  for i in [0:pats.size] do t := t.insert (← pathOf (valDiscr d) pats[i]!) i
  t.lookup (valDiscr d) goal

/-- The survivors as a set (the net never orders: `orderCandidates` does). -/
def check (label : String) (db : Name) (pats : Array Expr) (goal : Expr) (expected : Array Nat) : MetaM Unit := do
  let got := (← survivors db pats goal).qsort (· < ·)
  unless got == expected do throwError "{label}: survivors {got}, expected {expected}"

/-- The unifier as `applyHint` runs it: under the database's opacity, the goal's synthetic-opaque holes
assignable; the state discarded. -/
def unifies (db : Name) (pat goal : Expr) : MetaM Bool :=
  liWithHintDb db (withoutModifyingState (withAssignableSyntheticOpaque (isDefEq pat goal)))

/-- The net's invariant on a (patterns, goal) pair under `db`: every pattern the unifier accepts survives; and the
survivors as expected. -/
def checkKept (label : String) (db : Name) (pats : Array Expr) (goal : Expr) (expected : Array Nat) : MetaM Unit := do
  let got := (← survivors db pats goal).qsort (· < ·)
  for i in [0:pats.size] do
    if (← unifies db pats[i]! goal) && !got.contains i then
      throwError "{label}: pattern {i} unifies with the goal under {db} and the net pruned it (survivors {got})"
  unless got == expected do throwError "{label}: survivors {got}, expected {expected}"

example : True := by
  run_tac do
    let pq (e : Expr) := mkApp (mkConst ``Pq) e
    let n ← mkFreshExprMVar (mkConst ``Nat)
    -- a numeral in every spelling labels as its constructor form — `OfNat.ofNat Nat 3 _` and the raw literal
    -- alike, matched by `Nat.succ ?n` and by the same numeral, not by `Nat.zero` or by `4`
    let pats := #[pq (mkRawNatLit 3), pq (mkApp (mkConst ``Nat.succ) n), pq (mkConst ``Nat.zero), pq (mkNatLit 4), pq n]
    check "numeral, OfNat spelling" `typeclass_instances pats (pq (mkNatLit 3)) #[0, 1, 4]
    check "numeral, raw literal" `typeclass_instances pats (pq (mkRawNatLit 3)) #[0, 1, 4]
    check "numeral zero" `typeclass_instances pats (pq (mkNatLit 0)) #[2, 4]
    -- the two spellings of a projection: transparent under `typeclass_instances` (a wildcard on the goal side: every
    -- entry survives, as Coq's `Everything`); opaque under `netdb`'s `Hint Projections Opaque` both label as the
    -- upstream's one spelling, the non-primitive projection constant `gr Prod.fst` with its parameters (the
    -- syntactic `Expr.proj` read as the constant form), so the
    -- constant form and the primitive form keep each other and `Prod.snd` is pruned — laxer than the unifier, which
    -- parts the two spellings of a two-field projection under `netdb` (the control below, `isDefEq (Prod.fst q) q.1`
    -- `true` under `typeclass_instances`, `false` under `netdb`): `N` only, upstream's partition
    let pr (e : Expr) := mkApp (mkConst ``Pr) e
    let pt := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Nat) (mkConst ``Nat)
    let p ← mkFreshExprMVar pt
    let q ← mkFreshExprMVar pt
    let fst (x : Expr) := mkApp3 (mkConst ``Prod.fst [.zero, .zero]) (mkConst ``Nat) (mkConst ``Nat) x
    let snd (x : Expr) := mkApp3 (mkConst ``Prod.snd [.zero, .zero]) (mkConst ``Nat) (mkConst ``Nat) x
    let pats := #[pr (fst p), pr (mkProj ``Prod 0 p), pr n, pr (snd p)]
    checkKept "projection, transparent" `typeclass_instances pats (pr (mkProj ``Prod 0 q)) #[0, 1, 2, 3]
    checkKept "projection, opaque: the primitive form" `netdb pats (pr (mkProj ``Prod 0 q)) #[0, 1, 2]
    checkKept "projection, opaque: the constant form" `netdb pats (pr (fst q)) #[0, 1, 2]
    unless ← unifies `typeclass_instances (fst q) (mkProj ``Prod 0 q) do
      throwError "the control: the unifier identifies the two spellings under typeclass_instances"
    if ← unifies `netdb (fst q) (mkProj ``Prod 0 q) then
      throwError "the control: the unifier parts the two spellings of a two-field projection under netdb"
    -- an opaque projection constant keeps its parameters on the stack (`label_of_opaque_constant`'s `None` arm):
    -- `S.a Int ?y` is pruned for `S.a Nat z` under `cdb`'s `Hint Constants Opaque`, where the parameters dropped
    -- kept it; transparent, every entry survives; the unifier's control
    let sa (α x : Expr) := mkApp2 (mkConst ``S) α x
    let x ← mkFreshExprMVar (mkApp (mkConst ``S) (mkConst ``Nat))
    let y ← mkFreshExprMVar (mkApp (mkConst ``S) (mkConst ``Int))
    let z ← mkFreshExprMVar (mkApp (mkConst ``S) (mkConst ``Nat))
    let pats := #[pq (mkApp2 (mkConst ``S.a) (mkConst ``Nat) x), pq (mkApp2 (mkConst ``S.a) (mkConst ``Int) y), pq n]
    check "projection constant, opaque: the parameters labelled" `cdb pats (pq (mkApp2 (mkConst ``S.a) (mkConst ``Nat) z)) #[0, 2]
    check "projection constant, transparent" `typeclass_instances pats (pq (mkApp2 (mkConst ``S.a) (mkConst ``Nat) z)) #[0, 1, 2]
    if ← liWithHintDb `cdb (withoutModifyingState (isDefEq (mkApp2 (mkConst ``S.a) (mkConst ``Nat) z) (mkApp2 (mkConst ``S.a) (mkConst ``Int) y))) then
      throwError "the control: the unifier refuses S.a Nat z against S.a Int ?y"
    discard <| pure (sa (mkConst ``Nat) x)
    -- a product (`prod`, the stack dropped), a sort (every universe one label), a lambda (eta-reduced, then its head)
    let c (e : Expr) := mkApp (mkConst ``C) e
    let r ← mkFreshExprMVar (mkSort .zero)
    let nat := mkConst ``Nat
    let pats := #[c (mkForall `x .default nat (mkApp (mkConst ``Pq) (.bvar 0))), c r, c nat, c (mkSort .zero), c (mkSort (.succ .zero))]
    check "product, the body labelled too" `typeclass_instances pats (c (mkForall `x .default nat (mkApp (mkConst ``Pq) (.bvar 0)))) #[0, 1]
    check "product, another body" `typeclass_instances pats (c (mkForall `x .default nat (mkApp (mkConst ``Pr) (.bvar 0)))) #[1]
    check "sort" `typeclass_instances pats (c (mkSort (.succ (.succ .zero)))) #[1, 3, 4]
    let d (e : Expr) := mkApp (mkConst ``D) e
    let fn ← mkFreshExprMVar (mkForall `x .default nat nat)
    let pats := #[d (mkConst ``f), d fn, d (mkConst ``g)]
    check "lambda eta-reduced to its rigid head" `typeclass_instances pats (d (mkLambda `x .default nat (mkApp (mkConst ``f) (.bvar 0)))) #[0, 1]
    check "lambda not eta-reducible: a wildcard" `typeclass_instances pats (d (mkLambda `x .default nat (mkApp (mkConst ``f) (mkNatLit 0)))) #[0, 1, 2]
    -- the depth bound 8: the root at 8, a numeral's chain cut at depth 0 — `Pq 9` survives the patterns that
    -- agree to the bound (`7`, `8`, `9`, `10`) and not `6`, whose `Nat.zero` sits within it
    let pats := #[pq (mkNatLit 6), pq (mkNatLit 7), pq (mkNatLit 8), pq (mkNatLit 9), pq (mkNatLit 10)]
    check "depth 8" `typeclass_instances pats (pq (mkNatLit 9)) #[1, 2, 3, 4]
  trivial
-- Lean's singleton rule: on the one-field, non-class `S`, `(?m …).1 =?= v` is solved
-- as `?m := ⟨v⟩` at any transparency (`isDefEqSingleton`), so `Pr (?m.1)` unifies with `Pr (S.a Nat x)`, `Pr (x.1)`,
-- `Pr (?q.1)` and `Pr (S.a Nat ?q)` under every database and is a wildcard; on the two-field `S2` the rule is off
-- and `?m.1` labels as the constant form, kept for the constant form's goals under opacity where the unifier
-- refuses (`N` only, upstream's one label). The matrix: four patterns (the metavariable-headed projection, the
-- constant form over a metavariable, a hole, the projection of a plain definition over the metavariable) against
-- four goals under three databases, `isDefEq` under the database the control of each pair (`checkKept`: a pattern
-- the unifier accepts is never pruned)
/-- A plain definition over the structure value: the unifier unfolds it —
`isDefEqSingleton`'s `whnf s` runs under `applyHint`'s configuration, `.default` with the database's predicate — so
`(wrapS ?m).1` is `?m.1` to it and the singleton rule assigns, where the net's own reading at the `instances` level
leaves a plain definition folded; the metavariable-headedness is decided under the unifier's reading (`unifierWhnf`).
Under `cdb`'s `Hint Constants Opaque` neither unfolds it: the node labels as the constant form over `wrapS ?m`. -/
def wrapS (x : S Nat) : S Nat := x
def wrapS2 (x : S2 Nat) : S2 Nat := x
example (x : S Nat) (y : S2 Nat) : True := by
  run_tac withMainContext do
    let some xd := (← getLCtx).findFromUserName? `x | throwError "no x"
    let some yd := (← getLCtx).findFromUserName? `y | throwError "no y"
    let pr (e : Expr) := mkApp (mkConst ``Pr) e
    let n ← mkFreshExprMVar (mkConst ``Nat)
    for (S, v, wrap, singleton) in [(``S, mkFVar xd.fvarId, ``wrapS, true), (``S2, mkFVar yd.fvarId, ``wrapS2, false)] do
      let sT := mkApp (mkConst S) (mkConst ``Nat)
      let m ← mkFreshExprMVar sT
      let q ← mkFreshExprMVar sT
      let cst (e : Expr) := mkApp2 (mkConst (S ++ `a)) (mkConst ``Nat) e
      let wrapped := pr (mkProj S 0 (mkApp (mkConst wrap) m))
      let pats := #[pr (mkProj S 0 m), pr (cst m), pr n, wrapped]
      for db in [`typeclass_instances, `netdb, `cdb] do
        for (gn, g, ground) in [("x.1", pr (mkProj S 0 v), true), ("S.a Nat x", pr (cst v), true), ("?q.1", pr (mkProj S 0 q), false), ("S.a Nat ?q", pr (cst q), false)] do
          -- the wrapped pattern: a wildcard (`S`) or the constant form over `wrapS2 ?m`, itself evaluable (`S2`) where
          -- the wrapper unfolds; under `cdb` the constant form over the rigid `wrap ?m`, parted from the variable
          -- goals (`wrap/1` against `var x`), where the unifier refuses as well, and kept for the hole goals
          let expected := if db == `cdb && ground then #[0, 1, 2] else #[0, 1, 2, 3]
          checkKept s!"{S} under {db}, the goal {gn}" db pats g expected
      -- the rule's scope: `?m.1` against the constant form over a variable, under opacity; through the wrapper the
      -- same where the unifier unfolds it (`netdb`), off where it cannot (`cdb`)
      unless (← unifies `netdb (pr (mkProj S 0 m)) (pr (cst v))) == singleton do
        throwError "the control: the singleton rule on {S} under netdb expected {singleton}"
      unless (← unifies `netdb wrapped (pr (cst v))) == singleton do
        throwError "the control: the singleton rule through the wrapper on {S} under netdb expected {singleton}"
      if ← unifies `cdb wrapped (pr (cst v)) then
        throwError "the control: the wrapper stays folded for the unifier under cdb on {S}"
  exact (fun (_ : S Nat) (_ : S2 Nat) => trivial) x y
-- a let-bound variable: transparent (`Everything`) under `typeclass_instances`, a label under `vardb`'s `Hint
-- Variables Opaque` (`zetaDelta := false`)
example : True := by
  let y := 3
  run_tac withMainContext do
    let pq (e : Expr) := mkApp (mkConst ``Pq) e
    let n ← mkFreshExprMVar (mkConst ``Nat)
    let some yd := (← getLCtx).findFromUserName? `y | throwError "no y"
    let pats := #[pq (mkFVar yd.fvarId), pq (mkNatLit 3), pq n, pq (mkNatLit 4)]
    check "let-bound, transparent" `typeclass_instances pats (pq (mkFVar yd.fvarId)) #[0, 1, 2, 3]
    check "let-bound, opaque" `vardb pats (pq (mkFVar yd.fvarId)) #[0, 2]
  trivial
-- the local hints go through the net too (`make_hints`, `class_tactics.ml:428–429`): under entry (b) the context's
-- `Pq 0` and `Pq 1` are the entries under `Pq`, both pruned against `Pq 5` — Coq's 0 possibilities, not 2
example : ∀ (_ : Pq 0) (_ : Pq 1), True := by
  intro H1 H2
  run_tac do
    checkSearch "RefinedC.Search.Tests.Net." (mkApp (mkConst ``Pq) (mkNatLit 5)) (db := `netdb)
      #["1: looking for (Pq 5) with backtracking", "1: no match for (Pq 5), 0 possibilities"] (solved := false)
    checkSearch "RefinedC.Search.Tests.Net." (mkApp (mkConst ``Pq) (mkNatLit 1)) (db := `netdb)
      #["1: looking for (Pq 1) with backtracking", "1.1: exact H2 on (Pq 1), 0 subgoal(s)"]
  exact (fun (_ : Pq 0) (_ : Pq 1) => trivial) H1 H2

/-! The nodes are spelled under the database's configuration as the unifier has it — an
instance registered `hint_opaque` is not read through (Coq's `Everything` at the evaluable head, where the default
configuration read the instance's body and labelled it), and a let-bound variable under `Hint Variables Opaque` is
left folded (`zetaDelta := false`, as `liWithHintDb` sets it) -/
class Rel (α : Type) where rel : α → α → Prop
opaque myrel : Nat → Nat → Prop
opaque otherrel : Nat → Nat → Prop
@[li_instance] instance iRel : Rel Nat := ⟨myrel⟩   -- an `instance`: implicit-reducible, so `[local irreducible]` may move it below
class Pp (p : Prop) : Type where pp : Unit
create_hint_db odb discriminated
hint_opaque iRel : odb
example : True := by
  let v : Rel Nat := iRel
  run_tac withMainContext do
    let pp (e : Expr) := mkApp (mkConst ``Pp) e
    let a ← mkFreshExprMVar (mkConst ``Nat)
    let b ← mkFreshExprMVar (mkConst ``Nat)
    let p ← mkFreshExprMVar (mkSort .zero)
    let rel (i x y : Expr) := mkApp4 (mkConst ``Rel.rel) (mkConst ``Nat) i x y
    let pats := #[pp (rel (mkConst ``iRel) a b), pp (mkApp2 (mkConst ``myrel) a b), pp (mkApp2 (mkConst ``otherrel) a b), pp p]
    -- read through the instance: `Rel.rel Nat iRel 0 1` is `myrel 0 1`, `otherrel`'s pattern pruned
    check "instance read through" `typeclass_instances pats (pp (rel (mkConst ``iRel) (mkNatLit 0) (mkNatLit 1))) #[0, 1, 3]
    -- the instance opaque for `odb`: the reading stops at it, the node a wildcard, every pattern kept
    check "instance opaque: not read through" `odb pats (pp (rel (mkConst ``iRel) (mkNatLit 0) (mkNatLit 1))) #[0, 1, 2, 3]
    let some vd := (← getLCtx).findFromUserName? `v | throwError "no v"
    -- the let-bound instance: unfolded with variables transparent, folded under `vardb`
    check "let-bound instance, transparent" `typeclass_instances pats (pp (rel (mkFVar vd.fvarId) (mkNatLit 0) (mkNatLit 1))) #[0, 1, 3]
    check "let-bound instance, opaque" `vardb pats (pp (rel (mkFVar vd.fvarId) (mkNatLit 0) (mkNatLit 1))) #[0, 1, 2, 3]
  trivial

/-! A hypothesis stated through the dictionary's `SimplBoth` abbrev — upstream's notation
for `∀ b, SimplAndImpl b true true P Ps` — is read through `hintTypeR` as `applyHint` reads it, so its path is the
class's (read as it is, its `prod` label pruned it for every goal of the class): under entry (a) the local
instance is applied, 0 subgoals -/
example (P : Prop) (h : SimplBoth P (P ∧ True)) : True := by
  run_tac withMainContext do
    let some pd := (← getLCtx).findFromUserName? `P | throwError "no P"
    let safe ← mkFreshExprMVar (mkConst ``Bool)
    let changed ← mkFreshExprMVar (mkConst ``Bool)
    let ps ← mkFreshExprMVar (mkSort .zero)
    let goal := mkAppN (mkConst ``SimplAndImpl) #[mkConst ``Bool.true, safe, changed, mkFVar pd.fvarId, ps]
    checkSearch "RefinedC.Search.Tests.Net." goal
      #["1: looking for (SimplAndImpl true ?_ ?_ P ?_) with backtracking",
        "1.1: simple apply h on (SimplAndImpl true ?_ ?_ P ?_), 0 subgoal(s)"]
  exact (fun (_ : SimplBoth P (P ∧ True)) => trivial) h

/-! Under entries (b)/(c) — a database other than `typeclass_instances`, every
hypothesis whose conclusion head is the class — the head is read through `hintTypeR` as `kindOfType`, `hintPath`
and `applyHint` read it (Coq's `make_resolves` sees the notation's expansion): the same `SimplBoth` hypothesis is
collected under `SimplAndImpl` and applied under `netdb`, where on its type as it is its head was the abbreviation
and it was no entry -/
example (P : Prop) (h : SimplBoth P (P ∧ True)) : True := by
  run_tac withMainContext do
    let some pd := (← getLCtx).findFromUserName? `P | throwError "no P"
    let safe ← mkFreshExprMVar (mkConst ``Bool)
    let changed ← mkFreshExprMVar (mkConst ``Bool)
    let ps ← mkFreshExprMVar (mkSort .zero)
    let goal := mkAppN (mkConst ``SimplAndImpl) #[mkConst ``Bool.true, safe, changed, mkFVar pd.fvarId, ps]
    checkSearch "RefinedC.Search.Tests.Net." goal (db := `netdb)
      #["1: looking for (SimplAndImpl true ?_ ?_ P ?_) with backtracking",
        "1.1: simple apply h on (SimplAndImpl true ?_ ?_ P ?_), 0 subgoal(s)"]
  exact (fun (_ : SimplBoth P (P ∧ True)) => trivial) h

/-! The net cached per (database, head) follows the table — `attribute [local instance]`
goes to the scope's state (Lean's `addLocalEntry`), which a count of the extension's entries never saw; the key is
the table's entries under the head, so a scope's end and the next scope's instance of the same size are told apart -/
class K (n : Nat) : Type where k : Unit
@[reducible] def k1 : K 1 := ⟨()⟩
attribute [instance, li_instance] k1
@[reducible] def k2 : K 2 := ⟨()⟩
@[reducible] def k3 : K 3 := ⟨()⟩
example : True := by
  run_tac do
    -- the net for `K` built and cached here, with `k1` alone
    checkSearch "RefinedC.Search.Tests.Net." (mkApp (mkConst ``K) (mkNatLit 1))
      #["1: looking for (K 1) with backtracking", "1.1: exact k1 on (K 1), 0 subgoal(s)"]
    checkSearch "RefinedC.Search.Tests.Net." (mkApp (mkConst ``K) (mkNatLit 2))
      #["1: looking for (K 2) with backtracking", "1: no match for (K 2), 0 possibilities"] (solved := false)
  trivial
section
attribute [local instance, local li_instance] k2
example : True := by
  run_tac do
    checkSearch "RefinedC.Search.Tests.Net." (mkApp (mkConst ``K) (mkNatLit 2))
      #["1: looking for (K 2) with backtracking", "1.1: exact k2 on (K 2), 0 subgoal(s)"]
  trivial
end
section
attribute [local instance, local li_instance] k3
example : True := by
  run_tac do
    -- the swap: the table under `K` is `k1, k3` — as many entries as with `k2`, not the same
    checkSearch "RefinedC.Search.Tests.Net." (mkApp (mkConst ``K) (mkNatLit 3))
      #["1: looking for (K 3) with backtracking", "1.1: exact k3 on (K 3), 0 subgoal(s)"]
    checkSearch "RefinedC.Search.Tests.Net." (mkApp (mkConst ``K) (mkNatLit 2))
      #["1: looking for (K 2) with backtracking", "1: no match for (K 2), 0 possibilities"] (solved := false)
  trivial
end

/-! The transparent state: a reducibility status moved after the net is built (`[local irreducible]` on a
definition a pattern mentions; Coq's `rebuild_db` on `set_transparent_state`) — the standing of every constant the
labelling consulted is re-read, so `dd`, a wildcard while transparent, labels once irreducible and is a wildcard
again when the scope ends; and the standing `spell`'s unfolding consulted — an instance `[local irreducible]` is
no longer read through, its pattern a wildcard -/
class Pd (n : Nat) : Type where pd : Unit
def dd : Nat := 5
@[reducible] def i_dd : Pd dd := ⟨()⟩
attribute [instance, li_instance] i_dd
@[reducible] def i_3 : Pd 3 := ⟨()⟩
attribute [instance, li_instance] i_3
@[reducible] def i_rel : Pp (@Rel.rel Nat iRel 1 2) := ⟨()⟩
attribute [instance, li_instance] i_rel
example : True := by
  run_tac do
    checkSearch "RefinedC.Search.Tests.Net." (mkApp (mkConst ``Pd) (mkNatLit 7))
      #["1: looking for (Pd 7) with backtracking", "1: no match for (Pd 7), 1 possibilities"] (solved := false)
    checkSearch "RefinedC.Search.Tests.Net." (mkApp (mkConst ``Pp) (mkApp2 (mkConst ``otherrel) (mkNatLit 1) (mkNatLit 2)))
      #["1: looking for (Pp (otherrel 1 2)) with backtracking", "1: no match for (Pp (otherrel 1 2)), 0 possibilities"] (solved := false)
  trivial
section
attribute [local irreducible] dd
attribute [local irreducible] iRel
example : True := by
  run_tac do
    checkSearch "RefinedC.Search.Tests.Net." (mkApp (mkConst ``Pd) (mkNatLit 7))
      #["1: looking for (Pd 7) with backtracking", "1: no match for (Pd 7), 0 possibilities"] (solved := false)
    -- the unifier agrees: `dd` irreducible, `Pd dd` is not `Pd 5`
    checkSearch "RefinedC.Search.Tests.Net." (mkApp (mkConst ``Pd) (mkNatLit 5))
      #["1: looking for (Pd 5) with backtracking", "1: no match for (Pd 5), 0 possibilities"] (solved := false)
    checkSearch "RefinedC.Search.Tests.Net." (mkApp (mkConst ``Pp) (mkApp2 (mkConst ``otherrel) (mkNatLit 1) (mkNatLit 2)))
      #["1: looking for (Pp (otherrel 1 2)) with backtracking", "1: no match for (Pp (otherrel 1 2)), 1 possibilities"] (solved := false)
  trivial
end
example : True := by
  run_tac do
    checkSearch "RefinedC.Search.Tests.Net." (mkApp (mkConst ``Pd) (mkNatLit 5))
      #["1: looking for (Pd 5) with backtracking", "1.1: exact i_dd on (Pd 5), 0 subgoal(s)"]
  trivial

/-! A status moved on a constant consulted only inside a match discriminant. The
pattern `Pp (match HasB.b with | true => myrel 1 2 | false => otherrel 1 2)` read through the instance `iB` to
`myrel 1 2` (`spell`'s `whnf` at `.default` transparency under the database's predicate, where Lean's `whnfMatcher`
at `.instances` swapped in its own `canUnfoldAtMatcher` and consulted neither the predicate nor the cache's
standings), so `Pp (otherrel 1 2)` had 0 possibilities; `[local irreducible] iB` left the match stuck — the
matcher constant evaluable, the node a wildcard — and the cached net was rebuilt, 1 possibility; the scope's end
restored the reading. Now the node is `everything` in both states — Coq's `Case` arm by
the scrutinee's own discr: `HasB.b` reads to the constructor `true` with `iB` reducible, and to an evaluable
projection's application, `everything`, with it irreducible — so the three states read 1 possibility alike and this
probe no longer observes the rebuild (the discriminant is still read under the predicate and `iB`'s standing noted;
the probes below keep the rebuild observable); the unifier refuses in both states: not solved -/
class HasB where b : Bool
@[li_instance] instance iB : HasB := ⟨true⟩
@[reducible] def i_m : Pp (match HasB.b with | true => myrel 1 2 | false => otherrel 1 2) := ⟨()⟩
attribute [instance, li_instance] i_m
example : True := by
  run_tac do
    checkSearch "RefinedC.Search.Tests.Net." (mkApp (mkConst ``Pp) (mkApp2 (mkConst ``otherrel) (mkNatLit 1) (mkNatLit 2)))
      #["1: looking for (Pp (otherrel 1 2)) with backtracking", "1: no match for (Pp (otherrel 1 2)), 1 possibilities"] (solved := false)
  trivial
section
attribute [local irreducible] iB
example : True := by
  run_tac do
    checkSearch "RefinedC.Search.Tests.Net." (mkApp (mkConst ``Pp) (mkApp2 (mkConst ``otherrel) (mkNatLit 1) (mkNatLit 2)))
      #["1: looking for (Pp (otherrel 1 2)) with backtracking", "1: no match for (Pp (otherrel 1 2)), 1 possibilities"] (solved := false)
  trivial
end
example : True := by
  run_tac do
    checkSearch "RefinedC.Search.Tests.Net." (mkApp (mkConst ``Pp) (mkApp2 (mkConst ``otherrel) (mkNatLit 1) (mkNatLit 2)))
      #["1: looking for (Pp (otherrel 1 2)) with backtracking", "1: no match for (Pp (otherrel 1 2)), 1 possibilities"] (solved := false)
  trivial

/-! The pattern side: an extern's pattern is spelled with its holes
reopened as metavariables — left as loose bound variables, no node containing a hole was ever spelled, and the
pattern `Pp (Rel.rel ?a ?b)` labelled `gr Rel.rel` where the goal `Pp (Rel.rel 0 1)` reads through `iRel` to
`gr myrel`: pruned where the syntactic matcher matches. Now the pattern reads `myrel ?a ?b` and the extern is
found -/
@[li_hint_extern 1 (Pp (@Rel.rel Nat iRel _ _)) : typeclass_instances, li_extern_single_success] def pp_rel_ext : TacticM Unit := do
  evalTactic (← `(tactic| exact ⟨()⟩))
example : True := by
  run_tac do
    checkSearch "RefinedC.Search.Tests.Net." (mkApp (mkConst ``Pp) (mkApp4 (mkConst ``Rel.rel) (mkConst ``Nat) (mkConst ``iRel) (mkNatLit 0) (mkNatLit 1)))
      #["1: looking for (Pp (Rel.rel 0 1)) with backtracking", "1.1: (*external*) pp_rel_ext on (Pp (Rel.rel 0 1)), 0 subgoal(s)"]
  trivial

/-! A goal node the reading reduced further than the pattern's could follow — the
`@[implicit_reducible]` recursion of `Nat.add`, `Nat.sub`, `Nat.mul`, `List.length` on a literal or constructor
argument: `x + 3` read `Nat.succ (Nat.add x 2)`, and `2 + 3` read `5` by Lean's native `reduceNat?` (outside any
unfolding predicate), where the pattern's `?a + ?b` stopped at `Nat.add ?a ?b` — an extern the syntactic matcher
matches was pruned. The reading now stops at such a constant on both sides, its loop folding no closed arithmetic
(`spellUnfold`, `readWhnf`; upstream's net reduces nothing: `Nat.add x 3` is `Everything` on its goal side, `GRLabel
Nat.add` on its pattern side; inside `whnfCore` the full `whnf` still folds on a matcher's discriminant or a
recursor's major premise, which reached `2 + 3` through a reducible definition by `match` before the reading
stopped at such definitions — the probe after the alias one). The matrix: the extern patterns against the goals under `typeclass_instances`,
`matchSyntactic` the control of each pair (a pattern the matcher matches is never pruned); then the search: a cost-1
extern on `Pn ((_ : Nat) + _)` found for `Pn (x + 3)` and `Pn (2 + 3)`. `Nat.sub` is left out: the counterparts' guard
makes it opaque for `typeclass_instances` on the integrated tree, which would move the expectations -/
class Pn (n : Nat) : Type where pn : Unit

/-- The patterns as an extern's (`patDiscrSyntactic`, each with its holes), the goal under `valDiscr`, the syntactic
matcher the control. -/
def checkKeptExtern (label : String) (db : Name) (pats : Array (Array MVarId × Expr)) (goal : Expr) (expected : Array Nat) : MetaM Unit := do
  let d ← getLiHintDb (m := MetaM) db
  let mut t := Trie.empty
  for i in [0:pats.size] do t := t.insert (← pathOf (patDiscrSyntactic d) pats[i]!.2) i
  let got := (← t.lookup (valDiscr d) goal).qsort (· < ·)
  for i in [0:pats.size] do
    let (pvars, p) := pats[i]!
    if (← withoutModifyingState (matchSyntactic pvars p goal)) && !got.contains i then
      throwError "{label}: pattern {i} is matched by the syntactic matcher and the net pruned it (survivors {got})"
  unless got == expected do throwError "{label}: survivors {got}, expected {expected}"

@[li_hint_extern 1 (Pn ((_ : Nat) + _)) : typeclass_instances, li_extern_single_success] def pn_add_ext : TacticM Unit := do
  evalTactic (← `(tactic| exact ⟨()⟩))
example (x y : Nat) (l : List Nat) : True := by
  run_tac withMainContext do
    let some xd := (← getLCtx).findFromUserName? `x | throwError "no x"
    let some yd := (← getLCtx).findFromUserName? `y | throwError "no y"
    let some ld := (← getLCtx).findFromUserName? `l | throwError "no l"
    let nat := mkConst ``Nat
    let pn (e : Expr) := mkApp (mkConst ``Pn) e
    let add (a b : Expr) := mkApp6 (mkConst ``HAdd.hAdd [.zero, .zero, .zero]) nat nat nat (mkApp2 (mkConst ``instHAdd [.zero]) nat (mkConst ``instAddNat)) a b
    let mul (a b : Expr) := mkApp6 (mkConst ``HMul.hMul [.zero, .zero, .zero]) nat nat nat (mkApp2 (mkConst ``instHMul [.zero]) nat (mkConst ``instMulNat)) a b
    let len (l : Expr) := mkApp2 (mkConst ``List.length [.zero]) nat l
    let cons (h t : Expr) := mkApp3 (mkConst ``List.cons [.zero]) nat h t
    let a ← mkFreshExprMVar nat
    let b ← mkFreshExprMVar nat
    let d ← mkFreshExprMVar nat
    let hd ← mkFreshExprMVar nat
    let tl ← mkFreshExprMVar (mkApp (mkConst ``List [.zero]) nat)
    let p ← mkFreshExprMVar nat
    let pats : Array (Array MVarId × Expr) := #[
      (#[a.mvarId!, b.mvarId!], pn (add a b)),
      (#[hd.mvarId!, tl.mvarId!], pn (len (cons hd tl))),
      (#[p.mvarId!], pn p),
      (#[d.mvarId!], pn (mul d (mkNatLit 2)))]
    let x := mkFVar xd.fvarId
    let y := mkFVar yd.fvarId
    let l := mkFVar ld.fvarId
    -- `x + 3`, `2 + 3`, `x + y`, `2 * 2`, `(x :: l).length`: the goal's node stops at `Nat.add`, `Nat.mul`,
    -- `List.length` — evaluable, `everything` — so every pattern is kept; before the stop `x + 3` labelled
    -- `gr Nat.succ`, `2 + 3` the numeral `5` and `(x :: l).length` `gr Nat.succ`, each parted from its pattern's label
    checkKeptExtern "x + 3" `typeclass_instances pats (pn (add x (mkNatLit 3))) #[0, 1, 2, 3]
    checkKeptExtern "2 + 3" `typeclass_instances pats (pn (add (mkNatLit 2) (mkNatLit 3))) #[0, 1, 2, 3]
    checkKeptExtern "x + y" `typeclass_instances pats (pn (add x y)) #[0, 1, 2, 3]
    checkKeptExtern "2 * 2" `typeclass_instances pats (pn (mul (mkNatLit 2) (mkNatLit 2))) #[0, 1, 2, 3]
    checkKeptExtern "(x :: l).length" `typeclass_instances pats (pn (len (cons x l))) #[0, 1, 2, 3]
    -- a rigid head: `Nat.succ x` is the constructor's label, kept by the hole alone
    checkKeptExtern "Nat.succ x" `typeclass_instances pats (pn (mkApp (mkConst ``Nat.succ) x)) #[2]
    checkSearch "RefinedC.Search.Tests.Net." (pn (add x (mkNatLit 3)))
      #["1: looking for (Pn (x + 3)) with backtracking", "1.1: (*external*) pn_add_ext on (Pn (x + 3)), 0 subgoal(s)"]
    checkSearch "RefinedC.Search.Tests.Net." (pn (add (mkNatLit 2) (mkNatLit 3)))
      #["1: looking for (Pn (2 + 3)) with backtracking", "1.1: (*external*) pn_add_ext on (Pn (2 + 3)), 0 subgoal(s)"]
  exact (fun (_ : Nat) (_ : Nat) (_ : List Nat) => trivial) x y l

/-! A database created without `discriminated` — Coq's `ts = None` net, not modelled — is
refused (class 2, uncatchable) by a search consulting it, never netted as if discriminated -/
class Q0 : Type where q0 : Unit
create_hint_db plaindb
@[li_hint_extern 0 (Q0) : plaindb, li_extern_single_success] def q0_ext : TacticM Unit := do
  evalTactic (← `(tactic| exact ⟨()⟩))
example : True := by
  run_tac do
    match ← tryCatch (do discard <| searchFirst `plaindb (mkConst ``Q0); pure (none : Option Exception))
        (fun e => pure (some e)) with
    | none => throwError "a search consulting the undiscriminated database must be refused"
    | some e =>
      unless liIsUnsupported e do throwError "the refusal must be class 2 (unsupported capability); got: {e.toMessageData}"
      let msg ← e.toMessageData.toString
      unless (msg.splitOn "plaindb").length > 1 && (msg.splitOn "discriminated").length > 1 do
        throwError "the refusal must name the database and the flag; got: {msg}"
  trivial

/-! The parameters of a syntactic `Expr.proj` are read off the value's type at default
transparency (`projParams?`), and the constants that reading unfolds are noted for the cache — an alias type made
`[irreducible]` after the cache fills moves the label from `gr S3.a` with its parameters to the `proj S3 0 0`
fallback, which a cached net could not see. The entry `i_yv : Pr3 (yv.1)` (the syntactic projection, by `projExpr%`:
an elaborated `yv.1` is the constant form; `S3.a` opaque for `typeclass_instances` so that the label is the
constant's and not a wildcard — last in this module, so that no other probe sees the registration) is found for the
goal `Pr3 (yv.1)`; still found under `[local irreducible] Alias` — `Alias`'s standing moved, the net rebuilt, both
sides `proj S3 0 0` — where before the fix the cached `gr S3.a` entry was pruned against the goal's fallback label,
which the unifier accepts; and found again after the scope -/
structure S3 (α : Type) where
  a : Nat
class Pr3 (n : Nat) : Type where pr3 : Unit
def Alias := S3 Nat
def yv : Alias := ⟨5⟩
/-- The syntactic projection `Expr.proj S i c` as a term (elaborated terms carry none: `c.1` is the constant form). -/
elab "projExpr% " S:ident i:num c:term : term => do
  let S ← resolveGlobalConstNoOverload S
  let c ← Term.elabTerm c none
  return mkProj S i.getNat c
hint_opaque S3.a : typeclass_instances
@[reducible] def i_yv : Pr3 (projExpr% S3 0 yv) := ⟨()⟩
attribute [instance, li_instance] i_yv
example : True := by
  run_tac do
    checkSearch "RefinedC.Search.Tests.Net." (mkApp (mkConst ``Pr3) (mkProj ``S3 0 (mkConst ``yv)))
      #["1: looking for (Pr3 yv.1) with backtracking", "1.1: exact i_yv on (Pr3 yv.1), 0 subgoal(s)"]
  trivial
section
attribute [local irreducible] Alias
example : True := by
  run_tac do
    checkSearch "RefinedC.Search.Tests.Net." (mkApp (mkConst ``Pr3) (mkProj ``S3 0 (mkConst ``yv)))
      #["1: looking for (Pr3 yv.1) with backtracking", "1.1: exact i_yv on (Pr3 yv.1), 0 subgoal(s)"]
  trivial
end
example : True := by
  run_tac do
    checkSearch "RefinedC.Search.Tests.Net." (mkApp (mkConst ``Pr3) (mkProj ``S3 0 (mkConst ``yv)))
      #["1: looking for (Pr3 yv.1) with backtracking", "1.1: exact i_yv on (Pr3 yv.1), 0 subgoal(s)"]
  trivial

/-! A `@[reducible]` definition whose unfolding is not a plain delta-beta — by
`match` (`isZ`, `mk5`) or by structural recursion (`fz`, a `_sunfold` sibling) — was unfolded by the reading, and
`whnfCore` then reduced the match or the recursor on the spot with the full `whnf` on its discriminant: `isZ (2 + 3)`
read to `0` (`reduceNat?` inside the matcher's reading), `isZ (x + 3)` to `0` as well (`reduceRec`'s offset reading
`Nat.succ (x + 2)`), `(mk5 (2 + 3)).1` to `0` through the projection's structure argument, where the pattern's
`isZ (?a + ?b)` stayed at the stuck matcher — pruned where the syntactic matcher matches. The reading stops at such a
definition on both sides (`plainUnfolding`): the goal's node is the evaluable constant's `everything`, the pattern's
`gr isZ` — Coq's labels. The matrix as the arithmetic one: three patterns and a hole against six goals,
`matchSyntactic` the control of each pair; the readings' heads kept; the search finding a cost-1 extern on
`Pn (isZ ((_ : Nat) + _))` for `Pn (isZ (x + 3))` and `Pn (isZ (2 + 3))`. -/
@[reducible] def isZ (n : Nat) : Nat := match n with | 0 => 1 | _ + 1 => 0
@[reducible] def fz : Nat → Nat | 0 => 0 | n + 1 => fz n
@[reducible] def mk5 (n : Nat) : S Nat := match n with | 0 => ⟨5⟩ | k + 1 => ⟨k⟩
@[li_hint_extern 1 (Pn (isZ ((_ : Nat) + _))) : typeclass_instances, li_extern_single_success] def pn_isz_ext : TacticM Unit := do
  evalTactic (← `(tactic| exact ⟨()⟩))
example (x : Nat) : True := by
  run_tac withMainContext do
    let some xd := (← getLCtx).findFromUserName? `x | throwError "no x"
    let nat := mkConst ``Nat
    let pn (e : Expr) := mkApp (mkConst ``Pn) e
    let add (a b : Expr) := mkApp6 (mkConst ``HAdd.hAdd [.zero, .zero, .zero]) nat nat nat (mkApp2 (mkConst ``instHAdd [.zero]) nat (mkConst ``instAddNat)) a b
    let isz (e : Expr) := mkApp (mkConst ``isZ) e
    let fzE (e : Expr) := mkApp (mkConst ``fz) e
    let mk5p (e : Expr) := mkProj ``S 0 (mkApp (mkConst ``mk5) e)
    let a ← mkFreshExprMVar nat; let b ← mkFreshExprMVar nat
    let c ← mkFreshExprMVar nat; let d ← mkFreshExprMVar nat
    let e1 ← mkFreshExprMVar nat; let f1 ← mkFreshExprMVar nat
    let p ← mkFreshExprMVar nat
    let pats : Array (Array MVarId × Expr) := #[
      (#[a.mvarId!, b.mvarId!], pn (isz (add a b))),
      (#[c.mvarId!, d.mvarId!], pn (fzE (add c d))),
      (#[e1.mvarId!, f1.mvarId!], pn (mk5p (add e1 f1))),
      (#[p.mvarId!], pn p)]
    let x := mkFVar xd.fvarId
    let db ← getLiHintDb (m := MetaM) `typeclass_instances
    let two3 := add (mkNatLit 2) (mkNatLit 3)
    -- the reading stops at the three definitions: each goal node keeps its head (before: `0`, `0`, `0`, `⟨4⟩`)
    for (nm, g, hd) in [("isZ (2 + 3)", isz two3, ``isZ), ("isZ (x + 3)", isz (add x (mkNatLit 3)), ``isZ),
        ("fz (2 + 3)", fzE two3, ``fz), ("mk5 (2 + 3)", mkApp (mkConst ``mk5) two3, ``mk5)] do
      let r ← readWhnf db g
      unless r.getAppFn.isConstOf hd do throwError "the reading of {nm}: {r}, expected the head {hd} kept"
    -- the goal's node `everything` at the stopped constant: every pattern kept
    checkKeptExtern "isZ (2 + 3)" `typeclass_instances pats (pn (isz two3)) #[0, 1, 2, 3]
    checkKeptExtern "isZ (x + 3)" `typeclass_instances pats (pn (isz (add x (mkNatLit 3)))) #[0, 1, 2, 3]
    checkKeptExtern "isZ (0 + 0)" `typeclass_instances pats (pn (isz (add (mkNatLit 0) (mkNatLit 0)))) #[0, 1, 2, 3]
    checkKeptExtern "fz (2 + 3)" `typeclass_instances pats (pn (fzE two3)) #[0, 1, 2, 3]
    checkKeptExtern "(mk5 (2 + 3)).1" `typeclass_instances pats (pn (mk5p two3)) #[0, 1, 2, 3]
    checkKeptExtern "(mk5 (x + 3)).1" `typeclass_instances pats (pn (mk5p (add x (mkNatLit 3)))) #[0, 1, 2, 3]
    checkSearch "RefinedC.Search.Tests.Net." (pn (isz (add x (mkNatLit 3))))
      #["1: looking for (Pn (isZ (x + 3))) with backtracking", "1.1: (*external*) pn_isz_ext on (Pn (isZ (x + 3))), 0 subgoal(s)"]
    checkSearch "RefinedC.Search.Tests.Net." (pn (isz two3))
      #["1: looking for (Pn (isZ (2 + 3))) with backtracking", "1.1: (*external*) pn_isz_ext on (Pn (isZ (2 + 3))), 0 subgoal(s)"]
  exact (fun (_ : Nat) => trivial) x

/-! `hintTypeR`'s reading of an entry's type noted for the cache. The instance
`iPB : PB 3` through the abbrev `PB n := PA n` (Lean keys it under `PA`) is found for `PA 3` and the net for `PA`
cached; `[local irreducible] PB` (under `allowUnsafeReducibility`: a reducible made irreducible) leaves `hintTypeR`
at `PB 3`, so a fresh build labels the entry `gr PB` and prunes it for `PA 3` — the unifier refuses the pair too —
where the cached net, built with no standing for `PB`, kept it (`1 possibilities`); the scope's end restores it. -/
class PA (n : Nat) : Type where pa : Unit
abbrev PB (n : Nat) := PA n
@[li_instance] instance iPB : PB 3 := ⟨()⟩
example : True := by
  run_tac do
    checkSearch "RefinedC.Search.Tests.Net." (mkApp (mkConst ``PA) (mkNatLit 3))
      #["1: looking for (PA 3) with backtracking", "1.1: exact iPB on (PA 3), 0 subgoal(s)"]
  trivial
section
set_option allowUnsafeReducibility true in  -- Lean lets an abbrev change standing only under this option, and the change is what the test reads
attribute [local irreducible] PB
example : True := by
  run_tac do
    if ← unifies `typeclass_instances (← hintTypeR (← inferType (mkConst ``iPB))) (mkApp (mkConst ``PA) (mkNatLit 3)) then
      throwError "the control: the unifier identifies PB 3 with PA 3 under [local irreducible] PB"
    checkSearch "RefinedC.Search.Tests.Net." (mkApp (mkConst ``PA) (mkNatLit 3))
      #["1: looking for (PA 3) with backtracking", "1: no match for (PA 3), 0 possibilities"] (solved := false)
  trivial
end
example : True := by
  run_tac do
    checkSearch "RefinedC.Search.Tests.Net." (mkApp (mkConst ``PA) (mkNatLit 3))
      #["1: looking for (PA 3) with backtracking", "1.1: exact iPB on (PA 3), 0 subgoal(s)"]
  trivial

/-! A matcher or recursor in a non-head position of a `@[reducible]` definition's body — in an
argument (`gArg`), a `let`'s value (`gLet`), a `casesOn` in argument position (`gCases`), a constructor's argument
(`gPair`), under `id` (`gId`) — is exposed by the delta step and reduced by the sub-term's spelling with the full
`whnf` on its discriminant: `gArg (2 + 3)` read to `Nat.succ 0`'s path where the pattern's `gArg (?a + ?b)` stays at
the stuck matcher under `Nat.succ` — twelve pruned-but-matching pairs. The reading stops at a
definition whose body contains such a constant anywhere (`plainUnfolding` by `Expr.find?`): the readings' heads kept,
every pattern kept against every goal (the stopped constant's node `everything`), the cost-1 extern found. -/
@[reducible] def gArg (n : Nat) : Nat := Nat.succ (match n with | 0 => 1 | _ + 1 => 0)
@[reducible] def gLet (n : Nat) : Nat := let m := match n with | 0 => 1 | _ + 1 => 0; Nat.succ m
@[reducible] def gCases (n : Nat) : Nat := Nat.succ (Nat.casesOn n 1 fun _ => 0)
@[reducible] def gPair (n : Nat) : Nat × Nat := (match n with | 0 => 1 | _ + 1 => 0, n)
@[reducible] def gId (n : Nat) : Nat := id (match n with | 0 => 1 | _ + 1 => 0)
@[li_hint_extern 1 (Pn (gArg ((_ : Nat) + _))) : typeclass_instances, li_extern_single_success] def pn_garg_ext : TacticM Unit := do
  evalTactic (← `(tactic| exact ⟨()⟩))
example (x : Nat) : True := by
  run_tac withMainContext do
    let some xd := (← getLCtx).findFromUserName? `x | throwError "no x"
    let nat := mkConst ``Nat
    let pn (e : Expr) := mkApp (mkConst ``Pn) e
    let add (a b : Expr) := mkApp6 (mkConst ``HAdd.hAdd [.zero, .zero, .zero]) nat nat nat (mkApp2 (mkConst ``instHAdd [.zero]) nat (mkConst ``instAddNat)) a b
    let app (f : Name) (e : Expr) := mkApp (mkConst f) e
    let pairFst (e : Expr) := mkProj ``Prod 0 (mkApp (mkConst ``gPair) e)
    let shapes : List (String × (Expr → Expr) × Name) :=
      [("gArg", app ``gArg, ``gArg), ("gLet", app ``gLet, ``gLet), ("gCases", app ``gCases, ``gCases),
       ("(gPair _).1", pairFst, ``gPair), ("gId", app ``gId, ``gId)]
    let mut pats : Array (Array MVarId × Expr) := #[]
    for (_, mk, _) in shapes do
      let a ← mkFreshExprMVar nat; let b ← mkFreshExprMVar nat
      pats := pats.push (#[a.mvarId!, b.mvarId!], pn (mk (add a b)))
    let p ← mkFreshExprMVar nat
    pats := pats.push (#[p.mvarId!], pn p)
    let x := mkFVar xd.fvarId
    let db ← getLiHintDb (m := MetaM) `typeclass_instances
    let all := #[0, 1, 2, 3, 4, 5]
    for (nm, mk, hd) in shapes do
      for (gn, g) in [("2 + 3", add (mkNatLit 2) (mkNatLit 3)), ("x + 3", add x (mkNatLit 3)), ("0 + 0", add (mkNatLit 0) (mkNatLit 0))] do
        -- the reading stops at the definition (before: `Nat.succ 0`'s path, `0`, or `⟨0, _⟩.1`'s)
        let r ← readWhnf db (mkApp (mkConst hd) g)
        unless r.getAppFn.isConstOf hd do throwError "the reading of {nm} ({gn}): {r}, expected the head {hd} kept"
        checkKeptExtern s!"{nm} ({gn})" `typeclass_instances pats (pn (mk g)) all
    checkSearch "RefinedC.Search.Tests.Net." (pn (app ``gArg (add x (mkNatLit 3))))
      #["1: looking for (Pn (gArg (x + 3))) with backtracking", "1.1: (*external*) pn_garg_ext on (Pn (gArg (x + 3))), 0 subgoal(s)"]
    checkSearch "RefinedC.Search.Tests.Net." (pn (app ``gArg (add (mkNatLit 2) (mkNatLit 3))))
      #["1: looking for (Pn (gArg (2 + 3))) with backtracking", "1.1: (*external*) pn_garg_ext on (Pn (gArg (2 + 3))), 0 subgoal(s)"]
  exact (fun (_ : Nat) => trivial) x

/-! `hintTypeR`'s noting reading at `.default`, where `whnfMatcher` keeps the predicate. The
instance `iM`'s type is a match on the abbrev `bb` (Lean keys it under `PA`); the net for `PA` is built with `bb`
noted; `[local irreducible] bb` leaves the match stuck — the entry a wildcard, `PA 4` reaching it (`1 possibilities`,
the unifier refusing) — where a reading at `.reducible` consulted `bb` only through `canUnfoldAtMatcher`, noted
nothing, and reused the cached net (`0 possibilities`); the scope's end restores it. -/
abbrev bb := true
@[li_instance] instance iM : (match bb with | true => PA 3 | false => PA 4) := ⟨()⟩
example : True := by
  run_tac do
    checkSearch "RefinedC.Search.Tests.Net." (mkApp (mkConst ``PA) (mkNatLit 3))
      #["1: looking for (PA 3) with backtracking", "1.1: exact iM on (PA 3), 0 subgoal(s)"]
    checkSearch "RefinedC.Search.Tests.Net." (mkApp (mkConst ``PA) (mkNatLit 4))
      #["1: looking for (PA 4) with backtracking", "1: no match for (PA 4), 0 possibilities"] (solved := false)
  trivial
section
set_option allowUnsafeReducibility true in  -- Lean lets an abbrev change standing only under this option, and the change is what the test reads
attribute [local irreducible] bb
example : True := by
  run_tac do
    checkSearch "RefinedC.Search.Tests.Net." (mkApp (mkConst ``PA) (mkNatLit 4))
      #["1: looking for (PA 4) with backtracking", "1: no match for (PA 4), 1 possibilities"] (solved := false)
  trivial
end
example : True := by
  run_tac do
    checkSearch "RefinedC.Search.Tests.Net." (mkApp (mkConst ``PA) (mkNatLit 4))
      #["1: looking for (PA 4) with backtracking", "1: no match for (PA 4), 0 possibilities"] (solved := false)
  trivial

/-! The engine's holes are Coq's evars, assigned by unification alone. `ci [h : InhN Nat] :
Cn h.x` on `Cn 0`: the conclusion's unification is stuck at `InhN.x ?h =?= 0`, and upstream's `w_unify` leaves it
so — `1: no match for (C 0), 1 possibilities`, `Proof search failed` under the switch's `coqc` —
where the telescope's synthetic hole was filled by Lean's `synthPending` with the host's own instance,
`simple apply ci … 0 subgoal(s)`, by the host's instance order (with a second instance declared later, `Cn 7`
instead); the holes `.syntheticOpaque` now, `no match` on every one. -/
class Cn (n : Nat) : Prop
class InhN (A : Type) where x : A
@[li_instance] instance instInhN : InhN Nat := ⟨0⟩
@[li_instance] instance ci [h : InhN Nat] : Cn h.x := ⟨⟩
example : True := by
  run_tac do
    checkSearch "RefinedC.Search.Tests.Net." (mkApp (mkConst ``Cn) (mkNatLit 0))
      #["1: looking for (Cn 0) without backtracking", "1: no match for (Cn 0), 1 possibilities"] (solved := false)
  trivial
@[li_instance] instance instInhN' : InhN Nat := ⟨7⟩
example : True := by
  run_tac do
    checkSearch "RefinedC.Search.Tests.Net." (mkApp (mkConst ``Cn) (mkNatLit 0))
      #["1: looking for (Cn 0) without backtracking", "1: no match for (Cn 0), 1 possibilities"] (solved := false)
    checkSearch "RefinedC.Search.Tests.Net." (mkApp (mkConst ``Cn) (mkNatLit 7))
      #["1: looking for (Cn 7) without backtracking", "1: no match for (Cn 7), 1 possibilities"] (solved := false)
  trivial

/-! The `Case` arm's probe matrix: Coq's
`Case` arm on the goal side (`btermdn.ml:124–129` — `Everything` on a constructor scrutinee and on an `Everything` one,
`CaseLabel` with the scrutinee alone otherwise) and `PCase → None` on an extern's pattern side (`:169–190`), against
the port's reading: a matcher, `casesOn` or recursor application whose scrutinee is a constructor (or `everything`)
is `everything` on the goal side under every database (`caseScrutinee?`, before any reading); a stuck one is the
matcher constant's `gr` label with the motive, the scrutinee and the alternatives on the stack under an opaque
database and `everything` under an evaluating one (a stuck `casesOn` reads to `Nat.rec`, a recursor, labelled
`gr Nat.rec/4` under every database); on the pattern side every such node is a wildcard. The arm reads what
`whnfCore` reduces on: every discriminant of a matcher — Lean's match
compiler splits on whichever column decides, `match x, y with | _, 0 => …` on `y` — the major premise of every
auxiliary recursor (`recOn` as `casesOn`) and of `Quot.lift`/`Quot.ind` (`Quot.mk` its constructor), the head looked
through `mdata`; with the first discriminant alone eleven pairs are pruned and accepted on the
instance side under each opaque database (the goal reduced by the reading, the instance pattern keeping its label,
the unifier assigning the hole from the class's first argument and reducing): the rows `G11`–`G16`, `B1`, `P10`–`P13`,
`Q1` below carry those shapes. The firing is decided directly — the node
read by `whnfCore` as the unifier reads it (`caseFires`) instead of by the discriminants' labels, which missed the
major's reading by `whnf`: `2 + 3` cleaned to a successor (`cleanupNatOffsetMajor`), a closed `Nat.add`/`Nat.beq`
folded (`reduceNat?`), K on `Eq.refl`; and the head and the gate through `mdata` anywhere in the spine (`whnfCore`'s
`updateFn`, Coq's `Cast` at any position) — the rows `G17`–`G20`, `B3`, `P14`–`P16`, `Q3`. Twenty `Nat` goals against
sixteen patterns and three `Bool` goals against three, under
the three databases on both sides (an extern's pattern by `patDiscrSyntactic`, an instance's by `valDiscr`), each
pair with the unifier's answer: the net's invariant — a pattern the unifier accepts is never pruned — asserted on every
pair; the other direction is not Coq's (the wildcards keep what the unifier refuses), its figures asserted. With the numeral `0` for its constructor scrutinee — `OfNat.ofNat`, opaque under
the opaque databases, so not Coq's `Construct` case — the matrix finds no pruned-and-accepted pair; the `Nat.zero`
rows found eight under each opaque database on both sides (the reading's `whnfCore` iota-reducing the goal's match on
a constructor regardless of the predicate, the pattern's `gr <matcher>/4` label pruning what the unifier, assigning
`?n := Nat.zero` and reducing, accepts): the rule above closes them. Lean shares one matcher constant across a
module's definitions of one pattern shape (`mB`'s match is `isZ.match_1` above), so two matches on one scrutinee are
one label here as Coq's `CaseLabel` is one wherever their shapes coincide. -/
class Pq2 (n : Nat) (p : Prop) : Type where pq2 : Unit
def NA : Prop := True
def NB : Prop := False
def mA (x : Nat) : Prop := match x with | 0 => NA | _ + 1 => NB
def mB (x : Nat) : Prop := match x with | 0 => NA | _ + 1 => NB
def mC (x : Nat) : Prop := match x with | 0 => NA | 1 => NB | _ + 2 => NB
def cD (x : Nat) : Prop := Nat.casesOn x NA (fun _ => NB)
def mD (b : Bool) : Prop := match b with | true => NA | false => NB
class Pq2b (b : Bool) (p : Prop) : Type where pq2b : Unit
/-- two discriminants, the case tree on the second (`casesOn y`) -/
def m2 (x y : Nat) : Prop := match x, y with | _, 0 => NA | _, _ + 1 => NB
def m2b (x : Nat) (b : Bool) : Prop := match x, b with | _, true => NA | _, false => NB
/-- `Nat.recOn`: an auxiliary recursor `whnfCore` unfolds by `isAuxDef`, not a `casesOn` -/
def rD (x : Nat) : Prop := Nat.recOn x NA (fun _ _ => NB)
/-- `Quot.lift` on `Quot.mk`: `reduceQuotRec` -/
def qD (x : Nat) : Prop := Quot.lift (fun _ => NA) (fun _ _ _ => rfl) (Quot.mk (fun _ _ => True) x)
/-- `Eq.ndrec` on `Eq.refl`: an auxiliary recursor by name (`AuxRecursor.lean`), its major the equation, K -/
def eD (x : Nat) : Prop := @Eq.ndrec Nat x (fun _ => Prop) NA x (Eq.refl x)
/-- `a + b` on `Nat` as the elaborator spells it: `HAdd.hAdd Nat Nat Nat (instHAdd Nat instAddNat) a b` -/
def plus (a b : Expr) : Expr :=
  mkApp6 (mkConst ``HAdd.hAdd [.zero, .zero, .zero]) (mkConst ``Nat) (mkConst ``Nat) (mkConst ``Nat)
    (mkApp2 (mkConst ``instHAdd [.zero]) (mkConst ``Nat) (mkConst ``instAddNat)) a b
/-- the head applied to its first `k` arguments wrapped in `mdata`: `mdata` in the middle of the spine -/
def withMDataAt (e : Expr) (k : Nat) : Expr :=
  let args := e.getAppArgs
  mkAppN (mkMData {} (mkAppN e.getAppFn (args.extract 0 k))) (args.extract k args.size)
/-- the keys of the numeral `n`: `Nat.succ` over `n − 1`, down to `Nat.zero` -/
def natKeys (n : Nat) : List Key := List.replicate n (some (.gr ``Nat.succ, 1)) ++ [some (.gr ``Nat.zero, 0)]
/-- The definition's body at `e` (its value, a lambda, applied). -/
def bodyAt (f : Name) (e : Expr) : MetaM Expr := do
  let some v := (← getConstInfo f).value? | throwError "{f}: no value"
  return (v.beta #[e]).headBeta
def bodyAt2 (f : Name) (a b : Expr) : MetaM Expr := do
  let some v := (← getConstInfo f).value? | throwError "{f}: no value"
  return (v.beta #[a, b]).headBeta
/-- the application's head wrapped in `mdata` -/
def withMData (e : Expr) : Expr := mkAppN (mkMData {} e.getAppFn) e.getAppArgs
def showKey : Key → String
  | none => "*"
  | some (.gr c, n) => s!"gr {c}/{n}"
  | some (.var _, n) => s!"var/{n}"
  | some (.proj s i _, n) => s!"proj {s}.{i}/{n}"
  | some (.prod, n) => s!"prod/{n}"
  | some (.sort, n) => s!"sort/{n}"
def showPath (ks : List Key) : String := ", ".intercalate (ks.map showKey)
/-- The one pattern `p`, inserted by `ins`, kept for `goal` (looked up by `valDiscr`). -/
def keptOne (d : LiHintDb) (ins : Expr → MetaM Discr) (p goal : Expr) : MetaM Bool := do
  let t := Trie.empty.insert (← pathOf ins p) 0
  return (← t.lookup (valDiscr d) goal).contains 0
example (x : Nat) : True := by
  run_tac withMainContext do
    let some xd := (← getLCtx).findFromUserName? `x | throwError "no x"
    let x := mkFVar xd.fvarId
    let nat := mkConst ``Nat
    let pq (n p : Expr) := mkApp2 (mkConst ``Pq2) n p
    let zero := mkNatLit 0
    let nz := mkConst ``Nat.zero
    -- the matchers: `mB`'s is `mA`'s (the module's one matcher of that shape), `mC`'s its own
    let mName := (← bodyAt ``mA x).getAppFn.constName!
    unless isMatcherCore (← getEnv) mName do throwError "mA's match is not a matcher application: {mName}"
    unless (← bodyAt ``mB x).getAppFn.isConstOf mName do throwError "mB's match is not mA's matcher: {← bodyAt ``mB x}"
    let cName := (← bodyAt ``mC x).getAppFn.constName!
    unless isMatcherCore (← getEnv) cName && cName != mName do throwError "mC's match is not its own matcher: {cName}"
    let goals : List (String × Expr) := [
      ("G1 Pq2 x (mA-match x)", pq x (← bodyAt ``mA x)), ("G2 Pq2 0 (mA-match 0)", pq zero (← bodyAt ``mA zero)),
      ("G3 Pq2 x (mB-match x)", pq x (← bodyAt ``mB x)), ("G4 Pq2 x NA", pq x (mkConst ``NA)),
      ("G5 Pq2 0 NA", pq zero (mkConst ``NA)), ("G6 Pq2 x (mC-match x)", pq x (← bodyAt ``mC x)),
      ("G7 Pq2 x (casesOn x)", pq x (← bodyAt ``cD x)),
      ("G8 Pq2 Nat.zero (mA-match Nat.zero)", pq nz (← bodyAt ``mA nz)), ("G9 Pq2 Nat.zero NA", pq nz (mkConst ``NA)),
      ("G10 Pq2 x (mD-match true)", pq x (← bodyAt ``mD (mkConst ``Bool.true))),
      ("G11 Pq2 Nat.zero (m2-match x Nat.zero)", pq nz (← bodyAt2 ``m2 x nz)),
      ("G12 Pq2 Nat.zero (m2-match Nat.zero Nat.zero)", pq nz (← bodyAt2 ``m2 nz nz)),
      ("G13 Pq2 Nat.zero (mdata mA-match Nat.zero)", pq nz (withMData (← bodyAt ``mA nz))),
      ("G14 Pq2 Nat.zero (recOn Nat.zero)", pq nz (← bodyAt ``rD nz)),
      ("G15 Pq2 Nat.zero (Quot.lift … (Quot.mk Nat.zero))", pq nz (← bodyAt ``qD nz)),
      ("G16 Pq2 x (recOn x)", pq x (← bodyAt ``rD x)),
      ("G17 Pq2 3 (mA-match (2 + 3))", pq (mkNatLit 3) (← bodyAt ``mA (plus (mkNatLit 2) (mkNatLit 3)))),
      ("G18 Pq2 5 (mA-match (Nat.add 2 3))", pq (mkNatLit 5) (← bodyAt ``mA (mkApp2 (mkConst ``Nat.add) (mkRawNatLit 2) (mkRawNatLit 3)))),
      ("G19 Pq2 Nat.zero ((mdata (mA-match motive)) Nat.zero alts)", pq nz (withMDataAt (← bodyAt ``mA nz) 1)),
      ("G20 Pq2 x (Eq.ndrec … (Eq.refl x))", pq x (← bodyAt ``eD x))]
    let pqb (b p : Expr) := mkApp2 (mkConst ``Pq2b) b p
    let tt := mkConst ``Bool.true
    let beq := mkApp2 (mkConst ``Nat.beq) (mkRawNatLit 2) (mkRawNatLit 3)
    let bgoals : List (String × Expr) := [("B1 Pq2b true (m2b-match x true)", pqb tt (← bodyAt2 ``m2b x tt)), ("B2 Pq2b true NA", pqb tt (mkConst ``NA)),
      ("B3 Pq2b (Nat.beq 2 3) (mD-match (Nat.beq 2 3))", pqb beq (← bodyAt ``mD beq))]
    let n1 ← mkFreshExprMVar nat; let n2 ← mkFreshExprMVar nat; let n3 ← mkFreshExprMVar nat; let n4 ← mkFreshExprMVar nat
    let n5 ← mkFreshExprMVar nat; let p5 ← mkFreshExprMVar (mkSort .zero); let n6 ← mkFreshExprMVar nat; let n7 ← mkFreshExprMVar nat
    let n8 ← mkFreshExprMVar nat; let b8 ← mkFreshExprMVar (mkConst ``Bool); let n9 ← mkFreshExprMVar nat
    let pats : List (String × Array MVarId × Expr) := [
      ("P1 Pq2 ?n (mA-match ?n)", #[n1.mvarId!], pq n1 (← bodyAt ``mA n1)), ("P2 Pq2 ?n (mB-match ?n)", #[n2.mvarId!], pq n2 (← bodyAt ``mB n2)),
      ("P3 Pq2 ?n (mA-match 0)", #[n3.mvarId!], pq n3 (← bodyAt ``mA zero)), ("P4 Pq2 ?n NA", #[n4.mvarId!], pq n4 (mkConst ``NA)),
      ("P5 Pq2 ?n ?p", #[n5.mvarId!, p5.mvarId!], pq n5 p5), ("P6 Pq2 ?n (mC-match ?n)", #[n6.mvarId!], pq n6 (← bodyAt ``mC n6)),
      ("P7 Pq2 ?n (casesOn ?n)", #[n7.mvarId!], pq n7 (← bodyAt ``cD n7)),
      ("P8 Pq2 ?n (mD-match ?b)", #[n8.mvarId!, b8.mvarId!], pq n8 (← bodyAt ``mD b8)),
      ("P9 Pq2 ?n (mA-match Nat.zero)", #[n9.mvarId!], pq n9 (← bodyAt ``mA nz))]
    let n10 ← mkFreshExprMVar nat; let n11 ← mkFreshExprMVar nat; let n12 ← mkFreshExprMVar nat; let n13 ← mkFreshExprMVar nat
    let pats := pats ++ [
      ("P10 Pq2 ?n (m2-match x ?n)", #[n10.mvarId!], pq n10 (← bodyAt2 ``m2 x n10)),
      ("P11 Pq2 ?n (mdata mA-match ?n)", #[n11.mvarId!], pq n11 (withMData (← bodyAt ``mA n11))),
      ("P12 Pq2 ?n (recOn ?n)", #[n12.mvarId!], pq n12 (← bodyAt ``rD n12)),
      ("P13 Pq2 ?n (Quot.lift … (Quot.mk ?n))", #[n13.mvarId!], pq n13 (← bodyAt ``qD n13))]
    let n14 ← mkFreshExprMVar nat; let n15 ← mkFreshExprMVar nat; let n16 ← mkFreshExprMVar nat
    let pats := pats ++ [
      ("P14 Pq2 ?k (mA-match (2 + ?k))", #[n14.mvarId!], pq n14 (← bodyAt ``mA (plus (mkNatLit 2) n14))),
      ("P15 Pq2 ?n ((mdata (mA-match motive)) ?n alts)", #[n15.mvarId!], pq n15 (withMDataAt (← bodyAt ``mA n15) 1)),
      ("P16 Pq2 ?n (Eq.ndrec … (Eq.refl ?n))", #[n16.mvarId!], pq n16 (← bodyAt ``eD n16))]
    let bb ← mkFreshExprMVar (mkConst ``Bool); let bb2 ← mkFreshExprMVar (mkConst ``Bool); let bb3 ← mkFreshExprMVar (mkConst ``Bool)
    let bpats : List (String × Array MVarId × Expr) := [("Q1 Pq2b ?b (m2b-match x ?b)", #[bb.mvarId!], pqb bb (← bodyAt2 ``m2b x bb)), ("Q2 Pq2b ?b NA", #[bb2.mvarId!], pqb bb2 (mkConst ``NA)),
      ("Q3 Pq2b ?b (mD-match ?b)", #[bb3.mvarId!], pqb bb3 (← bodyAt ``mD bb3))]
    let g1 := goals[0]!.2; let g7 := goals[6]!.2; let g8 := goals[7]!.2; let g10 := goals[9]!.2
    let wild : List Key := [some (.gr ``Pq2, 2), none, none]
    for db in [`typeclass_instances, `li_entails, `solve_protected_eq_db] do
      let d ← getLiHintDb (m := MetaM) db
      let opq := db != `typeclass_instances
      -- the goal side: the stuck matcher `everything` where evaluable, its label with the stack where opaque
      let path ← pathOf (valDiscr d) g1
      let expected : List Key := if opq then [some (.gr ``Pq2, 2), some (.var xd.fvarId, 0), some (.gr mName, 4), none, some (.var xd.fvarId, 0), none, none]
        else [some (.gr ``Pq2, 2), some (.var xd.fvarId, 0), none]
      unless path == expected do throwError "{db}: G1's path [{showPath path}]"
      -- a stuck `casesOn` reads to `Nat.rec`, labelled under every database
      let path7 ← pathOf (valDiscr d) g7
      unless path7.length > 2 && path7[2]! == some (.gr ``Nat.rec, 4) do throwError "{db}: G7's path [{showPath path7}]"
      -- a constructor scrutinee: `everything` under every database (Coq's `Everything` on a `Construct`)
      let path8 ← pathOf (valDiscr d) g8
      unless path8 == [some (.gr ``Pq2, 2), some (.gr ``Nat.zero, 0), none] do throwError "{db}: G8's path [{showPath path8}]"
      let path10 ← pathOf (valDiscr d) g10
      unless path10 == [some (.gr ``Pq2, 2), some (.var xd.fvarId, 0), none] do throwError "{db}: G10's path [{showPath path10}]"
      -- a constructor on the second discriminant, under `mdata`, `recOn`'s and `Quot.lift`'s
      -- major: `everything` under every database (G11–G15, B1); a stuck `recOn` reads to `Nat.rec` like `casesOn`
      for i in [10, 11, 12, 13, 14] do
        let (gn, g) := goals[i]!
        let pth ← pathOf (valDiscr d) g
        unless pth == [some (.gr ``Pq2, 2), some (.gr ``Nat.zero, 0), none] do throwError "{db}: {gn}'s path [{showPath pth}]"
      let path16 ← pathOf (valDiscr d) goals[15]!.2
      unless path16.length > 2 && path16[2]! == some (.gr ``Nat.rec, 4) do throwError "{db}: G16's path [{showPath path16}]"
      let pathB1 ← pathOf (valDiscr d) bgoals[0]!.2
      unless pathB1 == [some (.gr ``Pq2b, 2), some (.gr ``Bool.true, 0), none] do throwError "{db}: B1's path [{showPath pathB1}]"
      -- the `Case` fired by the major's reading under every database — `2 + 3` a successor
      -- (G17), a closed `Nat.add` its value (G18), K on `Eq.refl` (G20), `Nat.beq 2 3` folded to `false` (B3) — and
      -- through a mid-spine `mdata` (G19): `everything` at the node, the class's first argument's keys before it
      -- (a numeral its chain; `Nat.beq 2 3` itself the reading's label under an opaque database, `everything` under
      -- an evaluating one)
      for (i, pre) in [(16, natKeys 3), (17, natKeys 5), (18, [some (.gr ``Nat.zero, 0)]), (19, [some (.var xd.fvarId, 0)])] do
        let (gn, g) := goals[i]!
        let pth ← pathOf (valDiscr d) g
        unless pth == [some (.gr ``Pq2, 2)] ++ pre ++ [none] do throwError "{db}: {gn}'s path [{showPath pth}]"
      let pathB3 ← pathOf (valDiscr d) bgoals[2]!.2
      let expectedB3 : List Key := if opq then [some (.gr ``Pq2b, 2), some (.gr ``Nat.beq, 2)] ++ natKeys 2 ++ natKeys 3 ++ [none]
        else [some (.gr ``Pq2b, 2), none, none]
      unless pathB3 == expectedB3 do throwError "{db}: B3's path [{showPath pathB3}]"
      -- the pattern side: `2 + ?k` leaves the matcher stuck — the label under an opaque database (the
      -- pair kept against G17's `everything`), `everything` under an evaluating one; the hole scrutinee under the
      -- mid-spine `mdata` and `Eq.refl ?n` (K fires) wildcards on both sides
      let (pn14, _, p14) := pats[13]!
      let pe14 ← pathOf (patDiscrSyntactic d) p14
      unless pe14 == wild do throwError "{db}: {pn14}'s extern path [{showPath pe14}]"
      let pi14 ← pathOf (valDiscr d) p14
      if opq then
        unless pi14.length > 2 && pi14[2]! == some (.gr mName, 4) do throwError "{db}: {pn14}'s instance path [{showPath pi14}]"
      else
        unless pi14 == wild do throwError "{db}: {pn14}'s instance path [{showPath pi14}]"
      for i in [14, 15] do
        let (pn, _, p) := pats[i]!
        let pe ← pathOf (patDiscrSyntactic d) p
        unless pe == wild do throwError "{db}: {pn}'s extern path [{showPath pe}]"
        let pi ← pathOf (valDiscr d) p
        unless pi == wild do throwError "{db}: {pn}'s instance path [{showPath pi}]"
      let wildB : List Key := [some (.gr ``Pq2b, 2), none, none]
      let (qn3, _, q3) := bpats[2]!
      let qe3 ← pathOf (patDiscrSyntactic d) q3
      unless qe3 == wildB do throwError "{db}: {qn3}'s extern path [{showPath qe3}]"
      let qi3 ← pathOf (valDiscr d) q3
      unless qi3 == wildB do throwError "{db}: {qn3}'s instance path [{showPath qi3}]"
      for i in [9, 10, 11, 12] do
        let (pn, _, p) := pats[i]!
        let pe ← pathOf (patDiscrSyntactic d) p
        unless pe == wild do throwError "{db}: {pn}'s extern path [{showPath pe}]"
        let pi ← pathOf (valDiscr d) p
        unless pi == wild do throwError "{db}: {pn}'s instance path [{showPath pi}]"
      -- the pattern side: a matcher or `casesOn` node a wildcard (`PCase → None`), on both sides
      for i in [0, 6, 7] do
        let (pn, _, p) := pats[i]!
        let pe ← pathOf (patDiscrSyntactic d) p
        unless pe == wild do throwError "{db}: {pn}'s extern path [{showPath pe}]"
        let pi ← pathOf (valDiscr d) p
        unless pi == wild do throwError "{db}: {pn}'s instance path [{showPath pi}]"
      -- every pair: accepted ⇒ kept; the figures of the other direction
      let mut prunedE : Nat := 0; let mut prunedI : Nat := 0; let mut keptRefE : Nat := 0; let mut keptRefI : Nat := 0
      for (gs, ps) in [(goals, pats), (bgoals, bpats)] do
       for (gn, g) in gs do
        for (pn, _, p) in ps do
          let ext ← keptOne d (patDiscrSyntactic d) p g
          let ins ← keptOne d (valDiscr d) p g
          let uni ← unifies db p g
          if uni && !ext then throwError "{db}: {gn} vs {pn}: the unifier accepts and the extern side pruned"
          if uni && !ins then throwError "{db}: {gn} vs {pn}: the unifier accepts and the instance side pruned"
          if !ext then prunedE := prunedE + 1
          if !ins then prunedI := prunedI + 1
          if ext && !uni then keptRefE := keptRefE + 1
          if ins && !uni then keptRefI := keptRefI + 1
      -- the 329 pairs (20 × 16 and 3 × 3): under the opaque databases 6 pruned on the extern side (the stuck goals
      -- G1, G2, G3, G6, G7, G16 against the bare `NA` pattern) and 23 on the instance side (those six; P14, the
      -- matcher label on `2 + ?k`, against the nine goals of another label or scrutinee; P3, the label on the stuck
      -- numeral `0`, against eight), each refused by the unifier, 163/146 kept and refused; under
      -- `typeclass_instances` the pruned pairs are G7 and G16 against `NA` (the extern side; the instance side none),
      -- 123/125 kept and refused
      let expectedFigures : Nat × Nat × Nat × Nat := if opq then (6, 23, 163, 146) else (2, 0, 123, 125)
      unless (prunedE, prunedI, keptRefE, keptRefI) == expectedFigures do
        throwError "{db}: pruned {prunedE}/{prunedI}, kept-but-refused {keptRefE}/{keptRefI}, expected {expectedFigures}"
  exact (fun (_ : Nat) => trivial) x


/-! A structure's class status among the standings. `i5 (m : S5 Nat) :
Pr5 (m.1)` (the syntactic projection; `S5.a` opaque for `typeclass_instances`) is a wildcard by the singleton rule and
is applied on `Pr5 (S5.a Int y5)`; `attribute [class] S5` turns the rule off — the unifier refuses the pair — and a
fresh build labels the entry `gr S5.a` over `Nat`, pruned for the goal over `Int`, where the cached net kept it
(`1 possibilities`). The attribute is global and cannot be scoped: last in the module. -/
structure S5 (α : Type) where
  a : Nat
class Pr5 (n : Nat) : Type where pr5 : Unit
hint_opaque S5.a : typeclass_instances
@[li_instance] instance i5 (m : S5 Nat) : Pr5 (projExpr% S5 0 m) := ⟨()⟩
def goal5 (y : Expr) : Expr := mkApp (mkConst ``Pr5) (mkApp2 (mkConst ``S5.a) (mkConst ``Int) y)
example (y5 : S5 Int) : True := by
  run_tac withMainContext do
    let some yd := (← getLCtx).findFromUserName? `y5 | throwError "no y5"
    let m ← mkFreshExprMVar (mkApp (mkConst ``S5) (mkConst ``Nat))
    unless ← unifies `typeclass_instances (mkApp (mkConst ``Pr5) (mkProj ``S5 0 m)) (goal5 (mkFVar yd.fvarId)) do
      throwError "the control: the singleton rule assigns through ?m.1 on the non-class S5"
    checkSearch "RefinedC.Search.Tests.Net." (goal5 (mkFVar yd.fvarId))
      #["1: looking for (Pr5 y5.a) with backtracking", "1.1: simple apply i5 on (Pr5 y5.a), 0 subgoal(s)"]
  exact (fun (_ : S5 Int) => trivial) y5
attribute [class] S5
example (y5 : S5 Int) : True := by
  run_tac withMainContext do
    let some yd := (← getLCtx).findFromUserName? `y5 | throwError "no y5"
    let m ← mkFreshExprMVar (mkApp (mkConst ``S5) (mkConst ``Nat))
    if ← unifies `typeclass_instances (mkApp (mkConst ``Pr5) (mkProj ``S5 0 m)) (goal5 (mkFVar yd.fvarId)) then
      throwError "the control: the singleton rule is off on the class S5"
    checkSearch "RefinedC.Search.Tests.Net." (goal5 (mkFVar yd.fvarId))
      #["1: looking for (Pr5 (S5.a y5)) with backtracking", "1: no match for (Pr5 (S5.a y5)), 0 possibilities"] (solved := false)
  exact (fun (_ : S5 Int) => trivial) y5
end Net

end RefinedC.Search.Tests
