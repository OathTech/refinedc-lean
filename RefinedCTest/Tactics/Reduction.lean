import RefinedC.Tactics
import RefinedCTest.Lithium.proof_state_tests

/-!
# The `simpl` counterpart's tests: the examples that reach `li_simpl_ref`, with the counterpart registered (the package's
root imported); the fixtures they read (`LiBox`, `liBoxInst`, `matchFixture`, `underLet`, `pairMatch`, `unitMatch`) are
in `RefinedCTest/Lithium/proof_state_tests.lean` under the counterpart namespace the rules read. Tests, never proofs: a
failing `example` fails the build.
-/

namespace RefinedC.Tactics.Tests
open scoped RefinedC.Caesium
open Lean Elab Meta Tactic RefinedC.Lithium RefinedC.Lithium.Tests _root_.Iris Iris.BI Iris.ProofMode

/-- The components of a right-nested tuple `(a, b, …, z)`. -/
partial def tupleComps (e : Expr) : List Expr :=
  if e.isAppOfArity ``Prod.mk 4 then (e.getArg! 2) :: tupleComps (e.getArg! 3) else [e]

/-! ## The `simpl` counterpart's fixpoint: the projection rule exposes a literal redex the simprocs then compute (a
counterpart class of the port's namespace) -/
example : (liBoxInst.val : Nat) = 2 := by
  run_tac liSimplTac
  run_tac do
    let t ← instantiateMVars (← getMainTarget)
    unless (t.getArg! 1).nat? == some 2 do throwError "the field should be computed after the projection: {t}"
  rfl

/-! ## The `simpl` counterpart's projection rule and its criterion on the `[instance …]` section's fixtures (the
fixtures `HA2_inst`, `instDemo` are in `RefinedCTest/Lithium/proof_state_tests.lean`'s notation section; `default : Nat`
here is the global instance's) -/
section
variable {GF : BundledGFunctors}
variable (A2 : Int → IProp GF)
variable (HA2 : ∀ (n : Int) (M : LiModal GF) (G : IProp GF), iprop(⌜n = 1⌝ ∗ G) ⊢ simplify_goal M (A2 n) G)
-- the `simpl` counterpart's projection rule (the dictionary's `simpl` entry): the projection of a
-- transparent instance reduces to the registered lemma's statement where `dsimp` alone leaves it; the connectives'
-- projections, registered `simpl never` as Iris's are, stay although `sep`'s instance unfolds to its constructor
example (n : Int) (M : LiModal GF) (G : IProp GF) :
    ((HA2_inst A2 HA2 n M).simplify_goal_proof G).i2p_P = iprop(⌜n = 1⌝ ∗ G) := by
  run_tac do
    let t ← instantiateMVars (← getMainTarget)
    let ctx ← Simp.mkContext {} (simpTheorems := #[]) (congrTheorems := ← getSimpCongrTheorems)
    let (e, _) ← Meta.dsimp t ctx (simprocs := #[← Simp.getSimprocs])
    unless (e.find? (·.isConstOf ``IPropToProp.i2p_P)).isSome do throwError "dsimp alone should leave the projection"
    liSimplTac
    let t ← instantiateMVars (← getMainTarget)
    if (t.find? (·.isConstOf ``IPropToProp.i2p_P)).isSome || (t.find? (·.isConstOf ``HA2_inst)).isSome then
      throwError "the projection should be reduced:{indentExpr t}"
  rfl
example (P Q : IProp GF) : iprop(P ∗ Q) = iprop(P ∗ Q) := by
  run_tac do
    let before ← instantiateMVars (← getMainTarget)
    unless (← whnf ((before.getArg! 1).getArg! 1)).isAppOf ``BIBase.mk do
      throwError "the probe's premise: `sep`'s instance unfolds to its constructor"
    liSimplTac
    let after ← instantiateMVars (← getMainTarget)
    unless before == after do throwError "the connectives should stay:{indentExpr after}"
  rfl
-- the criterion: a projection of a Lean-only class is the host's spelling and stays (a numeral, an operator,
-- `compare`, `default`, `==`), where the rule would give `Int.ofNat 1`, `Int.add x 1`, `compareOfLessAndEq`, …
example (x : Int) (l : List Nat) (a b : Nat) :
    ((1 : Int) + x, l ++ [2], compare a b, (default : Nat), a == b) = ((1 : Int) + x, l ++ [2], compare a b, (default : Nat), a == b) := by
  run_tac do
    let before ← instantiateMVars (← getMainTarget)
    liSimplTac
    let after ← instantiateMVars (← getMainTarget)
    unless before == after do throwError "the host's spellings should stay:{indentExpr after}"
  rfl
-- upstream's `simpl never` set silences the simprocs that compute its operations on literals, one case per
-- registration (`Z.of_nat` twice spelled, `Z.add`, `Z.sub`, `Z.mul`, `mult`, `N.shiftl`, `N.shiftr`, `Z.testbit`,
-- `Z.shiftl`, `Z.shiftr`); nat `1 + 1` computes, as upstream's `simpl` computes it
example :
    (((1 : Nat) : Int), Int.ofNat 1, (1 : Int) + 1, (2 : Int) - 1, (2 : Int) * 3, (2 : Nat) * 3, (1 : Nat) <<< 2, (8 : Nat) >>> 1,
      RefinedC.Caesium.Z.testbit 5 0, RefinedC.Caesium.Z.shiftl 1 2, RefinedC.Caesium.Z.shiftr 8 1) =
    (((1 : Nat) : Int), Int.ofNat 1, (1 : Int) + 1, (2 : Int) - 1, (2 : Int) * 3, (2 : Nat) * 3, (1 : Nat) <<< 2, (8 : Nat) >>> 1,
      RefinedC.Caesium.Z.testbit 5 0, RefinedC.Caesium.Z.shiftl 1 2, RefinedC.Caesium.Z.shiftr 8 1) := by
  run_tac do
    let before ← instantiateMVars (← getMainTarget)
    liSimplTac
    let after ← instantiateMVars (← getMainTarget)
    unless before == after do throwError "upstream's `simpl never` operations should stay:{indentExpr after}"
  rfl
example : (1 : Nat) + 1 = 2 := by
  run_tac liSimplTac
  run_tac do
    let t ← instantiateMVars (← getMainTarget)
    unless (t.getArg! 1).isRawNatLit || (t.getArg! 1).nat? == some 2 do throwError "nat `1 + 1` should compute: {t}"
  rfl
-- stdpp's `simpl nomatch` on `lookup`/`insert`: iris-lean's finite-map projections stay
example :
    Iris.Std.get? (M := (Std.ExtTreeMap Nat · compare)) (Iris.Std.insert (M := (Std.ExtTreeMap Nat · compare)) (∅ : Std.ExtTreeMap Nat Nat compare) 1 2) 1 =
    Iris.Std.get? (M := (Std.ExtTreeMap Nat · compare)) (Iris.Std.insert (M := (Std.ExtTreeMap Nat · compare)) (∅ : Std.ExtTreeMap Nat Nat compare) 1 2) 1 := by
  run_tac do
    let before ← instantiateMVars (← getMainTarget)
    liSimplTac
    let after ← instantiateMVars (← getMainTarget)
    unless before == after do throwError "the map projections should stay:{indentExpr after}"
  rfl
end

/-! ## The `simpl` counterpart's fixpoint rule: a recursive definition of a
counterpart namespace applied to a constructor reduces as upstream's `simpl` reduces a `Fixpoint`, and stays applied
where the match is stuck; `bigSepL` (an abbreviation over `bigOpL`, upstream's notation) reduces through it; the
`simpl never` set stays, as do core's other recursive definitions (`Nat.add`, recursing on the other argument than
Coq's); the stdlib's list fixpoints at their host spellings compute on a constructor list -/
section simpl_fixpoint
variable {GF : BundledGFunctors} (P : IProp GF) (Φ : Nat → Nat → Nat → IProp GF) (Ψ : Nat → Nat → IProp GF) (l1 l2 : List Nat) (l : List Nat)
example (h : iprop(Φ 0 1 2 ∗ emp) ⊢ P) : bigSepL2 Φ [1] [2] ⊢ P := by
  run_tac liSimplTac
  exact h
example (h : iprop(emp) ⊢ P) : bigSepL2 Φ [] [] ⊢ P := by
  run_tac liSimplTac
  exact h
example (h : bigSepL2 Φ l1 l2 ⊢ P) : bigSepL2 Φ l1 l2 ⊢ P := by
  run_tac do
    let before ← instantiateMVars (← getMainTarget)
    liSimplTac
    let after ← instantiateMVars (← getMainTarget)
    unless before == after do throwError "a stuck fixpoint should stay:{indentExpr after}"
  exact h
example (h : iprop(Ψ 0 1 ∗ Ψ 1 2 ∗ emp) ⊢ P) : iprop([∗list] k ↦ x ∈ [1, 2], Ψ k x) ⊢ P := by
  run_tac liSimplTac
  exact h
example (h : iprop([∗list] k ↦ x ∈ l, Ψ k x) ⊢ P) : iprop([∗list] k ↦ x ∈ l, Ψ k x) ⊢ P := by
  run_tac do
    let before ← instantiateMVars (← getMainTarget)
    liSimplTac
    let after ← instantiateMVars (← getMainTarget)
    unless before == after do throwError "a stuck big-op should stay:{indentExpr after}"
  exact h
example (h : ([1] ++ l).length = ([1] ++ l).length) : ([1] ++ l).length = ([1] ++ l).length := by
  -- the stdlib's list fixpoints compute on a constructor: Coq's `simpl` gives
  -- `S (length l)` on each side, the host's `l.length + 1`
  run_tac do
    liSimplTac
    let after ← instantiateMVars (← getMainTarget)
    if (after.find? (·.isConstOf ``HAppend.hAppend)).isSome then throwError "`[1] ++ l` should compute to `1 :: l`:{indentExpr after}"
    unless (after.find? fun e => e.isAppOfArity ``List.length 2 && (e.getArg! 1).isFVar).isSome do
      throwError "`length l` should remain, under the successor:{indentExpr after}"
  exact h
example : RefinedC.Caesium.Z.shiftl 1 2 = RefinedC.Caesium.Z.shiftl 1 2 := by
  run_tac do
    let before ← instantiateMVars (← getMainTarget)
    liSimplTac
    let after ← instantiateMVars (← getMainTarget)
    unless before == after do throwError "the `simpl never` set stays:{indentExpr after}"
  rfl
example (x y : Nat) (h : x = x) : (bif true then x = x else x = y) := by  -- Coq's `if true then … else …`: ι
  run_tac liSimplTac
  run_tac do
    let t ← instantiateMVars (← getMainTarget)
    unless t.isAppOfArity ``Eq 3 do throwError "the `bif` should reduce: {t}"
  exact h
example (b : Bool) (x y : Nat) (h : (bif b then x = x else x = y)) : (bif b then x = x else x = y) := by
  run_tac do
    let before ← instantiateMVars (← getMainTarget)
    liSimplTac
    let after ← instantiateMVars (← getMainTarget)
    unless before == after do throwError "a `bif` on a variable stays:{indentExpr after}"
  exact h
end simpl_fixpoint

/-! ## The `simpl` counterpart's `match` rule: a non-recursive definition whose
`match` is on a constructor computes to the branch; on a variable it stays (the typing fixtures `is_int_ot`, `ot_layout`
are `AutomationTests`', this package not importing them) -/
example : matchFixture (some 1) = 2 := by
  run_tac liSimplTac
  run_tac do
    let t ← instantiateMVars (← getMainTarget)
    if (t.find? (·.isConstOf ``matchFixture)).isSome then throwError "`matchFixture (some 1)` should compute:{indentExpr t}"
  rfl
example (o : Option Nat) (h : matchFixture o = 3) : matchFixture o = 3 := by
  run_tac liSimplTac  -- the matcher stuck on `o`: upstream's `simpl` leaves the application folded
  run_tac do
    let t ← instantiateMVars (← getMainTarget)
    unless (t.find? (·.isConstOf ``matchFixture)).isSome do throwError "`matchFixture o` should stay:{indentExpr t}"
  exact h

/-! ## The `simpl` counterpart on the stdlib's list fixpoints: Coq's `simpl`
computes `[a] ++ [b]`, `length [a; b]`, `map S [a]`, `zip [a] [b]`, `fold_right`/`fold_left` on literal lists and
`(zip [a] [b]).*2`, and leaves `l ++ []`, `l2.*2`, `length l`, `n + 1` (checked against Coq); `S n + 1` stays here where
Coq's `simpl` gives `S (n + 1)` — the `Nat.add` counterpart difference on another shape -/
example (a b n : Nat) (l : List Nat) (l2 : List (Nat × Nat)) (f : Nat → Nat → Nat) :
    ([a] ++ [b], l ++ [], [a, b].length, List.map Nat.succ [a], [a].zip [b], n + 1, n.succ + 1, [a].foldl f 0,
      [a, b].foldr f 0, ([a].zip [b]).*2, l2.*2, l.length, [a] ++ l) =
    ([a] ++ [b], l ++ [], [a, b].length, List.map Nat.succ [a], [a].zip [b], n + 1, n.succ + 1, [a].foldl f 0,
      [a, b].foldr f 0, ([a].zip [b]).*2, l2.*2, l.length, [a] ++ l) := by
  run_tac liSimplTac
  run_tac do
    -- per side: the literal shapes computed (`List.foldr`, `List.foldl`, `List.zip`, `List.zipWith` gone; `List.map` only
    -- `l2.*2`'s, `List.length` only `l.length`'s, `++` only `l ++ []`'s) and `n + 1`, `n.succ + 1` kept
    let t ← instantiateMVars (← getMainTarget)
    let count (c : Name) : Nat := t.foldConsts 0 fun n k => if n == c then k + 1 else k
    for (c, expected) in [(``List.foldr, 0), (``List.foldl, 0), (``List.zip, 0), (``List.zipWith, 0)] do
      unless count c == expected do throwError "{c}: {count c} occurrences expected {expected}:{indentExpr t}"
    -- the fixpoints on a variable list stay, those on a literal list are gone
    for (c, n, i, what) in [(``HAppend.hAppend, 6, 4, "`l ++ []`"), (``List.map, 4, 3, "`l2.*2`"), (``List.length, 2, 1, "`l.length`")] do
      unless (t.find? fun e => e.isAppOfArity c n && (e.getArg! i).isFVar).isSome do throwError "{what} should stay:{indentExpr t}"
      if (t.find? fun e => e.isAppOfArity c n && !(e.getArg! i).isFVar).isSome then
        throwError "{c} on a literal list should compute:{indentExpr t}"
    unless (t.find? fun e => e.isAppOfArity ``HAdd.hAdd 6 && (e.getArg! 4).isFVar).isSome do throwError "`n + 1` should stay:{indentExpr t}"
  rfl

/-! ## βζ before ι in the `simpl` counterpart's `match` rule: a `let`-bodied
definition computes on a constructor as upstream's `simpl` (`simpl underLet (Some 1)` gives `2 = 2` there) -/
example : underLet (some 1) = 2 := by
  run_tac liSimplTac
  run_tac do
    let t ← instantiateMVars (← getMainTarget)
    if (t.find? (·.isConstOf ``underLet)).isSome then throwError "`underLet (some 1)` should compute:{indentExpr t}"
  rfl

/-! ## The `simpl` counterpart leaves a `match` on a variable of a structure type folded:
Coq's `simpl` has no η for `prod` or `unit`, so the passes run with the host's structure η off; on a
constructor the `match` computes. The field-less pattern `fun (() : Unit) => e` is the host elaborator's business,
not the counterpart's: it drops the `match` (`isMatchUnit?`) when the discriminant's type is known, as the spec notation's
ascription makes it, so `∃ () : unit, …` reaches `liExist` as `∃ x : Unit, e` with `x` unused; the shape is checked
here -/
/-- The discriminants of the matcher applications in `e` (the argument after the motive). -/
partial def matcherDiscrs (env : Environment) : Expr → Array Expr
  | e@(.app ..) =>
    let here := if e.getAppFn.constName?.any (Meta.isMatcherCore env) && e.getAppNumArgs ≥ 2 then #[e.getArg! 1] else #[]
    e.getAppArgs.foldl (fun acc a => acc ++ matcherDiscrs env a) (here ++ matcherDiscrs env e.getAppFn)
  | .lam _ t b _ | .forallE _ t b _ => matcherDiscrs env t ++ matcherDiscrs env b
  | .letE _ t v b _ => matcherDiscrs env t ++ matcherDiscrs env v ++ matcherDiscrs env b
  | .mdata _ b => matcherDiscrs env b
  | .proj _ _ b => matcherDiscrs env b
  | _ => #[]
example (P : Nat × Nat → Prop) (p : Nat × Nat) (h : pairMatch P p) : pairMatch P p ∧ pairMatch P (1, 2) → pairMatch P p := by
  delta pairMatch  -- `match p with | (a, b) => P (a, b)` twice and `match (1, 2) with …` exposed
  run_tac do
    unless (matcherDiscrs (← getEnv) (← instantiateMVars (← getMainTarget))).size == 3 do throwError "three matches expected"
  run_tac liSimplTac
  run_tac withMainContext do
    let t ← instantiateMVars (← getMainTarget)
    let left := matcherDiscrs (← getEnv) t
    -- the two on the variable `p` stay, the one on `(1, 2)` computes to `P (1, 2)`
    unless left.size == 2 && left.all (·.isFVar) do
      throwError "the matches on the variable `p` should stay and the one on `(1, 2)` compute:{indentExpr t}"
    let P := (← getLocalDeclFromUserName `P).toExpr
    unless (t.find? fun e => e.isApp && e.appFn! == P && e.appArg!.isAppOfArity ``Prod.mk 4 && !(e.appArg!.getArg! 2).isFVar).isSome do
      throwError "`P (1, 2)` expected:{indentExpr t}"
  exact fun _ => h
example (P : Unit → Prop) (h : P ()) : ∃ x : Unit, unitMatch P x := by
  delta unitMatch
  run_tac do
    let t ← instantiateMVars (← getMainTarget)
    let env ← getEnv
    if (t.find? fun e => e.getAppFn.constName?.any (Meta.isMatcherCore env)).isSome then
      throwError "the host's elaborator drops the field-less pattern's `match` (`isMatchUnit?`); one found:{indentExpr t}"
    let .app _ (.lam _ _ body _) := t | throwError "∃ expected: {t}"
    if body.hasLooseBVars then throwError "the binder should be unused: {t}"
  exact ⟨(), h⟩

/-! ## The `simpl` counterpart computes a lookup in a literal map: upstream's
`simpl` reduces `list_to_map [("a", v); ("b", 2)] !! "a"` on the literal (`struct_test`'s search 7); here the host's
`whnf` of the closed lookup on the port's map counterpart, kept when it is `some`/`none` — the value a variable; a variable
map or a variable key stays -/
example (v : Nat) :
    (RefinedC.Caesium.list_to_map [("a", v), ("b", (2 : Nat))] : RefinedC.Caesium.gmap String Nat) !! "a" = some v ∧
    (RefinedC.Caesium.list_to_map [("a", v), ("b", (2 : Nat))] : RefinedC.Caesium.gmap String Nat) !! "b" = some 2 ∧
    (RefinedC.Caesium.list_to_map [("a", v), ("b", (2 : Nat))] : RefinedC.Caesium.gmap String Nat) !! "c" = none := by
  run_tac liSimplTac
  run_tac do
    let t ← instantiateMVars (← getMainTarget)
    if (t.find? (·.isConstOf ``RefinedC.Caesium.Lookup.lookup)).isSome then throwError "the three lookups should compute:{indentExpr t}"
  exact ⟨rfl, rfl, rfl⟩
example (v : Nat) (m : RefinedC.Caesium.gmap String Nat) (k : String) (h : m !! "a" = some v)
    (h2 : (RefinedC.Caesium.list_to_map [("a", v)] : RefinedC.Caesium.gmap String Nat) !! k = some v) :
    m !! "a" = some v ∧ (RefinedC.Caesium.list_to_map [("a", v)] : RefinedC.Caesium.gmap String Nat) !! k = some v := by
  run_tac liSimplTac
  run_tac do
    let t ← instantiateMVars (← getMainTarget)
    let some (l, r) := t.and? | throwError "∧ expected: {t}"
    for c in [l, r] do
      let some (_, lhs, _) := c.eq? | throwError "= expected: {c}"
      unless lhs.isAppOf ``RefinedC.Caesium.Lookup.lookup do throwError "the lookup should stay: {c}"
  exact ⟨h, h2⟩

example (v : Nat) :
    (RefinedC.Caesium.MapInsert.insert "key" v (∅ : RefinedC.Caesium.gmap String Nat)) !! "key" = some v ∧
    (RefinedC.Caesium.MapInsert.insert "key" v (∅ : RefinedC.Caesium.gmap String Nat)) !! "other" = none := by
  run_tac liSimplTac
  run_tac do
    let t ← instantiateMVars (← getMainTarget)
    if (t.find? (·.isConstOf ``RefinedC.Caesium.Lookup.lookup)).isSome then
      throwError "expected the literal insert and lookup to compute: {t}"
  exact ⟨rfl, rfl⟩

-- The generic lookup and insert interfaces impose no map laws. This
-- implementation ignores writes and has a defined lookup for every key.
private structure IgnoreWrites where
  deriving Inhabited
local instance : EmptyCollection IgnoreWrites := ⟨default⟩
local instance : Insert (String × Nat) IgnoreWrites := ⟨fun _ m => m⟩
local instance : GetElem? IgnoreWrites String Nat (fun _ _ => True) where
  getElem _ _ _ := 0
  getElem? _ _ := none

example : ((RefinedC.Caesium.MapInsert.insert "a" 9 (∅ : IgnoreWrites)) !! "a" : Option Nat) = none := by
  run_tac liSimplTac
  rfl

/-! ## The `simpl` counterpart on a decided `if`: `ite`/`dite`/`decide`
whose `Decidable` instance computes reduce (as Coq's `simpl` on `if bool_decide (true = true) then … else …`);
on a variable they stay -/
example (P Q : Prop) (hp : P) : (if true = true then P else Q) := by
  run_tac liSimplTac
  run_tac do
    let t ← instantiateMVars (← getMainTarget)
    if t.isAppOf ``ite then throwError "the decided `if` should reduce:{indentExpr t}"
  exact hp
example : decide ((1 : Int) < 2) = true ∧ (if (3 : Nat) < 2 then 1 else 2) = 2 := by
  run_tac liSimplTac
  run_tac do
    let t ← instantiateMVars (← getMainTarget)
    if (t.find? fun e => e.isAppOf ``ite || e.isAppOf ``Decidable.decide).isSome then
      throwError "the decided conditionals should reduce:{indentExpr t}"
  exact ⟨rfl, rfl⟩
example (x : Nat) (P Q : Prop) (h : if x = 0 then P else Q) : (if x = 0 then P else Q) := by
  run_tac liSimplTac
  run_tac do
    let t ← instantiateMVars (← getMainTarget)
    unless t.isAppOf ``ite do throwError "the `if` on a variable should stay:{indentExpr t}"
  exact h

/-! ## stdpp's `simpl never` on the `Z` operations: `Arguments Z.opp / Z.pow /
Z.to_nat / Z.quot / Z.rem / Z.div / Z.modulo : simpl never` (`numbers.v:519–524, 515`) at the dictionary's cores. z1, z2:
the literal cases the silenced simprocs computed stay where upstream's `simpl` leaves `- - (3)` and `(2 ^ 3)%Z`
(`Int.reduceNeg`, `Int.reducePow`). The spellings that are definitions — `Int.toNat` (`Z.to_nat`), `RefinedC.Caesium.Z.quot` and
its kin over `Int.tdiv`/`tmod`/`fdiv`/`fmod` — compute through rule (c) until the port's table registers them. -/
example (h : (- -(3 : Int), (2 : Int) ^ (3 : Nat)) = (- -(3 : Int), (2 : Int) ^ (3 : Nat))) :
    (- -(3 : Int), (2 : Int) ^ (3 : Nat)) = (- -(3 : Int), (2 : Int) ^ (3 : Nat)) := by
  run_tac liSimplTac
  run_tac do
    let t ← instantiateMVars (← getMainTarget)
    unless (t.find? fun e => e.isAppOfArity ``Neg.neg 3 && e.appArg!.isAppOf ``Neg.neg).isSome do
      throwError "z1: `- -3` should stay (`Z.opp : simpl never`):{indentExpr t}"
    unless (t.find? fun e => e.isAppOf ``HPow.hPow).isSome do
      throwError "z2: `(2 : Int) ^ 3` should stay (`Z.pow : simpl never`):{indentExpr t}"
  exact h

/-! ## The step bound at the `simpl` counterpart — b3: on the goal `2 ^ 64 - 1 = 2 ^ 64 - 1`
the counterpart raises class 2 (the pass's bound, the node named) instead of running without end; no heartbeat unit set. -/
example (h : (2 : Nat) ^ 64 - 1 = 2 ^ 64 - 1) : (2 : Nat) ^ 64 - 1 = 2 ^ 64 - 1 := by
  run_tac do
    let r ← try liSimplTac; pure none catch e => pure (some e)
    match r with
    | none => throwError "b3: the `simpl` counterpart on `2 ^ 64 - 1` should meet the pass's step bound"
    | some e =>
      unless liIsUnsupported e do throwError "b3: class 2 expected, not: {e.toMessageData}"
      unless ((← e.toMessageData.toString).splitOn "the `Nat` pass on").length > 1 do throwError "b3: the pass's own message expected: {e.toMessageData}"
  exact h

/-! ## Rule (c), the list fixpoints and conditional bodies (checked against Coq): c318 — rule (c) on any definition
(`Option.map S (Some 1)` computes to `Some 2`, `option_map S o` stays); c320 — the dictionary's list fixpoints
(`<[1 := 9]> [1; 2; 3]` is `[1; 9; 3]`, `<[0 := 9]> (x :: l)` is `9 :: l`, `<[1 := 9]> l` stays) and a conditional body
(`bool_to_Z true` is `1`, `bool_to_Z b` stays); the `Nat` pass's `simpl` rule is not realised, its staying shapes checked -/
example : Option.map Nat.succ (some 1) = some 2 := by
  run_tac liSimplTac
  run_tac do
    let t ← instantiateMVars (← getMainTarget)
    if (t.find? (·.isConstOf ``Option.map)).isSome then throwError "c318a: `Option.map Nat.succ (some 1)` should compute:{indentExpr t}"
    unless (t.getArg! 1).isAppOfArity ``Option.some 2 && ((t.getArg! 1).getArg! 1).nat? == some 2 do throwError "c318a: `some 2` expected: {t}"
  rfl
/-- c318c–e: rule (c) needs the `match` scrutinee to be a binder (`compute_consteval`'s `isRel`): `min_int
i32` (`if it.(it_signed) then …`) and `gproj (1, 2)` (`match fst p with …`) stay folded, `garg (some 3)` (`match o with
…`) computes. -/
def gproj (p : Nat × Nat) : Nat := match p.1 with | 0 => 1 | _ + 1 => 2
def garg (o : Option Nat) : Nat := match o with | some n => n | none => 0
example (h : (RefinedC.Caesium.min_int RefinedC.Caesium.i32, gproj (1, 2)) = (RefinedC.Caesium.min_int RefinedC.Caesium.i32, gproj (1, 2))) :
    (RefinedC.Caesium.min_int RefinedC.Caesium.i32, gproj (1, 2)) = (RefinedC.Caesium.min_int RefinedC.Caesium.i32, gproj (1, 2)) := by
  run_tac do
    let before ← instantiateMVars (← getMainTarget)
    liSimplTac
    let after ← instantiateMVars (← getMainTarget)
    unless before == after do throwError "c318c/d: `min_int i32` and `gproj (1, 2)` should stay folded:{indentExpr after}"
  exact h
example : garg (some 3) = 3 := by
  run_tac liSimplTac
  run_tac do
    let t ← instantiateMVars (← getMainTarget)
    if (t.find? (·.isConstOf ``garg)).isSome then throwError "c318e: `garg (some 3)` should compute:{indentExpr t}"
  rfl
example (o : Option Nat) (h : Option.map Nat.succ o = Option.map Nat.succ o) : Option.map Nat.succ o = Option.map Nat.succ o := by
  run_tac do
    let before ← instantiateMVars (← getMainTarget)
    liSimplTac
    let after ← instantiateMVars (← getMainTarget)
    unless before == after do throwError "c318b: `Option.map Nat.succ o` should stay:{indentExpr after}"
  exact h
example (x : Nat) (l : List Nat) (h : (x :: l).set 0 9 = 9 :: l) : ([1, 2, 3].set 1 9, (x :: l).set 0 9) = ([1, 9, 3], 9 :: l) := by
  run_tac liSimplTac
  run_tac do
    let t ← instantiateMVars (← getMainTarget)
    if (t.find? (·.isConstOf ``List.set)).isSome then throwError "c320a/c: the literal and the cons-headed `List.set` should compute:{indentExpr t}"
  exact h ▸ rfl
example (l : List Nat) (h : l.set 1 9 = l.set 1 9) : l.set 1 9 = l.set 1 9 := by
  run_tac do
    let before ← instantiateMVars (← getMainTarget)
    liSimplTac
    let after ← instantiateMVars (← getMainTarget)
    unless before == after do throwError "c320b: `l.set 1 9` should stay:{indentExpr after}"
  exact h
example : RefinedC.Caesium.bool_to_Z true = 1 := by
  run_tac liSimplTac
  run_tac do
    let t ← instantiateMVars (← getMainTarget)
    if (t.find? (·.isConstOf ``RefinedC.Caesium.bool_to_Z)).isSome then throwError "c320d: `bool_to_Z true` should compute:{indentExpr t}"
  rfl
example (b : Bool) (h : RefinedC.Caesium.bool_to_Z b = RefinedC.Caesium.bool_to_Z b) : RefinedC.Caesium.bool_to_Z b = RefinedC.Caesium.bool_to_Z b := by
  run_tac do
    let before ← instantiateMVars (← getMainTarget)
    liSimplTac
    let after ← instantiateMVars (← getMainTarget)
    unless before == after do throwError "c320e: `bool_to_Z b` should stay:{indentExpr after}"
  exact h
-- the `Nat` pass's `simpl` rule (c19b `1 + n` to `S n`, c31a `S n + 1` to `S (n + 1)`, c31c `2 * 3 + 1` to `7`) is not
-- realised: the pass's rewriting is no conversion in the host; the shapes that stay on both sides (c31b, c31d) are
-- checked
example (n : Nat) (h : (n + 1, 2 * n + 1) = (n + 1, 2 * n + 1)) : (n + 1, 2 * n + 1) = (n + 1, 2 * n + 1) := by
  run_tac do
    let before ← instantiateMVars (← getMainTarget)
    liSimplTac
    let after ← instantiateMVars (← getMainTarget)
    unless before == after do throwError "c31b/d: `n + 1` and `2 * n + 1` should stay:{indentExpr after}"
  exact h

/-! ## The list rows, the elimination-constant criterion and the `Nat` pass's conversions (checked against Coq): f2 —
the list rows under Coq's `Arguments` (`take 1 (x :: l)` is
`x :: take 0 l`, `drop 1 (x :: l)` is `drop 0 l`, `take 0 l` stays, `resize 1 0 (x :: l)` is `x :: resize 0 0 l`, `resize
1 0 l` stays, `rev [a; b]` is `[b; a]`, `sum_list [a; b]` is `a + (b + 0)`; `rev (x :: l)`, `sum_list (x :: l)`,
`mapM Some (x :: l)` are known differences: the host's forms differ, the counterpart leaves them); f4 — the
elimination-constant criterion as Rocq's `compute_constant_elimination` (`g4 true` through `negb`, `q17 (Some 3)`
through `from_option` compute; `f5 3 3` with `bool_decide (x = y)`, `h6 3 3` with `if decide (x = y)` stay); r15 —
the pass where it converts (`S n + 1` is `S (n + 1)`, `2 * 3 + 1` is `7`, `1 + n` stays: a known difference) -/
example (x : Nat) (l : List Nat)
    (h : ((x :: l).take 1, (x :: l).drop 1, l.take 0, (x :: l).takeD 1 0, l.takeD 1 0) =
         ((x :: l).take 1, (x :: l).drop 1, l.take 0, (x :: l).takeD 1 0, l.takeD 1 0)) :
    ((x :: l).take 1, (x :: l).drop 1, l.take 0, (x :: l).takeD 1 0, l.takeD 1 0) =
    ((x :: l).take 1, (x :: l).drop 1, l.take 0, (x :: l).takeD 1 0, l.takeD 1 0) := by
  run_tac liSimplTac
  run_tac do
    let t ← instantiateMVars (← getMainTarget)
    let [c1, c2, c3, c4, c5] := tupleComps (t.getArg! 1) | throwError "five components expected: {t}"
    let onVar (e : Expr) (c : Name) (n i : Nat) : Bool := e.isAppOfArity c n && (e.getArg! i).isFVar
    unless c1.isAppOfArity ``List.cons 3 && onVar (c1.getArg! 2) ``List.take 3 2 do throwError "f2a: `x :: take 0 l` expected: {c1}"
    unless onVar c2 ``List.drop 3 2 do throwError "f2b: `drop 0 l` expected: {c2}"
    unless onVar c3 ``List.take 3 2 do throwError "f2c: `take 0 l` should stay: {c3}"
    unless c4.isAppOfArity ``List.cons 3 && onVar (c4.getArg! 2) ``List.takeD 4 2 do throwError "f2d: `x :: takeD 0 l 0` expected: {c4}"
    unless onVar c5 ``List.takeD 4 2 do throwError "f2e: `takeD 1 l 0` should stay: {c5}"
  exact h
example (a b x : Nat) (l : List Nat)
    (h : ([a, b].reverse, [a, b].sum, (x :: l).reverse, (x :: l).sum, (x :: l).mapM some) =
         ([a, b].reverse, [a, b].sum, (x :: l).reverse, (x :: l).sum, (x :: l).mapM some)) :
    ([a, b].reverse, [a, b].sum, (x :: l).reverse, (x :: l).sum, (x :: l).mapM some) =
    ([a, b].reverse, [a, b].sum, (x :: l).reverse, (x :: l).sum, (x :: l).mapM some) := by
  run_tac liSimplTac
  run_tac do
    let t ← instantiateMVars (← getMainTarget)
    let [c1, c2, c3, c4, c5] := tupleComps (t.getArg! 1) | throwError "five components expected: {t}"
    unless c1.isAppOfArity ``List.cons 3 && (c1.getArg! 1).isFVar && (c1.getArg! 1) == (mkFVar (← getLocalDeclFromUserName `b).fvarId) do throwError "f2g: `[b, a]` expected: {c1}"
    unless c2.isAppOfArity ``HAdd.hAdd 6 && (c2.getArg! 4).isFVar && (c2.find? (·.isConstOf ``List.foldr)).isNone do throwError "f2i: `a + (b + 0)` expected: {c2}"
    unless c3.isAppOfArity ``List.reverse 2 do throwError "f2f: `rev (x :: l)` stays here (recorded on 3.20): {c3}"
    unless c4.isAppOfArity ``List.sum 4 do throwError "f2h: `sum_list (x :: l)` stays here (recorded on 3.20): {c4}"
    unless c5.isAppOf ``List.mapM do throwError "f2j: `mapM Some (x :: l)` stays here (recorded on 3.20): {c5}"
  exact h
/-! ## The dictionary's abbreviations over a list row's wrapper: they
reach the fixpoint through the chain — `sum_list [a, b]` is `a + (b + 0)` and `rev [a, b]`
is `[b, a]` at the port's spellings (s1, s3; the rows above test the host's `List.sum`/`List.reverse` alone);
`sum_list (x :: l)` and `rev (x :: l)` stay with the abbreviation intact (s2, s4: the variable-tail shapes,
never a quietly unfolded abbrev); the closed layout sums compute to `16` as upstream's `simpl in *` does (s5
`sum_list [ly_size (it_layout size_t); ly_size void*]`, s6 `sum_list [bytes_per_int size_t; bytes_per_addr]`, s9 the
hypothesis's `Z.of_nat` shape, `↑16` with the cast kept as stdpp's `simpl never`); the mixed shapes: s7 `sum_list [a;
ly_size (it_layout size_t)]` is `a + 8` as Coq's; s8 `sum_list [ly_size (it_layout size_t); a]` is Coq's `S (S (S (S (S
(S (S (S (a + 0))))))))` and stays `ly_size (it_layout size_t) + (a + 0)` here — the `Nat` pass's first-argument shape:
the pass writes the `S`-tower and the host converts no rewrite with `a` a variable, and the first
argument's δ goes with the dropped rewrite (in `sum_list [ly_size (it_layout size_t)] + a` the inner `+ 0`
converts and the counterpart gives `8 + a` for Coq's `S^8 a`; here the whole rewrite is the unit judged, so `ly_size (it_layout
size_t)` is not computed to `8` either). s10–s12: `max_list [3, 3]` and `max_list [a, b]` stay
folded here where Coq's `max_list_with` contracts to `3` and `a `max` (b `max` 0)` — the chain follows a reducible abbreviation
or a row at each level and `RefinedC.Caesium.max_list` is a `def` by the dictionary's convention, an open difference (the tests flip when
it closes); `s4 := s3` with `s3` registered `simpl never` stays, the `simpl never` constant stopping the chain on both sides. -/
example (a b x : Nat) (l : List Nat) (size : Int)
    (h : (RefinedC.Caesium.sum_list [a, b], RefinedC.Caesium.sum_list (x :: l), RefinedC.Caesium.rev [a, b], RefinedC.Caesium.rev (x :: l),
          RefinedC.Caesium.sum_list [(RefinedC.Caesium.it_layout RefinedC.Caesium.size_t).ly_size, RefinedC.Caesium.void_ptr.ly_size],
          RefinedC.Caesium.sum_list [RefinedC.Caesium.bytes_per_int RefinedC.Caesium.size_t, RefinedC.Caesium.bytes_per_addr],
          RefinedC.Caesium.sum_list [a, (RefinedC.Caesium.it_layout RefinedC.Caesium.size_t).ly_size],
          RefinedC.Caesium.sum_list [(RefinedC.Caesium.it_layout RefinedC.Caesium.size_t).ly_size, a],
          ¬ size < ((RefinedC.Caesium.sum_list [(RefinedC.Caesium.it_layout RefinedC.Caesium.size_t).ly_size, RefinedC.Caesium.void_ptr.ly_size] : Nat) : Int)) =
         (RefinedC.Caesium.sum_list [a, b], RefinedC.Caesium.sum_list (x :: l), RefinedC.Caesium.rev [a, b], RefinedC.Caesium.rev (x :: l),
          RefinedC.Caesium.sum_list [(RefinedC.Caesium.it_layout RefinedC.Caesium.size_t).ly_size, RefinedC.Caesium.void_ptr.ly_size],
          RefinedC.Caesium.sum_list [RefinedC.Caesium.bytes_per_int RefinedC.Caesium.size_t, RefinedC.Caesium.bytes_per_addr],
          RefinedC.Caesium.sum_list [a, (RefinedC.Caesium.it_layout RefinedC.Caesium.size_t).ly_size],
          RefinedC.Caesium.sum_list [(RefinedC.Caesium.it_layout RefinedC.Caesium.size_t).ly_size, a],
          ¬ size < ((RefinedC.Caesium.sum_list [(RefinedC.Caesium.it_layout RefinedC.Caesium.size_t).ly_size, RefinedC.Caesium.void_ptr.ly_size] : Nat) : Int))) :
    (RefinedC.Caesium.sum_list [a, b], RefinedC.Caesium.sum_list (x :: l), RefinedC.Caesium.rev [a, b], RefinedC.Caesium.rev (x :: l),
     RefinedC.Caesium.sum_list [(RefinedC.Caesium.it_layout RefinedC.Caesium.size_t).ly_size, RefinedC.Caesium.void_ptr.ly_size],
     RefinedC.Caesium.sum_list [RefinedC.Caesium.bytes_per_int RefinedC.Caesium.size_t, RefinedC.Caesium.bytes_per_addr],
     RefinedC.Caesium.sum_list [a, (RefinedC.Caesium.it_layout RefinedC.Caesium.size_t).ly_size],
     RefinedC.Caesium.sum_list [(RefinedC.Caesium.it_layout RefinedC.Caesium.size_t).ly_size, a],
     ¬ size < ((RefinedC.Caesium.sum_list [(RefinedC.Caesium.it_layout RefinedC.Caesium.size_t).ly_size, RefinedC.Caesium.void_ptr.ly_size] : Nat) : Int)) =
    (RefinedC.Caesium.sum_list [a, b], RefinedC.Caesium.sum_list (x :: l), RefinedC.Caesium.rev [a, b], RefinedC.Caesium.rev (x :: l),
     RefinedC.Caesium.sum_list [(RefinedC.Caesium.it_layout RefinedC.Caesium.size_t).ly_size, RefinedC.Caesium.void_ptr.ly_size],
     RefinedC.Caesium.sum_list [RefinedC.Caesium.bytes_per_int RefinedC.Caesium.size_t, RefinedC.Caesium.bytes_per_addr],
     RefinedC.Caesium.sum_list [a, (RefinedC.Caesium.it_layout RefinedC.Caesium.size_t).ly_size],
     RefinedC.Caesium.sum_list [(RefinedC.Caesium.it_layout RefinedC.Caesium.size_t).ly_size, a],
     ¬ size < ((RefinedC.Caesium.sum_list [(RefinedC.Caesium.it_layout RefinedC.Caesium.size_t).ly_size, RefinedC.Caesium.void_ptr.ly_size] : Nat) : Int)) := by
  run_tac liSimplTac
  run_tac do
    let t ← instantiateMVars (← getMainTarget)
    let [c1, c2, c3, c4, c5, c6, c7, c8, c9] := tupleComps (t.getArg! 1) | throwError "nine components expected: {t}"
    let fa := mkFVar (← getLocalDeclFromUserName `a).fvarId
    let fb := mkFVar (← getLocalDeclFromUserName `b).fvarId
    let isAdd (e : Expr) : Bool := e.isAppOfArity ``HAdd.hAdd 6
    unless isAdd c1 && c1.getArg! 4 == fa && isAdd (c1.getArg! 5) && (c1.getArg! 5).getArg! 4 == fb
        && ((c1.getArg! 5).getArg! 5).nat? == some 0 do throwError "s1: `a + (b + 0)` expected: {c1}"
    unless c2.isAppOfArity ``RefinedC.Caesium.sum_list 1 do throwError "s2: `sum_list (x :: l)` should stay, the abbrev intact: {c2}"
    unless c3.isAppOfArity ``List.cons 3 && c3.getArg! 1 == fb do throwError "s3: `[b, a]` expected: {c3}"
    unless c4.isAppOfArity ``RefinedC.Caesium.rev 2 do throwError "s4: `rev (x :: l)` should stay, the abbrev intact: {c4}"
    unless c5.nat? == some 16 do throwError "s5: `16` expected (upstream's `simpl in *` on the hypothesis's sum): {c5}"
    unless c6.nat? == some 16 do throwError "s6: `16` expected (upstream's `simpl in *` on the goal's sum): {c6}"
    unless isAdd c7 && c7.getArg! 4 == fa && (c7.getArg! 5).nat? == some 8 do throwError "s7: `a + 8` expected: {c7}"
    unless isAdd c8 && (c8.getArg! 4).isAppOf ``RefinedC.Caesium.layout.ly_size && isAdd (c8.getArg! 5)
        && (c8.getArg! 5).getArg! 4 == fa do throwError "s8: `ly_size (it_layout size_t) + (a + 0)` expected to stay: {c8}"
    let some lt := c9.not? | throwError "s9: a negation expected: {c9}"
    unless lt.isAppOfArity ``LT.lt 4 && (lt.getArg! 3).isAppOfArity ``Nat.cast 3 && ((lt.getArg! 3).getArg! 2).nat? == some 16 do
      throwError "s9: `¬ size < ↑16` expected: {c9}"
  exact h
end RefinedC.Tactics.Tests
namespace RefinedC.Lithium.Tests.Sweep2
/-- An abbrev chain with a `simpl never` constant inside it, under a
counterpart namespace as the fixpoint rule reads it. -/
abbrev s3 (l : List Nat) : Nat := l.sum
abbrev s4 (l : List Nat) : Nat := s3 l
simpl_never RefinedC.Lithium.Tests.Sweep2.s3
end RefinedC.Lithium.Tests.Sweep2
namespace RefinedC.Lithium.Tests.Sweep4
open RefinedC.Caesium
/-- A definition returning a pair through `getD` of a lookup on a
literal list — `ti_member`'s shape (`Union.lean:103`) — under a counterpart namespace as the δ oracle reads it; Coq's
`simpl` on `fst (memberOf 1)` is `"entry"`, on `memberOf 1` alone stays, on `snd (memberOf 1)` `2`, on `fst (memberOf r)`
stays. -/
def memberOf (r : Nat) : String × Nat := ([("a", 1), ("entry", 2)] !! r).getD ("", 0)
end RefinedC.Lithium.Tests.Sweep4
namespace RefinedC.Tactics.Tests
open Lean Elab Meta Tactic RefinedC.Lithium RefinedC.Lithium.Tests _root_.Iris Iris.BI Iris.ProofMode
example (a b : Nat)
    (h : (RefinedC.Caesium.max_list [3, 3], RefinedC.Caesium.max_list [a, b], RefinedC.Lithium.Tests.Sweep2.s4 [a, b]) =
         (RefinedC.Caesium.max_list [3, 3], RefinedC.Caesium.max_list [a, b], RefinedC.Lithium.Tests.Sweep2.s4 [a, b])) :
    (RefinedC.Caesium.max_list [3, 3], RefinedC.Caesium.max_list [a, b], RefinedC.Lithium.Tests.Sweep2.s4 [a, b]) =
    (RefinedC.Caesium.max_list [3, 3], RefinedC.Caesium.max_list [a, b], RefinedC.Lithium.Tests.Sweep2.s4 [a, b]) := by
  run_tac liSimplTac
  run_tac do
    let t ← instantiateMVars (← getMainTarget)
    let [c1, c2, c3] := tupleComps (t.getArg! 1) | throwError "three components expected: {t}"
    unless c1.isAppOfArity ``RefinedC.Caesium.max_list 1 do throwError "s10: `max_list [3, 3]` stays folded here (an open shape; Coq's `3`): {c1}"
    unless c2.isAppOfArity ``RefinedC.Caesium.max_list 1 do throwError "s11: `max_list [a, b]` stays folded here (an open shape; Coq's `max a (max b 0)`): {c2}"
    unless c3.isAppOfArity ``RefinedC.Lithium.Tests.Sweep2.s4 1 do throwError "s12: `s4 [a, b]` should stay, `s3` `simpl never` inside the chain: {c3}"
  exact h
/-! ## `fst`/`snd` of a definition that computes to a pair:
Coq's `fst`/`snd` are definitions by a `match` on their argument — elimination constants fired by rule (c) once the argument
is a pair, the argument brought to one by `whd_construct` (rule (d)) — so `simpl` computes `fst (ti_member item_tunion_info
(Entry k ty))` to `"entry"` through `ti_member`'s `default` and the lookup (upstream's `fsm_insert` needs it); the
projection rule's counterpart criterion excludes the core classes, so `Prod` is a dictionary record counterpart
(`liCoreRecordCounterparts`). p1 `(memberOf 1).fst` is `"entry"`, p2 `memberOf 1` alone stays (no elimination constant:
its `match` is on a lookup, not a binder), p3 `(memberOf 1).snd` is `2`, p4 `(memberOf r).fst` stays — as Coq's. -/
example (r : Nat)
    (h : ((RefinedC.Lithium.Tests.Sweep4.memberOf 1).fst, RefinedC.Lithium.Tests.Sweep4.memberOf 1, (RefinedC.Lithium.Tests.Sweep4.memberOf 1).snd, (RefinedC.Lithium.Tests.Sweep4.memberOf r).fst) =
         ((RefinedC.Lithium.Tests.Sweep4.memberOf 1).fst, RefinedC.Lithium.Tests.Sweep4.memberOf 1, (RefinedC.Lithium.Tests.Sweep4.memberOf 1).snd, (RefinedC.Lithium.Tests.Sweep4.memberOf r).fst)) :
    ((RefinedC.Lithium.Tests.Sweep4.memberOf 1).fst, RefinedC.Lithium.Tests.Sweep4.memberOf 1, (RefinedC.Lithium.Tests.Sweep4.memberOf 1).snd, (RefinedC.Lithium.Tests.Sweep4.memberOf r).fst) =
    ((RefinedC.Lithium.Tests.Sweep4.memberOf 1).fst, RefinedC.Lithium.Tests.Sweep4.memberOf 1, (RefinedC.Lithium.Tests.Sweep4.memberOf 1).snd, (RefinedC.Lithium.Tests.Sweep4.memberOf r).fst) := by
  run_tac liSimplTac
  run_tac do
    let t ← instantiateMVars (← getMainTarget)
    let [c1, c2, c3, c4] := tupleComps (t.getArg! 1) | throwError "four components expected: {t}"
    unless c1.consumeMData == mkStrLit "entry" do throwError "p1: `\"entry\"` expected: {c1}"
    unless c2.isAppOfArity ``RefinedC.Lithium.Tests.Sweep4.memberOf 1 do throwError "p2: `memberOf 1` should stay: {c2}"
    unless c3.nat? == some 2 do throwError "p3: `2` expected: {c3}"
    unless c4.isAppOf ``Prod.fst && (c4.appArg!).isAppOfArity ``RefinedC.Lithium.Tests.Sweep4.memberOf 1 do throwError "p4: `(memberOf r).fst` should stay: {c4}"
  exact h
def g4 (b : Bool) : Bool := !b
def q17 (o : Option Nat) : Nat := o.getD 0
def f5 (x y : Nat) : Bool := decide (x = y)
def h6 (x y : Nat) : Nat := if x = y then 1 else 0
example : (g4 true, q17 (some 3)) = (false, 3) := by
  run_tac liSimplTac
  run_tac do
    let t ← instantiateMVars (← getMainTarget)
    if (t.find? fun e => e.isConstOf ``g4 || e.isConstOf ``q17).isSome then throwError "f4a/b: `g4 true` and `q17 (some 3)` should compute through their wrappers:{indentExpr t}"
  rfl
example (h : (f5 3 3, h6 3 3) = (f5 3 3, h6 3 3)) : (f5 3 3, h6 3 3) = (f5 3 3, h6 3 3) := by
  run_tac do
    let before ← instantiateMVars (← getMainTarget)
    liSimplTac
    let after ← instantiateMVars (← getMainTarget)
    unless before == after do throwError "f4c/d: `f5 3 3` and `h6 3 3` should stay folded (their scrutinee is `decide`, no binder):{indentExpr after}"
  exact h
example (n : Nat) (h : (n.succ + 1, 2 * 3 + 1, 1 + n) = (n.succ + 1, 2 * 3 + 1, 1 + n)) :
    (n.succ + 1, 2 * 3 + 1, 1 + n) = (n.succ + 1, 2 * 3 + 1, 1 + n) := by
  run_tac liSimplTac
  run_tac do
    let t ← instantiateMVars (← getMainTarget)
    let [c1, c2, c3] := tupleComps (t.getArg! 1) | throwError "three components expected: {t}"
    unless c1.isAppOfArity ``Nat.succ 1 && (c1.getArg! 0).isAppOfArity ``HAdd.hAdd 6 do throwError "r15a: `S n + 1` should be `S (n + 1)` (a conversion): {c1}"
    unless c2.nat? == some 7 do throwError "r15b: `2 * 3 + 1` should be `7` (a conversion): {c2}"
    unless c3.isAppOfArity ``HAdd.hAdd 6 && (c3.getArg! 5).isFVar do throwError "c19b: `1 + n` stays (no conversion; a recorded difference): {c3}"
  exact h

/-! ## `progress` sees a change confined to the context (through `reduce_closed`) -/
example (x : Nat) (h : x = 2 * 3) : x = 6 := by
  run_tac liProgress (reduce_closed (← withMainContext do
    let h ← getLocalDeclFromUserName `h
    let some e := (← instantiateMVars h.type).find? (·.isAppOf ``HMul.hMul) | throwError "product expected"
    pure e))
  assumption

/-! ## `unfold`'s side flags after δ (`unfold_side_flags`, the βιζ-fix normal form of the
whole term) and `unfold … in *` through the counterpart (no simproc arithmetic, no matcher reduced by structure η); u1–u9
checked against Coq -/
section unfoldSide
def myc (P : Nat → Prop) (n : Nat) : Prop := P n
def myl (n : Nat) : Prop := let m := n + 1; m = m
def mym (o : Option Nat) : Nat := match o with | some x => x | none => 0
structure myr where
  fa : Nat
  fb : Nat
def myk : myr := ⟨4, 2⟩
def myf : List Nat → Nat
  | [] => 0
  | x :: l => x + myf l
structure mys where
  a : Nat
def mkp (x : mys) (n : Nat) : Nat := match x with | ⟨a⟩ => a + n

/-- the goal after `unfold cs` against the shape the hypothesis `hexp` carries -/
def unfoldGoalIs (cs : Array Name) (tag : String) : TacticM Unit := withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  let r ← liUnfoldExpr cs t
  let exp := (← getLocalDeclFromUserName `hexp).type
  unless r == exp do throwError "{tag}: `unfold {cs}` expected{indentExpr exp}\ngot{indentExpr r}"

/-- u1: β after δ — Coq's `unfold myc` on `myc (fun x => x = 1) 2` is `2 = 1` -/
example (hexp : (2 : Nat) = 1 → True) : myc (fun x => x = 1) 2 → True := by
  run_tac unfoldGoalIs #[``myc] "u1"
  exact hexp
/-- u2: ζ after δ — `unfold myl` on `myl 3` is `3 + 1 = 3 + 1` -/
example (hexp : (3 : Nat) + 1 = 3 + 1 → True) : myl 3 → True := by
  run_tac unfoldGoalIs #[``myl] "u2"
  exact hexp
/-- u3: ι on a constructor, the `match` on a variable standing — `3 + 0 + match o … = 3 + match o …` -/
example (o : Option Nat) : mym (some 3) + mym none + mym o = 3 + mym o → True := by
  run_tac do
    let t ← instantiateMVars (← getMainTarget)
    let r ← liUnfoldExpr #[``mym] t
    if (r.find? (·.isConstOf ``mym)).isSome then throwError "u3: `mym` should be unfolded everywhere: {r}"
    let eq := r.bindingDomain!
    let lhs := eq.getArg! 1
    unless lhs.isAppOfArity ``HAdd.hAdd 6 && (lhs.getArg! 4).isAppOfArity ``HAdd.hAdd 6
        && ((lhs.getArg! 4).getArg! 4).nat? == some 3 && ((lhs.getArg! 4).getArg! 5).nat? == some 0
        && (← isMatcherApp (lhs.getArg! 5)) do
      throwError "u3: `3 + 0 + match o with …` expected on the left: {lhs}"
    unless ← isMatcherApp ((eq.getArg! 2).getArg! 5) do throwError "u3: the match on `o` should stand: {eq}"
  intro _; trivial
/-- u4: `unfold myc in *` leaves the closed arithmetic as it is (`dsimp` would compute `2 + 3`) -/
example (_H : myc (fun x => x = 1) 1 → 2 + 3 = 5) : myc (fun x => x = 5) (2 + 3) := by
  run_tac do
    liUnfoldInAll #[``myc]
    withMainContext do
      let t ← instantiateMVars (← getMainTarget)
      unless t.isAppOfArity ``Eq 3 && (t.getArg! 1).isAppOfArity ``HAdd.hAdd 6 && (t.getArg! 2).nat? == some 5 do
        throwError "u4: the goal should be `2 + 3 = 5`, uncomputed: {t}"
      let ht ← instantiateMVars (← getLocalDeclFromUserName `_H).type
      unless ht.isArrow && ht.bindingDomain!.isAppOfArity ``Eq 3 && (ht.bindingDomain!.getArg! 1).nat? == some 1
          && (ht.bindingBody!.getArg! 1).isAppOfArity ``HAdd.hAdd 6 do
        throwError "u4: the hypothesis should be `1 = 1 → 2 + 3 = 5`, uncomputed: {ht}"
  rfl
/-- u5: a let-bound `H` unfolded (Coq's `unfold H`): the body substituted and the redex it exposes reduced -/
example : let H := fun (f : Nat → Prop) (n : Nat) => f n ∧ (fun y : Nat => y = 2) n; H (fun x => x = 2) 2 := by
  intro H
  run_tac withMainContext do
    let g ← liZetaDeltaTarget (← getMainGoal) (← getLocalDeclFromUserName `H).fvarId
    replaceMainGoal [g]
    let t ← instantiateMVars (← g.getType)
    unless t.isAppOfArity ``And 2 && (t.getArg! 0).isAppOfArity ``Eq 3 && (t.getArg! 1).isAppOfArity ``Eq 3
        && ((t.getArg! 1).getArg! 1).nat? == some 2 do
      throwError "u5: `2 = 2 ∧ 2 = 2` expected: {t}"
  exact ⟨rfl, rfl⟩
/-- u6: a projection on a constructor literal computes; on a constant it stays stuck — Coq's `match myk with …`, the
host's raw projection `myk.1` (the dictionary's spelling) -/
example (hexp : (4 : Nat) = myk.1 → True) : myr.fa ⟨4, 2⟩ = myr.fa myk → True := by
  run_tac do
    let t ← instantiateMVars (← getMainTarget)
    let r ← liUnfoldExpr #[``myr.fa] t
    let eq := r.bindingDomain!
    unless (eq.getArg! 1).nat? == some 4 do throwError "u6: the literal's projection should compute: {eq}"
    match eq.getArg! 2 with
    | .proj ``myr 0 (.const ``myk _) => pure ()
    | e => throwError "u6: the constant's projection should stand as the raw `myk.1`: {e}"
  exact hexp
/-- u7/u9: the whole term normalised — a β-redex standing elsewhere reduced beside the occurrence (u7) and with no
occurrence at all (u9); the redex built by hand (the elaborator reduces a written one) -/
example : True := by
  run_tac do
    let one := mkNatLit 1
    let redex := mkApp (.lam `z (mkConst ``Nat) (.bvar 0) .default) one
    let eq1 ← mkEq redex one
    let occ ← withLocalDeclD `x (mkConst ``Nat) fun x => do mkAppM ``myc #[← mkLambdaFVars #[x] (← mkEq x one), one]
    let r7 ← liUnfoldExpr #[``myc] (← mkArrow eq1 occ)
    let exp7 ← mkArrow (← mkEq one one) (← mkEq one one)
    unless r7 == exp7 do throwError "u7: `1 = 1 → 1 = 1` expected: {r7}"
    let r9 ← liUnfoldExpr #[``myc] eq1
    unless r9 == (← mkEq one one) do throwError "u9: `1 = 1` expected: {r9}"
  trivial
/-- u8: a structural recursion on a constructor tree computes through its calls (Coq's `unfold myf` on `myf [1; 2]` is
`1 + (2 + 0)`, the host's the same); on a variable the iteration refuses (class 2) where Coq leaves the `fix` stuck —
a known refusal (a `Nat` tree is not the shape: the host's `simp` folds `succ zero` to the literal `1` on the
way, which the iteration's constructor check then refuses — the `W` statements the iteration serves carry none) -/
example (hexp : 1 + (2 + 0) = 3 → True) (_l : List Nat) : myf [1, 2] = 3 → True := by
  run_tac unfoldGoalIs #[``myf] "u8"
  run_tac do
    let l ← getFVarFromUserName `_l
    match ← tryCatch (do discard <| liUnfoldExpr #[``myf] (mkApp (mkConst ``myf) l); pure none) (fun e => pure (some e)) with
    | some e => unless liIsUnsupported e do throwError "u8: class 2 expected: {e.toMessageData}"
    | none => throwError "u8: the variable argument should be refused (class 2)"
  exact hexp
/-- `unfold c in *` leaves a `match` on a variable of a structure type standing, as Coq's does (`dsimp` would
reduce it by structure η). Not the unit pattern: the host elaborates `match x with | () =>
e` to `e` at the definition (`mkp (x : Unit) n := match x with | () => n + 1` has the value `fun x n => n + 1`), so
the port's `let '() := x in …` difference stands before any `unfold` — the dictionary's -/
example (x : mys) (_H : mkp x 1 = 2) : mkp x 1 = 2 := by
  run_tac do
    liUnfoldInAll #[``mkp]
    withMainContext do
      let t ← instantiateMVars (← getMainTarget)
      unless ← isMatcherApp (t.getArg! 1) do throwError "3.29: the match on `x` should stand: {t}"
      let ht ← instantiateMVars (← getLocalDeclFromUserName `_H).type
      unless ← isMatcherApp (ht.getArg! 1) do throwError "3.29: the hypothesis's match on `x` should stand: {ht}"
  exact _H
end unfoldSide

/-! ## The βι device as Coq's `fMATCH`, and the elimination criterion's reversibility check
and projection arm; P2a–P2c, Q1–Q2 checked against Coq -/
section fmatch
def mm (n : Nat) : Nat := match n with | 0 => 7 | _ + 1 => 8
def idn (n : Nat) : Nat := n
/-- P2a: `unfold mm` on `mm (2 + 3) = 8` leaves the `match` on `2 + 3` stuck (no δ of `Nat.add` for `fMATCH`) -/
example : mm (2 + 3) = 8 → True := by
  run_tac do
    let r ← liUnfoldExpr #[``mm] (← instantiateMVars (← getMainTarget))
    let eq := r.bindingDomain!
    unless (← isMatcherApp (eq.getArg! 1)) do throwError "P2a: the match on `2 + 3` should stand: {r}"
  intro _; trivial
/-- P2b: on `mm (n + 1) = 8` the `match` on `n + 1` stands -/
example (n : Nat) : mm (n + 1) = 8 → True := by
  run_tac do
    let r ← liUnfoldExpr #[``mm] (← instantiateMVars (← getMainTarget))
    unless (← isMatcherApp (r.bindingDomain!.getArg! 1)) do throwError "P2b: the match on `n + 1` should stand: {r}"
  intro _; trivial
/-- P2c: on `mm 5 = 8` the `match` on the literal computes -/
example (hexp : (8 : Nat) = 8 → True) : mm 5 = 8 → True := by
  run_tac unfoldGoalIs #[``mm] "P2c"
  exact hexp
/-! L8′: the device alone, at its pinned transparency — `match n + 1`, `match 2 + 3` and `match idn 5` (a plain
definition's application) stand, `match 5` computes -/
/-- the goal's implication domain's left side after the device, under the caller's transparency `tr` -/
def deviceLhs (tr : TransparencyMode) : TacticM Expr := withMainContext do
  let r ← withTransparency tr <| liBetaIota (← instantiateMVars (← getMainTarget))
  pure (r.bindingDomain!.getArg! 1)
example (n : Nat) (hexp : (match n + 1 with | 0 => 7 | _ + 1 => 8) = 8 → True) :
    (match n + 1 with | 0 => 7 | _ + 1 => 8) = 8 → True := by
  run_tac do
    unless ← isMatcherApp (← deviceLhs .reducible) do throwError "L8′: `match n + 1` should stand"
    unless ← isMatcherApp (← deviceLhs .default) do throwError "L8′: the transparency is pinned (a default caller)"
  exact hexp
example (hexp : (match 2 + 3 with | 0 => 7 | _ + 1 => 8) = 8 → True) : (match 2 + 3 with | 0 => 7 | _ + 1 => 8) = 8 → True := by
  run_tac do
    unless ← isMatcherApp (← deviceLhs .reducible) do throwError "L8′: `match 2 + 3` should stand"
  exact hexp
example (hexp : (match idn 5 with | 0 => 7 | _ + 1 => 8) = 8 → True) : (match idn 5 with | 0 => 7 | _ + 1 => 8) = 8 → True := by
  run_tac do
    unless ← isMatcherApp (← deviceLhs .reducible) do throwError "L8′: `match idn 5` should stand"
    unless ← isMatcherApp (← deviceLhs .default) do throwError "L8′: `match idn 5` should stand at a default caller too"
  exact hexp
example (hexp : (8 : Nat) = 8 → True) : (match 5 with | 0 => 7 | _ + 1 => 8) = 8 → True := by
  run_tac do
    unless (← deviceLhs .reducible).nat? == some 8 do throwError "L8′: `match 5` should compute to `8`"
  exact hexp

/-! The device's no-δ `Decidable` arm on the literal constructor —
since Lean 4.35.0 `Decidable.isTrue h`/`isFalse h` are abbreviations of the structure's constructor, which `whnfCore` leaves
folded, and the arm reads the two heads as the constructors they were: `ite True (isTrue _) 1 2` computes to `1`,
`ite False (isFalse _) 1 2` to `2`, `dite True (isTrue _) …` to its left branch applied to the proof -/
example (hexp : (1 : Nat) = 1 → True) : @ite Nat True (Decidable.isTrue True.intro) 1 2 = 1 → True := by
  run_tac do
    unless (← deviceLhs .reducible).nat? == some 1 do throwError "`ite True (isTrue _) 1 2` should compute to `1`"
  exact hexp
example (hexp : (2 : Nat) = 2 → True) : @ite Nat False (Decidable.isFalse fun h => h) 1 2 = 2 → True := by
  run_tac do
    unless (← deviceLhs .reducible).nat? == some 2 do throwError "`ite False (isFalse _) 1 2` should compute to `2`"
  exact hexp
example (hexp : (1 : Nat) = 1 → True) :
    @dite Nat True (Decidable.isTrue True.intro) (fun _ => 1) (fun _ => 2) = 1 → True := by
  run_tac do
    unless (← deviceLhs .reducible).nat? == some 1 do throwError "`dite True (isTrue _) …` should compute to `1`"
  exact hexp
/-- A branch that uses the proof it is handed. -/
def useProof (_ : True) : Nat := 1
/-! A `dite` branch is handed the constructor's own proof `h` — `(fun h' => useProof h') h` β-reduces
to `useProof h`, Coq's `match left h with left h' => b h'` giving `b h` — not a synthesised `of_decide_eq_true … rfl`
(proof-irrelevant for defeq, a different term; compared syntactically) -/
example (h : True) (hexp : useProof h = 1 → True) :
    @dite Nat True (Decidable.isTrue h) (fun h' => useProof h') (fun _ => 2) = 1 → True := by
  run_tac do
    let hI := mkIdent `h
    let expected ← instantiateMVars (← Tactic.elabTerm (← `(useProof $hI)) none)
    let lhs := (← deviceLhs .reducible).consumeMData
    unless lhs == expected do throwError "the branch should be handed the constructor's `h`: {lhs} ≠ {expected}"
  exact hexp

/-! The gate reads the discriminants the matcher cases on alone (checked against Coq).
fm1: `(match Some 1 with Some z => fun _ => z | None => fun _ => 0 end) h` — the host's `match some 1, h with | some z,
_ => z | none, _ => 0` with the proof `h` passed through — fires under Coq's `cbv beta iota` to `1`, and under the device;
fm2: the same on a variable `o` stays on both sides. -/
example (_h : 0 = 0) : True := by
  run_tac do
    let hI := mkIdent `_h
    -- the match under a binder applied to the hypothesis (Coq's `(match Some 1 with …) h`): the device's β exposes the
    -- matcher on `some 1` and the free variable `_h`
    let e ← Tactic.elabTerm (← `((fun (h : 0 = 0) => (match some 1, h with | some z, _ => z | none, _ => 0 : Nat)) $hI)) none
    let r ← liBetaIota (← instantiateMVars e)
    unless r.consumeMData.nat? == some 1 do throwError "fm1: the match on `some 1` with `_h` passed through should fire: {r}"
  trivial
example (_o : Option Nat) (_h : 0 = 0) : True := by
  run_tac do
    let oI := mkIdent `_o
    let hI := mkIdent `_h
    let e ← Tactic.elabTerm (← `((fun (o : Option Nat) (h : 0 = 0) => (match o, h with | some z, _ => z | none, _ => 0 : Nat)) $oI $hI)) none
    let r ← liBetaIota (← instantiateMVars e)
    unless ← isMatcherApp r.consumeMData do throwError "fm2: the match on `_o` should stand: {r}"
  trivial
/-! The device on `Nat.rec 0 (fun _ ih => ih) 2` in the numeral's
three spellings — the `OfNat` view (the elaborated `2`: `reduceRec` alone reads a raw literal only), the raw
literal and `Nat.succ (Nat.succ Nat.zero)` — all `0`, as Coq's `nf_betaiota` on `(fix …) 2`; a numeral of another type
under its recursor (`(2 : Int)`) refuses, class 2. -/
example : True := by
  run_tac do
    let motive := mkLambda `t .default (mkConst ``Nat) (mkConst ``Nat)
    let minor := mkLambda `n .default (mkConst ``Nat) (mkLambda `ih .default (mkConst ``Nat) (.bvar 0))
    let natRec (major : Expr) : Expr := mkApp4 (mkConst ``Nat.rec [1]) motive (mkNatLit 0) minor major
    let two := mkApp (mkConst ``Nat.succ) (mkApp (mkConst ``Nat.succ) (mkConst ``Nat.zero))
    for (name, major) in [("the `OfNat` view", mkNatLit 2), ("the raw literal", mkRawNatLit 2), ("`Nat.succ (Nat.succ Nat.zero)`", two)] do
      let r ← liBetaIota (natRec major)
      unless r.consumeMData.nat? == some 0 do throwError "`Nat.rec 0 (fun _ ih => ih) 2` on {name} should reduce to `0`: {r}"
    let intRec := mkApp4 (mkConst ``Int.rec [1]) (mkLambda `t .default (mkConst ``Int) (mkConst ``Nat))
      (mkLambda `n .default (mkConst ``Nat) (.bvar 0)) (mkLambda `n .default (mkConst ``Nat) (.bvar 0)) (← mkNumeral (mkConst ``Int) 2)
    match ← tryCatch (do discard <| liBetaIota intRec; pure none) (fun e => pure (some e)) with
    | some e => unless liIsUnsupported e do throwError "a recursor on `(2 : Int)` must refuse as class 2; got {e.toMessageData}"
    | none => throwError "a recursor on `(2 : Int)` must refuse (the host takes no constructor view of it)"
  trivial
/-! `compute_constant_elimination`'s `Fix` arm with `check_fix_reversibility`, and the projection arm — the fixtures
under a counterpart namespace, so that the fixpoint rule (b) carries `myf` (`liCarriedFixpoint`) -/
end fmatch
end RefinedC.Tactics.Tests
namespace RefinedC.Lithium.Tests.F3
def myf : List Nat → Nat
  | [] => 0
  | x :: l => x + myf l
def hh (l : List Nat) : Nat := myf (l ++ l)
def hv (l : List Nat) : Nat := myf l
def hh2 (l : List Nat) : Nat := myf (1 :: l)
def hh3 (l : List Nat) (n : Nat) : Nat := myf (n :: l)
def fst' (p : Nat × Nat) : Nat := p.1
end RefinedC.Lithium.Tests.F3
namespace RefinedC.Tactics.Tests
open Lean Elab Meta Tactic RefinedC.Lithium RefinedC.Lithium.Tests _root_.Iris Iris.BI Iris.ProofMode
section fmatch2
open RefinedC.Lithium.Tests.F3
/-- the goal through the `simpl` counterpart against `hexp`'s shape -/
def simplGoalIs (tag : String) : TacticM Unit := withMainContext do
  let r ← liSimplExpr (← instantiateMVars (← getMainTarget))
  let exp := (← getLocalDeclFromUserName `hexp).type
  unless r == exp do throwError "{tag}: expected{indentExpr exp}\ngot{indentExpr r}"
/-- Q1: `hh l := myf (l ++ l)` is no elimination constant (the fixpoint's argument is not a binder): `hh [1] = 2` stays -/
example (hexp : hh [1] = 2 → True) : hh [1] = 2 → True := by
  run_tac do
    if ← liEliminationConstant ``hh then throwError "`hh` should be no elimination constant"
    simplGoalIs "Q1"
  exact hexp
/-- Q1b: `hv l := myf l` is one: `hv [1] = 1` computes -/
example (hexp : (1 : Nat) = 1 → True) : hv [1] = 1 → True := by
  run_tac do
    unless ← liEliminationConstant ``hv do throwError "`hv` should be an elimination constant"
    simplGoalIs "Q1b"
  exact hexp
/-- Q1c, Q1d: a constructor or a second binder inside the argument — none -/
example (hexp : hh2 [2] = 3 → True) : hh2 [2] = 3 → True := by
  run_tac do
    if ← liEliminationConstant ``hh2 then throwError "`hh2` should be no elimination constant"
    simplGoalIs "Q1c"
  exact hexp
example (hexp : hh3 [2] 1 = 3 → True) : hh3 [2] 1 = 3 → True := by
  run_tac do
    if ← liEliminationConstant ``hh3 then throwError "`hh3` should be no elimination constant"
    simplGoalIs "Q1d"
  exact hexp
/-- Q2: a projection of a binder is an elimination (Coq's `fst' p := fst p` computes on `(1, 2)`) -/
example (hexp : (1 : Nat) = 1 → True) : fst' (1, 2) = 1 → True := by
  run_tac do
    unless ← liEliminationConstant ``fst' do throwError "`fst'` should be an elimination constant"
    simplGoalIs "Q2"
  exact hexp
end fmatch2

/-! ## `cbv [c₁ … cₙ]` onto `unfoldTactic`; r5a–r5d checked against Coq -/
section cbv
def c1 (n : Nat) : Nat := n + 1
def c2 (n : Nat) : Nat := n * 2
def c3 (n : Nat) : Nat := c1 n
/-- r5a: `cbv [c1 c2]` and `unfold c1, c2` give the same normal form (the shared flag set): `1 * 2 + 1 + 2 = 5` -/
example (hexp : 1 * 2 + 1 + 2 = 5 → True) : c1 (c2 1) + 2 = 5 → True := by
  run_tac do
    let t ← instantiateMVars (← getMainTarget)
    let r ← liCbv (fun n => n == ``c1 || n == ``c2) t
    let u ← liUnfoldExpr #[``c1, ``c2] t
    let exp := (← getLocalDeclFromUserName `hexp).type
    unless r == exp do throwError "r5a: `cbv [c1 c2]` expected{indentExpr exp}\ngot{indentExpr r}"
    unless u == exp do throwError "r5a: `unfold c1, c2` should give the same: {u}"
  intro h; exact hexp h
/-- r5b: an unlisted constant stays folded — `cbv [c1]` on `c1 (c2 1)` is `c2 1 + 1` -/
example (hexp : c2 1 + 1 = 3 → True) : c1 (c2 1) = 3 → True := by
  run_tac do
    let r ← liCbv (· == ``c1) (← instantiateMVars (← getMainTarget))
    let exp := (← getLocalDeclFromUserName `hexp).type
    unless r == exp do throwError "r5b: expected{indentExpr exp}\ngot{indentExpr r}"
  exact hexp
/-- r5c: a listed constant the unfolding of another exposes is unfolded in the next round — `cbv [c3 c1]` on `c3 n` is
`n + 1` -/
example (n : Nat) (hexp : n + 1 = n + 1 → True) : c3 n = n + 1 → True := by
  run_tac do
    let r ← liCbv (fun c => c == ``c3 || c == ``c1) (← instantiateMVars (← getMainTarget))
    let exp := (← getLocalDeclFromUserName `hexp).type
    unless r == exp do throwError "r5c: expected{indentExpr exp}\ngot{indentExpr r}"
  exact hexp
/-- r5d: `cbv [H]` on a let-bound `H` — the let-bound form (`liZetaDeltaTarget`): the body substituted and the side flags'
normal form, `c1` itself folded (`c1 1 = 2`) -/
example : let H := fun n : Nat => c1 n; H 1 = 2 := by
  intro H
  run_tac withMainContext do
    let g ← liZetaDeltaTarget (← getMainGoal) (← getLocalDeclFromUserName `H).fvarId
    replaceMainGoal [g]
    let t ← instantiateMVars (← g.getType)
    unless (t.getArg! 1).isAppOf ``c1 do throwError "r5d: `c1 1 = 2` expected: {t}"
  rfl
/-- r5e: `cbv [li_fst li_snd]`
reduces a projection of `li_pair` and leaves a projection of a variable as the projection function applied —
`1 = 1 ∧ li_fst (li_snd y) = li_fst y`, no `.proj` node (`li_prod` is tagged `li_primitive_projections`) -/
example (y : li_prod Nat (li_prod Nat Unit)) (hexp : 1 = 1 ∧ li_fst (li_snd y) = li_fst y → True) :
    li_fst (li_pair 1 (li_pair 2 ())) = 1 ∧ li_fst (li_snd y) = li_fst y → True := by
  run_tac do
    let r ← liCbv (fun n => n == ``li_fst || n == ``li_snd) (← instantiateMVars (← getMainTarget))
    let exp := (← getLocalDeclFromUserName `hexp).type
    unless r == exp do throwError "r5e: expected{indentExpr exp}\ngot{indentExpr r}"
    if let some p := r.find? (·.isProj) then throwError "r5e: a `.proj` node {p} in{indentExpr r}"
  intro h; exact hexp h
/-- r5f: a projection of a bound variable stays applied — `cbv [li_fst li_snd]` on
`Q (fun y => li_fst (li_pair (li_fst y) ()))` is `Q (fun y => li_fst y)` -/
example (Q : (li_prod Nat Unit → Nat) → Prop) (hexp : Q (fun y => li_fst y) → True) :
    Q (fun y => li_fst (li_pair (li_fst y) ())) → True := by
  run_tac do
    let r ← liCbv (fun n => n == ``li_fst || n == ``li_snd) (← instantiateMVars (← getMainTarget))
    let exp := (← getLocalDeclFromUserName `hexp).type
    unless r == exp do throwError "r5f: expected{indentExpr exp}\ngot{indentExpr r}"
  exact hexp
/-- r5g: `li_fst (li_snd (li_pair 0 y))` is `li_fst y` — the shape the `IsEx (li_fst _)` extern matches -/
example (y : li_prod Nat Unit) (hexp : IsEx (li_fst y) → True) : IsEx (li_fst (li_snd (li_pair 0 y))) → True := by
  run_tac do
    let r ← liCbv (fun n => n == ``li_fst || n == ``li_snd) (← instantiateMVars (← getMainTarget))
    let exp := (← getLocalDeclFromUserName `hexp).type
    unless r == exp do throwError "r5g: expected{indentExpr exp}\ngot{indentExpr r}"
  exact hexp
structure np where
  f : Nat
  g : Nat
/-- r5h: an untagged structure's projection unfolds as the host unfolds it — `cbv [np.f]` on
`np.f z = np.f (np.mk 1 2)` is `z.1 = 1`, the host's `.proj` node standing for Coq's `match` -/
example (z : np) : np.f z = np.f (np.mk 1 2) → True := by
  run_tac do
    let r ← liCbv (· == ``np.f) (← instantiateMVars (← getMainTarget))
    let some (_, a, b) := r.bindingDomain!.eq? | throwError "r5h: not an implication from an equation: {r}"
    unless a.isProj do throwError "r5h: the `.proj` node expected, got {a}"
    unless b.isAppOf ``OfNat.ofNat do throwError "r5h: `1` expected, got {b}"
  intro _; trivial
end cbv

/-! Repeated subterms share work within one reduction. Metadata, changed
metavariables and different reduction options must retain their own results. -/
example : True := by
  run_tac do
    let nat := mkConst ``Nat
    let one := mkNatLit 1
    let mut input := mkApp (mkLambda `x .default nat (mkBVar 0)) one
    let mut expected := one
    for _ in [:16] do
      input := mkApp2 (mkConst ``Nat.add) input input
      expected := mkApp2 (mkConst ``Nat.add) expected expected
    let result ← liBetaIota input
    unless Expr.equal result expected do throwError "shared redex normal form changed"
    let lhs := mkMData (KVMap.empty.setName `name `left) input
    let rhs := mkMData (KVMap.empty.setName `name `right) input
    let pair ← mkAppM ``Prod.mk #[lhs, rhs]
    let marked ← liBetaIota pair (keepMData := true)
    unless Expr.equal (marked.getArg! 2) (mkMData (KVMap.empty.setName `name `left) expected) &&
        Expr.equal (marked.getArg! 3) (mkMData (KVMap.empty.setName `name `right) expected) do
      throwError "distinct metadata was merged"
  trivial

example : True := by
  run_tac do
    let nat := mkConst ``Nat
    let hole ← mkFreshExprMVar nat
    let term := mkApp (mkLambda `x .default nat (mkBVar 0)) hole
    let before ← liBetaIota term
    unless before == hole do throwError "unassigned hole was changed"
    hole.mvarId!.assign (mkNatLit 7)
    unless (← liBetaIota term) == mkNatLit 7 do throwError "stale metavariable result reused"
    let bound := mkLet `x nat (mkNatLit 3) (mkBVar 0)
    unless (← liBetaIota bound).isLet do throwError "let reduced with zeta disabled"
    unless (← liBetaIota bound (zeta := true)) == mkNatLit 3 do
      throwError "reduction options leaked between calls"
  trivial

end RefinedC.Tactics.Tests

/-! The fixpoint rule on a definition of the project being checked: a recursive specification
function declared outside the counterpart namespaces, as a side file declares one (`tutorial/t08_tree`), contracts on
a constructor and stays on a variable; `simpl never` still silences it; a dependency fixpoint outside the dictionary
rows stays as before. -/
namespace RefinedCTest.SimplProject
inductive tree where
  | leaf : tree
  | node : tree → Nat → tree → tree
def mirror : tree → tree
  | .leaf => .leaf
  | .node l k r => .node (mirror r) k (mirror l)
def frozen : tree → tree
  | .leaf => .leaf
  | .node l k r => .node (frozen r) k (frozen l)
simpl_never RefinedCTest.SimplProject.frozen
def grow (t : tree) : Nat → tree
  | 0 => t
  | n + 1 => .node (grow t n) n .leaf
end RefinedCTest.SimplProject
namespace RefinedC.Tactics.Tests
open Lean Elab Meta Tactic RefinedC.Lithium RefinedCTest.SimplProject
example (t : tree) (hexp : tree.node tree.leaf 1 (mirror t) = t → True) :
    mirror (tree.node t 1 tree.leaf) = t → True := by
  run_tac simplGoalIs "project fixpoint on a constructor"
  exact hexp
example (t : tree) (hexp : mirror t = t → True) : mirror t = t → True := by
  run_tac simplGoalIs "project fixpoint on a variable"
  exact hexp
example (t : tree) (hexp : frozen (tree.node t 1 tree.leaf) = t → True) :
    frozen (tree.node t 1 tree.leaf) = t → True := by
  run_tac simplGoalIs "project fixpoint under simpl never"
  exact hexp
/-- the recursive argument decides, not another one: a constructor in it contracts, `n + 1` (Coq's stuck `Nat.add`)
does not, whatever the other argument is -/
example (t : tree) (hexp : t = t → True) : grow t 0 = t → True := by
  run_tac simplGoalIs "project fixpoint on the literal 0"
  exact hexp
example (n : Nat) (hexp : grow tree.leaf (n + 1) = tree.leaf → True) : grow tree.leaf (n + 1) = tree.leaf → True := by
  run_tac simplGoalIs "project fixpoint on n + 1"
  exact hexp
example (hexp : List.intersperse 0 [1, 2] = [1, 0, 2] → True) : List.intersperse 0 [1, 2] = [1, 0, 2] → True := by
  run_tac simplGoalIs "a dependency fixpoint outside the rows"
  exact hexp
end RefinedC.Tactics.Tests
