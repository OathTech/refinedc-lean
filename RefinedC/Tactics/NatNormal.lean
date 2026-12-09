import RefinedC.Lithium

/-!
# The `Nat` normal-form pass

Coq's `simpl` on `nat` arithmetic, as upstream's own `Arguments` behaviours shape it (probed under the switch in the
typing's scope; `About` on each): `Nat.add` plain — the fixpoint recurses on its first argument, so `1 + n` is
`S n`, `n + 1` is stuck; `Nat.mul : simpl never` — never unfolded at the head of the term being simplified (`2 * 3`
stays), yet unfolded when a match forces it (`2 * 3 + 1` is `7`, `3 * 2 - 1` is `S (2 * 2)`); `Nat.sub : (!n !m) /` —
unfolded when both arguments evaluate to a constructor (`S n - S m` is `n - m`, `0 - n` stays, `S n - 1` is `n - 0`);
`Nat.pred` plain; `Nat.min`/`Nat.max : simpl nomatch` — unfolded unless the match would be stuck (`min (S n) (S m)` is
`S (min n m)`, `min n 0` stays); `bool_decide` on the comparisons through stdpp's `Decision` instances, unfolded by
`simpl` whenever the decider computes to a constructor — the deciders recurse (`le_lt_dec`: `nat_rec` on the left, its
zero case `left` with no match on the right, its successor case matching the right and recursing; `lt_dec n m :=
le_dec (S n) m`; `Nat.eq_dec`: `nat_rec` on the left, each case matching the right, the successor case recursing): a
closed comparison decided; `0 ≤ m`, `0 ≤ S m`, `2 ≤ S (S m)`, `0 ≤ n + m`, `1 < S (S m)`, `0 < 1 + n` decided `true`;
`S n ≤ 0`, `S (S n) ≤ 1`, `S n < 1`, `n < 0`, `S n = 0`, `0 = S m`, `S (S n) = 1` decided `false`; `S n ≤ S m`,
`S n < S m`, `S n = S m` recursing to the stuck `n ≤ m`, `n = m` and left as they came; `1 ≤ m`, `n ≤ 0`, `n = 0`,
`0 = m`, `0 < m`, `n + 1 ≤ 0` stuck at once and left (the layer is as deep as the deciders' recursion,
not one constructor). `Nat.pow` plain — the fixpoint recurses on the exponent, so `2 ^ (1 + n)` is `2 * 2 ^ n`, `2 ^ 3` is
`2 * (2 * (2 * 1))` (the products `simpl never`), `2 ^ (n + 1)` stays, `n ^ 0` is `1`, `2 ^ 3 + 1` is `9` (the forcing
`+` computes through `^` and `*`).

The host's `Nat.add` recurses on its second argument (`n + 1` is `succ n` under `whnf`, `1 + n` is stuck): the pass
rewrites a term to the shape Coq's `simpl` gives it, with `Nat.succ` as Coq's `S`, a closed value as its literal, and
the operators as found. Two layers, as in Coq: `whnfNat` is the conversion-level head reduction a match scrutinee gets
(every definition unfolded freely, `Nat.mul`'s `simpl never` not applying there), `natNormal` the
`simpl`-level rewriting at each operator's head under its `Arguments` behaviour, bottom-up. The δ of that first layer
(Coq's `whd_construct`, `tacred.ml:962–989`, with `red_behavior = empty` — every
transparent constant unfoldable at a scrutinee's or a fixpoint's recursive argument's position, the `Arguments` table set
aside) is the oracle `whdConstruct` the callers pass in: a definition under a counterpart namespace, not recursive (a structural fixpoint is the fixpoint rule's), not `@[irreducible]` (Coq's seal), applied to
its arguments and β-reduced; a primitive projection whose struct so reduces to its constructor takes the field — so
`bytes_per_addr_log + 1` is `4`, `2 ^ n_never` is `2 * (2 * (2 * 1))` whatever `n_never`'s `simpl never`, `2 ^ ly_size
(it_layout i32)` computes through the `simpl never` projection function, where Coq's `whd_construct` reduces each.
The pass's operator table also carries Coq's `leb` (plain, recursing on the first argument) and `div`/`modulo`
on two closed operands (Coq's `divmod` computing them; on a variable Coq's `simpl` leaves the partially unfolded
`fst (divmod …)`, a shape the pass does not spell). Every node the pass
inspects is read through `mdata` (the elaborator's `borrowed` annotation on the type argument of an operand under
`Nat.pred`'s `@&` binder would otherwise defeat the operator reader): an operator's head and
type argument, an operand, a literal, a `decide`'s proposition; a term the pass leaves keeps its annotations. The pass
is the counterparts' own reduction before the `simpl` counterpart's literal arithmetic, discrimination,
injection's descent and the case family; the host unifier's half is not built. `Nat` only.

The step bound:
the core runs in `NatM`, a plain counter, and spends one unit per round (`tick`: each entry of `whnfNat`, `step`,
`natNormalCore`, `decideLe`, `decideEq`) and one per level of an `S`-tower a fold walks (`foldM`: the fold's work is
not a round, and without the charge the descent's cost grows as the square of the rounds) against `stepBound`
(2^22 units). A term the pass cannot finish within it — `2 ^ 64 - 1`, which the pass descends in unary (one `S`
per round, the tower re-walked at each; Coq's `simpl` on the same `nat` term is a `Stack overflow` after 8 s, a noisy
stop by its own stack) — is raised by the pass's entries (`bounded`) as class 2 naming the term, never `.stuck`,
never a result: a resource bound met by a counterpart, with no heartbeat charged, no host counter read and no budget
unit of the pass's own. A
closed value the corpus reaches (`4096 - 1`: one round per unit, the folded literal one level) is thousands of units;
the bound is met only by a tower the pass builds against a non-literal base.
-/

namespace RefinedC.Tactics
open Lean Meta

/-- The namespaces of the port's and iris-lean's counterparts of upstream's items (the criterion of the
`simpl` counterpart's δ; the projection rule's criterion for class projections). -/
def liCounterpartNamespaces : List Name := [`RefinedC.Caesium, `RefinedC.Iris, `RefinedC.Lithium, `RefinedC.Typing, `Iris]

/-- Whether a constant is the counterpart of an upstream item: declared under a namespace of the port or of iris-lean. -/
def liIsCounterpartName (c : Name) : Bool := liCounterpartNamespaces.any (·.isPrefixOf c)

/-- The dictionary's record counterparts in the host's library (`RefinedC/Caesium/COUNTERPART-DICTIONARY.md`): Coq's `prod` with its
`fst`/`snd` ↦ core's `Prod` with `Prod.fst`/`Prod.snd`. Coq's `fst`/`snd` are definitions by a `match` on their argument —
elimination constants (`EliminationCases`) fired by rule (c) once the argument is a pair, the argument reduced to one by
`whd_construct` (rule (d)) — so `simpl` computes `fst (ti_member item_tunion_info (Entry k ty))` to `"entry"` through
`ti_member`'s `default` and the lookup (`fsm_insert` needs it); the
core classes the projection rule leaves (`OfNat`, `HAdd`, …) are Coq's definitions and constructors spelled as the host's
instances, which `simpl` leaves applied — `Prod` is a Coq record spelled as the host's structure, so its projections take
the rules a counterpart record's take. -/
def liCoreRecordCounterparts : List Name := [``Prod]

/-- Whether `structName` is the counterpart of an upstream class or record (`liIsCounterpartName`), or one of the host's
records the dictionary names for an upstream record (`liCoreRecordCounterparts`). -/
def liIsCounterpartStructure (structName : Name) : Bool :=
  liIsCounterpartName structName || liCoreRecordCounterparts.contains structName

namespace NatNormal

/-- The operators the pass knows, with the application's function part (the head and its instance arguments kept as
found) and the two operands. -/
inductive Op where
  | add | mul | sub | min | max | pow | ble | div | mod
  deriving BEq, Repr

/-- A `Nat` literal's value: `OfNat.ofNat Nat k _`, a raw literal, `Nat.zero` (metadata read through). -/
def natLit? (e : Expr) : Option Nat :=
  let e := e.consumeMData
  match e with
  | .lit (.natVal k) => some k
  | _ =>
    if e.isAppOfArity ``OfNat.ofNat 3 && (e.getArg! 0).consumeMData.isConstOf ``Nat then
      match (e.getArg! 1).consumeMData with | .lit (.natVal k) => some k | _ => none
    else if e.isConstOf ``Nat.zero then some 0 else none

/-- The literal `k` as the elaborator spells it. -/
def mkLit (k : Nat) : Expr :=
  mkApp3 (mkConst ``OfNat.ofNat [0]) (mkConst ``Nat) (mkRawNatLit k) (mkApp (mkConst ``instOfNatNat) (mkRawNatLit k))

/-- Coq's `S x`. -/
def mkSucc (x : Expr) : Expr := mkApp (mkConst ``Nat.succ) x

/-- The pass's monad: a plain step counter (the module's header), exhausted as the exception `()`. -/
abbrev NatM := StateT Nat (Except Unit)

/-- The pass's step bound: 2^22 units (rounds and fold levels; the header). -/
def stepBound : Nat := 4194304

/-- One unit spent; the exception at exhaustion. -/
@[inline] def tick (n : Nat := 1) : NatM Unit := do
  let k ← get
  if k < n then throw () else set (k - n)

/-- `S^k 0` folded to the literal `k` (Coq prints a closed value as its numeral), with the levels of the `S`-tower the
fold walked (the work `foldM` spends against the bound). -/
partial def foldN (e : Expr) : Expr × Nat :=
  let rec count (e : Expr) (k : Nat) : Option Nat × Nat :=
    let e := e.consumeMData
    if e.isAppOfArity ``Nat.succ 1 then count e.appArg! (k + 1)
    else match natLit? e with | some j => (some (k + j), k) | none => (none, k)
  if e.consumeMData.isAppOfArity ``Nat.succ 1 then
    (match count e 0 with | (some k, w) => (mkLit k, w) | (none, w) => (e, w))
  else (e, 0)

/-- `foldN`'s term alone (the pure readers). -/
def fold (e : Expr) : Expr := (foldN e).1

/-- `foldN` with the levels walked spent against the bound. -/
def foldM (e : Expr) : NatM Expr := do
  let (r, w) := foldN e
  tick w
  return r

/-- A binary `Nat` operator application: `(op, f, a, b)` with `f` the function part (`@HAdd.hAdd Nat Nat Nat inst`,
`Nat.add`, …), so that the result is rebuilt in the same spelling; the head and the type argument read through
metadata. -/
def op? (e : Expr) : Option (Op × Expr × Expr × Expr) := do
  let e := e.consumeMData
  guard (e.getAppNumArgs ≥ 2)
  let a := e.appFn!.appArg!; let b := e.appArg!; let f := e.appFn!.appFn!
  let onNat := e.getAppNumArgs == 2 || (e.getAppNumArgs ≥ 3 && (e.getArg! 0).consumeMData.isConstOf ``Nat)
  guard onNat
  match e.getAppFn.consumeMData.constName? with
  | some ``HAdd.hAdd | some ``Nat.add => pure (.add, f, a, b)
  | some ``HMul.hMul | some ``Nat.mul => pure (.mul, f, a, b)
  | some ``HSub.hSub | some ``Nat.sub => pure (.sub, f, a, b)
  | some ``Min.min | some ``Nat.min => pure (.min, f, a, b)
  | some ``Max.max | some ``Nat.max => pure (.max, f, a, b)
  | some ``HPow.hPow | some ``Nat.pow => pure (.pow, f, a, b)
  | some ``Nat.ble => pure (.ble, f, a, b)
  | some ``HDiv.hDiv | some ``Nat.div => pure (.div, f, a, b)
  | some ``HMod.hMod | some ``Nat.mod => pure (.mod, f, a, b)
  | _ => none

/-- `a * b` in the elaborator's spelling (`S p * m = m + p * m` and `a ^ S y = a * a ^ y` rebuilt with it). -/
def mkMul (a b : Expr) : Expr :=
  mkApp2 (mkAppN (mkConst ``HMul.hMul [0, 0, 0]) #[mkConst ``Nat, mkConst ``Nat, mkConst ``Nat, mkApp2 (mkConst ``instHMul [0]) (mkConst ``Nat) (mkConst ``instMulNat)]) a b

/-- `a + b` in the elaborator's spelling. -/
def mkAdd (a b : Expr) : Expr :=
  mkApp2 (mkAppN (mkConst ``HAdd.hAdd [0, 0, 0]) #[mkConst ``Nat, mkConst ``Nat, mkConst ``Nat, mkApp2 (mkConst ``instHAdd [0]) (mkConst ``Nat) (mkConst ``instAddNat)]) a b

/-- `Nat.pred a` as `some a`. -/
def pred? (e : Expr) : Option Expr :=
  let e := e.consumeMData
  if e.isAppOfArity ``Nat.pred 1 then some e.appArg! else none

/-- A term's head as a match scrutinee sees it. -/
inductive Head where
  | zero
  | succ (x : Expr)
  | stuck
  deriving Inhabited

/-- Upstream's `Global Opaque` definitions the port records as not reproduced (`caesium/bitfield.v:449`,
`RefinedC/Caesium/bitfield.lean`'s P-7; `lithium/base.v:25`, `:40`, `:638`, plain `def`s in `RefinedC/Lithium/base.lean`): Coq's
`is_evaluable_const` (`tacred.ml:57`) refuses them in `whd_construct`, so the oracle seals them (on
`match bf_nil with …` an unsealed oracle gives a half-reduced term, neither Coq's nor the input). A seal, not a
refinement. -/
def liUpstreamOpaque : List Name :=
  [`RefinedC.Caesium.bf_nil, `RefinedC.Caesium.bf_cons, `RefinedC.Caesium.bf_mask_cons, `RefinedC.Caesium.bf_slice, `RefinedC.Caesium.bf_update,
   `RefinedC.Lithium.rotate_nat_add, `RefinedC.Lithium.rotate_nat_sub, `RefinedC.Lithium.list_subequiv,
   `RefinedC.Caesium.Z.shiftl, `RefinedC.Caesium.Z.shiftr]

/-- Coq's `whd_construct` δ step (`tacred.ml:962–989`, `red_behavior = empty`: at a `match`'s scrutinee's, a
projection's major argument's or a fixpoint's recursive argument's position every transparent constant is unfoldable,
the `Arguments` table set aside), at the port's criterion: a
definition under a counterpart namespace (`liIsCounterpartName` — the dependencies' spellings of Coq's definitions are
left, as their projections are), not recursive (no smart-unfolding declaration: a structural fixpoint is the
fixpoint rule's), not a matcher, not `@[irreducible]` (Coq's `Qed` seal) and not in upstream's `Global Opaque` set
(`liUpstreamOpaque`, Coq's `Opaque` seal), applied to its arguments and β-reduced at the head; a primitive projection `s.i`
of a counterpart structure whose struct this step brings to its constructor takes the field (a parent projection left,
as the projection rule leaves it). `none` for anything else — in particular a let-bound hypothesis (Coq's
`match_eval_ref` reads a let-bound variable as evaluable: a recorded difference) and, inside the chain, the ι, ζ
and fix steps Coq's `whd_simpl_stack` runs (a recorded difference: a counterpart constant folding `ot_layout
(.IntOp i32)`, a `bif`, a pair projection, a list length or a `let` stays where Coq computes). Pure: the environment
given; terminating, a definition's body naming only earlier constants. -/
partial def whdConstruct (env : Environment) (e : Expr) : Option Expr :=
  let e := e.consumeMData
  match e with
  | .proj S i s =>
    if !liIsCounterpartStructure S then none
    else
      let subobject := (getStructureInfo? env S).any fun sinfo =>
        (sinfo.fieldNames[i]?).any fun field => (isSubobjectField? env S field).isSome
      if subobject then none
      else match env.find? S with
      | some (.inductInfo iv) =>
        let rec toCtor (s : Expr) (fuel : Nat) : Option Expr :=
          let s := s.consumeMData
          if (s.getAppFn.constName?).any (fun c => iv.ctors.contains c) then some s
          else match fuel, whdConstruct env s with
          | fuel' + 1, some s' => toCtor s' fuel'
          | _, _ => none
        match toCtor s 64 with
        | some ctorApp =>
          let args := ctorApp.getAppArgs
          if h : iv.numParams + i < args.size then some args[iv.numParams + i] else none
        | none => none
      | _ => none
  | _ =>
    match e.getAppFn.consumeMData with
    | .const c us =>
      if !liIsCounterpartName c || hasSmartUnfoldingDecl env c || (Meta.getMatcherInfoCore? env c).isSome
          || getReducibilityStatusCore env c == .irreducible || liUpstreamOpaque.contains c then none
      else match env.find? c with
      | some (.defnInfo d) => some (mkAppN (d.value.instantiateLevelParams d.levelParams us) e.getAppArgs).headBeta
      | _ => none
    | _ => none

/-- The conversion-level head reduction of a `Nat` term (Coq's `whd_construct` on a scrutinee or a recursive argument:
the fixpoints unfolded freely, `Nat.mul`'s `simpl never` not applying, and the δ step `δ` — `whdConstruct` at the
callers' environment, or none — where the term is otherwise stuck), to `0`, `S x` or stuck; one unit per round. -/
partial def whnfNat (δ : Expr → Option Expr) (e : Expr) : NatM Head := do
  tick
  let e := e.consumeMData
  let viaDelta : NatM Head := match δ e with | some e' => whnfNat δ e' | none => pure .stuck
  if let some k := natLit? e then return (if k == 0 then .zero else .succ (mkLit (k - 1)))
  else if e.isAppOfArity ``Nat.succ 1 then return .succ e.appArg!
  else if let some a := pred? e then
    match ← whnfNat δ a with | .zero => return .zero | .succ x => whnfNat δ x | .stuck => return .stuck
  else match op? e with
  | some (.add, f, a, b) =>
    match ← whnfNat δ a with | .zero => whnfNat δ b | .succ x => return .succ (mkApp2 f x b) | .stuck => return .stuck
  | some (.mul, f, a, b) =>
    -- `S p * m = m + p * m`: `Nat.add m (Nat.mul p m)` in the operator's own spelling
    match ← whnfNat δ a with | .zero => return .zero | .succ x => whnfNat δ (mkAdd b (mkApp2 f x b)) | .stuck => return .stuck
  | some (.sub, f, a, b) =>
    match ← whnfNat δ a with
    | .zero => return .zero
    | .succ x => (match ← whnfNat δ b with | .zero => return .succ x | .succ y => whnfNat δ (mkApp2 f x y) | .stuck => return .stuck)
    | .stuck => return .stuck
  | some (.min, f, a, b) =>
    match ← whnfNat δ a with
    | .zero => return .zero
    | .succ x => (match ← whnfNat δ b with | .zero => return .zero | .succ y => return .succ (mkApp2 f x y) | .stuck => return .stuck)
    | .stuck => return .stuck
  | some (.max, f, a, b) =>
    match ← whnfNat δ a with
    | .zero => whnfNat δ b
    | .succ x => (match ← whnfNat δ b with | .zero => return .succ x | .succ y => return .succ (mkApp2 f x y) | .stuck => return .stuck)
    | .stuck => return .stuck
  | some (.pow, f, a, b) =>
    -- `a ^ 0 = 1`, `a ^ S y = a * a ^ y` (the fixpoint on the exponent)
    match ← whnfNat δ b with | .zero => return .succ (mkLit 0) | .succ y => whnfNat δ (mkMul a (mkApp2 f a y)) | .stuck => return .stuck
  | some (.div, _, a, b) =>
    -- Coq's `div` through `divmod`: computed on two closed operands (`3 / 2` is `1`; `x / 0` is `0` on both sides), else stuck here
    let ca ← closed a; let cb ← closed b
    match ca, cb with
    | some x, some y => let k := x / y; return (if k == 0 then .zero else .succ (mkLit (k - 1)))
    | _, _ => return .stuck
  | some (.mod, _, a, b) =>
    -- Coq's `modulo x 0 = x` (the `match` on the divisor, no `divmod`): the operand's own head; else as `div`
    match ← closed b with
    | some 0 => whnfNat δ a
    | some y => (match ← closed a with | some x => let k := x % y; return (if k == 0 then .zero else .succ (mkLit (k - 1))) | none => return .stuck)
    | none => return .stuck
  | some (.ble, _, _, _) => return .stuck   -- a `Bool`, no `Nat` head
  | none => viaDelta
where
  /-- A closed value through this reduction. -/
  closed (x : Expr) : NatM (Option Nat) := do
    match natLit? x with
    | some k => return some k
    | none => match ← whnfNat δ x with
      | .zero => return some 0
      | .succ y => return (← closed y).map (· + 1)
      | .stuck => return none

/-- The `simpl`-level rewriting at one `Nat` operator's head (its operands already normalised), under upstream's
`Arguments` behaviour for that operator, the operands read through `whnfNat δ` (Coq's `whd_construct` at the recursive
position, the δ oracle included); `none` when nothing fires; one unit per round. -/
partial def step (δ : Expr → Option Expr) (e : Expr) : NatM (Option Expr) := do
  tick
  if let some a := pred? e then
    -- `Nat.pred`, plain: `pred 0 = 0`, `pred (S u) = u`
    match ← whnfNat δ a with | .zero => return some (mkLit 0) | .succ x => return some (← foldM (← norm x)) | .stuck => return none
  else match op? e with
  | some (.add, f, a, b) =>
    -- plain: recursion on the first argument
    match ← whnfNat δ a with | .zero => return some (← norm b) | .succ x => return some (← foldM (mkSucc (← norm (mkApp2 f x b)))) | .stuck => return none
  | some (.mul, _, _, _) => return none   -- `simpl never`
  | some (.sub, f, a, b) =>
    -- `(!n !m) /`: unfolded only when both arguments evaluate to a constructor
    let ha ← whnfNat δ a; let hb ← whnfNat δ b
    match ha, hb with
    | .zero, .zero | .zero, .succ _ => return some (mkLit 0)
    | .succ x, .zero => return some (← foldM (mkSucc (← norm x)))
    | .succ x, .succ y => return some (← norm (mkApp2 f x y))
    | _, _ => return none
  | some (.min, f, a, b) =>
    -- `simpl nomatch`: unfolded unless the match would be stuck
    match ← whnfNat δ a with
    | .zero => return some (mkLit 0)
    | .succ x => (match ← whnfNat δ b with | .zero => return some (mkLit 0) | .succ y => return some (← foldM (mkSucc (← norm (mkApp2 f x y)))) | .stuck => return none)
    | .stuck => return none
  | some (.max, f, a, b) =>
    match ← whnfNat δ a with
    | .zero => return some (← norm b)
    | .succ x => (match ← whnfNat δ b with | .zero => return some (← foldM (mkSucc (← norm x))) | .succ y => return some (← foldM (mkSucc (← norm (mkApp2 f x y)))) | .stuck => return none)
    | .stuck => return none
  | some (.pow, f, a, b) =>
    -- plain: recursion on the exponent; the product it exposes is `simpl never` (`2 ^ 3` is `2 * (2 * (2 * 1))`)
    match ← whnfNat δ b with | .zero => return some (mkLit 1) | .succ y => return some (← norm (mkMul a (mkApp2 f a y))) | .stuck => return none
  | some (.ble, f, a, b) =>
    -- Coq's `leb`, plain, recursing on the first argument: `leb 0 m = true`, `leb (S n) 0 = false`, `leb (S n) (S m) = leb n m`
    match ← whnfNat δ a with
    | .zero => return some (mkConst ``Bool.true)
    | .succ x => (match ← whnfNat δ b with | .zero => return some (mkConst ``Bool.false) | .succ y => return some (← norm (mkApp2 f x y)) | .stuck => return none)
    | .stuck => return none
  | some (.div, _, _, _) =>
    -- Coq's `div` through `divmod`: computed on two closed operands, else left
    match ← whnfNat δ e with | .zero => return some (mkLit 0) | .succ x => return some (← foldM (mkSucc x)) | .stuck => return none
  | some (.mod, _, a, b) =>
    -- Coq's `modulo x 0 = x`: the operand as it came (`bytes_per_addr_log mod 0` is `bytes_per_addr_log`)
    if (← whnfNat.closed δ b) == some 0 then return some a
    else match ← whnfNat δ e with | .zero => return some (mkLit 0) | .succ x => return some (← foldM (mkSucc x)) | .stuck => return none
  | none => return none
where
  /-- The pass on a subterm (bottom-up). -/
  norm (e : Expr) : NatM Expr := natNormalCore e
  /-- Bottom-up: the operands first, then the head's rule, the result folded. A term the pass leaves is returned as
  it came (its metadata kept); one it rewrites is rebuilt from the nodes read through the metadata. -/
  natNormalCore (e : Expr) : NatM Expr := do
    tick
    let e₀ := e.consumeMData
    if (natLit? e₀).isSome then return e
    let mut e' := e₀
    if let some a := pred? e₀ then e' := mkApp e₀.appFn! (← natNormalCore a)
    else match op? e₀ with
      | some (_, f, a, b) => e' := mkApp2 f (← natNormalCore a) (← natNormalCore b)
      | none =>
        if e₀.isAppOfArity ``Nat.succ 1 then e' := mkSucc (← natNormalCore e₀.appArg!)
    match ← step δ e' with
    | some r => return r
    | none => let r ← foldM e'; return (if r == e₀ then e else r)

/-- Coq's `le_lt_dec` (stdpp's `Decision (n ≤ m)` through `le_dec`, `le_gt_dec`): `nat_rec` on the left — the zero
case `left` with no match on the right, the successor case matching the right (`0`: `right`; `S`: the recursive
result) — on `whnfNat` of the operands; `none` where the recursion reaches a stuck operand (`simpl` leaves the term as
it came). A closed comparison is decided outright. -/
partial def decideLe (δ : Expr → Option Expr) (a b : Expr) : NatM (Option Bool) := do
  tick
  match natLit? a, natLit? b with
  | some x, some y => return some (x ≤ y)
  | _, _ =>
    match ← whnfNat δ a with
    | .zero => return some true
    | .succ x => (match ← whnfNat δ b with | .zero => return some false | .succ y => decideLe δ x y | .stuck => return none)
    | .stuck => return none

/-- Coq's `lt_dec n m := le_dec (S n) m`. -/
def decideLt (δ : Expr → Option Expr) (a b : Expr) : NatM (Option Bool) := do
  match natLit? a, natLit? b with
  | some x, some y => return some (x < y)
  | _, _ => decideLe δ (mkSucc a) b

/-- Coq's `Nat.eq_dec` (stdpp's `EqDecision nat`): `nat_rec` on the left, each case matching the right — `0`, `0`:
`left`; a constructor against the other: `right`; `S`, `S`: the recursive result. -/
partial def decideEq (δ : Expr → Option Expr) (a b : Expr) : NatM (Option Bool) := do
  tick
  match natLit? a, natLit? b with
  | some x, some y => return some (x == y)
  | _, _ =>
    match ← whnfNat δ a with
    | .zero => (match ← whnfNat δ b with | .zero => return some true | .succ _ => return some false | .stuck => return none)
    | .succ x => (match ← whnfNat δ b with | .zero => return some false | .succ y => decideEq δ x y | .stuck => return none)
    | .stuck => return none

/-- `bool_decide` on a `Nat` comparison (`decide` here), as stdpp's `Decision` instances compute under `simpl`: the
decider recursing on `whnfNat` of the operands as Coq's does (`decideLe`, `decideLt`, `decideEq`), `bool_decide`
unfolded to the constructor it computes to, the term left as it came where the recursion reaches a stuck operand. -/
def decideStep (δ : Expr → Option Expr) (e : Expr) : NatM (Option Expr) := do
  let e := e.consumeMData
  unless e.isAppOfArity ``Decidable.decide 2 do return none
  let p := (e.getArg! 0).consumeMData
  let bool (b : Bool) : Expr := mkConst (if b then ``Bool.true else ``Bool.false)
  let onNat := p.getAppNumArgs > 0 && (p.getArg! 0).consumeMData.isConstOf ``Nat
  if p.isAppOfArity ``LE.le 4 && onNat then return (← decideLe δ (p.getArg! 2) (p.getArg! 3)).map bool
  else if p.isAppOfArity ``LT.lt 4 && onNat then return (← decideLt δ (p.getArg! 2) (p.getArg! 3)).map bool
  else if p.isAppOfArity ``Eq 3 && onNat then return (← decideEq δ (p.getArg! 1) (p.getArg! 2)).map bool
  else return none

/-- The δ oracle at the current environment (`whdConstruct`). -/
def delta : MetaM (Expr → Option Expr) := do let env ← getEnv; return whdConstruct env

/-- A pass entry under the bound: `act` run with `stepBound` units; its exhaustion raised as class 2 naming the term
`t` (a resource bound met by a counterpart; the module's header) — never `.stuck`, never a result. -/
def bounded {α : Type} (t : Expr) (act : NatM α) : MetaM α := do
  match act.run stepBound with
  | .ok (a, _) => return a
  | .error () =>
    throw (Exception.error .missing (.tagged RefinedC.Lithium.liUnsupportedTag (← addMessageContext
      m!"unsupported capability: simpl: the `Nat` pass on{indentExpr t}\ndid not finish within its step bound ({stepBound} rounds and fold levels: a resource bound of the `simpl` counterpart — a unary descent through a closed term, as Coq's `simpl` overflows its stack on `(2 ^ 64 - 1)%nat`)")))

end NatNormal

/-- The pass: every `Nat` subterm of `e` rewritten to Coq's `simpl` normal form (the module's header), the comparisons'
`decide` included; the rest of the term untouched (a metadata node is left as the transform rebuilt it, its body
already visited); each node under the bound. -/
def natNormal (e : Expr) : MetaM Expr := do
  let δ ← NatNormal.delta
  Meta.transform e (post := fun t => do
    if t.isMData then return .continue
    let r ← NatNormal.bounded t do
      match ← NatNormal.decideStep δ t with
      | some r => pure r
      | none => NatNormal.step.natNormalCore δ t
    return if r == t then .continue else .done r)

end RefinedC.Tactics
