import RefinedC.Typing.TypeRelations
import RefinedC.Lithium.solvers

/-!
FOLLOWED: RefinedC 2e89846b, typing/type.v:635–693 (BSD, docs/licenses/RefinedC-BSD.txt): the file's Ltac after `TypeMono` —
`simpl_type`, `unfold_type_equiv`, `f_equiv'`, `solve_type_proper` — a module of its own, since the tactics compose the
Lithium package's counterparts (`RefinedC/Lithium/solvers.lean`: stdpp's `solve_proper` family, lithium's
`fast_reflexivity`, Iris's `f_contractive`), which the relations' module does not import
(`solve_type_proper` is a generated-interface obligation — the frontend's `Global Instance
id_rec_le : TypeMono id_rec. Proof. solve_type_proper. Qed.` on 34 of the oracle's specs, printed `instance id_rec_le :
TypeMono (GF := GF) id_rec := by solve_type_proper`).
-/

namespace RefinedC.Typing
open Lean Elab Meta Tactic RefinedC.Lithium RefinedC.Iris RefinedC.Caesium

/-- type.v:635: `simpl_type := simpl; repeat match goal with | |- context C [ty_own {| ty_own := ?f |}] => let G :=
context C [f] in change G | |- context C [ty_own_val {| ty_own_val := ?f |}] => … | |- context C [ty_own (?x @ {| rty
:= ?f |})] => let G := context C [let '({| ty_own := y |}) := (f x) in y] in change G | |- context C [ty_own_val (?x @
{| rty := ?f |})] => … end; simpl` — `ty_own`/`ty_own_val` being `simpl never`, the projections of a literal are
replaced by their field by `change`; the projection of a refinement `x @ {| rty := f |}` by upstream's `let '{| ty_own
:= y |} := f x in y`, a `match` the next `simpl` reduces once `f x` is a literal — here by the projection of `f x`
(β-reduced), which the first arm then reduces when it is a literal: the same end on a literal, a projection instead of a
`match` otherwise (recorded on the row; the behaviour of what follows — `fast_reflexivity`'s syntactic comparison —
is the same on both sides, transformed alike). -/
def simpl_type : TacticM Unit := focus do
  liSimplTac
  liRepeat <| withMainContext do
    let t ← instantiateMVars (← getMainTarget)
    -- a literal `{| ty_own := _; … |}`: the constructor at its two parameters and every field
    let litArity := (getStructureFields (← getEnv) ``RefinedType).size + 2
    let lit (e : Expr) : Option Expr := let e := e.consumeMData; if e.isAppOfArity ``RefinedType.mk litArity then some e else none
    let refined (e : Expr) : Option (Expr × Expr) :=
      let e := e.consumeMData
      if e.isAppOfArity ``with_refinement 5 && (e.getArg! 3).consumeMData.isAppOfArity ``RType.mk 4 then
        some ((e.getArg! 3).consumeMData.getArg! 3, e.getArg! 4)
      else none
    let change (p : Expr → Bool) (r : Expr → Expr) : TacticM Unit := do
      let some (t', _) := liReplaceFirst t p r | liNoMatch m!"simpl_type: No matching clauses for match."
      replaceMainGoal [← liChangeTarget (← getMainGoal) t']
    let projOfLit (proj : Name) (i : Nat) : TacticM Unit :=
      change (fun e => e.isAppOfArity proj 3 && (lit (e.getArg! 2)).isSome) (fun e => (lit (e.getArg! 2)).get!.getArg! i)
    let projOfRefined (proj : Name) : TacticM Unit :=
      change (fun e => e.isAppOfArity proj 3 && (refined (e.getArg! 2)).isSome) fun e =>
        let (f, x) := (refined (e.getArg! 2)).get!
        mkAppN e.getAppFn #[e.getArg! 0, e.getArg! 1, (mkApp f x).headBeta]
    liMatch #[projOfLit ``RefinedType.ty_own 3, projOfLit ``RefinedType.ty_own_val 4,
      projOfRefined ``RefinedType.ty_own, projOfRefined ``RefinedType.ty_own_val] "simpl_type"
  liAllGoals liSimplTac

scoped elab (name := simpl_type_tactic) "simpl_type" : tactic => withoutRecover simpl_type

/-- The first `match x with …` in `e` (a matcher application) whose scrutinee is a variable: Coq's `context [let '_ :=
?x in _]` with `destruct x` wanting a variable. -/
private def liMatchOnVar? (e : Expr) : MetaM (Option Expr) := do
  let env ← getEnv
  let found := e.find? fun o =>
    (o.getAppFn.constName?.bind (Meta.Match.Extension.getMatcherInfo? env)).any fun info =>
      o.getAppNumArgs ≥ info.numParams + 1 + info.numDiscrs && (o.getArg! (info.numParams + 1)).consumeMData.isFVar
  return found.map fun o =>
    let info := (Meta.Match.Extension.getMatcherInfo? env o.getAppFn.constName!).get!
    (o.getArg! (info.numParams + 1)).consumeMData

/-- type.v:648: `unfold_type_equiv` (a `lazymatch goal`, in order): `Forall2 _ (_ <$> _) (_ <$> _)` by `apply
list_fmap_Forall2_proper`; `(?a @ ?ty1) ⊑ (?b @ ?ty2)` (and `≡`) `change`d to `rty ty1 a ⊑ rty ty2 b` and `simpl`;
`ty_of_rty _ ⊑ ty_of_rty _` by `simple refine (ty_of_rty_le _ _ _ _) => ? /=` (`≡`: `ty_of_rty_proper`); two literals
`{| ty_own := _ |} ⊑ {| ty_own := _ |}` (and `≡`) by `constructor => *; simpl_type`; a goal containing `let '_ := ?x
in _` by `destruct x`; any other goal the `lazymatch`'s failure. `⊑` is the typing's `TypeLe`, `≡` its `TypeEquiv`
(the dictionary's reading of the two relations on `type`). -/
def unfold_type_equiv : TacticM Unit := focus <| withMainContext do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData
  let isMap (e : Expr) := e.consumeMData.isAppOfArity ``List.map 4
  let refined? (e : Expr) : Option (Expr × Expr) :=
    let e := e.consumeMData
    if e.isAppOfArity ``with_refinement 5 then some (e.getArg! 3, e.getArg! 4) else none
  let litArity := (getStructureFields (← getEnv) ``RefinedType).size + 2
  let isLit (e : Expr) := e.consumeMData.isAppOfArity ``RefinedType.mk litArity
  let rel? : Option (Bool × Expr × Expr) :=
    if t.isAppOfArity ``TypeLe 4 then some (true, t.getArg! 2, t.getArg! 3)
    else if t.isAppOfArity ``TypeEquiv 4 then some (false, t.getArg! 2, t.getArg! 3) else none
  let destructLet : TacticM Unit := do
    let some x ← liMatchOnVar? t | liNoMatch m!"unfold_type_equiv: No matching clauses for match."
    liTacticCall `destruct do replaceMainGoal ((← liHost .cases ((← getMainGoal).cases x.fvarId!)).toList.map (·.mvarId))
  if t.isAppOfArity ``RefinedC.Caesium.Forall2 5 && isMap (t.getArg! 3) && isMap (t.getArg! 4) then
    replaceMainGoal (← liHost .apply ((← getMainGoal).apply (← mkConstWithFreshMVarLevels ``list_fmap_Forall2_proper)))
  else if let some (le, a, b) := rel? then
    if let (some (ty1, x), some (ty2, y)) := (refined? a, refined? b) then
      liChange (mkAppN t.getAppFn #[t.getArg! 0, t.getArg! 1, mkApp (← mkAppM ``RType.rty #[ty1]) x, mkApp (← mkAppM ``RType.rty #[ty2]) y])
      liAllGoals liSimplTac
    else if a.consumeMData.isAppOfArity ``ty_of_rty 4 && b.consumeMData.isAppOfArity ``ty_of_rty 4 then
      setGoals (← liSimpleRefine (← mkConstWithFreshMVarLevels (if le then ``ty_of_rty_le else ``ty_of_rty_proper)))
      liAllGoals do discard <| liIntroFresh `x; liSimplTac
    else if isLit a && isLit b then
      liConstructor
      liAllGoals do liIntros; simpl_type
    else destructLet
  else destructLet

scoped elab (name := unfold_type_equiv_tactic) "unfold_type_equiv" : tactic => withoutRecover unfold_type_equiv

/-- The port's `pointwise_relation _ R f g`: `∀ x, R (f x) (g x)` (one or two binders), the dictionary's reading. -/
private def liPointwiseShape : Expr → Nat → Bool
  | .forallE _ _ body _, depth => depth < 2 && liPointwiseShape body (depth + 1)
  | e, depth => depth ≥ 1 && e.getAppNumArgs ≥ 2 && (e.appFn!.appArg!).consumeMData.isApp && e.appArg!.consumeMData.isApp

/-! ## Upstream's `Proper` instances on the bi connectives

`Print HintDb typeclass_instances` over the compiled theories (its `For Proper`
group) registers, for every bi connective, iris's monotonicity, congruence and non-expansiveness instances —
`sep_mono'`, `sep_flip_mono'`, `sep_proper`, `sep_ne`, and the same four for `bi_and`, `bi_or`, `bi_impl`, `bi_wand`;
`exist_mono'`/`forall_mono'` with pointwise premises and their `_flip_mono'`/`_proper`/`_ne`; `pure_mono'`
(`impl ==> ⊢`), `pure_flip_mono`, `pure_proper` (`iff ==> ≡`), `pure_ne`; `persistently_`, `affinely_`,
`intuitionistically_`, `absorbingly_`, `later_`, `except_0_`'s `mono'`/`flip_mono'`/`proper`/`ne`; `bupd_mono'`,
`bupd_flip_mono'`, `bupd_proper`, `bupd_ne`; `big_sepL_mono'`, `big_sepM_mono'` and their flips — the instances
`f_equiv'`'s `simple apply (_ : Proper (R ==> … ==> R) f)` finds on a connective. Carried here by iris-lean's lemmas of
the same statement through the counterpart dictionary's reading of `Proper` (the premises in the relation's order, the
conclusion `R (f …) (f …)`): a `flip` instance is the same lemma read on the goal the other way (the host's `apply`
unifies the conclusion with the goal as it stands, so the variance Coq's setoid machinery tracks is not a separate
item), a `_ne` instance (`dist n`) is carried where iris-lean states the lemma (`exists_ne`, `forall_ne`,
`affinely_ne`, `absorbingly_ne`, `intuitionistically_ne`, `except0_ne`) and otherwise not — `sep_ne`, `and_ne`,
`or_ne`, `impl_ne`, `wand_ne`, `pure_ne`, `later_ne`, `persistently_ne`, `bupd_ne`, `bupd_proper` are not carried
(upstream's `f_contractive`/`solve_proper` on `dist` goals is `f_contractive`'s route, not reached by the typing's
`solve_type_proper` goals, which relate by `⊢`, `⊣⊢` and `⊑`): a `dist` goal on such a head reaches a carried
theorem that does not apply, upstream's ordinary failure — recorded on the `f_equiv'` row. -/
section ProperBI
open Iris.BI
attribute [li_proper Iris.BI.BIBase.sep] Iris.BI.sep_mono Iris.BI.sep_congr
attribute [li_proper Iris.BI.BIBase.and] Iris.BI.and_mono Iris.BI.and_congr
attribute [li_proper Iris.BI.BIBase.or] Iris.BI.or_mono Iris.BI.or_congr
attribute [li_proper Iris.BI.BIBase.imp] Iris.BI.imp_mono Iris.BI.imp_congr
attribute [li_proper Iris.BI.BIBase.wand] Iris.BI.wand_mono Iris.BI.wand_congr
attribute [li_proper Iris.BI.BIBase.forall] Iris.BI.forall_mono Iris.BI.forall_congr Iris.BI.forall_ne
attribute [li_proper Iris.BI.BIBase.exists] Iris.BI.exists_mono Iris.BI.exists_congr Iris.BI.exists_ne
attribute [li_proper Iris.BI.BIBase.pure] Iris.BI.pure_mono Iris.BI.pure_congr
attribute [li_proper Iris.BI.BIBase.persistently] Iris.BI.persistently_mono Iris.BI.persistently_congr
attribute [li_proper Iris.BI.BIBase.affinely] Iris.BI.affinely_mono Iris.BI.affinely_congr Iris.BI.affinely_ne
attribute [li_proper Iris.BI.BIBase.intuitionistically] Iris.BI.intuitionistically_mono Iris.BI.intuitionistically_congr Iris.BI.intuitionistically_ne
attribute [li_proper Iris.BI.BIBase.absorbingly] Iris.BI.absorbingly_mono Iris.BI.absorbingly_congr Iris.BI.absorbingly_ne
attribute [li_proper Iris.BI.BIBase.later] Iris.BI.later_mono Iris.BI.later_congr
attribute [li_proper Iris.BI.BIBase.except0] Iris.BI.except0_mono Iris.BI.except0_congr Iris.BI.except0_ne
attribute [li_proper Iris.BUpd.bupd] Iris.bupd_mono
attribute [li_proper Iris.FUpd.fupd] Iris.fupd_mono
attribute [li_proper Iris.BI.BIBase.Plainly.plainly] Iris.plainly_mono
attribute [li_proper Iris.BI.BIBase.laterN] Iris.BI.laterN_mono Iris.BI.laterN_congr
attribute [li_proper Iris.BI.bigSepL2] Iris.BI.BigSepL2.bigSepL2_mono
attribute [li_proper Iris.BI.bigSepS] Iris.BI.BigSepS.bigSepS_mono
attribute [li_proper Iris.BI.bigSepMS] Iris.BI.BigSepMS.bigSepMS_mono
attribute [li_proper Iris.BI.bigAndL] Iris.BI.BigAndL.bigAndL_mono
attribute [li_proper Iris.BI.bigOrL] Iris.BI.BigOrL.bigOrL_mono
attribute [li_proper Iris.BI.bigSepL] Iris.BI.BigSepL.bigSepL_mono
attribute [li_proper Iris.BI.bigSepM] Iris.BI.BigSepM.bigSepM_mono
end ProperBI

/-- type.v:664: `f_equiv'` ("a version of f_equiv which performs better for the kinds of goals we see in this
development"), a `match goal` whose arms are, in order: `pointwise_relation _ _ _ _ => intros ?` (a `∀` whose body
relates two applications of its variable — the dictionary's pointwise relation); `prod_relation _ _ ?p _ => is_var p;
destruct p` (no `prod_relation` counterpart: the arm is absent); `?R (match ?x with _ => _ end) (match ?x with _ => _
end) => destruct x`; `H : ?R ?x ?y |- ?R2 (match ?x …) (match ?y …) => destruct H`; `_ = _ => reflexivity`; the
eight `?R (?f _ … _) _ => simple apply (_ : Proper (R ==> … ==> R) f)` arms, the search for `f`'s monotonicity
instance — for a constant `f`, unsupported capability: upstream's instances (`struct_le`, `array_le`,
`frac_ptr_type_le`, …) are the port's pointwise theorems, not instances (the dictionary), so the search has no
counterpart, the closure condition being the setoid counterparts (a registry of the laws as `Proper` instances) or a
per-type lemma strategy; for a variable or a lambda `f` upstream's search fails ordinarily (no instance for a
local), as here; then `H : pointwise_relation _ ?R ?f ?g |- ?R (?f ?x) (?g ?x) => simple apply H` and its
two-argument form, the hypothesis applied. Two restrictions: the refusal is raised at the `Proper` arm's position and is uncatchable, so it pre-empts upstream's later arms
— where upstream's `simple apply (_ : Proper …)` fails and `match goal` falls through to the two hypothesis arms,
the port stops at the refusal (the closure condition covers this: once the search is carried, a failed search falls
through as upstream's); and the two `match`-destructing arms take a free-variable scrutinee only (`dx.isFVar`: the
counterpart's `cases` takes a hypothesis, where Coq's `destruct x` on a compound `x` generalises it first), so a compound
scrutinee matched on both sides falls through to the later arms where upstream would case on it — unobserved on the
corpus, the closure a `destruct` counterpart over a term. The `Proper` arms read the left side's head through the
dictionary's notation-abbrevs (`liNotationExpansion`): Coq's pattern `?R (?f _) _` on
`constrained ty P ⊑ constrained ty' P` sees `own_constrained (persistent_own_constraint P) ty`, the notation being
parsing, and `typeclasses eauto` finds `own_constrained_rty_le`; the port's `abbrev` is unfolded at the head before
`f` is bound, and the registered theorem's `apply` unifies with the goal as it stands (the abbrev transparent to it). -/
def f_equiv' : TacticM Unit := focus <| withMainContext do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData
  let recent := (← liHypDecls).reverse
  let env ← getEnv
  let matchOn? (e : Expr) : Option Expr :=
    let e := e.consumeMData
    (e.getAppFn.constName?.bind (Meta.Match.Extension.getMatcherInfo? env)).bind fun info =>
      if e.getAppNumArgs ≥ info.numParams + 1 + info.numDiscrs then some ((e.getArg! (info.numParams + 1)).consumeMData) else none
  let binRel? : Option (Expr × Expr) := if t.getAppNumArgs ≥ 2 then some (t.appFn!.appArg!.consumeMData, t.appArg!.consumeMData) else none
  let mut arms : Array (TacticM Unit) := #[]
  if liPointwiseShape t 0 then arms := arms.push (discard <| liIntroFresh `x)
  if let some (x, y) := binRel? then
    if let (some dx, some dy) := (matchOn? x, matchOn? y) then
      if dx == dy && dx.isFVar then
        arms := arms.push (liTacticCall `destruct do replaceMainGoal ((← liHost .cases ((← getMainGoal).cases dx.fvarId!)).toList.map (·.mvarId)))
      for d in recent do
        let ty := (← instantiateMVars d.type).consumeMData
        if ty.getAppNumArgs ≥ 2 && ty.appFn!.appArg!.consumeMData == dx && ty.appArg!.consumeMData == dy then
          arms := arms.push (liTacticCall `destruct do replaceMainGoal ((← liHost .cases ((← getMainGoal).cases d.fvarId)).toList.map (·.mvarId)))
  if t.isAppOfArity ``Eq 3 then arms := arms.push liReflexivity
  if let some (x, _) := binRel? then
    -- the left side as upstream's `match goal` reads it: a notation's expansion, never the notation — the dictionary's
    -- notation-abbrevs unfolded at the head before `?f` is bound (`liNotationExpansion`:
    -- `constrained ty P` is upstream's `own_constrained (persistent_own_constraint P) ty`, whose `Proper`
    -- instances the table carries under `own_constrained`; unexpanded, it is refused as the unregistered head `constrained`)
    let x ← liNotationExpansion x
    if x.isApp then  -- `?f _ … _` binds the head applied to the leading arguments: any application
      let f := x.getAppFn
      if let some c := f.constName? then
        -- `simple apply (_ : Proper (R ==> … ==> R) f)`: the instance upstream registers is the theorem registered
        -- for `f` (`@[li_proper f]`, base.lean's table) — the typing's own and
        -- upstream's instances on the bi connectives from the hint-db print, carried by
        -- iris-lean's lemmas (the section above); the theorems in registration order, the most recent first (Coq's
        -- resolution), each an arm — `apply`'s unification selects the one whose conclusion is the goal's relation
        -- (`_le` on `⊑`, `_proper`/`_congr` on `≡`, `_mono` on `⊢`). A constant head with no theorem carried is not
        -- upstream's ordinary failure (upstream's resolution may hold an instance the table lacks: read as a
        -- failure it lets `solve_proper_core`'s `first` take a route upstream never takes): class 2
        let thms := liProperTheorems env c
        if thms.isEmpty then
          arms := arms.push (liUnsupported m!"f_equiv': `simple apply (_ : Proper (R ==> … ==> R) {f})` — no `Proper` instance of upstream's is carried for the head `{c}` (`@[li_proper {c}]`, `base.lean`'s table): unsupported capability, not upstream's ordinary failure")
        for thm in thms.reverse do
          arms := arms.push (do replaceMainGoal (← liHost .apply ((← getMainGoal).apply (← mkConstWithFreshMVarLevels thm))))
      else arms := arms.push (liNoMatch m!"f_equiv': no `Proper` instance for {f} (a variable or a lambda: upstream's search fails)")
  for d in recent do
    let ty := (← instantiateMVars d.type).consumeMData
    if liPointwiseShape ty 0 then
      arms := arms.push (do replaceMainGoal (← liHost .apply ((← getMainGoal).apply d.toExpr)))
  liMatch arms "f_equiv'"

scoped elab (name := f_equiv'_tactic) "f_equiv'" : tactic => withoutRecover f_equiv'

/-- type.v:693: `solve_type_proper := solve_proper_core ltac:(fun _ => first [ fast_reflexivity | unfold_type_equiv |
f_contractive | f_equiv' | reflexivity ])`. -/
def solve_type_proper : TacticM Unit :=
  solve_proper_core (liFirst #[fast_reflexivity, unfold_type_equiv, f_contractive, f_equiv', liReflexivity])

scoped elab (name := solve_type_proper_tactic) "solve_type_proper" : tactic => withoutRecover solve_type_proper

end RefinedC.Typing
