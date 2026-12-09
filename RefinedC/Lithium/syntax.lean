import RefinedC.Lithium.definitions

/-!
FOLLOWED: RefinedC 2e89846b, lithium/syntax.v (BSD, docs/licenses/RefinedC-BSD.txt): the one Lean module for the one Coq file,
item by item in the file's order. `Module li` ↦ `namespace li`; `Declare Custom Entry lithium` ↦ the syntax category
`lithium`, Coq level `L` ↦ precedence `200 - L`, a `constr` argument ↦ `term` (wrapped in `iprop(…)` where upstream's
`bi_scope` applies); the notations parse only (upstream's `format` directives, the printing side, are not mirrored);
`Declare Reduction liFromSyntax_eval` ↦ the list of constants it unfolds; the `Ltac` items ↦ `MetaM` functions with
the same branches. The `li_test` module's `Abort`ed lemmas are parser tests: each is the statement, elaborated as a
`def … : Prop`, nothing proven, as upstream leaves them.
-/

namespace RefinedC.Lithium
open _root_.Iris Iris.BI Iris.ProofMode Iris.Std

universe u

namespace li
variable {GF : BundledGFunctors}

/-- syntax.v:11. -/
def exhale (P T : IProp GF) : IProp GF := iprop(P ∗ T)
/-- syntax.v:14. -/
def inhale (P T : IProp GF) : IProp GF := iprop(P -∗ T)
/-- syntax.v:17. -/
def all {A : Type} : (A → IProp GF) → IProp GF := BIBase.«forall»
/-- syntax.v:19 (universe note: `A : Type u` where upstream's `A` floats — `instances.v`'s `find_sep_list` binds a
type). -/
def exist {A : Type u} : (A → IProp GF) → IProp GF := BIBase.«exists»
/-- syntax.v:22. -/
def done : IProp GF := iprop(True)
/-- syntax.v:23. -/
def false : IProp GF := iprop(False)
/-- syntax.v:25. -/
def and : IProp GF → IProp GF → IProp GF := BIBase.and
/-- syntax.v:27: `gmap K A` is `Std.ExtTreeMap K A compare` (the dictionary), whose lawful finite-map instance in
iris-lean asks `Ord`, `TransOrd` and `LawfulEqOrd` of the key where stdpp asks `EqDecision` and `Countable`. -/
def and_map {K A : Type} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K] (m : Std.ExtTreeMap K A compare)
    (Φ : K → A → IProp GF) : IProp GF :=
  bigAndM (M := (Std.ExtTreeMap K · compare)) Φ m
/-- syntax.v:31. -/
def find_in_context : ∀ fic : FindInContextInfo GF, (fic.fic_A → IProp GF) → IProp GF :=
  RefinedC.Lithium.find_in_context
/-- syntax.v:34. -/
def case_if : Prop → IProp GF → IProp GF → IProp GF := RefinedC.Lithium.case_if
/-- syntax.v:36. -/
def case_destruct {A : Type} : A → (A → Bool → IProp GF) → IProp GF := @RefinedC.Lithium.case_destruct GF A
/-- syntax.v:39. -/
def drop_spatial : IProp GF → IProp GF := BIBase.intuitionistically
/-- syntax.v:42. -/
def tactic {A : Type} : ((A → IProp GF) → IProp GF) → (A → IProp GF) → IProp GF := @li_tactic GF A
/-- syntax.v:45. -/
def accu : (IProp GF → IProp GF) → IProp GF := RefinedC.Lithium.accu
/-- syntax.v:48. -/
def trace {A : Type} : A → IProp GF → IProp GF := @li_trace GF A
/-- syntax.v:51. -/
def modal : LiModal GF → IProp GF → IProp GF := @LiModal.li_modal GF
/-- syntax.v:54. -/
def subsume {A : Type} : IProp GF → LiModal GF → (A → IProp GF) → (A → IProp GF) → IProp GF :=
  RefinedC.Lithium.subsume
/-- syntax.v:58. -/
def ret (T : IProp GF) : IProp GF := T
/-- syntax.v:59: `@foldr A B`. -/
def iterate {A B : Type} : (B → A → A) → A → List B → A := @List.foldr B A
/-- syntax.v:62. -/
def bind0 (P : IProp GF → IProp GF) (T : IProp GF) : IProp GF := P T
/-- syntax.v:63. Universe note (identical, as `FindInContextInfo.fic_A`): the bound type carries a universe parameter,
for the one bind of a `Type 1` descriptor (`typing/locked.v`'s `type_subsume_lock_token`). -/
def bind1 {A1 : Type u} (P : (A1 → IProp GF) → IProp GF) (T : A1 → IProp GF) : IProp GF := P T
/-- syntax.v:64. -/
def bind2 {A1 A2 : Type} (P : (A1 → A2 → IProp GF) → IProp GF) (T : A1 → A2 → IProp GF) : IProp GF := P T
/-- syntax.v:65. -/
def bind3 {A1 A2 A3 : Type} (P : (A1 → A2 → A3 → IProp GF) → IProp GF) (T : A1 → A2 → A3 → IProp GF) :
    IProp GF := P T
/-- syntax.v:66. -/
def bind4 {A1 A2 A3 A4 : Type} (P : (A1 → A2 → A3 → A4 → IProp GF) → IProp GF)
    (T : A1 → A2 → A3 → A4 → IProp GF) : IProp GF := P T
/-- syntax.v:67. -/
def bind5 {A1 A2 A3 A4 A5 : Type} (P : (A1 → A2 → A3 → A4 → A5 → IProp GF) → IProp GF)
    (T : A1 → A2 → A3 → A4 → A5 → IProp GF) : IProp GF := P T
end li

/-! ## The Lithium syntax (syntax.v:70–207)

`Declare Custom Entry lithium` is the category below; `behavior := both` keeps the keyword-like leading tokens
(`inhale`, `find_in_context`, …) usable as identifiers, as upstream's quoted `'ident'` tokens are. -/

declare_syntax_cat lithium (behavior := both)

/-- syntax.v:80: `[{ e }]`; the brackets are spelled as iris-lean spells its `{{ Φ }}` (adjacent single tokens), so
no `[{`, `}]`, `{{` or `}}` token is introduced. -/
scoped syntax:max (name := lithium_syntax) "[" noWs "{" lithium "}" noWs "]" : term
/-- syntax.v:83: `{ x }` escapes to a term. -/
scoped syntax:200 "{" term "}" : lithium
/-- syntax.v:85. -/
scoped syntax:200 "inhale " term : lithium
/-- syntax.v:87. -/
scoped syntax:200 "exhale " term : lithium
/-- syntax.v:90. -/
scoped syntax:100 "∀ " Lean.explicitBinders ", " lithium:100 : lithium
/-- syntax.v:93. -/
scoped syntax:100 "∃ " Lean.explicitBinders ", " lithium:100 : lithium
/-- syntax.v:97. -/
scoped syntax:200 "done" : lithium
/-- syntax.v:98. -/
scoped syntax:200 "false" : lithium
/-- syntax.v:103. -/
scoped syntax:100 "and" ":" " | " lithium:100 " | " lithium:100 : lithium
/-- syntax.v:109. -/
scoped syntax:200 "and_map " term : lithium
/-- syntax.v:112. -/
scoped syntax:200 "find_in_context " term : lithium
/-- syntax.v:115. -/
scoped syntax:100 "if" ":" term " | " lithium:100 " | " lithium:100 : lithium
/-- syntax.v:118. -/
scoped syntax:200 "destruct " term : lithium
/-- syntax.v:121. -/
scoped syntax:200 "drop_spatial" : lithium
/-- syntax.v:123. -/
scoped syntax:200 "tactic " term : lithium
/-- syntax.v:126. -/
scoped syntax:200 "accu" : lithium
/-- syntax.v:128. -/
scoped syntax:200 "trace " term : lithium
/-- syntax.v:131. -/
scoped syntax:100 "‖" term "‖ " lithium:100 : lithium
/-- syntax.v:136: `x :‖ M ‖> y`; and its `‖-‖` form (definitions.v's `-` modality, the one token as there). -/
scoped syntax:200 term:max " :‖" term "‖> " term : lithium
scoped syntax:200 term:max " :‖-‖> " term : lithium
/-- syntax.v:139. -/
scoped syntax:200 "return " term : lithium
/-- syntax.v:142–160: `iterate: l {{ x T, P }}`, with up to three accumulators. -/
scoped syntax:200 "iterate" ":" term:max " {" noWs "{" ident ident ", " lithium:100 "}" noWs "}" : lithium
scoped syntax:200 "iterate" ":" term:max " with " term:max " {" noWs "{" ident ident ident ", " lithium:100 "}" noWs "}" : lithium
scoped syntax:200 "iterate" ":" term:max " with " term:max ", " term:max " {" noWs "{" ident ident ident ident ", " lithium:100
  "}" noWs "}" : lithium
scoped syntax:200 "iterate" ":" term:max " with " term:max ", " term:max ", " term:max " {" noWs "{" ident ident ident ident
  ident ", " lithium:100 "}" noWs "}" : lithium
/-- syntax.v:164. -/
scoped syntax:100 lithium:101 " ; " lithium:100 : lithium
/-- syntax.v:167–185: the binds. The binder is a `term:max` (a name or a parenthesised pattern); Lean-forced: Coq's
`' x` strict-pattern form cannot be spelled (a leading `'` starts a character literal), so the pattern form is the
same notation with the pattern in parentheses. -/
scoped syntax:200 term:max " ← " lithium:101 " ; " lithium:100 : lithium
scoped syntax:200 term:max ", " term:max " ← " lithium:101 " ; " lithium:100 : lithium
scoped syntax:200 term:max ", " term:max ", " term:max " ← " lithium:101 " ; " lithium:100 : lithium
scoped syntax:200 term:max ", " term:max ", " term:max ", " term:max " ← " lithium:101 " ; " lithium:100 : lithium
scoped syntax:200 term:max ", " term:max ", " term:max ", " term:max ", " term:max " ← " lithium:101 " ; " lithium:100 :
  lithium
/-- syntax.v:195: `P :- Q` is `Q ⊢ P` (Coq level 99). The `P where x1 .. xn :- Q` form (line 193) is not provided:
`where` is Lean's declaration keyword, and a trailing term parser on it would intercept `def … where`; no typing
statement uses that form (every rule is written with `:-` alone). -/
scoped syntax:99 (name := lithium_rule) term:100 " :- " lithium:100 : term
/-- syntax.v:200: `pattern: x .. y, P ; G`. -/
scoped syntax:100 "pattern" ":" Lean.explicitBinders ", " term " ; " lithium:100 : lithium

macro_rules (kind := lithium_syntax)
  | `([{ { $x:term } }]) => ``(iprop($x))
  | `([{ inhale $x }]) => ``(li.inhale iprop($x))
  | `([{ exhale $x }]) => ``(li.exhale iprop($x))
  | `([{ ∀ $xs, $P }]) => do Lean.expandExplicitBinders ``li.all xs (← ``([{ $P:lithium }]))
  | `([{ ∃ $xs, $P }]) => do Lean.expandExplicitBinders ``li.exist xs (← ``([{ $P:lithium }]))
  | `([{ done }]) => ``(li.done)
  | `([{ false }]) => ``(li.false)
  | `([{ and: | $x | $y }]) => ``(li.and [{ $x:lithium }] [{ $y:lithium }])
  | `([{ and_map $x }]) => ``(li.and_map $x)
  | `([{ find_in_context $x }]) => ``(li.find_in_context $x)
  | `([{ if: $P | $G1 | $G2 }]) => ``(li.case_if $P [{ $G1:lithium }] [{ $G2:lithium }])
  | `([{ destruct $x }]) => ``(li.case_destruct $x)
  | `([{ drop_spatial }]) => ``(li.drop_spatial)
  | `([{ tactic $x }]) => ``(li.tactic $x)
  | `([{ accu }]) => ``(li.accu)
  | `([{ trace $x }]) => ``(li.trace $x)
  | `([{ ‖ $x ‖ $P }]) => ``(li.modal $x [{ $P:lithium }])
  | `([{ $x:term :‖ $M ‖> $y }]) => ``(li.subsume iprop($x) $M $y)
  | `([{ $x:term :‖-‖> $y }]) => ``(li.subsume iprop($x) lm_id $y)
  | `([{ return $x }]) => ``(li.ret iprop($x))
  | `([{ iterate: $l {{ $x $T, $P }} }]) => ``(fun $T => li.iterate (fun $x $T => [{ $P:lithium }]) $T $l)
  | `([{ iterate: $l with $a1 {{ $x $T $x1, $P }} }]) =>
    ``(fun $T => li.iterate (fun $x $T $x1 => [{ $P:lithium }]) $T $l $a1)
  | `([{ iterate: $l with $a1, $a2 {{ $x $T $x1 $x2, $P }} }]) =>
    ``(fun $T => li.iterate (fun $x $T $x1 $x2 => [{ $P:lithium }]) $T $l $a1 $a2)
  | `([{ iterate: $l with $a1, $a2, $a3 {{ $x $T $x1 $x2 $x3, $P }} }]) =>
    ``(fun $T => li.iterate (fun $x $T $x1 $x2 $x3 => [{ $P:lithium }]) $T $l $a1 $a2 $a3)
  | `([{ $y ; $z }]) => ``(li.bind0 [{ $y:lithium }] [{ $z:lithium }])
  | `([{ $x:term ← $y ; $z }]) => ``(li.bind1 [{ $y:lithium }] (fun $x => [{ $z:lithium }]))
  | `([{ $x1:term, $x2:term ← $y ; $z }]) => ``(li.bind2 [{ $y:lithium }] (fun $x1 $x2 => [{ $z:lithium }]))
  | `([{ $x1:term, $x2:term, $x3:term ← $y ; $z }]) => ``(li.bind3 [{ $y:lithium }] (fun $x1 $x2 $x3 => [{ $z:lithium }]))
  | `([{ $x1:term, $x2:term, $x3:term, $x4:term ← $y ; $z }]) => ``(li.bind4 [{ $y:lithium }] (fun $x1 $x2 $x3 $x4 => [{ $z:lithium }]))
  | `([{ $x1:term, $x2:term, $x3:term, $x4:term, $x5:term ← $y ; $z }]) =>
    ``(li.bind5 [{ $y:lithium }] (fun $x1 $x2 $x3 $x4 $x5 => [{ $z:lithium }]))
  | `([{ pattern: $xs, $P ; $G }]) => do
    Lean.expandExplicitBinders ``li.exist xs (← ``(li.bind0 (li.exhale iprop($P)) [{ $G:lithium }]))

macro_rules (kind := lithium_rule)
  | `($P :- $Q) => ``([{ $Q:lithium }] ⊢ $P)

/-- syntax.v:204: `Declare Reduction liFromSyntax_eval := cbv [li.exhale … li.bind5]`: the constants it unfolds. -/
def liFromSyntax_eval : List Lean.Name :=
  [``li.exhale, ``li.inhale, ``li.all, ``li.exist, ``li.done, ``li.false, ``li.and, ``li.and_map,
    ``li.find_in_context, ``li.case_if, ``li.case_destruct, ``li.drop_spatial, ``li.tactic,
    ``li.accu, ``li.trace, ``li.modal, ``li.subsume, ``li.ret, ``li.iterate,
    ``li.bind0, ``li.bind1, ``li.bind2, ``li.bind3, ``li.bind4, ``li.bind5]

open Lean Elab Meta Tactic in
/-- Definition and proof tooling (not an item of the interpreter's): `eval liFromSyntax_eval in c` where the upstream
evaluates it at definition time — the term-level `[type_from_syntax x]` (syntax.v:227), by which the port states its
`[instance …]` definitions — and in the port's own lemma proofs (`liFromSyntaxProof`): δ on `liFromSyntax_eval`'s
constants, then `whnfCore` at every subterm (β, ι, ζ), an `mdata` node kept (the hypothesis annotations), the context's
let-bindings never unfolded (`zetaDelta := false`), the host's structure η off (`etaStruct := .none`: Coq's `cbv` keeps
`λ '(existT A (l2, β, ty)), …` — `fMATCH` fires on a constructor only — where `whnfCore`'s η would turn the pattern's `match`
into projections on `type_subsume_lock_token`'s statement) — the port's
evaluator, kept so that no port definition or proof depends on the extensions: the one `cbv` realisation of
the port's own, agreeing with the counterpart on every statement it evaluates (`RefinedCTest/Tactics/Syntax.lean`);
the run-time item `liFromSyntax` reads `li_cbv_ref` through
`liFromSyntaxTerm`. -/
def liFromSyntaxEval (c : Expr) : MetaM Expr :=
  withConfig (fun cfg => { cfg with zetaDelta := false, etaStruct := .none }) do
    Meta.transform (← Meta.deltaExpand (← instantiateMVars c) liFromSyntax_eval.contains) (post := fun e => do
      if e.isMData then return .done e
      let e' ← Meta.whnfCore e
      return if e' == e then .done e else .visit e')

open Lean Elab Meta Tactic in
/-- syntax.v:210: `liFromSyntaxTerm c := eval liFromSyntax_eval in c`: delta-unfold the listed constants, then beta, iota
and zeta everywhere (`whnfCore` at every subterm, revisited while it changes), as `cbv [ids]` does; on the instantiated
term (a goal under `iintro` is an assigned metavariable) and with the name annotations of iris-lean's hypotheses
(`mdata`) kept (`liUnfoldSyntax` meets both). -/
def liFromSyntaxTerm (c : Expr) : MetaM Expr :=
  -- the `cbv` counterpart (`liCbv`, `li_cbv_ref`; `cbvTactic`): the context's let-bindings never unfolded and the
  -- hypothesis annotations kept (one counterpart with `red_li_prod`)
  liCbv liFromSyntax_eval.contains c

open Lean Elab Meta Tactic in
/-- syntax.v:213: `liFromSyntax`: `change` the goal to its unfolding (a `TacticM` def with its front, the Ltac
dictionary's pattern). -/
def liFromSyntax : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let Q ← liFromSyntaxTerm (← g.getType)
    replaceMainGoal [← liChangeTarget g Q]  -- the port's checked `change`

open Lean Elab Meta Tactic in
scoped elab (name := liFromSyntax_tactic) "liFromSyntax" : tactic => withoutRecover liFromSyntax

open Lean Elab Meta Tactic in
/-- syntax.v:220: `liFromSyntaxGoal`: the goal `envs_entails Δ P` (iris-lean's proof-mode goal `Entails' Δ P`)
changed to `envs_entails Δ Q` (a def with its front). -/
def liFromSyntaxGoal : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let t ← instantiateMVars (← g.getType)
    let .app (.app (.app (.app (.const ``Iris.ProofMode.Entails' us) prop) bi) Δ) P := t.consumeMData
      | liNoMatch m!"liFromSyntaxGoal: the goal is not a proof-mode entailment"
    let Q ← liFromSyntaxTerm P
    replaceMainGoal [← liChangeTarget g (.app (.app (.app (.app (.const ``Iris.ProofMode.Entails' us) prop) bi) Δ) Q)]

open Lean Elab Meta Tactic in
scoped elab (name := liFromSyntaxGoal_tactic) "liFromSyntaxGoal" : tactic => withoutRecover liFromSyntaxGoal

open Lean Elab Meta Tactic in
/-- Proof tooling (not an item): the port's own lemma proofs — `iterate_elim*` below, `instances.lean`'s eleven, the
typing's thirty-odd — open the syntax of their statements with this tactic in place of `liFromSyntax`, a run-time item
that reads `li_cbv_ref`, so that no port proof depends on the extensions (proofs are
not mirrored, so any tactic serves): the goal changed to its `liFromSyntaxEval` — the definition-time evaluator above. -/
def liFromSyntaxProofTac : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let t ← instantiateMVars (← g.getType)
    -- on a proof-mode goal the proposition alone, as `liFromSyntaxGoal` does (the hand-certified derivations of the
    -- readout open their goals so); on any other goal the whole goal, as `liFromSyntax`
    if let .app (.app (.app (.app (.const ``Iris.ProofMode.Entails' us) prop) bi) Δ) P := t.consumeMData then
      let Q ← liFromSyntaxEval P
      replaceMainGoal [← liChangeTarget g (.app (.app (.app (.app (.const ``Iris.ProofMode.Entails' us) prop) bi) Δ) Q)]
    else
      replaceMainGoal [← liChangeTarget g (← liFromSyntaxEval t)]

open Lean Elab Meta Tactic in
scoped elab (name := liFromSyntaxProof_tactic) "liFromSyntaxProof" : tactic => withoutRecover liFromSyntaxProofTac

open Lean Elab Term Meta in
/-- syntax.v:227: `[type_from_syntax x]`: the type of `x` with the syntax unfolded. -/
scoped elab (name := type_from_syntax) "[type_from_syntax " x:term "]" : term => do
  let e ← match x with
    | `($id:ident) => do
      let n ← realizeGlobalConstNoOverloadWithInfo id
      mkConstWithLevelParams n
    | _ => elabTerm x none
  -- at definition time, the port's evaluator (`liFromSyntaxEval`): the `[instance …]` definitions are stated by it,
  -- and a port definition cannot depend on the extensions
  liFromSyntaxEval (← instantiateMVars (← inferType e))

/-- syntax.v:230. -/
def liToSyntax_UNFOLD_MARKER {A : Sort _} (x : A) : A := x

/-! ## Lemmas for working with `li.iterate` (syntax.v:324–384) -/

variable {GF : BundledGFunctors}

/-- syntax.v:325. -/
theorem iterate_elim0_mod {A : Type} (INV : Nat → IProp GF) (M : LiModal GF) (l : List A)
    (F : A → IProp GF → IProp GF) (G : IProp GF) :
    ⊢ [{ iterate: l {{ x T, return F x T }}; return G }] -∗
      INV 0 -∗
      □ (∀ i x T, ⌜l[i]? = some x⌝ -∗ INV i -∗ F x T -∗ ‖M‖ INV (i + 1) ∗ T) -∗
      ‖M‖ INV l.length ∗ G := by
  liFromSyntaxProof
  induction l generalizing INV with
  | nil =>
    iintro Hiter Hinv _
    isimp only [List.foldr_nil] at Hiter
    imodintro
    iframe
  | cons x l IH =>
    iintro Hiter Hinv #HF
    isimp only [List.foldr_cons] at Hiter
    ihave H := HF $$ %0 %x %_ %(by simp) Hinv Hiter
    imod H with ⟨Hinv, Hiter⟩
    ihave H := IH (fun i => INV (i + 1)) $$ Hiter Hinv [#]
    · imodintro
      iintro %i %x' %T %hl Hinv HF'
      iapply HF $$ %(i + 1) %x' %T %(by simpa using hl) Hinv HF'
    isimp only [List.length_cons]
    iexact H

/-- syntax.v:336. -/
theorem iterate_elim0 {A : Type} (INV : Nat → IProp GF) (l : List A) (F : A → IProp GF → IProp GF)
    (G : IProp GF) :
    ⊢ [{ iterate: l {{ x T, return F x T }}; return G }] -∗
      INV 0 -∗
      □ (∀ i x T, ⌜l[i]? = some x⌝ -∗ INV i -∗ F x T -∗ INV (i + 1) ∗ T) -∗
      INV l.length ∗ G :=
  iterate_elim0_mod INV lm_id l F G

/-- syntax.v:343. -/
theorem iterate_elim1 {A B : Type} (INV : Nat → B → IProp GF) (l : List A) (F : A → (B → IProp GF) → B → IProp GF)
    (G : B → IProp GF) (a : B) :
    ⊢ [{ x ← iterate: l with a {{ x T a, return F x T a }}; return G x }] -∗
      INV 0 a -∗
      □ (∀ i x T a, ⌜l[i]? = some x⌝ -∗ INV i a -∗ F x T a -∗ ∃ a', INV (i + 1) a' ∗ T a') -∗
      ∃ a', INV l.length a' ∗ G a' := by
  liFromSyntaxProof
  induction l generalizing INV a with
  | nil =>
    iintro Hiter Hinv _
    isimp only [List.foldr_nil] at Hiter
    iexists a
    iframe
  | cons x l IH =>
    iintro Hiter Hinv #HF
    isimp only [List.foldr_cons] at Hiter
    ihave ⟨%a', Hinv, Hiter⟩ := HF $$ %0 %x %_ %a %(by simp) Hinv Hiter
    ihave H := IH (fun i => INV (i + 1)) a' $$ Hiter Hinv [#]
    · imodintro
      iintro %i %x' %T %a'' %hl Hinv HF'
      iapply HF $$ %(i + 1) %x' %T %a'' %(by simpa using hl) Hinv HF'
    isimp only [List.length_cons]
    iexact H

/-- syntax.v:356. -/
theorem iterate_elim2 {A B C : Type} (INV : Nat → B → C → IProp GF) (l : List A)
    (F : A → (B → C → IProp GF) → B → C → IProp GF) (G : B → C → IProp GF) (a : B) (b : C) :
    ⊢ [{ x, y ← iterate: l with a, b {{ x T a b, return F x T a b }}; return G x y }] -∗
      INV 0 a b -∗
      □ (∀ i x T a b, ⌜l[i]? = some x⌝ -∗ INV i a b -∗ F x T a b -∗ ∃ a' b', INV (i + 1) a' b' ∗ T a' b') -∗
      ∃ a' b', INV l.length a' b' ∗ G a' b' := by
  liFromSyntaxProof
  induction l generalizing INV a b with
  | nil =>
    iintro Hiter Hinv _
    isimp only [List.foldr_nil] at Hiter
    iexists a, b
    iframe
  | cons x l IH =>
    iintro Hiter Hinv #HF
    isimp only [List.foldr_cons] at Hiter
    ihave ⟨%a', %b', Hinv, Hiter⟩ := HF $$ %0 %x %_ %a %b %(by simp) Hinv Hiter
    ihave H := IH (fun i => INV (i + 1)) a' b' $$ Hiter Hinv [#]
    · imodintro
      iintro %i %x' %T %a'' %b'' %hl Hinv HF'
      iapply HF $$ %(i + 1) %x' %T %a'' %b'' %(by simpa using hl) Hinv HF'
    isimp only [List.length_cons]
    iexact H

/-- syntax.v:369. -/
theorem iterate_elim3 {A B C D : Type} (INV : Nat → B → C → D → IProp GF) (l : List A)
    (F : A → (B → C → D → IProp GF) → B → C → D → IProp GF) (G : B → C → D → IProp GF) (a : B) (b : C) (c : D) :
    ⊢ [{ x, y, z ← iterate: l with a, b, c {{ x T a b c, return F x T a b c }}; return G x y z }] -∗
      INV 0 a b c -∗
      □ (∀ i x T a b c, ⌜l[i]? = some x⌝ -∗ INV i a b c -∗ F x T a b c -∗
        ∃ a' b' c', INV (i + 1) a' b' c' ∗ T a' b' c') -∗
      ∃ a' b' c', INV l.length a' b' c' ∗ G a' b' c' := by
  liFromSyntaxProof
  induction l generalizing INV a b c with
  | nil =>
    iintro Hiter Hinv _
    isimp only [List.foldr_nil] at Hiter
    iexists a, b, c
    iframe
  | cons x l IH =>
    iintro Hiter Hinv #HF
    isimp only [List.foldr_cons] at Hiter
    ihave ⟨%a', %b', %c', Hinv, Hiter⟩ := HF $$ %0 %x %_ %a %b %c %(by simp) Hinv Hiter
    ihave H := IH (fun i => INV (i + 1)) a' b' c' $$ Hiter Hinv [#]
    · imodintro
      iintro %i %x' %T %a'' %b'' %c'' %hl Hinv HF'
      iapply HF $$ %(i + 1) %x' %T %a'' %b'' %c'' %(by simpa using hl) Hinv HF'
    isimp only [List.length_cons]
    iexact H

/-! ## `Module li_test` (syntax.v:387–468): the parser tests, each the statement of an `Abort`ed lemma. -/

namespace li_test
section test
variable {GF : BundledGFunctors}
-- syntax.v:391–392: the section's parameters.
variable (check_wp : Int → (Int → IProp GF) → IProp GF) (get_tuple : (Int × Int × Int → IProp GF) → IProp GF)

/-- syntax.v:398. -/
def ex1_1 : Prop :=
  ⊢ get_tuple (fun (x1, _, _) =>
    iprop(⌜x1 = 0⌝ ∗ subsume iprop(False) lm_id (fun _ : Unit => iprop(False)) (fun _ => iprop(True))))

/-- syntax.v:409. -/
def ex1_2 : Prop :=
  ⊢ ([{ (x1, _, _) ← {get_tuple};
        exhale ⌜x1 = 0⌝;
        _ ← (False) :‖-‖> fun _ : Unit => [{ false }];
        done }] : IProp GF)

/-- syntax.v:420: the big conjunction over the map is written as the term its `[∧ map]` notation stands for (the
functor is given, as `Std.ExtTreeMap`'s applied form does not determine it). -/
def ex1_3 : Prop :=
  ⊢ iprop(∀ n1 n2, (⌜n1 + (n2.toNat : Int) > 0⌝ ∗ ⌜n2 = (1 : Int)⌝) -∗
    check_wp (n1 + 1) (fun v =>
      iprop(∃ n' : Nat, (⌜v = n'⌝ ∗ ⌜n' > 0⌝) ∗ li_trace 1 (accu (fun P =>
      find_in_context (FindDirect (fun (n, m) => iprop(⌜n = (m : Int)⌝))) (fun (n, m) => iprop(⌜n = m⌝ ∗
      get_tuple (fun (x1, _, _) => iprop(□ ⌜x1 = 0⌝ ∗ (P ∧
        □ bigAndM (M := (Std.ExtTreeMap Int · compare))
          (fun a (p : Int × Int) => iprop(⌜a = p.1⌝ ∗
            case_if (n' = 1) (case_destruct n' (fun n'' b =>
              iprop(⌜b = b⌝ ∗ ⌜n'' = 0⌝ ∗
                subsume iprop(True) lm_id (fun _ : Unit => iprop(True))
                  (fun _ => iprop(True ∗ True ∗ True ∗ True ∗ True ∗ True))))) iprop(False)))
          ((∅ : Std.ExtTreeMap Int (Int × Int) compare).insert 1 (1, 1))))))))))))

/-- syntax.v:440. -/
def iterate0 (ls : List Int) : Prop :=
  ⊢ ([{ iterate: ls {{x T,
          exhale ⌜x = 1⌝;
          return T}};
        exhale ⌜[] = ls⌝;
        done}] : IProp GF)

/-- syntax.v:447. -/
def iterate1 (ls : List Int) : Prop :=
  ⊢ ([{ a ← iterate: ls with [] {{x T a,
          exhale ⌜a = []⌝;
          exhale ⌜a = []⌝;
          exhale ⌜a = []⌝;
          return T (a ++ [x])}};
        exhale ⌜a = ls⌝;
        done}] : IProp GF)

/-- syntax.v:457. -/
def iterate2 (ls : List Int) : Prop :=
  ⊢ ([{ a, _b ← iterate: ls with [], [] {{x T a b,
          exhale ⌜a = b⌝;
          exhale ⌜a = []⌝;
          exhale ⌜a = []⌝;
          return T (a ++ [x]) (b ++ [x])}};
        exhale ⌜a = ls⌝;
        done}] : IProp GF)

/-- syntax.v:467. -/
def iterate3 (ls : List Int) : Prop :=
  ⊢ ([{ a, b, _c ← iterate: ls with [], [], [] {{x T a b c,
          exhale ⌜a = b⌝;
          exhale ⌜a = c⌝;
          exhale ⌜a = []⌝;
          return T (a ++ [x]) (b ++ [x]) (c ++ [x])}};
        exhale ⌜a = ls⌝;
        exhale ⌜a = b⌝;
        done}] : IProp GF)

end test
end li_test

/-! ## The Ltac items of the file -/

/-! The Ltac items `liToSyntax` (syntax.v:233) and `liToSyntaxGoal` (syntax.v:264) live in `interpreter.lean`, beside their
callers `liShow` and `liInst`: they call `liToSyntax_hook` (`hooks.lean`, above this module in the import order); the
`change pat with repl` counterpart they use is `proof_state.lean`'s `liChangePatternTerm`. -/

end RefinedC.Lithium
