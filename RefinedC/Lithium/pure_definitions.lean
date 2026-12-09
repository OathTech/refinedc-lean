import RefinedC.Lithium.base
import RefinedC.Lithium.tactics
import Iris.ProofMode

/-!
FOLLOWED: RefinedC 2e89846b, lithium/pure_definitions.v (BSD, docs/licenses/RefinedC-BSD.txt): the one Lean module for the one
Coq file, item by item in the file's order. The dictionary: `Set` ↦ `Type`, `Inhabited`/`populate`/`inhabitant` ↦ Lean core's `Inhabited`/`⟨·⟩`/`default`;
the notations parse only (upstream's `format` directives are its printing side, not mirrored); every instance's
priority is upstream's own hint cost as `(priority := 1001 - cost)` (`definitions.lean`). The file's Ltac
(`red_li_prod`) and its `Hint Extern`s on `ContainsEx` and `IsEx` (tactic-backed instances: Lean's instance
resolution runs no tactics) are here; the `can_solve` tactic notation over `hooks.v`'s `can_solve_hook` and the
`CanSolve` extern are `solvers.lean`'s.
-/

universe u

namespace RefinedC.Lithium

/-! Coq's `typeclass_instances` database, which every `Hint` of the upstream assumes: created here, in the first module above
`base.lean` (where the registration commands are: an initializer cannot run in its declaring module), so that this
module's own hints and every module above can register to it. -/
create_hint_db typeclass_instances discriminated

/-! The hint modes of the dependencies' classes the port's instances take as premises (the engine searches them as
subgoals): stdpp `base.v:192` `Hint Mode TCExists ! ! !`; `base.v:183–184`
`Hint Mode TCForall2 ! ! ! ! -` and `! ! ! - !` (cumulative: either list the unknown); `base.v:376` `Hint Mode Decision !`
↦ `Decidable` (the dictionary's counterpart); `base.v:402` `Hint Mode Inhabited !`; `base.v:211` `Hint Mode TCEq ! - -` ↦
iris-lean's `Iris.Std.TCEq`; Iris `bi/derived_connectives.v:21` `Hint Mode Persistent - + !` over `(SI : sidx) (PROP : bi)
(P : PROP)` ↦ iris-lean's `Persistent [BI PROP] (P : PROP)` over `(PROP) [BI PROP] (P)`: `+ - !` (the step index gone,
the `BI` instance in its place, an output). Every other dependency class with an upstream mode is a premise of no instance
or hint of the port's packages and is searched by nothing (the ledger's record). Registered here, not in `base.lean`, which
declares the attribute (an `initialize` cannot run in its own module). -/
attribute [li_hint_mode ! ! !] TCExists
attribute [li_hint_mode ! ! ! ! -] TCForall2
attribute [li_hint_mode ! ! ! - !] TCForall2
attribute [li_hint_mode !] Decidable
attribute [li_hint_mode !] Inhabited
attribute [li_hint_mode ! - -] Iris.Std.TCEq
-- Upstream's TCEq reflexivity rule compares terms at database transparency.
-- This explicit dependency bridge preserves that contract for folded models;
-- ordinary imported Lean instances retain native matching.
attribute [li_instance] Iris.Std.instTCEq
attribute [li_hint_mode + - !] Iris.BI.Persistent

/-! ## `[li_prod]`: products for marking existential quantifiers (pure_definitions.v:8–51) -/

/-- pure_definitions.v:11: `Record li_prod (A B : Type) : Type := li_pair { li_fst : A; li_snd : B }`, "linear and
always terminated by unit for uniformity"; the `#[projections(primitive)]` flag (line 10) is mirrored by the tag
`li_primitive_projections` (`base.lean`): observable through `red_li_prod`'s `cbv [li_fst li_snd]`, which leaves a
projection of a variable as `li_fst y`, the form every `li_fst _` pattern matches; `Add Printing Constructor` (line 12) is a printing
setting, not mirrored; the `Arguments` lines (13–15) make the type arguments implicit, as a structure's are. -/
@[li_primitive_projections]
structure li_prod (A B : Type) : Type where
  li_pair ::
  li_fst : A
  li_snd : B

-- pure_definitions.v:11–15: `li_pair`, `li_fst` and `li_snd` are global names in upstream.
export li_prod (li_pair li_fst li_snd)

/-- pure_definitions.v:17; cost 2 (the two `Inhabited` premises). -/
@[li_instance] instance (priority := 1001 - 2) li_prod_inhabited (A B : Type) [Inhabited A] [Inhabited B] :
    Inhabited (li_prod A B) := ⟨li_pair default default⟩

/-- pure_definitions.v:20–39: the projection notations, Coq level 2 (postfix, left-associative; `stdpp_scope`), each
the one token after the term (`p.1ₗ`); the word-like `.nextₗ` follows a bare identifier only in parentheses,
`(p).nextₗ`, since Lean reads `p.nextₗ` as a dotted name. -/
scoped notation:max (name := li_fst_notation) p:max ".1ₗ" => li_fst p
/-- pure_definitions.v:21. -/
scoped notation:max (name := li_next_notation) p:max ".nextₗ" => li_snd p
/-- pure_definitions.v:22. -/
scoped notation:max (name := li_proj2_notation) p:max ".2ₗ" => li_fst (li_snd p)
/-- pure_definitions.v:24. -/
scoped notation:max (name := li_proj3_notation) p:max ".3ₗ" => li_fst (li_snd (li_snd p))
/-- pure_definitions.v:26. -/
scoped notation:max (name := li_proj4_notation) p:max ".4ₗ" => li_fst (li_snd (li_snd (li_snd p)))
/-- pure_definitions.v:28. -/
scoped notation:max (name := li_proj5_notation) p:max ".5ₗ" => li_fst (li_snd (li_snd (li_snd (li_snd p))))
/-- pure_definitions.v:30. -/
scoped notation:max (name := li_proj6_notation) p:max ".6ₗ" => li_fst (li_snd (li_snd (li_snd (li_snd (li_snd p)))))
/-- pure_definitions.v:32. -/
scoped notation:max (name := li_proj7_notation) p:max ".7ₗ" => li_fst (li_snd (li_snd (li_snd (li_snd (li_snd (li_snd p))))))
/-- pure_definitions.v:34. -/
scoped notation:max (name := li_proj8_notation) p:max ".8ₗ" => li_fst (li_snd (li_snd (li_snd (li_snd (li_snd (li_snd (li_snd p)))))))
/-- pure_definitions.v:36. -/
scoped notation:max (name := li_proj9_notation) p:max ".9ₗ" => li_fst (li_snd (li_snd (li_snd (li_snd (li_snd (li_snd (li_snd (li_snd p))))))))

/-- pure_definitions.v:40: `A *ₗ B` at Coq level 39, right-associative — one level tighter than `*` (level 40, Lean's
70), so `infixr:71` (`type_scope`). -/
scoped infixr:71 (name := li_prod_notation) " *ₗ " => li_prod

/-- pure_definitions.v:43: `( x , .. , y , z )ₗ` is `li_pair x .. (li_pair y z) ..` (two components at least;
`stdpp_scope`). -/
scoped syntax (name := li_tuple_notation) "(" term ", " term,+ ")ₗ" : term
macro_rules
  | `(($x, $y)ₗ) => ``(li_pair $x $y)
  | `(($x, $y, $zs,*)ₗ) => ``(li_pair $x ($y, $zs,*)ₗ)

/-- pure_definitions.v:46: `∃ₗ x .. y , P` is `bi_exist (A := _ *ₗ _) (λ x, .. (bi_exist (A := _ *ₗ _) (λ y, P)) ..)`,
every bound variable at a product with holes; `bi_scope`, `only parsing`: `P` is an Iris proposition (the `iprop`
rule), and the notation is reached inside `iprop(…)` as well. -/
scoped syntax (name := li_exist_notation) "∃ₗ " Lean.binderIdent+ ", " term : term
macro_rules
  | `(∃ₗ $x:binderIdent, $P) => ``(iprop(∃ ($x : _ *ₗ _), $P))
  | `(∃ₗ $x:binderIdent $xs:binderIdent*, $P) => ``(iprop(∃ ($x : _ *ₗ _), ∃ₗ $xs*, $P))
macro_rules
  | `(iprop(∃ₗ $xs:binderIdent*, $P)) => ``(∃ₗ $xs*, $P)

/-! ## `[IsEx]` and `[ContainsEx]` (pure_definitions.v:53–57) -/

/-- pure_definitions.v:54: `Class ContainsEx {A} (x : A) : Set := {}` (`Set` ↦ `Type`; `A` at any universe, as the
upstream's `{A}`). Its `Hint Extern 0 (ContainsEx ?x)` (line 56: `constructor` when `x` mentions `li_fst`) is a
tactic-backed instance (`contains_ex_hint` below). -/
class ContainsEx {A : Sort u} (x : A) : Type where

/-- pure_definitions.v:55: `Class IsEx {A} (x : A) : Set := {}`; its `Hint Extern 0 (IsEx (li_fst _))` (line 58)
likewise. -/
class IsEx {A : Sort u} (x : A) : Type where

open Lean Elab Tactic in
/-- pure_definitions.v:56: `Hint Extern 0 (ContainsEx ?x) => (lazymatch x with context [li_fst _] => constructor end)`:
`constructor` when `x` mentions `li_fst` (upstream's `context` pattern, a syntactic occurrence); single-success. -/
@[li_hint_extern 0 (ContainsEx _) : typeclass_instances, li_extern_single_success]
def contains_ex_hint : TacticM Unit := withMainContext do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData
  unless t.isAppOfArity ``ContainsEx 2 do liNoMatch m!"contains_ex_hint: the goal is not `ContainsEx _`"
  unless (t.getArg! 1).find? (·.isConstOf ``li_fst) |>.isSome do
    liNoMatch m!"contains_ex_hint: no `li_fst` in {t.getArg! 1}"
  replaceMainGoal (← (← getMainGoal).constructor)

open Lean Elab Tactic in
/-- pure_definitions.v:58: `Hint Extern 0 (IsEx (li_fst _)) => constructor`; single-success. -/
@[li_hint_extern 0 (IsEx (li_fst _)) : typeclass_instances, li_extern_single_success]
def is_ex_li_fst_hint : TacticM Unit := withMainContext do
  replaceMainGoal (← (← getMainGoal).constructor)

/-! ## `[CanSolve]` (pure_definitions.v:59–65) -/

/-- pure_definitions.v:64: `Class CanSolve (P : Prop) : Prop := can_solve_proof: P`. The `can_solve` tactic notation
(line 63, `hooks.v`'s `can_solve_hook`) and the `Hint Extern 10 (CanSolve ?P) => (change P; can_solve)` (line 65) are
the solver hook, a tactic-backed instance (`solvers.lean`'s `can_solve` front and `can_solve_hint`). -/
class CanSolve (P : Prop) : Prop where
  can_solve_proof : P

/-! ## The Ltac items of the file -/

open Lean Elab Meta Tactic in
/-- pure_definitions.v:51: `red_li_prod := cbv [li_fst li_snd]`: the two projections unfolded in the goal and every
redex reduced (`liFromSyntaxTerm`'s recipe for `cbv [ids]`, over the two constants). -/
def red_li_prod : TacticM Unit := liTacticCall `cbv do
  let g ← getMainGoal
  g.withContext do
    -- the `cbv` counterpart (`liCbv`; the annotations and the context's let-bindings kept)
    let t' ← liCbv (fun n => n == ``li_prod.li_fst || n == ``li_prod.li_snd) (← g.getType)
    replaceMainGoal [← liChangeTarget g t']

open Lean Elab Meta Tactic in
scoped elab (name := red_li_prod_tactic) "red_li_prod" : tactic => withoutRecover red_li_prod

end RefinedC.Lithium
