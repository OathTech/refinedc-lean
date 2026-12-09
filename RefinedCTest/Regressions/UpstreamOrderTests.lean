import RefinedC.Typing
import RefinedC.Search
import RefinedC.Tactics

set_option RefinedC.Search.trace true   -- the trace recorded for the test (off by default; this test reads it)

/-! # The upstream order on the typing's registrations through the engine: the three
`OwnConstraint` goals the mixed-pair refusal stopped (`constrained.v`'s `Program Instance`s unpositioned beside the
positioned `persistent_own_constraint_inst`), found; and the pair the hint-db
print orders the other way round than the port's import index did — `frac_ptr_optional_agree` (own.v:617) before
`optionable_agree_id` (optional.v:40) on `OptionableAgree (&frac{β} ty) (&frac{β} ty)`: Coq tries the more recent
first, and so does the engine keyed by upstream's load order. The Lithium
and Caesium registrations are positioned too: the `Subsume` pair `subsume_id_inst` (lithium/instances.v, loaded after
`typing/fixpoint.v`) and `subsume_optionalO_ty_val_inst` (typing/optional.v), which unify with one goal — the print
tries the Lithium one first, and so does the engine. Tests, never proofs. -/

namespace RefinedCTest.Regressions.Tests.UpstreamOrder
open Lean Elab Meta Tactic RefinedC.Lithium RefinedC.Iris RefinedC.Typing Iris RefinedC.Caesium

section
variable {GF : BundledGFunctors} [TypeG GF] (l : loc) (ty : RefinedType GF) (P : IProp GF) (β : OwnState)

-- Each `OwnConstraint` goal found (the positions of `constrained.v`'s three instances, `Program Instance`s included).
include l ty P in
example : True := by
  run_tac withMainContext do
    for stx in [← `(OwnConstraint (GF := $(mkIdent `GF)) (tyown_constraint $(mkIdent `l) $(mkIdent `ty))),
                ← `(OwnConstraint (GF := $(mkIdent `GF)) (nonshr_constraint $(mkIdent `P))),
                ← `(OwnConstraint (GF := $(mkIdent `GF)) (persistent_own_constraint $(mkIdent `P)))] do
      let goal ← Tactic.elabTerm stx none
      let some _ ← liSynthInstance goal | throwError "the search must find an instance for {goal}"
  trivial

-- The unifying pair: upstream's more recent `frac_ptr_optional_agree` (own.v) taken before `optionable_agree_id`
-- (optional.v).
include ty β in
example : True := by
  run_tac withMainContext do
    let goal ← Tactic.elabTerm (← `(OptionableAgree (GF := $(mkIdent `GF))
      (ty_of_rty (frac_ptr $(mkIdent `β) $(mkIdent `ty))) (ty_of_rty (frac_ptr $(mkIdent `β) $(mkIdent `ty))))) none
    let some e ← liSynthInstance goal | throwError "the search must find an instance for {goal}"
    let e ← instantiateMVars e
    unless e.getAppFn.isConstOf ``frac_ptr_optional_agree do
      throwError "upstream's more recent instance `frac_ptr_optional_agree` must be taken; got {e}"
  trivial

-- The cross-zone pair: on `Subsume (v ◁ᵥ b @@ optionalO ty optty) M (fun _ => v ◁ᵥ b @@ optionalO
-- ty optty)` both `subsume_id_inst` (lithium/instances.v:77, file 44 of the load order) and
-- `subsume_optionalO_ty_val_inst` (typing/optional.v:372, file 30) unify; upstream's more recent one, Lithium's, is
-- tried first — read off the trace, as `subsume_id` closes the goal without a premise either way.
section
variable (v : val) (M : LiModal GF) (b : Option Int) (ty : Int → RefinedType GF) (optty : RefinedType GF)
include v M b ty optty in
example : True := by
  run_tac withMainContext do
    let goal ← Tactic.elabTerm (← `(Subsume (GF := $(mkIdent `GF))
      (($(mkIdent `b) @@ optionalO $(mkIdent `ty) $(mkIdent `optty)).ty_own_val $(mkIdent `v)) $(mkIdent `M)
      (fun _ : Unit => ($(mkIdent `b) @@ optionalO $(mkIdent `ty) $(mkIdent `optty)).ty_own_val $(mkIdent `v)))) none
    RefinedC.Search.resetTrace
    let some _ ← liSynthInstance goal | throwError "the search must find an instance for {goal}"
    let lines ← RefinedC.Search.traceLines
    let first? := lines.find? fun l =>
      (l.splitOn "subsume_id_inst").length > 1 || (l.splitOn "subsume_optionalO_ty_val_inst").length > 1
    let some first := first? | throwError "the trace must show the Subsume candidates:\n{String.intercalate "\n" lines.toList}"
    unless (first.splitOn "subsume_id_inst").length > 1 do
      throwError "upstream's more recent `subsume_id_inst` (lithium/instances.v) must be tried before `subsume_optionalO_ty_val_inst` (typing/optional.v); the trace's first: {first}"
  trivial
end
end

/-! ## The key's regions in the differential's environment: every module placed; the
dependencies — Lean core, Batteries, Qq, iris-lean — region 0, so that `Batteries.Util.instInhabitedLibraryNote`
(`@[expose] def LibraryNote := Unit`, transparent to the hint database's unifier) is keyed `(0, …)` where the
whitelist of four prefixes keyed it `(2, …)`, more recent than every upstream hint, and ten `Inhabited Unit` searches of
five functions among the ten (`call_int_ptrs` 139; `init_int_test` 48, 104; `int_id` 73; `looping_add` 23, 219; `struct_test` 9, 21, 72, 120) took it first. -/
example : True := by
  run_tac do
    let env ← getEnv
    let reg ← RefinedC.Search.registrationOrder
    let deps : List Name := [`Init, `Std, `Lean, `Batteries, `Qq, `Iris]
    for i in [0:env.header.moduleNames.size] do
      let m := env.header.moduleNames[i]!
      let some r := reg.regions[i]! | throwError "the module {m} is unclassified in the derivations' environment"
      if deps.any (·.isPrefixOf m) then
        unless r == 0 do throwError "the dependency module {m} must be region 0; got {r}"
    let sq ← RefinedC.Search.recencyOf reg ``Batteries.Util.instInhabitedLibraryNote
    unless sq.1 == 0 do throwError "Batteries' `instInhabitedLibraryNote` must be keyed in region 0; got {sq.1}"
  trivial

end RefinedCTest.Regressions.Tests.UpstreamOrder
