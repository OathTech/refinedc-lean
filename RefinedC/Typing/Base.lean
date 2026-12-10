import RefinedC.Typing.TypeBase
/- FOLLOWED: RefinedC 2e89846b, typing/base.v:4–8. The proposition class and both empty-set facts retain their
statements; the hint `Hint Extern 1 (CoPsetFact ?P) => (change P; clear; eauto using coPset_disjoint_empty_r with
solve_ndisj) : typeclass_instances` is refused (below). -/
namespace RefinedC.Typing
open _root_.Iris Iris.Std
class CoPsetFact (P : Prop) : Prop where
  copset_fact : P

open Lean Elab Tactic RefinedC.Lithium in
/-- typing/base.v:8: the hint on `CoPsetFact ?P` — `change P; clear; eauto using coPset_disjoint_empty_r,
coPset_disjoint_empty_r with solve_ndisj` — is unsupported capability: its body needs Coq's `eauto`
(a counterpart this hint is not wired to, the `refined_solver@62` row) and Iris's `solve_ndisj` (the mask-disjointness solver, no counterpart
in iris-lean); no theory poses a `CoPsetFact` goal (`typing/base.v` is its only mention), so the refusal is reached by
no replay of the corpus. The closure condition: a rule posing `CoPsetFact P`, and the two counterparts. -/
@[li_hint_extern 1 (CoPsetFact _) : typeclass_instances]
def coPsetFact_hint : TacticM Unit := do
  liUnsupported m!"the `CoPsetFact` hint (typing/base.v:8): `eauto using coPset_disjoint_empty_r with solve_ndisj` has no counterpart here — on {← getMainTarget}"

/-- typing/automation/loc_eq.v:11: `Create HintDb refinedc_loc_eq_rewrite discriminated` — the rewrite set of
`prepare_loc_eq` (the port's `register_simp_attr`, as `lithium_rewrite`'s in `RefinedC/Lithium/base.lean`); registered
here rather than in `AutomationLocEq.lean`, the file's module, because the host's attribute registration is inert in
its declaring module (Lean-forced; the `initialize` rule), the entries `hint_rewrite … : refinedc_loc_eq_rewrite` being
that module's. -/
register_simp_attr refinedc_loc_eq_rewrite

theorem coPset_disjoint_empty_r (E : CoPset) : Iris.Std.Disjoint.disjoint E ∅ := LawfulSet.disjoint_empty_right
theorem coPset_disjoint_empty_l (E : CoPset) : Iris.Std.Disjoint.disjoint ∅ E := LawfulSet.disjoint_empty_left

end RefinedC.Typing
