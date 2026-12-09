import RefinedC.Lithium.definitions
import RefinedC.Lithium.simpl_classes
import RefinedC.Lithium.proof_state  -- the `[instance …]` elaborator (upstream's `Require Import proof_state`)

/-!
FOLLOWED: RefinedC 2e89846b, lithium/lvar.v (BSD, docs/licenses/RefinedC-BSD.txt): the one Lean module for the one Coq file,
item by item in the file's order: the logical-variable hint and its marker, the type synonym, the goal
simplification of `set_lvar` with its registration at upstream's cost, and the `SimplExist` lemma behind the file's
`Hint Extern 2` (tactic-backed, with its `eassumption`). The dictionary:
`string` ↦ `String`, ssreflect's `locked` ↦ the counterpart `locked` in `base.lean`; the `only printing` notation `lvar id
: v` is printing sugar (open on its row). Upstream imports `proof_state.v` for its `[instance …]` notation alone.
-/

universe u

namespace RefinedC.Lithium
open _root_.Iris Iris.BI Iris.ProofMode

variable {GF : BundledGFunctors}

/-- lvar.v:3: `Inductive LVAR_HINT {A} (name : string) (x : A) : Prop := { lvar_locked : locked True }` (a
one-constructor record in `Prop`, its field ssreflect's `locked True`). -/
inductive LVAR_HINT {A : Sort u} (name : String) (x : A) : Prop where
  | mk (lvar_locked : locked True)

/-- lvar.v:4: `Definition lvar (name : string) (A : Type) : Type := A`. -/
def lvar (_name : String) (A : Type u) : Type u := A

/-- lvar.v:6: `Definition set_lvar {Σ A} (name : string) (x : A) : iProp Σ := True`; `Typeclasses Opaque` (line 7): a
`def`. -/
def set_lvar {A : Sort u} (_name : String) (_x : A) : IProp GF := iprop(True)

/-- lvar.v:11 (upstream's plain entailment, not the `:-` form). -/
theorem simplify_goal_set_lvar (M : LiModal GF) {A : Sort u} (x : A) (name : String) (T : IProp GF) :
    iprop(⌜LVAR_HINT name x⌝ -∗ ‖M‖ T) ⊢ simplify_goal M (set_lvar name x) T := by
  unfold simplify_goal set_lvar
  iintro HT
  ihave HM := HT $$ %(LVAR_HINT.mk (unlock.symm ▸ trivial))
  iapply li_modal_mono M T _ ?_ $$ HM
  iintro HT'
  iframe HT'

/-- lvar.v:17: `[instance simplify_goal_set_lvar with 0%N]`, `Existing Instance`; cost 0. -/
@[reducible] def simplify_goal_set_lvar_inst := [instance simplify_goal_set_lvar with 0]
attribute [instance 1001 - 0, li_instance] simplify_goal_set_lvar_inst

/-- lvar.v:20: `LVAR_HINT name x → SimplExist (lvar name A) (λ P, P x)`, registered by the `Hint Extern 2 (SimplExist
(lvar ?i _) _) => (notypeclasses refine (simpl_exist_lvar _ _ _ _ _); eassumption)` of line 24, a tactic-backed instance
whose hypothesis an `eassumption` finds in the context. -/
theorem simpl_exist_lvar {A : Type u} (x : A) (name : String) :
    LVAR_HINT name x → SimplExist (GF := GF) (lvar name A) (fun P => P x) :=
  fun _ => ⟨fun _ => exists_intro x⟩

open Lean Elab Tactic in
/-- lvar.v:24: `Hint Extern 2 (SimplExist (lvar ?i _) _) => (notypeclasses refine (simpl_exist_lvar _ _ _ _ _);
eassumption)`: the lemma applied (the host's `apply`, its `x` the metavariable the hypothesis determines), the
`LVAR_HINT name x` premise found by `eassumption` — the `assumption` extension point in its unifying form,
`liEassumption`;
not single-success — several `LVAR_HINT` hypotheses are several successes. -/
@[li_hint_extern 2 (SimplExist (lvar _ _) _) : typeclass_instances]
def simpl_exist_lvar_hint : TacticM Unit := withMainContext do
  liHost .apply (evalTactic (← `(tactic| apply RefinedC.Lithium.simpl_exist_lvar)))
  liEassumption

end RefinedC.Lithium
