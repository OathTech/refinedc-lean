/-
RefinedC/Caesium/config/config.lean — the transcription of RefinedC `theories/caesium/config/config.v`
(upstream at 2e89846b, BSD: docs/licenses/RefinedC-BSD.txt).
Each item's status is recorded in RefinedC/Caesium/CORRESPONDENCE.md.

Policy: Coq's `Module Type config_sig` with its `Parameter`/`Axiom` is a Lean structure whose fields are the
parameter and the (proved) equation; `Module caesium_config : config_sig` is an `opaque` value of it, which reproduces the
module-type sealing: `caesium_config.enforce_alignment` does not unfold, its value is reached only through
`enforce_alignment_value` (D-9).
-/
import Lean.Elab.Command
import RefinedC.Caesium.config.selected_config
set_option autoImplicit false

namespace RefinedC.Caesium

/-- Compile time configuration for Caesium. -/
structure config_sig where
  /-- Should Caesium check that all pointers are well-aligned? -/
  enforce_alignment : Bool
  enforce_alignment_value : enforce_alignment = selected_config.enforce_alignment

/-- `Module caesium_config : config_sig` — sealed by the module-type ascription in Coq, sealed by `opaque` here: nothing
unfolds `caesium_config.enforce_alignment`; the only way to its value is `enforce_alignment_value` (as in Coq). -/
opaque caesium_config : config_sig := {
  enforce_alignment := selected_config.enforce_alignment
  enforce_alignment_value := rfl
}

/-- config.v:22: `Class CaesiumConfigEnforceAlignment`. The selected configuration checks that pointers are aligned.
Lemmas and rules that depend on alignment take it as an instance premise; the instance exists exactly when the
selected configuration sets `enforce_alignment` (the guarded declaration below), so under `no_align_config` they
cannot be used. -/
class CaesiumConfigEnforceAlignment : Prop where
  caesium_config_enforce_alignment : caesium_config.enforce_alignment = true

/- `Global Hint Extern 0 (CaesiumConfigEnforceAlignment) => (exact caesium_config.enforce_alignment_value)`: the hint
applies exactly when `exact` unifies the equation's right-hand side, `selected_config.enforce_alignment`, with `true`;
under a configuration where it is `false` the hint fails to apply and no instance exists. The instance is registered
under the same condition (a declaration guarded by that unification), so that `no_align_config` builds. This guarded
declaration is the port's one metaprogram among its items (hence `import Lean.Elab.Command` above, the package's only
elaborator import; the tactic macros `omega_loc`, `bitfield_rewrite`, `rt_simp`, `subst_conj` are proof tooling, P-9):
the faithful counterpart of the `exact`-guarded hint, at the cost of importing the elaborator into the port. -/
open Lean Elab Command in
run_cmd do
  let applies ← liftTermElabM <| Meta.isDefEq (mkConst ``selected_config.enforce_alignment) (mkConst ``Bool.true)
  if applies then
    elabCommand (← `(instance : CaesiumConfigEnforceAlignment := ⟨caesium_config.enforce_alignment_value⟩))

end RefinedC.Caesium
