/-
RefinedC/Caesium/config/no_align_config.lean — the transcription of RefinedC `theories/caesium/config/no_align_config.v`
(upstream at 2e89846b, BSD: docs/licenses/RefinedC-BSD.txt).
Each item's status is recorded in RefinedC/Caesium/CORRESPONDENCE.md.
-/
set_option autoImplicit false

/-! Configuration for Caesium that disables alignment checking. -/
namespace RefinedC.Caesium.no_align_config

/-- See config.v for explanation of the different configurations. -/
def enforce_alignment : Bool := false

end RefinedC.Caesium.no_align_config
