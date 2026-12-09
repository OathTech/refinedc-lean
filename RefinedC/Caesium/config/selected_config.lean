/-
RefinedC/Caesium/config/selected_config.lean — the transcription of RefinedC `theories/caesium/config/selected_config.v`
(upstream at 2e89846b, BSD: docs/licenses/RefinedC-BSD.txt).
Each item's status is recorded in RefinedC/Caesium/CORRESPONDENCE.md.
-/
set_option autoImplicit false

/-! Default configuration for Caesium.

NOTE: Do not modify selected_config.v! Instead modify the original
configuration file and then use the Makefile to set the desired
configuration.

(The port has no Makefile: this file is committed as a copy of default_config.lean under this namespace, and
docs/SETUP.md, "Caesium configuration", gives the one command that selects another configuration.) -/
namespace RefinedC.Caesium.selected_config

/-- See config.v for explanation of the different configurations. -/
def enforce_alignment : Bool := true

end RefinedC.Caesium.selected_config
