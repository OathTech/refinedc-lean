import RefinedC.Adequacy.Statement
import RefinedC.Adequacy.Resources
import RefinedC.Adequacy.Proof

/-!
# RefinedC.Adequacy: what a typing derivation says about executions

Function adequacy, this project's own theorem (upstream has whole-program adequacy only, ported as
`RefinedC.Typing.refinedc_adequacy`): from `typed_function fn spec` and a physical state that realises the
precondition at the entry of `fn`'s installed frame, no configuration reached before the activation's matching return
is stuck, and at that return the postcondition's pure consequences hold (`function_adequacy : FunctionAdequacy`).
`import RefinedC` does not import this layer: proofs of functions do not need it.

Opening the namespace brings in the statement's vocabulary (`FnSpec`, `Activation`, `Cfg`, `Prefix`,
`SafeUntilBoundary`, `realises`, `erase`, …). Two of its names also exist in the layers below, so with those open
they are ambiguous and need their namespace: `Return` (here the matching return of an activation; in
`RefinedC.Caesium` the statement) and `int_readout` (here the readout theorem for a returned integer; in
`RefinedC.Iris` the lemma it rests on). Start at `README.md`, then `Statement.lean`, which states the theorem in
full; `RefinedCTest/Adequacy/Function.lean` applies it to a generated proof.
-/
