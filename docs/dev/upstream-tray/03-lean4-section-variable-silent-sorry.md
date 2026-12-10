# Lean 4: an elaboration error in a re-elaborated section variable is replaced by `sorry` with no error message

Against Lean 4.35.0 (commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, the toolchain of cerberus-caesium, an earlier development that is not published). Found
on 2026-10-31 while a helper of cerberus-caesium's link failed its axiom check: `lean` had exited 0 with the warning
`declaration uses `sorry`` on a declaration whose source contains no `sorry`, and `#print axioms` reported `sorryAx`
(recorded in a note of that development, which cannot be consulted from here).

## Input

```lean
import Lean

inductive context where
  | hole

namespace Repro
set_option autoImplicit false
variable {contexts : Nat → Option context}

structure Destination (contexts : Nat → Option context) where
  index : Nat
  context : contexts index = none

def Destination.rebuild (sameContext : contexts 0 = none) : Destination contexts :=
  ⟨0, sameContext⟩

#print Destination.rebuild
#print axioms Destination.rebuild
end Repro
```

## What Lean does

`lean Repro.lean` exits 0 and prints

```
Repro.lean:14:4: warning: declaration uses `sorry`
def Repro.Destination.rebuild.{u_1} : {contexts : Nat → Option sorry} → contexts 0 = none → Destination sorry :=
fun {contexts} sameContext => { index := 0, context := ⋯ }
'Repro.Destination.rebuild' depends on axioms: [sorryAx]
```

No error is reported. The section variable `contexts : Nat → Option context` elaborates at the `variable` command
(where `context` is the inductive); when it is re-elaborated for `Destination.rebuild`, the declaration's name opens
the namespace `Destination`, in which `context` resolves to the projection `Destination.context`, which is not a
type. That elaboration fails, and the failure is recovered as `sorry` in the variable's type — but the error message
that error recovery normally logs is absent: the only diagnostic is the `declaration uses `sorry`` warning, and the
exit status is 0, so a `lake build` is green and the declaration depends on `sorryAx`.

Two variants, each checked independently, isolate the name resolution: qualifying the section variable's type as
`Option _root_.context` gives a declaration with no axioms; keeping it unqualified and renaming the structure field
`context` to `condition` likewise.

## What it should do

Every `sorry` that error recovery inserts should come with the error that caused it (Lean's own invariant: `sorryAx`
from recovery is never silent). Here the error — presumably "type expected" or an application error on
`Destination.context` — is dropped; whether the suppression is the one that avoids re-reporting errors the
`variable` command already reported, it misfires here because the `variable` command itself elaborated without error.
The expected behaviour is an error at `def Destination.rebuild` naming the section variable whose type failed to
elaborate in the declaration's namespace, and a non-zero exit.

## Where

The re-elaboration of section variables for a declaration (`Lean.Elab.Command.runTermElabM`, the binders of
`scope.varDecls` elaborated under the declaration's namespace), and the message handling around it. No patch
offered.

## Impact on a consumer

A project whose build is the kernel check (every warning tolerated by `lake build`) can accept a declaration that
depends on `sorryAx` without an error in its log; an axiom census (`collectAxioms` over every declaration) catches it,
a grep for `sorry` in the source does not. cerberus-caesium's censuses would report it; the production helper binds its
variables explicitly (`contexts : Mark → Option _root_.context`).
