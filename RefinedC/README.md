# RefinedC

The library of the repository's one Lake package, `RefinedC`. A project
requires the package and its generated modules write `import RefinedC`, or
`import RefinedC.Compat` in a project with `compat = true`.

Each subdirectory is one layer, and its namespace is its module path:

| Directory | Namespace | What it holds |
| --- | --- | --- |
| `Caesium/` | `RefinedC.Caesium` | The C semantics: values, layouts, the heap, the step relation, and an executable stepper proved sound against it. `config/` holds the compile-time configuration. |
| `Iris/` | `RefinedC.Iris` | The program logic over Caesium, on iris-lean. |
| `Lithium/` | `RefinedC.Lithium` | Lithium, RefinedC's separation-logic programming language, in which the typing rules are stated and proof search runs, and its rule classes. |
| `Typing/` | `RefinedC.Typing` | The RefinedC type system and its typing rules. |
| `Search/` | `RefinedC.Search` | The proof search that Lithium calls to find rules. |
| `Tactics/` | `RefinedC.Tactics` | Lean counterparts of the Coq tactics that upstream's proof scripts call. |
| `Adequacy/` | `RefinedC.Adequacy` | Function adequacy: what a typing derivation says about executions. |
| `LeanSupport/` | `RefinedC.LeanSupport` | The extensions: proof support with no upstream counterpart. |
| `include/` | | The C headers the tool supplies (`refinedc.h` and the others). |

`Caesium`, `Lithium` and `Typing` correspond to upstream's `theories/caesium`,
`theories/lithium` and `theories/typing`. Each of `Caesium`, `Iris`, `Lithium`
and `Typing` has a `CORRESPONDENCE.md` that records, declaration by
declaration, how it relates to upstream.

The library has two roots. `import RefinedC.Compat` (`Compat.lean`) is the
port of upstream RefinedC without this port's extensions: `RefinedC.Typing`,
`RefinedC.Search` and `RefinedC.Tactics`, and with them the layers below.
`import RefinedC` (`../RefinedC.lean`) is that with the extensions under
`LeanSupport`. Neither imports `RefinedC.Adequacy`, which proofs do not need,
or the multiset library, which brings in Mathlib. A single layer can be
imported on its own, for instance `RefinedC.Caesium` for the language alone.

Importing the library changes no syntax. Notations (`!!`, `@@`, `&own`) and
generic tactic words (`done`, `eauto`) are `scoped` in the namespace of their
layer. `open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing`
brings them in, as the generated modules do.

## Extensions

These modules have no upstream counterpart. `import RefinedC` brings them in,
so they are on in a project's default mode and in a hand-written file that
imports the root. `import RefinedC.Compat` does not: a C source of a compat
project asks for one by name, with the line shown. One takes effect in every
module that imports it, directly or through another import, and a proof
elaborated with one loaded is proved with Lean support.
`RefinedCTest.Regressions.CompatExtensionsOff` and `DefaultExtensionsOn`
check the two roots.

- `//@rc::import List from RefinedC.LeanSupport (for proofs only)` registers
  `List.reverse_cons` in the `lithium_rewrite` database. With the ported
  append rules this closes the list reversals of the tutorial without
  per-function annotations. `RefinedCTest.Regressions.LeanSupportTests`
  exercises it.
- `//@rc::import GroundBounds from RefinedC.LeanSupport (for proofs only)`
  registers a preparation step at the head of the `lia` counterpart: closed
  integer powers and integer-type bounds (`max_int i32`) become numerals
  before the arithmetic solvers see them. Without it `lia` reads them as
  opaque terms. `RefinedCTest.Tactics.GroundBounds` exercises it.
- `//@rc::import PointerComparison from RefinedC.LeanSupport (for proofs only)`
  adds typing rules for `==` and `!=` on two `array_ptr` views of a common
  base with a positive-sized element layout: the result is the comparison of
  the element indices. The rule needs a liveness witness for the base and
  keeps the backing storage available to the continuation. Bounds in an
  `array_ptr` alone do not supply that witness.
- `//@rc::import BytewiseAlive from RefinedC.LeanSupport (for proofs only)`
  adds the instance `alloc_alive_bytewise`: ownership of a nonempty
  `bytewise` representation witnesses that its allocation is alive.
- `//@rc::import BoolArith from RefinedC.LeanSupport (for proofs only)`
  adds typing rules for unary `-` and `~` on an integer typed as a boolean
  (`-b` and `~b` for a `_Bool b`, whose operand the default mode promotes to
  `int`): the operand is read as `bool_to_Z b` and the `int` rules apply.
  `RefinedCTest.Regressions.BoolArithTests` exercises it.
- `//@rc::import ArithShift from RefinedC.LeanSupport (for proofs only)`
  adds the typing rule for `>>` on a possibly negative left operand, which
  asks only for the count bounds. Upstream's rule also asks for a nonnegative
  left operand, and stays registered behind it.

Not in either root, and named by a source in both modes:

- `//@rc::import Multiset from RefinedC.Lithium` brings in the multiset
  library over Mathlib's `Multiset`.

## Building and checking

From the repository root, `lake build` builds the library, its tests
(`../RefinedCTest/`) and the example proofs (`../RefinedCExamples/`).
`lake check` replays all of it through the kernel and accepts only the axioms
`propext`, `Classical.choice` and `Quot.sound`. See
[the setup guide](../docs/SETUP.md).

A project of your own requires this package by git and imports `RefinedC`
(or `RefinedC.Compat`, with `compat = true`);
[the setup guide](../docs/SETUP.md#your-own-project) shows the requirement.
