# RefinedC.Typing

The RefinedC type system: the types, the typing judgements and the typing
rules, ported from upstream RefinedC's `theories/typing` with their proofs.
The rules cover integers, Booleans, pointers and ownership, structs, arrays,
optionals, function calls and the other types of upstream. The layer
builds on `RefinedC.Iris` for the program logic and on `RefinedC.Lithium` for
the proof language.

- [CORRESPONDENCE.md](CORRESPONDENCE.md) classifies every item of upstream's
  40 typing files (34 in `theories/typing` and 6 under `automation/`): ported as it is, adapted, or open.
  [Upstream reports](../../docs/UPSTREAM-REPORTS.md) says how to rerun the
  comparison.
- [Automation.lean](Automation.lean) holds the typing-specific tactics that
  generated proof scripts call. The search and the primitive tactics come from
  `RefinedC.Search` and `RefinedC.Tactics`, which register themselves into
  Lithium's hooks when `RefinedC` is imported.
- [Adequacy.lean](Adequacy.lean) is the port of upstream's whole-program
  adequacy theorem. Function adequacy is in
  [`../Adequacy/`](../Adequacy/README.md).

Upstream's `typing/axioms.v` assumes one axiom. Here it is a theorem, proved
by proof irrelevance, and the layer declares no axiom.

`lake build` at the repository root builds this layer with the rest of the
package, and `lake check` replays it through the kernel.
