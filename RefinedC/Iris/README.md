# RefinedC.Iris

The program logic over Caesium, on iris-lean. It supplies:

- the language instance: evaluation contexts, and the agreement of the
  primitive step and of "not stuck" with the definitions in
  `RefinedC.Caesium.Context` (`Language.lean`);
- the ghost state and the heap resources, with the lemmas that allocate,
  read, write and free them (`GhostState.lean`, `HeapLifting.lean` and the
  modules beside them);
- the weakest-precondition rules for expressions and statements
  (`Lifting.lean` and the `*Lifting.lean` modules);
- the initial ghost state for a physical state, and the readouts that turn
  owned resources back into facts about the physical state (`StateInit.lean`,
  `Readout.lean`), which adequacy uses.

[CORRESPONDENCE.md](CORRESPONDENCE.md) relates each declaration to its
source in upstream RefinedC's `theories/caesium` (`ghost_state.v`,
`lifting.v` and the others).

The dependency is iris-lean, unmodified, at the revision pinned in
`../../lakefile.toml`. Iris and Mathlib both define `List.Forall₂` lemmas
under the same names; code that needs them with both libraries imported uses
the forwarding theorems in `RefinedC.Caesium.LeanSupport.Forall2`.

`lake build` at the repository root builds this layer with the rest of the
package, and `lake check` replays it through the kernel. See
[the setup guide](../../docs/SETUP.md).

To profile one module, build first, then:

```sh
lake env lean -Dprofiler=true -Dprofiler.threshold=0 RefinedC/Iris/ByteLookup.lean
```

The profiler's category totals are exclusive, not total elaboration time.
