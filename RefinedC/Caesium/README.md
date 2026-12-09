# RefinedC.Caesium

The C semantics that the type system is proved sound for: upstream
RefinedC's Caesium (`theories/caesium`), ported file by file. This layer has
no Iris in it and can be imported on its own.

Start at [lang.lean](lang.lean): the expressions and statements (`expr`,
`stmt`), a function (`function`), the machine state (`state`) and the step
relations (`expr_step`, `stmt_step`, `runtime_step`).

From upstream, one module per Coq file of the same name:

- `int_type.lean`, `layout.lean`, `struct.lean`: integer types, layouts and
  struct layouts.
- `loc.lean`, `byte.lean`, `val.lean`: locations, memory bytes and values,
  with the encoding of integers (`val_to_Z`, `val_of_Z`, `i2v`).
- `heap.lean`: the heap and its allocations.
- `lang.lean`: the language and its semantics.
- `notation.lean`: the notation generated code modules are written in
  (`use{ot} e`, `e1 +{ot1, ot2} e2`, `locinfo: l ; s`).
- `builtins_specs.lean`, `bitfield.lean`: the mathematical functions that the
  specifications of builtins and bitfields use.
- `config/`: the compile-time configuration, as upstream has it.
  `caesium_config` is the selected one of `default_config` and
  `no_align_config`.
- `base.lean`: the Lean counterparts of the Coq library definitions that the
  files use. [COUNTERPART-DICTIONARY.md](COUNTERPART-DICTIONARY.md) lists
  them.

[CORRESPONDENCE.md](CORRESPONDENCE.md) records the status of every upstream
item. The semantics differs from upstream's in two places, both described
there: the signed remainder, where upstream lacks a side condition that its own
source marks as a TODO (`lang.v`, at `ModOp`), and the arithmetic
right shift of a negative operand, which gives a result where upstream has
none. Both are unconditional: there is one Caesium.

Not from upstream:

- `Context.lean`: a step under an evaluation context (`CStep`), and `Stuck`,
  stated without Iris. The adequacy theorems conclude with them.
- `Exec.lean`: an executable stepper, `Exec.step` and `Exec.run`.
- `ExecSound.lean`: `Exec.step_sound`, each successful step of the stepper is
  a step of the relation. Nothing is proved about `run` or about a step that
  fails.
- `LeanSupport/`: two small modules that the layers above need below them:
  the `li_instance` attribute, and stable names for two `List.Forall₂` lemmas
  that Iris and Mathlib both declare.
