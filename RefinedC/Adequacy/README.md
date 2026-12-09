# RefinedC.Adequacy

Adequacy relates the typing judgement `typed_function` to executions of the
Caesium step relation. Two theorems do this.

**Whole programs.** `RefinedC.Typing.refinedc_adequacy`
(`RefinedC/Typing/Adequacy.lean`) is the port of upstream RefinedC's
`typing/adequacy.v`. Start from the empty heap with a list of globals
allocated and a function table; if the globals' ownership and the table's
entries yield, for each thread's `main`, a typed function pointer and its
precondition, then no thread in any reachable configuration is stuck.

**One function.** `function_adequacy` (`Proof.lean`, stated in
`Statement.lean` as `FunctionAdequacy`) is this project's own. Take a function
with a derivation of `typed_function` under the typed pointers of a table of
callees, each callee typed the same way (`tableTyped`), and a state whose
function table holds those callees (`tableIn`). Enter the function's installed
frame, under any caller context, in a state that realises the frame's
precondition: the argument slots owned at the argument types, the local slots
uninitialised, the precondition, and every slot freeable (`realises` of
`installedArguments`). Then:

- no configuration reached before the activation's matching return is stuck
  (`SafeUntilBoundary`), and
- at every matching return, every pure fact that the postcondition entails
  under the state interpretation is true (`erase` of `callPost`).

`pending_call_adequacy` is the same from the call expression, through the step
that allocates the slots. `int_readout` and `own_readout` instantiate the
erasure: a returned value of type `n @ int<it>` decodes to `n`; a returned
`p @ &own<ty>` is the pointer `p`, and `p`'s pointee satisfies what `ty`
entails.

A configuration is stuck (`RefinedC.Caesium.Stuck`) when it is not a value and
has no step. Undefined behaviour in Caesium has no step, so "not stuck" covers
it. Allocation failure steps to itself and is not stuck. The theorems say
nothing about termination, about the caller after the return, or about the
Cerberus driver: they are statements about the Caesium model that this
repository defines.

## Files

- `Statement.lean`: the statements and their vocabulary (`FnSpec`, `FnEntry`,
  `fnptrs`, `tableTyped`, `tableIn`, `fragments`, `realises`, `erase`,
  `installedArguments`, `callArguments`, `callPost`, `callAdequate`), and the
  two readout theorems.
- `Boundary.lean`: configurations, activations, the matching return, prefixes
  of a run up to it, `SafeUntilBoundary`.
- `StoppedContext.lean`: a run under a caller context, up to the matching
  return, is a run of the frame alone.
- `Resources.lean`: the table's typed pointers from the function table by Löb
  induction (`table_closure`), the ghost state from a physical state
  (`realises_init`), the installed frame's weakest precondition
  (`installed_wp`).
- `Proof.lean`: `function_adequacy` and `pending_call_adequacy`, through
  iris-lean's `wp_strong_adequacy_gen`.

The modules import `RefinedC.Typing` and below, and none of the proof search
or the tactics.

## Instances

Both theorems are applied to generated proofs of the examples, in the tests:

- `RefinedCTest/Adequacy/Function.lean` applies `function_adequacy` and
  `int_readout` to `type_add1`, the generated theorem of the tutorial's
  `int add1(int a) { return a + 1; }`. `add1_adequate`: entered with an
  argument slot holding `n`, where `n + 1 ≤ max_int i32`, `add1` is not stuck
  before its return, and every returned value decodes to `n + 1`.
  `add1_adequate_alloc` states it from the state Caesium's `alloc_new_block`
  produces for the slot, and `add1_41` is a closed case (41 in, 42 out) whose
  initial state is constructed.
- `RefinedCTest/Adequacy/Tutorial.lean` applies `refinedc_adequacy` to the
  four generated theorems of `examples/mpool_simpl.c`, as upstream's
  `tutorial/adequacy/adequacy.v` does for its program. `mpool_adequate`: with
  the two globals allocated in the empty heap and the four functions in the
  table, no configuration reachable from `main` is stuck.
  `mpool_premises_satisfiable` shows that such an initial state exists.
  Upstream's own program (the tutorial's `t05_main.c` with its list, allocator,
  spinlock and latch) is not closed here: `talloc` and `t03_list`'s `test`
  have no proof in the examples, and adequacy needs a derivation for every
  function that can be called.
- `RefinedCTest/Adequacy/Statements.lean` writes the four statements and the
  definitions they rest on out in full, so that weakening one of them stops
  the build.

No other example is connected to an execution statement. Doing so for a
function means discharging `realises` for its precondition from a physical
state, as `int_slot_from_fragments` does for one integer slot.

## Checking

`lake build`, `lake test` and `lake check` at the repository root cover this
directory and the three test modules; `lake check` replays them through the
kernel and accepts only `propext`, `Classical.choice` and `Quot.sound`.
