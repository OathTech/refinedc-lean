# libxml2: four internal functions

Four unmodified functions from libxml2 v2.15.4 (`96498992`), each proved
against an exact functional contract with no assumed callee. They are taken
one function at a time because the frontend refuses whole `dict.c` and
`buf.c`.

They are library internals. The goal of the libxml2 work, a specification
that client code can use, is stated in the
[libxml2 case study](../../../examples/libxml2/README.md), which does not use
them. They are kept as results that could become part of such a contract.

| Source | Function | In libxml2 | Contract |
|---|---|---|---|
| `dict_hash.c` | `xmlDictCombineHash` | `dict.c:524` | returns `{dictCombineHash a b} @ int<u32>` |
| `dict_hash.c` | `xoroshiro64ss` | `dict.c:998` | returns `rngResult a`; the two-word state `[a, b]` becomes `[rngNext0 a b, rngNext1 a b]` |
| `dict_hash.c` | `xmlDictHashName` | `dict.c:453` | returns `dictHashName seed bytes maxLen.toNat` and writes `min bytes.length maxLen.toNat` through the length pointer; the input is a shared byte array, `bytes` being its prefix before the first NUL |
| `buffer_core.c` | `xmlBufShrink` | `buf.c:245` | returns `bcShrinkCount p s n`; the buffer becomes `bcBuffer (bcShrinkView p s n)`; covers the null, error, zero and too-long cases |

The definitions the contracts name are in the side files:
`dict_hash/dict_hash_extra.lean` and `buffer_core/buffer_model.lean`.
[SIDEFILES.md](SIDEFILES.md) says what each side file holds and where it
comes from.

`xmlBufShrink` requires exclusive ownership of the buffer, and nothing here
constructs one: no creation function is proved. Two examples outside this
directory use the buffer model, the provider sources and the
pointer-comparison source of [examples/project](../../../examples/project/README.md).

## Budgets

`xmlDictCombineHash` builds at Lean's default of 200,000 heartbeats. The other
three have a raised budget, scoped to the one theorem and recorded with its
measurement in `recipe.env`:

| Function | Budget | Closes at | Stops at | Time |
|---|---|---|---|---|
| `xoroshiro64ss` | 510,000 | about 410,000 | 400,000 | 20 s |
| `xmlDictHashName` | 7,700,000 | about 6,300,000 | 6,000,000 | 320 s |
| `xmlBufShrink` | 6,800,000 | about 5,500,000 | 5,300,000 | 290 s |

The heartbeat figures were measured on 2026-12-01; each budget is 27 to 28%
above the highest figure at which the proof stopped. The times are of one
proof run alone, measured on 2026-11-27 and not since (Lean 4.35.0): `xmlDictHashName` and `xmlBufShrink` take about five
minutes each.

## Check

```sh
lake build RefinedCExamples.libxml2.surface.buffer_core.generated_proof_xmlBufShrink
scripts/reports/corpus-drift.sh libxml2/surface/buffer_core.c libxml2/surface/dict_hash.c
```

The first builds one proof; the second checks that the committed
`generated_*.lean` modules are what the frontend prints from the C. After a
change to a source or to `recipe.env`, regenerate with
`scripts/reports/corpus-drift.sh --refresh libxml2/surface/<source>.c`. The four
theorems are imported by `RefinedCExamples.lean`, so `lake check` at the
repository root replays them through the kernel.

## What is not here

Other libxml2 internals were attempted earlier and removed on 2026-11-24.
They are not part of this repository:

| Removed | Reason |
|---|---|
| Six project-written client sources (`dict_client.c`, `dict_list_client.c`, `dict_list_wrapped_client.c`, `dict_empty_mixed_client.c`, `buffer_client.c`, `buffer_nested_client.c`) | Synthetic callers, not libxml2 code |
| `xmlDictCleanup`, the three allocation-scheme functions, `xmlMutexLock`, `xmlMutexUnlock` | Empty, constant or no-thread bodies: nothing to make a contract from |
| `xmlDictSetLimit` | Required the whole dictionary invariant to exchange one field, and nothing constructs a dictionary |
| `xmlBufContent`, `xmlBufferContent` | Returned an address with no permission to read through it |
| `xmlBufUse`, `xmlBufAvail`, `xmlBufMemoryError`, `xmlBufOverflowError` | Exact but trivial, with no verified caller |
| `xmlGlobalRandom` | Required the caller to own library-static globals |
| `xmlBufFree`, `xmlBufferFree` | Conditional on an assumed allocator hook |
| `xmlBufferShrink`, `xmlBufferLength`, `xmlBufferDump` | One allocation mode only, or relative to an assumed `fwrite` |
| `xmlBufCreate`, `xmlBufferCreate`, `xmlBufIsEmpty`, `xmlBufEnd` | Proofs not closed; `xmlBufEnd` also had a guard added to its body |
| `chvalid.c`, `tree_slice.c` | Translated only; `tree_slice.c` was from v2.9.14 and its specification did not elaborate |
| The parts of the buffer side files that only those functions used | Unused by the four proofs here and by the example project |

The record of the 25 functions that were attempted, and of where each
stopped, was removed with them. The limits of the search and of the tactic counterparts
that those stops exposed are recorded in
[RefinedC/Tactics/STATUS.md](../../../RefinedC/Tactics/STATUS.md) and
[RefinedC/Lithium/CORRESPONDENCE.md](../../../RefinedC/Lithium/CORRESPONDENCE.md).
The side files are ported from this project's earlier, unpublished Coq
verification of libxml2 with RefinedC (`RefinedCLibxml2`, cited at its commit
`c6abac5d`), which is not part of this repository; the ports are under the
root BSD-3-Clause licence.
