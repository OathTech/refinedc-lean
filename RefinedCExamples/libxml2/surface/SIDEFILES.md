# Side files

The side files here are ports of side files of an earlier Coq verification of
libxml2 with RefinedC (`RefinedCLibxml2/`), which is not part of this
repository. "Upstream" in this file is that Coq development,
including its own storage rules, not bare RefinedC.

Each file holds only what the four proofs of this directory, or the three
sources of [examples/project](../../../examples/project/README.md) that import
the buffer model, use. The rest of the upstream files is not ported here.

| Side file | What it is | Coq material under `RefinedCLibxml2/` |
|---|---|---|
| `buffer_core/buffer_storage.lean` | Byte descriptors (`byteCell`, `byteCells`), `storageSlice`, the persistence and alias rule of a buffer pointer, `optionalOwned`, and the ownership of the backing bytes (`bufStorage`, `bufOwned`) | `buf/proofs/storage/storage_extra.v` |
| `buffer_core/buffer_rules.lean` | The instance of the alias rule, `storage_alias_loc_inst`, with its `TCUnless` guard | `buf/proofs/storage/storage_extra.v` |
| `buffer_core/buffer_model.lean` | The view of a buffer (`bcView`), its invariant, the shrink result (`bcShift`, `bcShrinkCount`, `bcShrinkView`), the ownership type `bcBuffer`, and five query results that the proof tail names | `buf/proofs/api/api_extra.v` |
| `buffer_core/buffer_ops_model.lean` | Six pure lemmas of the shrink proof: `bcShift_zero`, `bcShift_used`, `bcSlice_drop`, `bcShift_invariant`, `bcInvariant_bounds`, `bcInvariant_failed` | `buf/proofs/api/api_extra.v` |
| `buffer_core/buffer_ops_rules.lean` | The rules that open and close `bcBuffer`, `bufStorage` and `optionalOwned`; rebinding, copying and agreement of buffer pointers; `storage_lookup` and `storage_cell_alive` for the backing bytes | `buf/proofs/storage/storage_extra.v`, `buf/proofs/api/api_extra.v` |
| `buffer_core/buffer_ops_tactics.lean` | The tactic `bc_shrink_tail`, which the annotation of `xmlBufShrink` calls, with upstream's `bc_shrink_pure` and `bc_pure` and the helpers they need | `buf/proofs/api/api_extra.v` |
| `dict_hash/dict_hash_extra.lean` | The wrapping rule for unsigned arithmetic and its four `u32` registrations; the definitions of the combine hash, the name hash and the generator step; their lemmas and the tactics `dict_combine_pure` and `hash_name` | `dict/proofs/dict/dict_extra.v` |

There is no additions file: no declaration here is a lemma, hint or instance
beyond upstream's. Lean proofs of upstream's statements, the instance wrappers
(`…_inst`) and the Lean implementations of upstream's Ltac are ports. A wrapper
has a name of this port where upstream's was generated.

Three points where a file differs from a plain transcription:

- `buffer_model.lean` keeps `bcUseResult`, `bcAvailResult`, `bcEmptyResult`,
  `bcContentResult` and `bcEndResult`, which no function here returns: upstream's
  `bc_pure`, the last step of `bc_shrink_tail`, unfolds them by name.
- `buffer_ops_rules.lean` holds `storage_frac_agree` and `storage_close`, which
  an earlier layout kept in a file of creation rules.
- The tactics use the port's counterparts of Coq's tactics. Where a counterpart
  behaves differently from Coq's tactic, [RefinedC/Tactics/STATUS.md](../../../RefinedC/Tactics/STATUS.md)
  records it.

`dict_hash_extra.lean` registers a fourth `u32` rule, for subtraction, that
none of the three proofs uses; it is kept with the other three as upstream
registers them together.

The parts of the buffer side files that served other functions (creation,
freeing, errors, queries, the legacy `xmlBuffer`, dumping) were removed with
those functions and are not part of this repository.
