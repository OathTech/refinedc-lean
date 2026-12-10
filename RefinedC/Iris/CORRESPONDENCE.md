# RefinedC.Iris: correspondence with upstream RefinedC

The inventory compares declarations with upstream RefinedC at `2e89846b`.
For the census prerequisites, see [upstream reports](../../docs/UPSTREAM-REPORTS.md).
Scripts parse the tables, so their rows are kept as written and keep the
vocabulary of the development that produced them. Run, checkpoint and review
numbers, dated notes under `docs/`, the obligations register, probe and gate
scripts and modules named `CaesiumReadout.*` belong to the
[original development](../../docs/dev/EXTRACTION.md) and are not in this
repository. Tests cited as `Tests/<Module>.lean` are under `RefinedCTest/`.

Policy A1 (signed remainder), ratified on 2026-11-01, strengthens remainder
with quotient representability. The affected rows below record the upstream bug
fix; [the policy](../Caesium/CORRESPONDENCE.md#alignment-policy-a1-signed-remainder)
and [the record of the departure](../../docs/dev/upstream-tray/04-refinedc-signed-remainder-definedness.md)
name the witness and source-proof cost.

Source: RefinedC `2e89846baeaa7f65cbe17e3ae7297a8ed5b4feca`,
`theories/caesium/` (BSD). The counterpart dictionary is
[Caesium's](../Caesium/COUNTERPART-DICTIONARY.md). The slice tables that come
first are earlier records; current classifications are in the
[per-item inventory](#full-cycle-per-item-inventory).

Policy B1 keeps `int_arithop_sidecond` and `wp_int_arithop` unchanged as
sound special cases of the widened shift semantics. The generalized rule
(`wp_shr_aligned`) is in the extension `RefinedC.LeanSupport.ArithShift`, outside
`RefinedC.Iris`; [B1's ratified policy and
witness](../Caesium/CORRESPONDENCE.md#alignment-policy-b1-arithmetic-signed-right-shift)
record it (ratified `[USER 2026-11-01]`). B1 is unconditional in Caesium
(`[USER 2026-11-28]`, replacing the configuration setting of `[USER 2026-11-26]`).

## Classification policy after the full-cycle review

`port-reuse` records declarations inherited from the port, with their policy
in RefinedC/Caesium/CORRESPONDENCE.md; these are not transcriptions made for this layer. `identical`
includes the counterpart dictionary, renamed declarations, pointwise relation laws,
canonical structures represented by candidate classes, and definitional syntax
expansions. `adapted` is reserved for the specific redesigns below. Every such
row gives its own reason. The first code span of each implemented/reused row is
an actual fully qualified Lean declaration, checked by the inventory script in
the imported environment (not a source-text substring).

The design changes are the HeapPreG/HeapG separation for allocating names,
the three PartialMap.map conversions (complete-map equality bridges are proved),
the candidate's separate state interpretation/later-credit interface, explicit
expression-to-runtime embedding, and removal of wp_alloc's unused binder.
Internal Iris insert/delete operations have exact port-operation bridge
theorems; their source rows now name those identical statements. The six Coq
Build_* constructor rows name Lean's actual mk constructors.

| Lean declaration or mechanism | Coq origin and adaptation |
|---|---|
| `instLanguage` | `lang.v:714–720`, `c_lang_mixin` / `c_lang`; Iris splits the language into typeclasses. The port's existing fill and runtime-step laws discharge the fields. Observation type remains `Empty`; the base step is literally `runtime_step`. |
| `fill_agrees`, `primStep_iff`, `notStuck_iff` | New interface agreement lemmas, no Coq counterpart. Compare Iris's generated context closure with `RefinedC.Caesium.Context`'s `CStep` and `Stuck` (the context-closure counterpart below both packages since the zone restructuring, docs/2026-10-22_zone-restructuring-spec.md §2.1; `RefinedC.Adequacy.Context` until then), including empty observations and forks. |
| `Maps` three instance witnesses; `map_lookup_agrees` | Instance seam used by `ghost_state.v:19–29` (`addr`, `alloc_id`) and `lang.v`'s `f_code` (`label`). Reuse Iris's lawful `ExtTreeMap` instances for the port's `gmap`; the lookup equation is definitional, not a change of counterpart (landing F6). |
| Scoped Nat OFE/CMRA instances | `ghost_state.v:14`'s `natR`, from Iris Rocq's `algebra/numbers.v`: additive naturals, zero core, always valid, discrete equality. I2 aliases the candidate's `CommMonoidLike.instCMRA`, `instDiscrete` and `instUCMRA`, retaining only the port's discrete Nat OFE instances (landing F2). |
| `LockStateR`, `HeapCellR`, `HeapUR` | `ghost_state.v:13–20`, `lock_stateR`, `heap_cellR`, `heapUR`; retain `csum(excl unit,nat)`, the full fractional product, and agreement on `(alloc_id,mbyte)`. `DiscreteO` wraps the pair because the candidate uses Leibniz equality. |
| `to_lock_stateR`, `to_heap_cellR`, `to_heapUR` | `ghost_state.v:33–40`, same cell encodings. `to_heapUR` uses Iris's `PartialMap.map`, pointwise equal to the port's `fmap` but not the same function; the landing F3 note is retained and `get?_map` proves the lookup seam. |
| `to_lock_stateR_injective`, `to_heap_cellR_injective` | Local factorization of the constructor/agreement reasoning inside `heap_mapsto_mbyte_lookup_1`; no separate source lemma. |
| `to_heapUR_fmap`, `to_alloc_meta_map_fmap`, `to_alloc_alive_map_fmap` | I3's extensional bridges to the port's literal `<$>` for `ghost_state.v:39–49`. Each uses map extensionality and both map lookup equations; this discharges I2 review F3 without a named policy exception. |
| `ByteHeapG` | **Partial** projection of `heapG` (`ghost_state.v:22–31`): just its byte-authority functor membership. The low-level `byte_ctx`/`byte_mapsto_st` take an explicit common name. I2's `HeapG` supplies the names for the Coq-facing predicates; see the I2 rows below. |
| `heap_ctx` | `ghost_state.v:177–178`; authoritative map at full ownership. |
| `heap_mapsto_mbyte_st` | `ghost_state.v:136–138`; singleton fragment at address `l.2`, with the same lock state, fraction, allocation id and byte. As in Coq, this low-level predicate does not constrain `l.1`. |
| `heap_byte_lookup` | Pure algebra part of `heap_mapsto_mbyte_lookup_1` (`ghost_state.v:618–631`): authority validity, singleton inclusion, exclusivity of the full fraction, and injectivity. Candidate `Heap.exclusive_singleton_inc_iff` factors Coq's inclusion destructuring. |
| `heap_mapsto_mbyte_lookup_1` | `ghost_state.v:618–631`; I2 restores Coq's curried separating implications and obtains the byte name from `HeapG` (landing F4/F8). `iOwn_cmraValid_op` corresponds to `own_valid_2`; the physical conclusion is unchanged. |

Upstream consultation (read with `git show`, never imported or built):

| Archive revision and module | Use |
|---|---|
| `cerberus-sl` `spike/T5-rebuild@af06f0c2`, `CerberusIris/CerberusIris/Lang.lean` | Consulted its language-instance organization. Its driver mirror differs from the relational port; no source copied. |
| `cerberus-sl` `spike/T3-levelC@057038c2`, `CerberusIris/CerberusIris/HeapReadout.lean`, `conc_cell_readout` | Followed the same-physical-heap readout pattern. No definition/proof copied; the new proof uses RefinedC's byte/lock algebra. |

The third prototype, T5's `CerberusIris2`, has not been consulted in I1.
Every new theorem is re-elaborated and freshly replayed with the current port
and plain candidate; upstream success is not evidence for this package.

## Increment 2 scalar slice

Build and replay status is in the progress note. The following rows distinguish
transcribed predicates and lookup statements from the new initialization and
physical readout assembly.

| Lean declaration or mechanism | Origin and status |
|---|---|
| `HeapPreG`, `HeapG`, `heapGF`, `heapGF_pre` | `ghost_state.v:22–31` and the memory membership part of `typing/adequacy.v:10–24`. Four common names are bundled with functor membership, following Coq. The concrete memory functor collection excludes invariant resources until I3. |
| `to_alloc_metaR`, `to_alloc_meta_map`, `to_alloc_alive_map` | `ghost_state.v:42–49`; same metadata triple and alive Boolean. As with `to_heapUR`, maps use Iris's pointwise-correct `PartialMap.map` (landing F3 policy retained), with `get?_map` at every lookup seam. |
| `alloc_meta`, `loc_in_bounds`, `alloc_alive`, `fntbl_entry` | `ghost_state.v:58–59,75–78,92–93,121–122`. Same resource assertions; sealing wrappers omitted as in the candidate ghost-map library. |
| `heap_ctx`, `heap_mapsto_mbyte_st`, `heap_mapsto_mbyte`, `heap_mapsto` | `ghost_state.v:136–149,177–178`; Coq-facing names come from `HeapG`. I1's byte predicates are retained internally as `byte_ctx` and `byte_mapsto_st`. |
| `alloc_meta_ctx`, `alloc_alive_ctx`, `fntbl_ctx`, `heap_state_ctx`, `state_ctx` | `ghost_state.v:180–197`, retaining the exact physical heap invariant and all four authorities. |
| `allocs_range_pers`, `fntbl_entry_pers` | `ghost_state.v:65–66,128–129`; candidate persistent discarded ghost-map fragments. |
| `fntbl_entry_lookup`, `alloc_meta_lookup`, `alloc_alive_lookup` | `ghost_state.v:244–251,294–303,336–342`; separate curried lookup statements, no assumption that metadata alone determines liveness. |
| `to_heapUR_valid` | `ghost_state.v:222–223`, validity cell by cell. |
| `to_heapUR_singletons`, `byte_heap_init` | New factors for arbitrary-state initialization, following `typing/adequacy.v:53–58`'s authority/fragment allocation. Validity is proved, then all bytes are split with the candidate's map big-operation homomorphisms. |
| `map_seqZ_lookup_iff`, `extract_map`, `byte_at`, `byte_slice` | New initializer factors. Use the candidate's sequential finite map and `bigSepM_impl_strong`. The byte split proves that snapshot addresses lie outside the scalar footprint, then extracts from the remaining map. |
| `PhysicalInt`, `Snapshot`, `SnapshotHolds`, `SnapshotEq`, `SnapshotAdmissible`, `ScalarMemoryEntry`, `snapshot_byte_ne_scalar` | Scout §4's explicit physical contract and its disjointness consequence. No Iris premise occurs in these definitions; `ScalarMemoryEntry` is only the memory part of the later installed-function entry. |
| `IntOwn`, `SnapshotOwn` | Full-owned expansion of `typing/int.v:10–14`, and scout §4's finite frame. `IntOwn` is the resource expansion, not yet a transcribed typing structure or derivation. |
| `ghost_map_alloc_persistent` | Factors the persistence step in `typing/adequacy.v:69–73`, using candidate `ghost_map_alloc` and `ghost_map_elem_persist`. |
| `MetaFragments`, `AliveFragments`, `FunctionFragments` and persistence instances | New big-separation abbreviations over the existing Coq-facing predicates. No extra authority or interpretation. |
| `state_init` | New arbitrary-state initializer, following the resource allocation and name bundling of `typing/adequacy.v:52–60`. Coq starts from an empty heap and allocates globals; this theorem directly allocates ghost resources for the supplied invariant-satisfying physical state. This is an intentional new theorem, not a claim to port Coq's adequacy statement. |
| `int_own_from_bytes`, `snapshot_own_from_fragments`, `scalar_init` | New assembly for scout §4, using the preceding allocation theorem and disjoint byte extraction. `scalar_init` takes physical entry and actual table membership, has no ownership premise, and returns the full scalar, finite snapshot, state interpretation and persistent callee fragment under one `HeapG`. It implements the memory initializer with no additional logical frame (`emp`); typing/invariant resources remain I3. |
| `int_readout`, `snapshot_readout`, `scalar_readout` | New physical readouts from Coq's byte/metadata/liveness/function agreement lemmas. Scalar liveness follows from its nonempty byte list and the physical heap invariant. Snapshot allocation equality combines immutable metadata with the separate alive token. The combined result uses additive conjunction to observe one shared authority. |

No additional archive upstream was consulted for I2. The concrete memory collection
`heapGF_pre` witnesses all four membership assumptions; it is included in the
headline axiom prints. Outside this namespace, clients of the byte algebra open
`scoped RefinedC.Iris` for the Nat OFE/CMRA instances (landing F8).

## Omitted from the cited ranges (landing review of increment 2, F4)

Per the plan's §3 record, items inside the ranges cited above that this slice does not transcribe, each `omitted:
why`. These are I2's omissions; the current I3 dispositions are included below.

| Item (`ghost_state.v`) | Status |
|---|---|
| `Timeless` instances of `alloc_meta`, `loc_in_bounds`, `alloc_alive`, `fntbl_entry` (`:68, 87, 99, 131`) | I2 omitted: no later-stripping needed. I3: all four are transcribed in `GhostFacts.lean`. |
| `loc_in_bounds_pers` (`:84`) | I2 omitted: no persistent bounds consumed. I3: `loc_in_bounds_pers` in `TypeShare.lean`, used by the type record's sharing proof. |
| `to_heapUR` insert and delete (`:225–235`) | I3 insert bridge in `ByteUpdate.lean`; port partial-alter agreement in `ByteArray.lean`. Delete omitted: the scalar does not delete bytes or free slots. |
| Metadata/alive update and agreement lemmas (`:258–292,305–319,326–334,344–352`) | omitted: the scalar store changes existing bytes/locks, not allocation metadata or liveness. The required byte update is `heap_write_mbyte_vs` with `byte_array_update`; readout uses the already-transcribed authority/fragment lookups. Allocation, kill and pairwise-fragment agreement are not needed for this body. |
| `heap_mapsto_layout` (`:212–213`) | I2 omitted: typing dependency. I3: transcribed in `Typing.lean`. |
| `alloc_global` (`:102–114`), `alloc_alive_loc` (`:156–163`), `freeable` (`:165–173`) | omitted: globals, allocation and freeing are outside the scalar experiment's scope (the charter's boundary) |

## Increment 3 typing, lifting and per-call assembly

These are selected dependencies for the scalar, not a port of the entire
typing library. Specializations and new factors are distinguished below.
No additional archive upstream was consulted for I3; nothing is imported or built
from the archive. Every module's header identifies its pinned Coq source or
marks it as new assembly.

| Lean declaration or mechanism | Origin and status |
|---|---|
| `RefinedCG`, `caesiumStateInterp`, `caesiumIrisG` | `caesium/lifting.v:9–20`. Same invariant bundle, heap bundle, state interpretation, zero extra laters and trivial fork postcondition. The candidate carries later credits explicitly. |
| `runtime_expr_step_iff`, `runtime_stmt_step_iff` | New inversion factors for the port's `runtime_step`, used to recover the two step relations of `wp_c_lift_step_fupd`. |
| `wp_runtime_step_fupd`, `wp_lift_expr_step_fupd`, `wp_lift_stmt_step_fupd` | `caesium/lifting.v:61–104`. The first factors the common runtime-step proof; the latter two retain the Coq contracts. Candidate `EctxLifting` is private, so the proof uses public `wp_lift_step_fupd`, exact `primStep_iff`, and `CStep.of_head`. No Iris lemma was copied, backported or patched. |
| `stmt_wp` | `caesium/lifting.v:1002–1008`, unsealed. The return continuation has mask top, while the installed statement has mask E, as in Coq. |
| `to_heapUR_insert`, `heap_write_mbyte_vs` | `ghost_state.v:704–713`, full exclusive byte update. Both Coq and Lean take the physical lookup premise explicitly; `byte_array_lookup` supplies it at the scalar uses. Iris insert is pointwise port insert, with its lookup seam proved. |
| `byte_array`, `heap_mapsto_byte_array`, `byte_array_cons`, `byte_array_lookup`, `byte_array_update` | New factors for `ghost_state.v:618–758`. Full-owned bytes parameterized by lock, equivalent to the byte part of `heap_mapsto` at `RSt 0`. They retain the bounds resource separately, factor list induction, and update both authority and fragments. Read locking here is only q=1; Coq's arbitrary fractional read rule is not ported. |
| `loc_in_bounds_has_id`, `heap_lookup_loc_lock_mono`, `heap_upd_cons_fun`, `heap_upd_cons`, `heap_upd_lock_eq` | New pure/bounds factors for the same update proofs. The physical `heap_upd` remains the port's; equalities connect its partial alterations to Iris map insertion and its lock function to the known current lock. |
| `wp_assign_na_full` | Full-owned, fixed-old-value, non-atomic installed-frame specialization of `wps_assign`, `caesium/lifting.v:1171–1206`. Both actual `AssignS` steps and the intermediate write lock remain. General atomic assignment and modal client premises are not claimed ported. |
| `wp_deref_na_full` | q=1, top-mask, non-atomic, memcast-identity specialization of `wp_deref`, `caesium/lifting.v:222–261`. Both read-lock steps remain. Integer decoding supplies memcast identity; this is not a general shared-read theorem. |
| `wp_return_nil`, `wp_goto`, `stmt_return`, `stmt_goto` | `caesium/lifting.v:1046–1119`. Empty-slot specialization of the installed cleanup used in `wp_call`; direct goto; `wps_return` and `wps_goto`. Lean uses the `stmt_` spelling to respect the existing quarry-name tripwire; the source identities are recorded here. General call/slot allocation is outside this scalar. |
| `TypeG`, `shrN`, `mtN`, `mtE`, `OwnState`, `MemcastCompat`, `heap_mapsto_own_state`, `RefinedType` | `typing/type.v:9–11,122–142,240–306`. Full type record retained, including sharing, persistence, alignment, size, dereference, reference and all memcast modes. `TypeG` is upstream's single-field class `typeG` (`type_heapG :: refinedcG`), restored by W7 run 1. |
| `loc_in_bounds_pers`, `heap_mapsto_shr_persistent`, `loc_in_bounds_byte`, `heap_mapsto_own_state_share` | `ghost_state.v:358–371`, `typing/type.v:155–215`. The byte bound is a specialized split factor; per-byte invariant allocation proves sharing. Shared ownership is needed to construct the full type record; the physical contract remains fully owned. |
| `is_int_ot`, `is_int_ot_layout`, `int_memcast_id`, `int_inner_type`, `int_owned_i32` | `typing/type.v:327–355`, `typing/int.v:10–26`. Same integer type, with every record obligation proved. `int_owned_i32` is the new equivalence to I2's initialized/read-out resource. |
| `bytewise`, `uninit`, `uninit_own_spec` | `typing/bytes.v:12–32,175–186`. Local-slot type dependency, although the scalar has none. The predicate `Forall P v` is represented extensionally as `∀ b ∈ v, P b`; the uninitialized full-owned layout equivalence is new. |
| `heap_mapsto_layout`, `typed_stmt_post_cond`, `typed_stmt`, `typed_val_expr`, `typed_value` | `ghost_state.v`'s layout ownership and `typing/programs.v:66–69,96–102`. Same logical assertions. |
| `type_val`, `i2v_decode`, `type_val_int`, `type_goto`, `wp_return_bind`, `type_return_nil` | `typing/programs.v:1082–1089,1224–1232`, `typing/int.v:81–91`, `typing/bytes.v:207–224`. Integer decoding and return binding are factored; return is specialized to empty arguments and locals. |
| `type_use_int_full`, `type_assign_int_full` | Specialized derivations following `typing/programs.v:1099–1113,1381–1437` and `typing/int.v:10–26,66–91`. Fully owned integer and literal-location cases, proved directly through the lifting rules. General `typed_read`/`typed_write`, place-search, `CopyAs` automation and atomic/shared branches are not transcribed. This specialization is a recorded gap in coverage, not a claim that the general Coq rules have landed. |
| `LocVec`, `introduce_typed_stmt`, `FnRet`, `FnParams`, `fn_ret_prop`, `typed_function`, persistence instance | `typing/function.v:5–9,29–65`. Lists with length proofs represent vectors. The code map uses the port's own `Functor.map`; substitution remains literal port substitution. Moved to `RefinedC/Typing/FunctionTyping.lean` at W7 run 4 (checkpoint 21: upstream's package, Lithium's modality in scope; `fn_ret_prop` now spells `‖={⊤}=‖`), with the scalar slice that depends on it (`ScalarTyping`, `ScalarWP`, `ScalarAdequacy`, `ScalarTermination`, `ScalarPerCall`, then `RefinedC/Typing/`, since the zone restructuring `CaesiumReadout/CaesiumReadout/Scalar/{Typing,WP,Adequacy,Termination,PerCall}.lean` — docs/2026-10-22_zone-restructuring-spec.md §2.3, W5's own assembly in the adequacy layer's package — their declarations keeping their `RefinedC.Iris` names); the typing ledger's `function.v` rows are the record. |
| `scalarBody`, `scalarFunction`, `scalarFrame`, `scalar_code`, `scalar_subst_body`, `scalar_subst_code`, `scalarSpec`, `typed_scalar_body`, `typed_scalar_function` | New selected function and derivation in the transcribed judgments. No WP/safety/typing premise for the body is assumed. Function specification quantifies over the initial integer and returns the integer-13 type with cell-13 ownership. |
| `Generated.quotedScalar`, `scalar_source_agrees` | Computed quotation from the checked-in C fixture through unchanged `QuoteMain`; kernel equality to the parametric scalar at `(ProvAlloc (some 1), 8)`. No producer-correctness theorem is claimed. The literal's module is `CaesiumReadout.Generated.ScalarSource` and the parametric body's `CaesiumReadout.Scalar.Syntax` since the zone restructuring (§2.3; the names unchanged). |
| `scalarPost`, `scalar_installed_wp` | New empty-slot installed-body application of `typed_scalar_function`, following `typing/adequacy.v` and the final return cleanup of `caesium/lifting.v`'s `wp_call`. The WP ends at the isolated return value. |
| `refinedcGF`, its heap/invariant membership instances | `typing/adequacy.v:10–24`, extended with the candidate's invariant and later-credit functors. I2 allocates the four memory resources; candidate adequacy allocates invariant resources. |
| `steps_iris`, `scalar_function_readout`, `scalar_isolated_adequacy` | New arbitrary-entry, state-sensitive assembly using candidate `wp_strong_adequacy_gen`, I2 `scalar_init`, the proved installed-body WP, and I2 `scalar_readout`. Snapshot resources frame the WP and are read against the actual final state authority. The persistent selected-callee fragment is retained and independently read with `fntbl_entry_lookup`, as required by scout §4. |
| `noExit`, `Steps`, all `StoppedContext` lemmas | New scout §§2–3 adapter. Prefixes retain the selected outer frame; boundary projection and path lifting use the actual `ReturnS` cleanup and fill injectivity. Neither caller WP nor caller safety is assumed. The module is the link's since the zone restructuring (`CoreCaesium/CoreCaesium/StoppedContext.lean`, §2.2: Iris-free, the projection of `RefinedC.Adequacy.Consumer`'s boundary); the names keep their `RefinedC.Iris` prefix. |
| `HeadReady`, ready lemmas, `head_of_ready`, `ScalarPhase`, `scalar_phase_step`, `scalar_terminates` | New finite-control termination argument. Each possible step strictly decreases the phase from 6 to 0; progress is obtained from typing adequacy. No heap-side step premises or computed execution trace provide progress. |
| `scalarEntryCfg`, `ScalarResult`, `scalar_per_call`, `stuck_stmt_bad`, `scalar_safe_callee_unsafe_caller` | New physical per-call assembly and boundary example. The headline contains only port configurations/relations and physical predicates. It proves safety, existence of a matching return and readout of every matching return. The example's caller steps to its own stuck statement after returning. |

The return authentication is relative to the supplied installed port entry.
`entryOccurrence` stays universally quantified; no driver-event authentication
or source-level call installation is claimed here. Those are the consumer's
separate W4 obligations. Neither consumer definition nor interface changed.

## General physical initializer

`RegionsPhysical` and `RegionsInit` are new assembly over the transcribed
state_init, byte/bounds and freeable predicates. Their entry condition records
actual unlocked bytes, bounds, full allocation records for freeable slots,
uniqueness of byte addresses/slot IDs and exclusion from the selected snapshot.
No new Coq item is claimed. The initializer partitions the fresh authority's
fragments and returns every requested byte range, every freeable token, the
snapshot and persistent function-table fragments. Metadata may be shared;
byte and liveness ownership are consumed once. Bounds for empty regions do not
imply live storage.

## Full-cycle per-item inventory

Source: RefinedC `2e89846b`, top-level `theories/caesium/*.v`.
`open` records work not yet classified; it is not a transcription claim.
Program obligations are included in their parent declaration; record fields and
constructors have separate rows. Syntax-only notations/hints and imports are not
named declarations. Configuration subfiles remain in the port ledger.

The earlier slice tables describe existing work; the rows below track full-file
coverage. An open row can therefore have a partial implementation already.


## Source: base.v

| Coq item | kind | line | status / Lean counterpart |
|---|---|---|---|

## Source: bitfield.v

| Coq item | kind | line | status / Lean counterpart |
|---|---|---|---|
| `bf_nil` | Definition | 7 | port-reuse: `RefinedC.Caesium.bf_nil`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, bitfield.v; no W5 transcription |
| `bf_cons` | Definition | 9 | port-reuse: `RefinedC.Caesium.bf_cons`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, bitfield.v; no W5 transcription |
| `bf_mask_cons` | Definition | 12 | port-reuse: `RefinedC.Caesium.bf_mask_cons`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, bitfield.v; no W5 transcription |
| `bf_slice` | Definition | 15 | port-reuse: `RefinedC.Caesium.bf_slice`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, bitfield.v; no W5 transcription |
| `bf_update` | Definition | 18 | port-reuse: `RefinedC.Caesium.bf_update`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, bitfield.v; no W5 transcription |
| `bf_shr_singleton` | Lemma | 23 | port-reuse: `RefinedC.Caesium.bf_shr_singleton`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, bitfield.v; no W5 transcription |
| `bf_cons_singleton_z_iff` | Lemma | 30 | port-reuse: `RefinedC.Caesium.bf_cons_singleton_z_iff`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, bitfield.v; no W5 transcription |
| `bf_cons_singleton_nz_iff` | Lemma | 38 | port-reuse: `RefinedC.Caesium.bf_cons_singleton_nz_iff`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, bitfield.v; no W5 transcription |
| `bf_cons_bool_singleton_false_iff` | Lemma | 45 | port-reuse: `RefinedC.Caesium.bf_cons_bool_singleton_false_iff`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, bitfield.v; no W5 transcription |
| `bf_cons_bool_singleton_true_iff` | Lemma | 53 | port-reuse: `RefinedC.Caesium.bf_cons_bool_singleton_true_iff`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, bitfield.v; no W5 transcription |
| `bf_mask_cons_singleton` | Lemma | 61 | port-reuse: `RefinedC.Caesium.bf_mask_cons_singleton`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, bitfield.v; no W5 transcription |
| `bf_mask_cons_singleton_nonempty` | Lemma | 68 | port-reuse: `RefinedC.Caesium.bf_mask_cons_singleton_nonempty`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, bitfield.v; no W5 transcription |
| `bf_land_nil` | Lemma | 82 | port-reuse: `RefinedC.Caesium.bf_land_nil`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, bitfield.v; no W5 transcription |
| `bf_land_mask_cons` | Lemma | 88 | port-reuse: `RefinedC.Caesium.bf_land_mask_cons`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, bitfield.v; no W5 transcription |
| `bf_land_mask_flip` | Lemma | 96 | port-reuse: `RefinedC.Caesium.bf_land_mask_flip`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, bitfield.v; no W5 transcription |
| `bf_lor_nil_l` | Lemma | 105 | port-reuse: `RefinedC.Caesium.bf_lor_nil_l`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, bitfield.v; no W5 transcription |
| `bf_lor_nil_r` | Lemma | 109 | port-reuse: `RefinedC.Caesium.bf_lor_nil_r`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, bitfield.v; no W5 transcription |
| `bf_lor_update` | Lemma | 115 | port-reuse: `RefinedC.Caesium.bf_lor_update`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, bitfield.v; no W5 transcription |
| `bf_lor_update_ne` | Lemma | 125 | port-reuse: `RefinedC.Caesium.bf_lor_update_ne`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, bitfield.v; no W5 transcription |
| `bf_lor_mask_cons_l` | Lemma | 134 | port-reuse: `RefinedC.Caesium.bf_lor_mask_cons_l`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, bitfield.v; no W5 transcription |
| `bf_lor_mask_cons_ne_l` | Lemma | 144 | port-reuse: `RefinedC.Caesium.bf_lor_mask_cons_ne_l`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, bitfield.v; no W5 transcription |
| `bf_lor_mask_cons_r` | Lemma | 153 | port-reuse: `RefinedC.Caesium.bf_lor_mask_cons_r`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, bitfield.v; no W5 transcription |
| `bf_lor_mask_cons` | Lemma | 163 | port-reuse: `RefinedC.Caesium.bf_lor_mask_cons`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, bitfield.v; no W5 transcription |
| `bf_lor_mask_cons_ne_r` | Lemma | 172 | port-reuse: `RefinedC.Caesium.bf_lor_mask_cons_ne_r`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, bitfield.v; no W5 transcription |
| `bf_slice_nil` | Lemma | 181 | port-reuse: `RefinedC.Caesium.bf_slice_nil`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, bitfield.v; no W5 transcription |
| `bf_range_empty` | Definition | 188 | port-reuse: `RefinedC.Caesium.bf_range_empty`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, bitfield.v; no W5 transcription |
| `bf_range_empty_nil` | Lemma | 191 | port-reuse: `RefinedC.Caesium.bf_range_empty_nil`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, bitfield.v; no W5 transcription |
| `bf_range_empty_cons` | Lemma | 198 | port-reuse: `RefinedC.Caesium.bf_range_empty_cons`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, bitfield.v; no W5 transcription |
| `bf_slice_cons` | Lemma | 210 | port-reuse: `RefinedC.Caesium.bf_slice_cons`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, bitfield.v; no W5 transcription |
| `bf_slice_cons_ne` | Lemma | 221 | port-reuse: `RefinedC.Caesium.bf_slice_cons_ne`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, bitfield.v; no W5 transcription |
| `bf_update_nil` | Lemma | 231 | port-reuse: `RefinedC.Caesium.bf_update_nil`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, bitfield.v; no W5 transcription |
| `bf_update_cons` | Lemma | 238 | port-reuse: `RefinedC.Caesium.bf_update_cons`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, bitfield.v; no W5 transcription |
| `bf_update_cons_ne` | Lemma | 249 | port-reuse: `RefinedC.Caesium.bf_update_cons_ne`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, bitfield.v; no W5 transcription |
| `Create HintDb bitfield_rewrite` | hint | 260 | Lean-forced: `RefinedC.Lithium.Parser.Attr.bitfield_rewrite` (the attribute `register_simp_attr` declares, as `lithium_rewrite`'s row; the simp set `bitfield_rewrite` — the simp set (`RefinedC/Lithium/base.lean`, registered beside `lithium_rewrite`; Lean-forced placement), populated in `RefinedC/Lithium/bitfield.lean` — R5's third feature (`[AGENT 2026-10-28]`); the Iris-free port's `RefinedC/Caesium/bitfield.lean` keeps its `bitfield_rewrite` tactic macro as its own stand-in (`RefinedC/Caesium/CORRESPONDENCE.md` D-14) |
| `Hint Rewrite … : bitfield_rewrite` | hint | 262–282 | identical: `RefinedC.Lithium.hintRewriteCmd` (`hint_rewrite … : bitfield_rewrite`, the set's command; the eighteen entries — the eighteen entries as `hint_rewrite … : bitfield_rewrite` in the file's order with their dischargers — `bf_land_mask_cons`, `bf_land_mask_flip`, `bf_slice_cons`, `bf_update_cons` `using can_solve`; the seven `bf_lor_*` of lines 268–274, `bf_slice_cons_ne`, `bf_update_cons_ne` `using lia`; the rest unconditional (`RefinedC/Lithium/bitfield.lean`) |
| `normalize_bitfield` | Ltac | 285 | identical: `RefinedC.Lithium.normalize_bitfield_ltac` with its front `normalize_bitfield` (`RefinedC/Lithium/bitfield.lean`: `autorewrite with bitfield_rewrite; exact: eq_refl` — the `autorewrite` counterpart over the set, then `liExactEqRefl`; named `_ltac` because Coq keeps the Ltac and the Gallina `normalize_bitfield` of line 289 in separate namespaces — an elaboration artefact); tested (`CaesiumReadout/AutomationTests.lean`'s bitfield section: the unconditional and the `using lia` entries). R5's third feature (`[AGENT 2026-10-28]`), after the independent review's F1
| `normalize_bitfield` | Definition | 289 | identical: `RefinedC.Lithium.normalize_bitfield` (`RefinedC/Lithium/bitfield.lean`, the Lithium split; the status corrected 2026-10-27 after the independent review's F5)
| `li_normalize_bitfield_tac` | Lemma | 292 | identical: `RefinedC.Lithium.li_normalize_bitfield_tac` (`RefinedC/Lithium/bitfield.lean`; R5's third feature, `[AGENT 2026-10-28]`) |
| `Hint Extern 10 (LiEntails _ _ (li_tactic (normalize_bitfield _) _)) … : li_entails` | hint-extern | 300 | identical: `RefinedC.Lithium.li_normalize_bitfield_hint` (`@[li_hint_extern 10 … : li_entails, li_extern_single_success]`): `eapply li_normalize_bitfield_tac; [normalize_bitfield | shelve]` as `li_vm_compute_hint` spells its `li_tactic` hint — the equation closed by `normalize_bitfield`, the `LiEntailsShelved` premise shelved
| `normalize_bitfield_eq` | Definition | 306 | port-reuse: `RefinedC.Caesium.normalize_bitfield_eq`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, bitfield.v; no W5 transcription |
| `NormalizeBitfield` | Class | 309 | port-reuse: `RefinedC.Caesium.NormalizeBitfield`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, bitfield.v; no W5 transcription |
| `NormalizeBitfield.normalize_bitfield_proof` | field | 309 | port-reuse: `RefinedC.Caesium.NormalizeBitfield.normalize_bitfield_proof`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, bitfield.v; no W5 transcription |
| `simpl_and_normalize_bitfield` | Instance | 312 | identical: `RefinedC.Lithium.simpl_and_normalize_bitfield` (`RefinedC/Lithium/bitfield.lean`, the Lithium split; the status corrected 2026-10-27 after the independent review's F5)
| `Hint Extern 10 (NormalizeBitfield _ _) => normalize_bitfield : typeclass_instances` | hint-extern | 316 | identical: `RefinedC.Lithium.normalize_bitfield_hint` (Lean-forced in one step; `@[li_hint_extern 10 (NormalizeBitfield _ _) : typeclass_instances, li_extern_single_success]`) — Coq's `exact: eq_refl` closes the definitional class `NormalizeBitfield bv norm := bv = norm`; the port's class is a structure, so the hint applies its constructor first (the goal `bv = ?norm` underneath), as `can_solve_hint` refines `CanSolve` and `li_entails_shelve_hint` applies `LiEntailsShelve.mk`; the independent review's probe `NormalizeBitfield 0 0` by `typeclasses eauto` closes (`RefinedCTest/Search/UpstreamReplays.lean`, the regression). R5's third feature (`[AGENT 2026-10-28]`)
| `bf_range_empty_nil_inst` | Instance | 321 | identical: `RefinedC.Lithium.bf_range_empty_nil_inst` (`RefinedC/Lithium/bitfield.lean`, the Lithium split; the status corrected 2026-10-27 after the independent review's F5)
| `bf_range_empty_cons_inst` | Instance | 328 | identical: `RefinedC.Lithium.bf_range_empty_cons_inst` (`RefinedC/Lithium/bitfield.lean`, the Lithium split; the status corrected 2026-10-27 after the independent review's F5)
| `bf_cons_singleton_z` | Instance | 341 | identical: `RefinedC.Lithium.bf_cons_singleton_z` (`RefinedC/Lithium/bitfield.lean`, the Lithium split; the status corrected 2026-10-27 after the independent review's F5)
| `bf_cons_singleton_z_sym` | Definition | 347 | identical: `RefinedC.Lithium.bf_cons_singleton_z_sym` (`RefinedC/Lithium/bitfield.lean`, the Lithium split; the status corrected 2026-10-27 after the independent review's F5)
| `bf_cons_singleton_nz_1` | Instance | 351 | identical: `RefinedC.Lithium.bf_cons_singleton_nz_1` (`RefinedC/Lithium/bitfield.lean`, the Lithium split; the status corrected 2026-10-27 after the independent review's F5)
| `bf_cons_singleton_nz_2` | Instance | 357 | identical: `RefinedC.Lithium.bf_cons_singleton_nz_2` (`RefinedC/Lithium/bitfield.lean`, the Lithium split; the status corrected 2026-10-27 after the independent review's F5)
| `bf_cons_eq` | Instance | 366 | identical: `RefinedC.Lithium.bf_cons_eq` (`RefinedC/Lithium/bitfield.lean`, the Lithium split; the status corrected 2026-10-27 after the independent review's F5)
| `Z_shl_bound` | Lemma | 375 | port-reuse: `RefinedC.Caesium.Z_shl_bound`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, bitfield.v; no W5 transcription |
| `Z_shiftl_1_range` | Lemma | 396 | port-reuse: `RefinedC.Caesium.Z_shiftl_1_range`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, bitfield.v; no W5 transcription |
| `bf_mask_bit` | Lemma | 403 | port-reuse: `RefinedC.Caesium.bf_mask_bit`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, bitfield.v; no W5 transcription |
| `bf_mask_high` | Lemma | 410 | port-reuse: `RefinedC.Caesium.bf_mask_high`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, bitfield.v; no W5 transcription |
| `bf_mask_gen` | Lemma | 418 | port-reuse: `RefinedC.Caesium.bf_mask_gen`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, bitfield.v; no W5 transcription |
| `Z_least_significant_one_nonempty_mask` | Lemma | 429 | port-reuse: `RefinedC.Caesium.Z_least_significant_one_nonempty_mask`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, bitfield.v; no W5 transcription |
| `bf_slice_shl` | Lemma | 439 | port-reuse: `RefinedC.Caesium.bf_slice_shl`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, bitfield.v; no W5 transcription |

## Source: builtins_specs.v

| Coq item | kind | line | status / Lean counterpart |
|---|---|---|---|
| `is_least_significant_one` | Definition | 6 | port-reuse: `RefinedC.Caesium.is_least_significant_one`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, builtins_specs.v; no W5 transcription |
| `Z_least_significant_one` | Definition | 9 | port-reuse: `RefinedC.Caesium.Z_least_significant_one`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, builtins_specs.v; no W5 transcription |
| `Z_least_significant_one_sound` | Lemma | 12 | port-reuse: `RefinedC.Caesium.Z_least_significant_one_sound`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, builtins_specs.v; no W5 transcription |
| `Z_least_significant_one_lower_bound_pos` | Lemma | 27 | port-reuse: `RefinedC.Caesium.Z_least_significant_one_lower_bound_pos`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, builtins_specs.v; no W5 transcription |
| `Z_least_significant_one_lower_bound` | Lemma | 36 | port-reuse: `RefinedC.Caesium.Z_least_significant_one_lower_bound`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, builtins_specs.v; no W5 transcription |
| `Z_land_neg_pos` | Lemma | 44 | port-reuse: `RefinedC.Caesium.Z_land_neg_pos`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, builtins_specs.v; no W5 transcription |
| `Z_least_significant_one_xH` | Lemma | 62 | port-reuse: `RefinedC.Caesium.Z_least_significant_one_xH`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, builtins_specs.v; no W5 transcription |
| `Z_least_significant_one_xO` | Lemma | 66 | port-reuse: `RefinedC.Caesium.Z_least_significant_one_xO`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, builtins_specs.v; no W5 transcription |
| `Z_least_significant_one_xI` | Lemma | 76 | port-reuse: `RefinedC.Caesium.Z_least_significant_one_xI`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, builtins_specs.v; no W5 transcription |
| `Z_least_significant_one_is_least_significant_one` | Lemma | 87 | port-reuse: `RefinedC.Caesium.Z_least_significant_one_is_least_significant_one`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, builtins_specs.v; no W5 transcription |
| `Z_least_significant_one_upper_bound` | Lemma | 102 | port-reuse: `RefinedC.Caesium.Z_least_significant_one_upper_bound`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, builtins_specs.v; no W5 transcription |

## Source: byte.v

| Coq item | kind | line | status / Lean counterpart |
|---|---|---|---|
| `bits_per_byte` | Definition | 5 | port-reuse: `RefinedC.Caesium.bits_per_byte`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, byte.v; no W5 transcription |
| `byte_modulus` | Definition | 7 | port-reuse: `RefinedC.Caesium.byte_modulus`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, byte.v; no W5 transcription |
| `byte` | Record | 10 | port-reuse: `RefinedC.Caesium.byte`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, byte.v; no W5 transcription |
| `byte.Byte` | constructor | 10 | port-reuse: `RefinedC.Caesium.byte.Byte`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, byte.v; no W5 transcription |
| `byte.byte_val` | field | 10 | port-reuse: `RefinedC.Caesium.byte.byte_val`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, byte.v; no W5 transcription |
| `byte.byte_constr` | field | 10 | port-reuse: `RefinedC.Caesium.byte.byte_constr`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, byte.v; no W5 transcription |
| `byte0` | Definition | 16 | port-reuse: `RefinedC.Caesium.byte0`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, byte.v; no W5 transcription |
| `byte_eq_dec` | Instance | 19 | port-reuse: `RefinedC.Caesium.byte_eq_dec`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, byte.v; no W5 transcription |
| `byte_eq` | Lemma | 26 | port-reuse: `RefinedC.Caesium.byte_eq`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, byte.v; no W5 transcription |

## Source: ghost_state.v

| Coq item | kind | line | status / Lean counterpart |
|---|---|---|---|
| `lock_stateR` | Definition | 13 | identical: `RefinedC.Iris.LockStateR` (counterpart dictionary) |
| `heap_cellR` | Definition | 16 | identical: `RefinedC.Iris.HeapCellR` (counterpart dictionary) |
| `heapUR` | Definition | 19 | identical: `RefinedC.Iris.HeapUR` (counterpart dictionary) |
| `heapG` | Class | 22 | adapted: `RefinedC.Iris.HeapG`; membership is separated into HeapPreG so arbitrary-state initialization can allocate the four names before bundling them; the original four authorities remain shared |
| `heapG.heap_heap_inG` | field | 22 | adapted: `RefinedC.Iris.HeapPreG.toByteHeapG`; the byte-algebra membership is inherited through HeapPreG and ByteHeapG, allowing initialization before a heap name exists |
| `heapG.heap_heap_name` | field | 22 | adapted: `RefinedC.Iris.HeapG.heap_name`; the byte name lives in the post-allocation HeapG bundle, separate from its pre-allocation membership witness |
| `heapG.heap_alloc_meta_map_inG` | field | 22 | adapted: `RefinedC.Iris.HeapPreG.metaG`; metadata-map membership lives in HeapPreG so the metadata name can be allocated later |
| `heapG.heap_alloc_meta_map_name` | field | 22 | adapted: `RefinedC.Iris.HeapG.meta_name`; the allocated metadata name is a field of HeapG, rather than part of pre-allocation membership |
| `heapG.heap_alloc_alive_map_inG` | field | 22 | adapted: `RefinedC.Iris.HeapPreG.aliveG`; liveness-map membership lives in HeapPreG so its name can be allocated later |
| `heapG.heap_alloc_alive_map_name` | field | 22 | adapted: `RefinedC.Iris.HeapG.alive_name`; the allocated liveness name is a field of HeapG, separate from membership |
| `heapG.heap_fntbl_inG` | field | 22 | adapted: `RefinedC.Iris.HeapPreG.fntblG`; function-table membership lives in HeapPreG so its name can be allocated later |
| `heapG.heap_fntbl_name` | field | 22 | adapted: `RefinedC.Iris.HeapG.fntbl_name`; the allocated function-table name is a field of HeapG, separate from membership |
| `to_lock_stateR` | Definition | 33 | identical: `RefinedC.Iris.to_lock_stateR` (counterpart dictionary) |
| `to_heap_cellR` | Definition | 36 | identical: `RefinedC.Iris.to_heap_cellR` (counterpart dictionary) |
| `to_heapUR` | Definition | 39 | adapted: `RefinedC.Iris.to_heapUR`; the byte-heap conversion uses Iris PartialMap.map for its ghost-map API instead of port fmap; `to_heapUR_fmap` proves equality of the complete maps |
| `to_alloc_metaR` | Definition | 42 | identical: `RefinedC.Iris.to_alloc_metaR` (counterpart dictionary) |
| `to_alloc_meta_map` | Definition | 45 | adapted: `RefinedC.Iris.to_alloc_meta_map`; the allocation-metadata conversion uses Iris PartialMap.map for its ghost-map API instead of port fmap; `to_alloc_meta_map_fmap` proves equality of the complete maps |
| `to_alloc_alive_map` | Definition | 48 | adapted: `RefinedC.Iris.to_alloc_alive_map`; the allocation-liveness conversion uses Iris PartialMap.map for its ghost-map API instead of port fmap; `to_alloc_alive_map_fmap` proves equality of the complete maps |
| `alloc_meta_def` | Definition | 58 | identical: `RefinedC.Iris.alloc_meta` (counterpart dictionary) |
| `alloc_meta_aux` | Definition | 60 | omitted: Coq sealing wrapper/equality; corresponding Lean predicate unfolds by definitional equality |
| `alloc_meta` | Definition | 61 | identical: `RefinedC.Iris.alloc_meta` (counterpart dictionary) |
| `alloc_meta_eq` | Definition | 62 | omitted: Coq sealing wrapper/equality; corresponding Lean predicate unfolds by definitional equality |
| `allocs_range_pers` | Instance | 65 | identical: `RefinedC.Iris.allocs_range_pers` (counterpart dictionary); cost 0 (`priority := 1001 - 0`) |
| `allocs_range_tl` | Instance | 68 | identical: `RefinedC.Iris.allocs_range_tl` (counterpart dictionary); cost 0 (`priority := 1001 - 0`) |
| `loc_in_bounds_def` | Definition | 75 | identical: `RefinedC.Iris.loc_in_bounds` (counterpart dictionary) |
| `loc_in_bounds_aux` | Definition | 79 | omitted: Coq sealing wrapper/equality; corresponding Lean predicate unfolds by definitional equality |
| `loc_in_bounds` | Definition | 80 | identical: `RefinedC.Iris.loc_in_bounds` (counterpart dictionary) |
| `loc_in_bounds_eq` | Definition | 81 | omitted: Coq sealing wrapper/equality; corresponding Lean predicate unfolds by definitional equality |
| `loc_in_bounds_pers` | Instance | 84 | identical: `RefinedC.Iris.loc_in_bounds_pers` (counterpart dictionary); cost 0 (`priority := 1001 - 0`) |
| `loc_in_bounds_tl` | Instance | 87 | identical: `RefinedC.Iris.loc_in_bounds_tl` (counterpart dictionary); cost 0 (`priority := 1001 - 0`) |
| `alloc_alive_def` | Definition | 92 | identical: `RefinedC.Iris.alloc_alive` (counterpart dictionary) |
| `alloc_alive_aux` | Definition | 94 | omitted: Coq sealing wrapper/equality; corresponding Lean predicate unfolds by definitional equality |
| `alloc_alive` | Definition | 95 | identical: `RefinedC.Iris.alloc_alive` (counterpart dictionary) |
| `alloc_alive_eq` | Definition | 96 | omitted: Coq sealing wrapper/equality; corresponding Lean predicate unfolds by definitional equality |
| `alloc_alive_tl` | Instance | 99 | identical: `RefinedC.Iris.alloc_alive_tl` (counterpart dictionary); cost 0 (`priority := 1001 - 0`) |
| `alloc_global_def` | Definition | 104 | identical: `RefinedC.Iris.alloc_global` (counterpart dictionary) |
| `alloc_global_aux` | Definition | 106 | omitted: Coq sealing wrapper/equality; corresponding Lean predicate unfolds by definitional equality |
| `alloc_global` | Definition | 107 | identical: `RefinedC.Iris.alloc_global` (counterpart dictionary) |
| `alloc_global_eq` | Definition | 108 | omitted: Coq sealing wrapper/equality; corresponding Lean predicate unfolds by definitional equality |
| `alloc_global_tl` | Instance | 111 | identical: `RefinedC.Iris.alloc_global_tl` (counterpart dictionary); cost 0 (`priority := 1001 - 0`) |
| `alloc_global_pers` | Instance | 113 | identical: `RefinedC.Iris.alloc_global_pers` (counterpart dictionary); cost 0 (`priority := 1001 - 0`) |
| `fntbl_entry_def` | Definition | 121 | identical: `RefinedC.Iris.fntbl_entry` (counterpart dictionary) |
| `fntbl_entry_aux` | Definition | 123 | omitted: Coq sealing wrapper/equality; corresponding Lean predicate unfolds by definitional equality |
| `fntbl_entry` | Definition | 124 | identical: `RefinedC.Iris.fntbl_entry` (counterpart dictionary) |
| `fntbl_entry_eq` | Definition | 125 | omitted: Coq sealing wrapper/equality; corresponding Lean predicate unfolds by definitional equality |
| `fntbl_entry_pers` | Instance | 128 | identical: `RefinedC.Iris.fntbl_entry_pers` (counterpart dictionary); cost 0 (`priority := 1001 - 0`) |
| `fntbl_entry_tl` | Instance | 131 | identical: `RefinedC.Iris.fntbl_entry_tl` (counterpart dictionary); cost 0 (`priority := 1001 - 0`) |
| `heap_mapsto_mbyte_st` | Definition | 136 | identical: `RefinedC.Iris.heap_mapsto_mbyte_st` (counterpart dictionary) |
| `heap_mapsto_mbyte_def` | Definition | 140 | identical: `RefinedC.Iris.heap_mapsto_mbyte` (counterpart dictionary) |
| `heap_mapsto_mbyte_aux` | Definition | 142 | omitted: Coq sealing wrapper/equality; corresponding Lean predicate unfolds by definitional equality |
| `heap_mapsto_mbyte` | Definition | 143 | identical: `RefinedC.Iris.heap_mapsto_mbyte` (counterpart dictionary) |
| `heap_mapsto_mbyte_eq` | Definition | 144 | omitted: Coq sealing wrapper/equality; corresponding Lean predicate unfolds by definitional equality |
| `heap_mapsto_def` | Definition | 147 | identical: `RefinedC.Iris.heap_mapsto` (counterpart dictionary) |
| `heap_mapsto_aux` | Definition | 150 | omitted: Coq sealing wrapper/equality; corresponding Lean predicate unfolds by definitional equality |
| `heap_mapsto` | Definition | 151 | identical: `RefinedC.Iris.heap_mapsto` (counterpart dictionary) |
| `heap_mapsto_eq` | Definition | 152 | omitted: Coq sealing wrapper/equality; corresponding Lean predicate unfolds by definitional equality |
| `alloc_alive_loc_def` | Definition | 157 | identical: `RefinedC.Iris.alloc_alive_loc` (counterpart dictionary) |
| `alloc_alive_loc_aux` | Definition | 160 | omitted: Coq sealing wrapper/equality; Lean predicate unfolds by definitional equality |
| `alloc_alive_loc` | Definition | 161 | identical: `RefinedC.Iris.alloc_alive_loc` (counterpart dictionary) |
| `alloc_alive_loc_eq` | Definition | 162 | omitted: Coq sealing wrapper/equality; Lean predicate unfolds by definitional equality |
| `freeable_def` | Definition | 167 | identical: `RefinedC.Iris.freeable` (counterpart dictionary) |
| `freeable_aux` | Definition | 170 | omitted: Coq sealing wrapper/equality; corresponding Lean predicate unfolds by definitional equality |
| `freeable` | Definition | 171 | identical: `RefinedC.Iris.freeable` (counterpart dictionary) |
| `freeable_eq` | Definition | 172 | omitted: Coq sealing wrapper/equality; corresponding Lean predicate unfolds by definitional equality |
| `heap_ctx` | Definition | 177 | identical: `RefinedC.Iris.heap_ctx` (counterpart dictionary) |
| `alloc_meta_ctx` | Definition | 180 | identical: `RefinedC.Iris.alloc_meta_ctx` (counterpart dictionary) |
| `alloc_alive_ctx` | Definition | 183 | identical: `RefinedC.Iris.alloc_alive_ctx` (counterpart dictionary) |
| `fntbl_ctx` | Definition | 186 | identical: `RefinedC.Iris.fntbl_ctx` (counterpart dictionary) |
| `heap_state_ctx` | Definition | 189 | identical: `RefinedC.Iris.heap_state_ctx` (counterpart dictionary) |
| `state_ctx` | Definition | 195 | identical: `RefinedC.Iris.state_ctx` (counterpart dictionary) |
| `heap_mapsto_layout` | Definition | 212 | identical: `RefinedC.Iris.heap_mapsto_layout` (counterpart dictionary) |
| `to_heapUR_valid` | Lemma | 222 | identical: `RefinedC.Iris.to_heapUR_valid` (counterpart dictionary) |
| `lookup_to_heapUR_None` | Lemma | 225 | identical: `RefinedC.Iris.lookup_to_heapUR_None` (counterpart dictionary) |
| `to_heapUR_insert` | Lemma | 229 | identical: `RefinedC.Iris.to_heapUR_clone_insert` (counterpart dictionary) |
| `to_heapUR_delete` | Lemma | 233 | identical: `RefinedC.Iris.to_heapUR_clone_delete` (counterpart dictionary) |
| `fntbl_entry_lookup` | Lemma | 244 | identical: `RefinedC.Iris.fntbl_entry_lookup` (counterpart dictionary) |
| `alloc_meta_mono` | Lemma | 258 | identical: `RefinedC.Iris.alloc_meta_mono` (counterpart dictionary) |
| `alloc_meta_agree` | Lemma | 267 | identical: `RefinedC.Iris.alloc_meta_agree` (counterpart dictionary) |
| `alloc_meta_alloc` | Lemma | 274 | identical: `RefinedC.Iris.alloc_meta_alloc` (counterpart dictionary) |
| `alloc_meta_to_loc_in_bounds` | Lemma | 284 | identical: `RefinedC.Iris.alloc_meta_to_loc_in_bounds` (counterpart dictionary) |
| `alloc_meta_lookup` | Lemma | 294 | identical: `RefinedC.Iris.alloc_meta_lookup` (counterpart dictionary) |
| `alloc_meta_ctx_same_range` | Lemma | 305 | identical: `RefinedC.Iris.alloc_meta_ctx_same_range` (counterpart dictionary) |
| `alloc_meta_ctx_killed` | Lemma | 316 | identical: `RefinedC.Iris.alloc_meta_ctx_killed` (counterpart dictionary) |
| `alloc_alive_alloc` | Lemma | 326 | identical: `RefinedC.Iris.alloc_alive_alloc` (counterpart dictionary) |
| `alloc_alive_lookup` | Lemma | 336 | identical: `RefinedC.Iris.alloc_alive_lookup` (counterpart dictionary) |
| `alloc_alive_kill` | Lemma | 344 | identical: `RefinedC.Iris.alloc_alive_kill` (counterpart dictionary) |
| `loc_in_bounds_split` | Lemma | 358 | identical: `RefinedC.Iris.loc_in_bounds_split` (counterpart dictionary) |
| `loc_in_bounds_split_mul_S` | Lemma | 373 | identical: `RefinedC.Iris.loc_in_bounds_split_mul_S` (counterpart dictionary) |
| `loc_in_bounds_shorten` | Lemma | 380 | identical: `RefinedC.Iris.loc_in_bounds_shorten` (counterpart dictionary) |
| `loc_in_bounds_offset` | Lemma | 387 | identical: `RefinedC.Iris.loc_in_bounds_offset` (counterpart dictionary) |
| `loc_in_bounds_to_heap_loc_in_bounds` | Lemma | 400 | identical: `RefinedC.Iris.loc_in_bounds_to_heap_loc_in_bounds` (counterpart dictionary) |
| `loc_in_bounds_ptr_in_range` | Lemma | 410 | identical: `RefinedC.Iris.loc_in_bounds_ptr_in_range` (counterpart dictionary) |
| `loc_in_bounds_in_range_size_t` | Lemma | 417 | identical: `RefinedC.Iris.loc_in_bounds_in_range_size_t` (counterpart dictionary) |
| `loc_in_bounds_has_alloc_id` | Lemma | 427 | identical: `RefinedC.Iris.loc_in_bounds_has_alloc_id` (counterpart dictionary) |
| `heap_mapsto_mbyte_tl` | Instance | 440 | identical: `RefinedC.Iris.heap_mapsto_mbyte_tl` (counterpart dictionary); cost 0 (`priority := 1001 - 0`) |
| `heap_mapsto_mbyte_frac` | Instance | 443 | identical: `RefinedC.Iris.heap_mapsto_mbyte_frac` (counterpart dictionary); cost 0 (`priority := 1001 - 0`) |
| `heap_mapsto_mbyte_as_fractional` | Instance | 452 | identical: `RefinedC.Iris.heap_mapsto_mbyte_as_fractional` (counterpart dictionary); cost 0 (`priority := 1001 - 0`) |
| `heap_mapsto_timeless` | Instance | 456 | identical: `RefinedC.Iris.heap_mapsto_timeless` (counterpart dictionary); cost 0 (`priority := 1001 - 0`) |
| `heap_mapsto_fractional` | Instance | 459 | identical: `RefinedC.Iris.heap_mapsto_fractional` (counterpart dictionary); cost 0 (`priority := 1001 - 0`) |
| `heap_mapsto_as_fractional` | Instance | 462 | identical: `RefinedC.Iris.heap_mapsto_as_fractional` (counterpart dictionary); cost 0 (`priority := 1001 - 0`) |
| `heap_mapsto_loc_in_bounds` | Lemma | 466 | identical: `RefinedC.Iris.heap_mapsto_loc_in_bounds` (counterpart dictionary) |
| `heap_mapsto_has_alloc_id` | Lemma | 470 | identical: `RefinedC.Iris.heap_mapsto_has_alloc_id` (counterpart dictionary) |
| `heap_mapsto_loc_in_bounds_0` | Lemma | 476 | identical: `RefinedC.Iris.heap_mapsto_loc_in_bounds_0` (counterpart dictionary) |
| `heap_mapsto_nil` | Lemma | 484 | identical: `RefinedC.Iris.heap_mapsto_nil` (counterpart dictionary) |
| `heap_mapsto_cons_mbyte` | Lemma | 488 | identical: `RefinedC.Iris.heap_mapsto_cons_mbyte` (counterpart dictionary) |
| `heap_mapsto_cons` | Lemma | 498 | identical: `RefinedC.Iris.heap_mapsto_cons` (counterpart dictionary) |
| `heap_mapsto_app` | Lemma | 506 | identical: `RefinedC.Iris.heap_mapsto_app` (counterpart dictionary) |
| `heap_mapsto_mbyte_agree` | Lemma | 519 | identical: `RefinedC.Iris.heap_mapsto_mbyte_agree` (counterpart dictionary) |
| `heap_mapsto_agree` | Lemma | 531 | identical: `RefinedC.Iris.heap_mapsto_agree` (counterpart dictionary) |
| `heap_mapsto_layout_has_layout` | Lemma | 543 | identical: `RefinedC.Iris.heap_mapsto_layout_has_layout` (counterpart dictionary) |
| `heap_alloc_st` | Lemma | 547 | identical: `RefinedC.Iris.heap_alloc_st` (counterpart dictionary) |
| `heap_alloc` | Lemma | 572 | identical: `RefinedC.Iris.heap_alloc` (counterpart dictionary) |
| `heap_mapsto_mbyte_lookup_q` | Lemma | 598 | identical: `RefinedC.Iris.heap_mapsto_mbyte_lookup_q` (counterpart dictionary) |
| `heap_mapsto_mbyte_lookup_1` | Lemma | 618 | identical: `RefinedC.Iris.heap_mapsto_mbyte_lookup_1` (counterpart dictionary) |
| `heap_mapsto_lookup_q` | Lemma | 633 | identical: `RefinedC.Iris.heap_mapsto_lookup_q` (counterpart dictionary) |
| `heap_mapsto_lookup_1` | Lemma | 646 | identical: `RefinedC.Iris.heap_mapsto_lookup_1` (counterpart dictionary) |
| `heap_read_mbyte_vs` | Lemma | 659 | identical: `RefinedC.Iris.heap_read_mbyte_vs` (counterpart dictionary) |
| `heap_read_na` | Lemma | 672 | identical: `RefinedC.Iris.heap_read_na` (counterpart dictionary) |
| `heap_write_mbyte_vs` | Lemma | 704 | identical: `RefinedC.Iris.heap_write_mbyte_vs` (counterpart dictionary) |
| `heap_write` | Lemma | 715 | identical: `RefinedC.Iris.heap_write` (counterpart dictionary) |
| `heap_write_na` | Lemma | 733 | identical: `RefinedC.Iris.heap_write_na` (counterpart dictionary) |
| `heap_free_free_st` | Lemma | 766 | identical: `RefinedC.Iris.heap_free_free_st` (counterpart dictionary) |
| `heap_free_free` | Lemma | 791 | identical: `RefinedC.Iris.heap_free_free` (counterpart dictionary) |
| `alloc_alive_loc_mono` | Lemma | 807 | identical: `RefinedC.Iris.alloc_alive_loc_mono` (counterpart dictionary) |
| `heap_mapsto_alive_strong` | Lemma | 812 | identical: `RefinedC.Iris.heap_mapsto_alive_strong` (counterpart dictionary) |
| `heap_mapsto_alive` | Lemma | 819 | identical: `RefinedC.Iris.heap_mapsto_alive` (counterpart dictionary) |
| `alloc_global_alive` | Lemma | 828 | identical: `RefinedC.Iris.alloc_global_alive` (counterpart dictionary) |
| `alloc_alive_loc_to_block_alive` | Lemma | 836 | identical: `RefinedC.Iris.alloc_alive_loc_to_block_alive` (counterpart dictionary) |
| `alloc_alive_loc_to_valid_ptr` | Lemma | 852 | identical: `RefinedC.Iris.alloc_alive_loc_to_valid_ptr` (counterpart dictionary) |
| `heap_alloc_new_block_upd` | Lemma | 864 | identical: `RefinedC.Iris.heap_alloc_new_block_upd` (counterpart dictionary) |
| `heap_alloc_new_blocks_upd` | Lemma | 878 | identical: `RefinedC.Iris.heap_alloc_new_blocks_upd` (counterpart dictionary) |
| `heap_free_block_upd` | Lemma | 894 | identical: `RefinedC.Iris.heap_free_block_upd` (counterpart dictionary) |
| `heap_free_blocks_upd` | Lemma | 912 | identical: `RefinedC.Iris.heap_free_blocks_upd` (counterpart dictionary) |

## Source: heap.v

| Coq item | kind | line | status / Lean counterpart |
|---|---|---|---|
| `lock_state` | Inductive | 9 | port-reuse: `RefinedC.Caesium.lock_state`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `lock_state.WSt` | constructor | 9 | port-reuse: `RefinedC.Caesium.lock_state.WSt`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `lock_state.RSt` | constructor | 9 | port-reuse: `RefinedC.Caesium.lock_state.RSt`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `heap_cell` | Record | 11 | port-reuse: `RefinedC.Caesium.heap_cell`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `heap_cell.HeapCell` | constructor | 11 | port-reuse: `RefinedC.Caesium.heap_cell.HeapCell`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `heap_cell.hc_alloc_id` | field | 11 | port-reuse: `RefinedC.Caesium.heap_cell.hc_alloc_id`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `heap_cell.hc_lock_state` | field | 11 | port-reuse: `RefinedC.Caesium.heap_cell.hc_lock_state`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `heap_cell.hc_value` | field | 11 | port-reuse: `RefinedC.Caesium.heap_cell.hc_value`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `heap` | Definition | 17 | port-reuse: `RefinedC.Caesium.heap`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `heap_lookup` | Fixpoint | 24 | port-reuse: `RefinedC.Caesium.heap_lookup`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `heap_update` | Fixpoint | 36 | port-reuse: `RefinedC.Caesium.heap_update`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `heap_lookup_loc` | Definition | 50 | port-reuse: `RefinedC.Caesium.heap_lookup_loc`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `heap_alloc` | Definition | 54 | port-reuse: `RefinedC.Caesium.heap_alloc`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `heap_at` | Definition | 57 | port-reuse: `RefinedC.Caesium.heap_at`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `heap_upd` | Definition | 62 | port-reuse: `RefinedC.Caesium.heap_upd`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `heap_range_free` | Definition | 67 | port-reuse: `RefinedC.Caesium.heap_range_free`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `heap_free` | Fixpoint | 71 | port-reuse: `RefinedC.Caesium.heap_free`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `heap_lookup_inj_val` | Lemma | 79 | port-reuse: `RefinedC.Caesium.heap_lookup_inj_val`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `heap_lookup_is_Some` | Lemma | 88 | port-reuse: `RefinedC.Caesium.heap_lookup_is_Some`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `heap_update_ext` | Lemma | 98 | port-reuse: `RefinedC.Caesium.heap_update_ext`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `heap_update_lookup_not_in_range` | Lemma | 106 | port-reuse: `RefinedC.Caesium.heap_update_lookup_not_in_range`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `heap_update_lookup_in_range` | Lemma | 114 | port-reuse: `RefinedC.Caesium.heap_update_lookup_in_range`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `heap_free_delete` | Lemma | 132 | port-reuse: `RefinedC.Caesium.heap_free_delete`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `heap_upd_ext` | Lemma | 136 | port-reuse: `RefinedC.Caesium.heap_upd_ext`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `heap_at_inj_val` | Lemma | 140 | port-reuse: `RefinedC.Caesium.heap_at_inj_val`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `heap_lookup_loc_inj_val` | Lemma | 147 | port-reuse: `RefinedC.Caesium.heap_lookup_loc_inj_val`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `heap_upd_heap_at_id` | Lemma | 154 | port-reuse: `RefinedC.Caesium.heap_upd_heap_at_id`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `heap_free_lookup_in_range` | Lemma | 166 | port-reuse: `RefinedC.Caesium.heap_free_lookup_in_range`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `heap_free_lookup_not_in_range` | Lemma | 176 | port-reuse: `RefinedC.Caesium.heap_free_lookup_not_in_range`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `alloc_kind` | Inductive | 188 | port-reuse: `RefinedC.Caesium.alloc_kind`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `alloc_kind.HeapAlloc` | constructor | 188 | port-reuse: `RefinedC.Caesium.alloc_kind.HeapAlloc`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `alloc_kind.StackAlloc` | constructor | 188 | port-reuse: `RefinedC.Caesium.alloc_kind.StackAlloc`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `alloc_kind.GlobalAlloc` | constructor | 188 | port-reuse: `RefinedC.Caesium.alloc_kind.GlobalAlloc`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `allocation` | Record | 193 | port-reuse: `RefinedC.Caesium.allocation`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `allocation.Allocation` | constructor | 193 | port-reuse: `RefinedC.Caesium.allocation.Allocation`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `allocation.al_start` | field | 193 | port-reuse: `RefinedC.Caesium.allocation.al_start`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `allocation.al_len` | field | 193 | port-reuse: `RefinedC.Caesium.allocation.al_len`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `allocation.al_alive` | field | 193 | port-reuse: `RefinedC.Caesium.allocation.al_alive`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `allocation.al_kind` | field | 193 | port-reuse: `RefinedC.Caesium.allocation.al_kind`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `al_end` | Definition | 201 | port-reuse: `RefinedC.Caesium.al_end`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `allocs` | Definition | 204 | port-reuse: `RefinedC.Caesium.allocs`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `alloc_same_range` | Definition | 206 | port-reuse: `RefinedC.Caesium.alloc_same_range`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `killed` | Definition | 209 | port-reuse: `RefinedC.Caesium.killed`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `min_alloc_start` | Definition | 213 | port-reuse: `RefinedC.Caesium.min_alloc_start`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `max_alloc_end` | Definition | 217 | port-reuse: `RefinedC.Caesium.max_alloc_end`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `allocation_in_range` | Definition | 221 | port-reuse: `RefinedC.Caesium.allocation_in_range`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `elem_of_alloc` | Instance | 224 | port-reuse: `RefinedC.Caesium.elem_of_alloc`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `heap_state` | Record | 229 | port-reuse: `RefinedC.Caesium.heap_state`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `heap_state.Build_heap_state` | constructor | 229 | port-reuse: `RefinedC.Caesium.heap_state.mk`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `heap_state.hs_heap` | field | 229 | port-reuse: `RefinedC.Caesium.heap_state.hs_heap`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `heap_state.hs_allocs` | field | 229 | port-reuse: `RefinedC.Caesium.heap_state.hs_allocs`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `alloc_id_alive` | Definition | 234 | port-reuse: `RefinedC.Caesium.alloc_id_alive`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `block_alive` | Definition | 237 | port-reuse: `RefinedC.Caesium.block_alive`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `heap_state_loc_in_bounds` | Definition | 243 | port-reuse: `RefinedC.Caesium.heap_state_loc_in_bounds`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `heap_state_loc_in_bounds_has_alloc_id` | Lemma | 251 | port-reuse: `RefinedC.Caesium.heap_state_loc_in_bounds_has_alloc_id`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `valid_ptr` | Definition | 257 | port-reuse: `RefinedC.Caesium.valid_ptr`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `valid_ptr_in_allocation_range` | Lemma | 260 | port-reuse: `RefinedC.Caesium.valid_ptr_in_allocation_range`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `valid_ptr_has_alloc_id` | Lemma | 264 | port-reuse: `RefinedC.Caesium.valid_ptr_has_alloc_id`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `addr_in_range_alloc` | Definition | 268 | port-reuse: `RefinedC.Caesium.addr_in_range_alloc`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `alloc_kind_eq_dec` | Instance | 271 | port-reuse: `RefinedC.Caesium.alloc_kind_eq_dec`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `allocation_eq_dec` | Instance | 273 | port-reuse: `RefinedC.Caesium.allocation_eq_dec`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `alloc_id_alive_dec` | Instance | 275 | port-reuse: `RefinedC.Caesium.alloc_id_alive_dec`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `block_alive_dec` | Instance | 283 | port-reuse: `RefinedC.Caesium.block_alive_dec`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `heap_state_loc_in_bounds_dec` | Instance | 289 | port-reuse: `RefinedC.Caesium.heap_state_loc_in_bounds_dec`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `heap_loc_eq` | Definition | 303 | port-reuse: `RefinedC.Caesium.heap_loc_eq`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `heap_loc_eq_symmetric` | Lemma | 330 | port-reuse: `RefinedC.Caesium.heap_loc_eq_symmetric`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `heap_loc_eq_NULL_NULL` | Lemma | 337 | port-reuse: `RefinedC.Caesium.heap_loc_eq_NULL_NULL`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `heap_loc_eq_alloc_NULL` | Lemma | 341 | port-reuse: `RefinedC.Caesium.heap_loc_eq_alloc_NULL`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `heap_loc_eq_fnptr_NULL` | Lemma | 349 | port-reuse: `RefinedC.Caesium.heap_loc_eq_fnptr_NULL`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `heap_loc_eq_alloc_alloc` | Lemma | 356 | port-reuse: `RefinedC.Caesium.heap_loc_eq_alloc_alloc`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `cast_to_bool` | Definition | 370 | port-reuse: `RefinedC.Caesium.cast_to_bool`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `mem_cast` | Fixpoint | 383 | port-reuse: `RefinedC.Caesium.mem_cast`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `mem_cast_id` | Definition | 415 | port-reuse: `RefinedC.Caesium.mem_cast_id`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `mem_cast_length` | Lemma | 418 | port-reuse: `RefinedC.Caesium.mem_cast_length`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `mem_cast_id_loc` | Lemma | 440 | port-reuse: `RefinedC.Caesium.mem_cast_id_loc`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `mem_cast_id_int` | Lemma | 444 | port-reuse: `RefinedC.Caesium.mem_cast_id_int`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `mem_cast_id_bool` | Lemma | 449 | port-reuse: `RefinedC.Caesium.mem_cast_id_bool`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `mem_cast_struct_reshape` | Lemma | 454 | port-reuse: `RefinedC.Caesium.mem_cast_struct_reshape`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `alloc_new_block` | Inductive | 498 | port-reuse: `RefinedC.Caesium.alloc_new_block`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `alloc_new_block.AllocNewBlock` | constructor | 498 | port-reuse: `RefinedC.Caesium.alloc_new_block.AllocNewBlock`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `alloc_new_blocks` | Inductive | 510 | port-reuse: `RefinedC.Caesium.alloc_new_blocks`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `alloc_new_blocks.AllocNewBlock_nil` | constructor | 510 | port-reuse: `RefinedC.Caesium.alloc_new_blocks.AllocNewBlock_nil`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `alloc_new_blocks.AllocNewBlock_cons` | constructor | 510 | port-reuse: `RefinedC.Caesium.alloc_new_blocks.AllocNewBlock_cons`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `free_block` | Inductive | 518 | port-reuse: `RefinedC.Caesium.free_block`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `free_block.FreeBlock` | constructor | 518 | port-reuse: `RefinedC.Caesium.free_block.FreeBlock`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `free_blocks` | Inductive | 531 | port-reuse: `RefinedC.Caesium.free_blocks`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `free_blocks.FreeBlocks_nil` | constructor | 531 | port-reuse: `RefinedC.Caesium.free_blocks.FreeBlocks_nil`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `free_blocks.FreeBlocks_cons` | constructor | 531 | port-reuse: `RefinedC.Caesium.free_blocks.FreeBlocks_cons`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `free_block_inj` | Lemma | 539 | port-reuse: `RefinedC.Caesium.free_block_inj`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `free_blocks_inj` | Lemma | 543 | port-reuse: `RefinedC.Caesium.free_blocks_inj`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `heap_state_heap_cell_in_range_alloc` | Definition | 557 | port-reuse: `RefinedC.Caesium.heap_state_heap_cell_in_range_alloc`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `heap_state_heap_cell_alloc_alive` | Definition | 564 | port-reuse: `RefinedC.Caesium.heap_state_heap_cell_alloc_alive`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `heap_state_alloc_in_range` | Definition | 571 | port-reuse: `RefinedC.Caesium.heap_state_alloc_in_range`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `heap_state_alloc_disjoint` | Definition | 577 | port-reuse: `RefinedC.Caesium.heap_state_alloc_disjoint`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `heap_state_alloc_alive_in_heap` | Definition | 588 | port-reuse: `RefinedC.Caesium.heap_state_alloc_alive_in_heap`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `heap_state_invariant` | Definition | 595 | port-reuse: `RefinedC.Caesium.heap_state_invariant`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `heap_state_alloc_alive_free_disjoint` | Lemma | 604 | port-reuse: `RefinedC.Caesium.heap_state_alloc_alive_free_disjoint`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `alloc_new_block_invariant` | Lemma | 616 | port-reuse: `RefinedC.Caesium.alloc_new_block_invariant`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `alloc_new_blocks_invariant` | Lemma | 674 | port-reuse: `RefinedC.Caesium.alloc_new_blocks_invariant`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `free_block_invariant` | Lemma | 683 | port-reuse: `RefinedC.Caesium.free_block_invariant`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `free_blocks_invariant` | Lemma | 736 | port-reuse: `RefinedC.Caesium.free_blocks_invariant`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `heap_update_heap_cell_in_range_alloc` | Lemma | 745 | port-reuse: `RefinedC.Caesium.heap_update_heap_cell_in_range_alloc`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `heap_update_heap_cell_alloc_alive` | Lemma | 766 | port-reuse: `RefinedC.Caesium.heap_update_heap_cell_alloc_alive`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `heap_update_alloc_alive_in_heap` | Lemma | 787 | port-reuse: `RefinedC.Caesium.heap_update_alloc_alive_in_heap`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |
| `heap_update_heap_state_invariant` | Lemma | 803 | port-reuse: `RefinedC.Caesium.heap_update_heap_state_invariant`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, heap.v; no W5 transcription |

## Source: int_type.v

| Coq item | kind | line | status / Lean counterpart |
|---|---|---|---|
| `signed` | Definition | 5 | port-reuse: `RefinedC.Caesium.signed`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, int_type.v; no W5 transcription |
| `int_type` | Record | 7 | port-reuse: `RefinedC.Caesium.int_type`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, int_type.v; no W5 transcription |
| `int_type.IntType` | constructor | 7 | port-reuse: `RefinedC.Caesium.int_type.IntType`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, int_type.v; no W5 transcription |
| `int_type.it_byte_size_log` | field | 7 | port-reuse: `RefinedC.Caesium.int_type.it_byte_size_log`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, int_type.v; no W5 transcription |
| `int_type.it_signed` | field | 7 | port-reuse: `RefinedC.Caesium.int_type.it_signed`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, int_type.v; no W5 transcription |
| `int_type_dec` | Instance | 13 | port-reuse: `RefinedC.Caesium.int_type_dec`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, int_type.v; no W5 transcription |
| `bytes_per_int` | Definition | 16 | port-reuse: `RefinedC.Caesium.bytes_per_int`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, int_type.v; no W5 transcription |
| `bits_per_int` | Definition | 19 | port-reuse: `RefinedC.Caesium.bits_per_int`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, int_type.v; no W5 transcription |
| `int_modulus` | Definition | 22 | port-reuse: `RefinedC.Caesium.int_modulus`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, int_type.v; no W5 transcription |
| `int_half_modulus` | Definition | 25 | port-reuse: `RefinedC.Caesium.int_half_modulus`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, int_type.v; no W5 transcription |
| `min_int` | Definition | 29 | port-reuse: `RefinedC.Caesium.min_int`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, int_type.v; no W5 transcription |
| `max_int` | Definition | 33 | port-reuse: `RefinedC.Caesium.max_int`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, int_type.v; no W5 transcription |
| `int_elem_of_it` | Instance | 36 | port-reuse: `RefinedC.Caesium.int_elem_of_it`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, int_type.v; no W5 transcription |
| `int_elem_of_it_dec` | Instance | 39 | port-reuse: `RefinedC.Caesium.int_elem_of_it_dec`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, int_type.v; no W5 transcription |
| `it_layout` | Definition | 43 | port-reuse: `RefinedC.Caesium.it_layout`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, int_type.v; no W5 transcription |
| `i8` | Definition | 46 | port-reuse: `RefinedC.Caesium.i8`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, int_type.v; no W5 transcription |
| `u8` | Definition | 47 | port-reuse: `RefinedC.Caesium.u8`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, int_type.v; no W5 transcription |
| `i16` | Definition | 48 | port-reuse: `RefinedC.Caesium.i16`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, int_type.v; no W5 transcription |
| `u16` | Definition | 49 | port-reuse: `RefinedC.Caesium.u16`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, int_type.v; no W5 transcription |
| `i32` | Definition | 50 | port-reuse: `RefinedC.Caesium.i32`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, int_type.v; no W5 transcription |
| `u32` | Definition | 51 | port-reuse: `RefinedC.Caesium.u32`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, int_type.v; no W5 transcription |
| `i64` | Definition | 52 | port-reuse: `RefinedC.Caesium.i64`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, int_type.v; no W5 transcription |
| `u64` | Definition | 53 | port-reuse: `RefinedC.Caesium.u64`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, int_type.v; no W5 transcription |
| `bytes_per_addr_log` | Definition | 60 | port-reuse: `RefinedC.Caesium.bytes_per_addr_log`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, int_type.v; no W5 transcription |
| `bytes_per_addr` | Definition | 61 | port-reuse: `RefinedC.Caesium.bytes_per_addr`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, int_type.v; no W5 transcription |
| `void_ptr` | Definition | 63 | port-reuse: `RefinedC.Caesium.void_ptr`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, int_type.v; no W5 transcription |
| `size_t` | Definition | 66 | port-reuse: `RefinedC.Caesium.size_t`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, int_type.v; no W5 transcription |
| `ssize_t` | Definition | 67 | port-reuse: `RefinedC.Caesium.ssize_t`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, int_type.v; no W5 transcription |
| `intptr_t` | notation-abbrev | 70 | port-reuse: `RefinedC.Caesium.intptr_t`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, int_type.v; no W5 transcription |
| `ptrdiff_t` | notation-abbrev | 71 | port-reuse: `RefinedC.Caesium.ptrdiff_t`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, int_type.v; no W5 transcription |
| `uintptr_t` | notation-abbrev | 72 | port-reuse: `RefinedC.Caesium.uintptr_t`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, int_type.v; no W5 transcription |
| `bool_layout` | Definition | 74 | port-reuse: `RefinedC.Caesium.bool_layout`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, int_type.v; no W5 transcription |
| `bytes_per_int_gt_0` | Lemma | 78 | port-reuse: `RefinedC.Caesium.bytes_per_int_gt_0`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, int_type.v; no W5 transcription |
| `bits_per_int_gt_0` | Lemma | 85 | port-reuse: `RefinedC.Caesium.bits_per_int_gt_0`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, int_type.v; no W5 transcription |
| `int_modulus_twice_half_modulus` | Lemma | 92 | port-reuse: `RefinedC.Caesium.int_modulus_twice_half_modulus`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, int_type.v; no W5 transcription |
| `it_in_range_mod` | Lemma | 105 | port-reuse: `RefinedC.Caesium.it_in_range_mod`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, int_type.v; no W5 transcription |
| `min_int_le_0` | Lemma | 114 | port-reuse: `RefinedC.Caesium.min_int_le_0`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, int_type.v; no W5 transcription |
| `max_int_ge_127` | Lemma | 122 | port-reuse: `RefinedC.Caesium.max_int_ge_127`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, int_type.v; no W5 transcription |
| `int_modulus_mod_in_range` | Lemma | 131 | port-reuse: `RefinedC.Caesium.int_modulus_mod_in_range`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, int_type.v; no W5 transcription |
| `elem_of_int_type_0_to_127` | Lemma | 143 | port-reuse: `RefinedC.Caesium.elem_of_int_type_0_to_127`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, int_type.v; no W5 transcription |
| `bool_to_Z_elem_of_int_type` | Lemma | 152 | port-reuse: `RefinedC.Caesium.bool_to_Z_elem_of_int_type`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, int_type.v; no W5 transcription |

## Source: lang.v

| Coq item | kind | line | status / Lean counterpart |
|---|---|---|---|
| `label` | Definition | 9 | port-reuse: `RefinedC.Caesium.label`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `bin_op` | Inductive | 12 | port-reuse: `RefinedC.Caesium.bin_op`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `bin_op.AddOp` | constructor | 12 | port-reuse: `RefinedC.Caesium.bin_op.AddOp`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `bin_op.SubOp` | constructor | 12 | port-reuse: `RefinedC.Caesium.bin_op.SubOp`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `bin_op.MulOp` | constructor | 12 | port-reuse: `RefinedC.Caesium.bin_op.MulOp`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `bin_op.DivOp` | constructor | 12 | port-reuse: `RefinedC.Caesium.bin_op.DivOp`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `bin_op.ModOp` | constructor | 12 | port-reuse: `RefinedC.Caesium.bin_op.ModOp`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `bin_op.AndOp` | constructor | 12 | port-reuse: `RefinedC.Caesium.bin_op.AndOp`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `bin_op.OrOp` | constructor | 12 | port-reuse: `RefinedC.Caesium.bin_op.OrOp`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `bin_op.XorOp` | constructor | 12 | port-reuse: `RefinedC.Caesium.bin_op.XorOp`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `bin_op.ShlOp` | constructor | 12 | port-reuse: `RefinedC.Caesium.bin_op.ShlOp`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `bin_op.ShrOp` | constructor | 12 | port-reuse: `RefinedC.Caesium.bin_op.ShrOp`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `bin_op.EqOp` | constructor | 12 | port-reuse: `RefinedC.Caesium.bin_op.EqOp`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `bin_op.NeOp` | constructor | 12 | port-reuse: `RefinedC.Caesium.bin_op.NeOp`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `bin_op.LtOp` | constructor | 12 | port-reuse: `RefinedC.Caesium.bin_op.LtOp`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `bin_op.GtOp` | constructor | 12 | port-reuse: `RefinedC.Caesium.bin_op.GtOp`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `bin_op.LeOp` | constructor | 12 | port-reuse: `RefinedC.Caesium.bin_op.LeOp`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `bin_op.GeOp` | constructor | 12 | port-reuse: `RefinedC.Caesium.bin_op.GeOp`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `bin_op.Comma` | constructor | 12 | port-reuse: `RefinedC.Caesium.bin_op.Comma`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `bin_op.PtrOffsetOp` | constructor | 12 | port-reuse: `RefinedC.Caesium.bin_op.PtrOffsetOp`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `bin_op.PtrNegOffsetOp` | constructor | 12 | port-reuse: `RefinedC.Caesium.bin_op.PtrNegOffsetOp`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `bin_op.PtrDiffOp` | constructor | 12 | port-reuse: `RefinedC.Caesium.bin_op.PtrDiffOp`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `un_op` | Inductive | 21 | port-reuse: `RefinedC.Caesium.un_op`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `un_op.NotBoolOp` | constructor | 21 | port-reuse: `RefinedC.Caesium.un_op.NotBoolOp`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `un_op.NotIntOp` | constructor | 21 | port-reuse: `RefinedC.Caesium.un_op.NotIntOp`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `un_op.NegOp` | constructor | 21 | port-reuse: `RefinedC.Caesium.un_op.NegOp`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `un_op.CastOp` | constructor | 21 | port-reuse: `RefinedC.Caesium.un_op.CastOp`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `order` | Inductive | 23 | port-reuse: `RefinedC.Caesium.order`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `order.ScOrd` | constructor | 23 | port-reuse: `RefinedC.Caesium.order.ScOrd`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `order.Na1Ord` | constructor | 23 | port-reuse: `RefinedC.Caesium.order.Na1Ord`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `order.Na2Ord` | constructor | 23 | port-reuse: `RefinedC.Caesium.order.Na2Ord`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `expr` | Inductive | 28 | port-reuse: `RefinedC.Caesium.expr`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `expr.Var` | constructor | 28 | port-reuse: `RefinedC.Caesium.expr.Var`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `expr.Val` | constructor | 28 | port-reuse: `RefinedC.Caesium.expr.Val`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `expr.UnOp` | constructor | 28 | port-reuse: `RefinedC.Caesium.expr.UnOp`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `expr.BinOp` | constructor | 28 | port-reuse: `RefinedC.Caesium.expr.BinOp`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `expr.CopyAllocId` | constructor | 28 | port-reuse: `RefinedC.Caesium.expr.CopyAllocId`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `expr.Deref` | constructor | 28 | port-reuse: `RefinedC.Caesium.expr.Deref`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `expr.CAS` | constructor | 28 | port-reuse: `RefinedC.Caesium.expr.CAS`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `expr.Call` | constructor | 28 | port-reuse: `RefinedC.Caesium.expr.Call`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `expr.Concat` | constructor | 28 | port-reuse: `RefinedC.Caesium.expr.Concat`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `expr.IfE` | constructor | 28 | port-reuse: `RefinedC.Caesium.expr.IfE`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `expr.Alloc` | constructor | 28 | port-reuse: `RefinedC.Caesium.expr.Alloc`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `expr.SkipE` | constructor | 28 | port-reuse: `RefinedC.Caesium.expr.SkipE`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `expr.StuckE` | constructor | 28 | port-reuse: `RefinedC.Caesium.expr.StuckE`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `expr_ind` | Lemma | 45 | port-reuse: `RefinedC.Caesium.expr_ind`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `val_inj` | Instance | 68 | port-reuse: `RefinedC.Caesium.val_inj`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `stmt` | Inductive | 74 | port-reuse: `RefinedC.Caesium.stmt`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `stmt.Goto` | constructor | 74 | port-reuse: `RefinedC.Caesium.stmt.Goto`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `stmt.Return` | constructor | 74 | port-reuse: `RefinedC.Caesium.stmt.Return`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `stmt.IfS` | constructor | 74 | port-reuse: `RefinedC.Caesium.stmt.IfS`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `stmt.Switch` | constructor | 74 | port-reuse: `RefinedC.Caesium.stmt.Switch`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `stmt.Assign` | constructor | 74 | port-reuse: `RefinedC.Caesium.stmt.Assign`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `stmt.Free` | constructor | 74 | port-reuse: `RefinedC.Caesium.stmt.Free`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `stmt.SkipS` | constructor | 74 | port-reuse: `RefinedC.Caesium.stmt.SkipS`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `stmt.StuckS` | constructor | 74 | port-reuse: `RefinedC.Caesium.stmt.StuckS`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `stmt.ExprS` | constructor | 74 | port-reuse: `RefinedC.Caesium.stmt.ExprS`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `function` | Record | 90 | port-reuse: `RefinedC.Caesium.function`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `function.Build_function` | constructor | 90 | port-reuse: `RefinedC.Caesium.function.mk`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `function.f_args` | field | 90 | port-reuse: `RefinedC.Caesium.function.f_args`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `function.f_local_vars` | field | 90 | port-reuse: `RefinedC.Caesium.function.f_local_vars`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `function.f_code` | field | 90 | port-reuse: `RefinedC.Caesium.function.f_code`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `function.f_init` | field | 90 | port-reuse: `RefinedC.Caesium.function.f_init`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `state` | Record | 99 | port-reuse: `RefinedC.Caesium.state`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `state.Build_state` | constructor | 99 | port-reuse: `RefinedC.Caesium.state.mk`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `state.st_heap` | field | 99 | port-reuse: `RefinedC.Caesium.state.st_heap`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `state.st_fntbl` | field | 99 | port-reuse: `RefinedC.Caesium.state.st_fntbl`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `heap_fmap` | Definition | 104 | port-reuse: `RefinedC.Caesium.heap_fmap`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `runtime_function` | Record | 109 | port-reuse: `RefinedC.Caesium.runtime_function`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `runtime_function.Build_runtime_function` | constructor | 109 | port-reuse: `RefinedC.Caesium.runtime_function.mk`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `runtime_function.rf_fn` | field | 109 | port-reuse: `RefinedC.Caesium.runtime_function.rf_fn`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `runtime_function.rf_locs` | field | 109 | port-reuse: `RefinedC.Caesium.runtime_function.rf_locs`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `runtime_expr` | Inductive | 117 | port-reuse: `RefinedC.Caesium.runtime_expr`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `runtime_expr.Expr` | constructor | 117 | port-reuse: `RefinedC.Caesium.runtime_expr.Expr`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `runtime_expr.Stmt` | constructor | 117 | port-reuse: `RefinedC.Caesium.runtime_expr.Stmt`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `runtime_expr.AllocFailed` | constructor | 117 | port-reuse: `RefinedC.Caesium.runtime_expr.AllocFailed`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `rtexpr` | Inductive | 117 | port-reuse: `RefinedC.Caesium.rtexpr`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `rtexpr.RTVar` | constructor | 117 | port-reuse: `RefinedC.Caesium.rtexpr.RTVar`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `rtexpr.RTVal` | constructor | 117 | port-reuse: `RefinedC.Caesium.rtexpr.RTVal`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `rtexpr.RTUnOp` | constructor | 117 | port-reuse: `RefinedC.Caesium.rtexpr.RTUnOp`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `rtexpr.RTBinOp` | constructor | 117 | port-reuse: `RefinedC.Caesium.rtexpr.RTBinOp`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `rtexpr.RTCopyAllocId` | constructor | 117 | port-reuse: `RefinedC.Caesium.rtexpr.RTCopyAllocId`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `rtexpr.RTDeref` | constructor | 117 | port-reuse: `RefinedC.Caesium.rtexpr.RTDeref`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `rtexpr.RTCall` | constructor | 117 | port-reuse: `RefinedC.Caesium.rtexpr.RTCall`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `rtexpr.RTCAS` | constructor | 117 | port-reuse: `RefinedC.Caesium.rtexpr.RTCAS`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `rtexpr.RTConcat` | constructor | 117 | port-reuse: `RefinedC.Caesium.rtexpr.RTConcat`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `rtexpr.RTAlloc` | constructor | 117 | port-reuse: `RefinedC.Caesium.rtexpr.RTAlloc`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `rtexpr.RTIfE` | constructor | 117 | port-reuse: `RefinedC.Caesium.rtexpr.RTIfE`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `rtexpr.RTSkipE` | constructor | 117 | port-reuse: `RefinedC.Caesium.rtexpr.RTSkipE`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `rtexpr.RTStuckE` | constructor | 117 | port-reuse: `RefinedC.Caesium.rtexpr.RTStuckE`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `rtstmt` | Inductive | 117 | port-reuse: `RefinedC.Caesium.rtstmt`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `rtstmt.RTGoto` | constructor | 117 | port-reuse: `RefinedC.Caesium.rtstmt.RTGoto`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `rtstmt.RTReturn` | constructor | 117 | port-reuse: `RefinedC.Caesium.rtstmt.RTReturn`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `rtstmt.RTIfS` | constructor | 117 | port-reuse: `RefinedC.Caesium.rtstmt.RTIfS`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `rtstmt.RTSwitch` | constructor | 117 | port-reuse: `RefinedC.Caesium.rtstmt.RTSwitch`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `rtstmt.RTAssign` | constructor | 117 | port-reuse: `RefinedC.Caesium.rtstmt.RTAssign`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `rtstmt.RTFree` | constructor | 117 | port-reuse: `RefinedC.Caesium.rtstmt.RTFree`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `rtstmt.RTSkipS` | constructor | 117 | port-reuse: `RefinedC.Caesium.rtstmt.RTSkipS`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `rtstmt.RTStuckS` | constructor | 117 | port-reuse: `RefinedC.Caesium.rtstmt.RTStuckS`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `rtstmt.RTExprS` | constructor | 117 | port-reuse: `RefinedC.Caesium.rtstmt.RTExprS`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `to_rtexpr` | Fixpoint | 147 | port-reuse: `RefinedC.Caesium.to_rtexpr`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `coerce_rtexpr` | Definition | 163 | port-reuse: `RefinedC.Caesium.coerce_rtexpr`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `to_rtstmt` | Definition | 166 | port-reuse: `RefinedC.Caesium.to_rtstmt`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `to_rtexpr_inj` | Instance | 179 | port-reuse: `RefinedC.Caesium.to_rtexpr_inj`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `to_rtstmt_inj` | Instance | 190 | port-reuse: `RefinedC.Caesium.to_rtstmt_inj`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `subst` | Fixpoint | 196 | port-reuse: `RefinedC.Caesium.subst`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `subst_l` | Fixpoint | 213 | port-reuse: `RefinedC.Caesium.subst_l`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `subst_stmt` | Fixpoint | 219 | port-reuse: `RefinedC.Caesium.subst_stmt`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `subst_function` | Definition | 232 | port-reuse: `RefinedC.Caesium.subst_function`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `eval_bin_op` | Inductive | 240 | port-reuse: `RefinedC.Caesium.eval_bin_op`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `eval_bin_op.PtrOffsetOpIP` | constructor | 240 | port-reuse: `RefinedC.Caesium.eval_bin_op.PtrOffsetOpIP`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `eval_bin_op.PtrNegOffsetOpIP` | constructor | 240 | port-reuse: `RefinedC.Caesium.eval_bin_op.PtrNegOffsetOpIP`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `eval_bin_op.PtrDiffOpPP` | constructor | 240 | port-reuse: `RefinedC.Caesium.eval_bin_op.PtrDiffOpPP`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `eval_bin_op.CmpOpPP` | constructor | 240 | port-reuse: `RefinedC.Caesium.eval_bin_op.CmpOpPP`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `eval_bin_op.RelOpPP` | constructor | 240 | port-reuse: `RefinedC.Caesium.eval_bin_op.RelOpPP`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `eval_bin_op.RelOpII` | constructor | 240 | port-reuse: `RefinedC.Caesium.eval_bin_op.RelOpII`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `eval_bin_op.ArithOpII` | constructor | 240 | upstream-bug-fixed: `RefinedC.Caesium.eval_bin_op.ArithOpII`; different: policy A1 (signed remainder), quotient representability; witness `tests/suite/undefined/08-overflow_mod.undef.c`, tray 2026-11-01 / draft 04; driver-aligned: policy B1 (arithmetic signed right shift), witness `frontend/tests/differential/w18_negative_right_shift.c` (ratified `[USER 2026-11-01]` at b04b29a8, landed at 688e83d4) |
| `eval_bin_op.CommaOp` | constructor | 240 | port-reuse: `RefinedC.Caesium.eval_bin_op.CommaOp`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `eval_un_op` | Inductive | 340 | port-reuse: `RefinedC.Caesium.eval_un_op`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `eval_un_op.CastOpII` | constructor | 340 | port-reuse: `RefinedC.Caesium.eval_un_op.CastOpII`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `eval_un_op.CastOpPP` | constructor | 340 | port-reuse: `RefinedC.Caesium.eval_un_op.CastOpPP`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `eval_un_op.CastOpPI` | constructor | 340 | port-reuse: `RefinedC.Caesium.eval_un_op.CastOpPI`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `eval_un_op.CastOpPIFn` | constructor | 340 | port-reuse: `RefinedC.Caesium.eval_un_op.CastOpPIFn`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `eval_un_op.CastOpPINull` | constructor | 340 | port-reuse: `RefinedC.Caesium.eval_un_op.CastOpPINull`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `eval_un_op.CastOpIP` | constructor | 340 | port-reuse: `RefinedC.Caesium.eval_un_op.CastOpIP`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `eval_un_op.CastOpB` | constructor | 340 | port-reuse: `RefinedC.Caesium.eval_un_op.CastOpB`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `eval_un_op.CastOpBI` | constructor | 340 | port-reuse: `RefinedC.Caesium.eval_un_op.CastOpBI`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `eval_un_op.NegOpI` | constructor | 340 | port-reuse: `RefinedC.Caesium.eval_un_op.NegOpI`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `eval_un_op.NotIntOpI` | constructor | 340 | port-reuse: `RefinedC.Caesium.eval_un_op.NotIntOpI`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `expr_step` | Inductive | 397 | port-reuse: `RefinedC.Caesium.expr_step`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `expr_step.SkipES` | constructor | 397 | port-reuse: `RefinedC.Caesium.expr_step.SkipES`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `expr_step.UnOpS` | constructor | 397 | port-reuse: `RefinedC.Caesium.expr_step.UnOpS`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `expr_step.BinOpS` | constructor | 397 | port-reuse: `RefinedC.Caesium.expr_step.BinOpS`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `expr_step.DerefS` | constructor | 397 | port-reuse: `RefinedC.Caesium.expr_step.DerefS`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `expr_step.CasFailS` | constructor | 397 | port-reuse: `RefinedC.Caesium.expr_step.CasFailS`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `expr_step.CasSucS` | constructor | 397 | port-reuse: `RefinedC.Caesium.expr_step.CasSucS`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `expr_step.CallS` | constructor | 397 | port-reuse: `RefinedC.Caesium.expr_step.CallS`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `expr_step.CallFailS` | constructor | 397 | port-reuse: `RefinedC.Caesium.expr_step.CallFailS`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `expr_step.ConcatS` | constructor | 397 | port-reuse: `RefinedC.Caesium.expr_step.ConcatS`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `expr_step.CopyAllocIdS` | constructor | 397 | port-reuse: `RefinedC.Caesium.expr_step.CopyAllocIdS`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `expr_step.IfES` | constructor | 397 | port-reuse: `RefinedC.Caesium.expr_step.IfES`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `expr_step.AllocS` | constructor | 397 | port-reuse: `RefinedC.Caesium.expr_step.AllocS`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `expr_step.AllocFailS` | constructor | 397 | port-reuse: `RefinedC.Caesium.expr_step.AllocFailS`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `stmt_step` | Inductive | 499 | port-reuse: `RefinedC.Caesium.stmt_step`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `stmt_step.AssignS` | constructor | 499 | port-reuse: `RefinedC.Caesium.stmt_step.AssignS`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `stmt_step.IfSS` | constructor | 499 | port-reuse: `RefinedC.Caesium.stmt_step.IfSS`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `stmt_step.SwitchS` | constructor | 499 | port-reuse: `RefinedC.Caesium.stmt_step.SwitchS`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `stmt_step.GotoS` | constructor | 499 | port-reuse: `RefinedC.Caesium.stmt_step.GotoS`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `stmt_step.ReturnS` | constructor | 499 | port-reuse: `RefinedC.Caesium.stmt_step.ReturnS`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `stmt_step.FreeS` | constructor | 499 | port-reuse: `RefinedC.Caesium.stmt_step.FreeS`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `stmt_step.SkipSS` | constructor | 499 | port-reuse: `RefinedC.Caesium.stmt_step.SkipSS`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `stmt_step.ExprSS` | constructor | 499 | port-reuse: `RefinedC.Caesium.stmt_step.ExprSS`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `runtime_step` | Inductive | 535 | port-reuse: `RefinedC.Caesium.runtime_step`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `runtime_step.ExprStep` | constructor | 535 | port-reuse: `RefinedC.Caesium.runtime_step.ExprStep`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `runtime_step.StmtStep` | constructor | 535 | port-reuse: `RefinedC.Caesium.runtime_step.StmtStep`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `runtime_step.AllocFailedStep` | constructor | 535 | port-reuse: `RefinedC.Caesium.runtime_step.AllocFailedStep`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `expr_step_preserves_invariant` | Lemma | 546 | port-reuse: `RefinedC.Caesium.expr_step_preserves_invariant`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `stmt_step_preserves_invariant` | Lemma | 559 | port-reuse: `RefinedC.Caesium.stmt_step_preserves_invariant`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `runtime_step_preserves_invariant` | Lemma | 574 | port-reuse: `RefinedC.Caesium.runtime_step_preserves_invariant`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `expr_ectx` | Inductive | 586 | port-reuse: `RefinedC.Caesium.expr_ectx`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `expr_ectx.UnOpCtx` | constructor | 586 | port-reuse: `RefinedC.Caesium.expr_ectx.UnOpCtx`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `expr_ectx.BinOpLCtx` | constructor | 586 | port-reuse: `RefinedC.Caesium.expr_ectx.BinOpLCtx`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `expr_ectx.BinOpRCtx` | constructor | 586 | port-reuse: `RefinedC.Caesium.expr_ectx.BinOpRCtx`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `expr_ectx.CopyAllocIdLCtx` | constructor | 586 | port-reuse: `RefinedC.Caesium.expr_ectx.CopyAllocIdLCtx`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `expr_ectx.CopyAllocIdRCtx` | constructor | 586 | port-reuse: `RefinedC.Caesium.expr_ectx.CopyAllocIdRCtx`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `expr_ectx.DerefCtx` | constructor | 586 | port-reuse: `RefinedC.Caesium.expr_ectx.DerefCtx`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `expr_ectx.CallLCtx` | constructor | 586 | port-reuse: `RefinedC.Caesium.expr_ectx.CallLCtx`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `expr_ectx.CallRCtx` | constructor | 586 | port-reuse: `RefinedC.Caesium.expr_ectx.CallRCtx`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `expr_ectx.CASLCtx` | constructor | 586 | port-reuse: `RefinedC.Caesium.expr_ectx.CASLCtx`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `expr_ectx.CASMCtx` | constructor | 586 | port-reuse: `RefinedC.Caesium.expr_ectx.CASMCtx`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `expr_ectx.CASRCtx` | constructor | 586 | port-reuse: `RefinedC.Caesium.expr_ectx.CASRCtx`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `expr_ectx.ConcatCtx` | constructor | 586 | port-reuse: `RefinedC.Caesium.expr_ectx.ConcatCtx`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `expr_ectx.IfECtx` | constructor | 586 | port-reuse: `RefinedC.Caesium.expr_ectx.IfECtx`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `expr_ectx.AllocCtx` | constructor | 586 | port-reuse: `RefinedC.Caesium.expr_ectx.AllocCtx`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `expr_ectx.SkipECtx` | constructor | 586 | port-reuse: `RefinedC.Caesium.expr_ectx.SkipECtx`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `expr_fill_item` | Definition | 604 | port-reuse: `RefinedC.Caesium.expr_fill_item`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `stmt_ectx` | Inductive | 624 | port-reuse: `RefinedC.Caesium.stmt_ectx`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `stmt_ectx.AssignRCtx` | constructor | 624 | port-reuse: `RefinedC.Caesium.stmt_ectx.AssignRCtx`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `stmt_ectx.AssignLCtx` | constructor | 624 | port-reuse: `RefinedC.Caesium.stmt_ectx.AssignLCtx`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `stmt_ectx.ReturnCtx` | constructor | 624 | port-reuse: `RefinedC.Caesium.stmt_ectx.ReturnCtx`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `stmt_ectx.FreeCtx` | constructor | 624 | port-reuse: `RefinedC.Caesium.stmt_ectx.FreeCtx`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `stmt_ectx.IfSCtx` | constructor | 624 | port-reuse: `RefinedC.Caesium.stmt_ectx.IfSCtx`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `stmt_ectx.SwitchCtx` | constructor | 624 | port-reuse: `RefinedC.Caesium.stmt_ectx.SwitchCtx`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `stmt_ectx.ExprSCtx` | constructor | 624 | port-reuse: `RefinedC.Caesium.stmt_ectx.ExprSCtx`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `stmt_fill_item` | Definition | 635 | port-reuse: `RefinedC.Caesium.stmt_fill_item`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `to_val` | Definition | 645 | port-reuse: `RefinedC.Caesium.to_val`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `of_val` | Definition | 651 | port-reuse: `RefinedC.Caesium.of_val`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `lang_ectx` | Inductive | 653 | port-reuse: `RefinedC.Caesium.lang_ectx`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `lang_ectx.ExprCtx` | constructor | 653 | port-reuse: `RefinedC.Caesium.lang_ectx.ExprCtx`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `lang_ectx.StmtCtx` | constructor | 653 | port-reuse: `RefinedC.Caesium.lang_ectx.StmtCtx`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `lang_fill_item` | Definition | 657 | port-reuse: `RefinedC.Caesium.lang_fill_item`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `list_expr_val_eq_inv` | Lemma | 663 | port-reuse: `RefinedC.Caesium.list_expr_val_eq_inv`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `list_expr_val_eq_false` | Lemma | 675 | port-reuse: `RefinedC.Caesium.list_expr_val_eq_false`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `of_to_val` | Lemma | 681 | port-reuse: `RefinedC.Caesium.of_to_val`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `val_stuck` | Lemma | 684 | port-reuse: `RefinedC.Caesium.val_stuck`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `fill_item_inj` | Instance | 688 | port-reuse: `RefinedC.Caesium.fill_item_inj`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `fill_item_val` | Lemma | 691 | port-reuse: `RefinedC.Caesium.fill_item_val`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `fill_item_no_val_inj` | Lemma | 695 | port-reuse: `RefinedC.Caesium.fill_item_no_val_inj`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `expr_ctx_step_val` | Lemma | 704 | port-reuse: `RefinedC.Caesium.expr_ctx_step_val`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `c_lang_mixin` | Lemma | 714 | identical: `RefinedC.Iris.c_lang_mixin` (counterpart dictionary) |
| `c_ectxi_lang` | Canonical Structure | 718 | identical: `RefinedC.Iris.c_ectxi_lang` (counterpart dictionary) |
| `c_ectx_lang` | Canonical Structure | 719 | identical: `RefinedC.Iris.c_ectx_lang` (counterpart dictionary) |
| `c_lang` | Canonical Structure | 720 | identical: `RefinedC.Iris.c_lang` (counterpart dictionary) |
| `mbyte_inhabited` | Instance | 724 | port-reuse: `RefinedC.Caesium.mbyte_inhabited`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `val_inhabited` | Instance | 725 | port-reuse: `RefinedC.Caesium.val_inhabited`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `expr_inhabited` | Instance | 726 | port-reuse: `RefinedC.Caesium.expr_inhabited`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `stmt_inhabited` | Instance | 727 | port-reuse: `RefinedC.Caesium.stmt_inhabited`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `function_inhabited` | Instance | 728 | port-reuse: `RefinedC.Caesium.function_inhabited`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `heap_state_inhabited` | Instance | 730 | port-reuse: `RefinedC.Caesium.heap_state_inhabited`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `state_inhabited` | Instance | 732 | port-reuse: `RefinedC.Caesium.state_inhabited`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, lang.v; no W5 transcription |
| `mbyteO` | Canonical Structure | 735 | identical: `RefinedC.Iris.mbyteO` (counterpart dictionary) |
| `functionO` | Canonical Structure | 736 | identical: `RefinedC.Iris.functionO` (counterpart dictionary) |
| `locO` | Canonical Structure | 737 | identical: `RefinedC.Iris.locO` (counterpart dictionary) |
| `alloc_idO` | Canonical Structure | 738 | identical: `RefinedC.Iris.alloc_idO` (counterpart dictionary) |
| `layoutO` | Canonical Structure | 739 | identical: `RefinedC.Iris.layoutO` (counterpart dictionary) |
| `valO` | Canonical Structure | 740 | identical: `RefinedC.Iris.valO` (counterpart dictionary) |
| `exprO` | Canonical Structure | 741 | identical: `RefinedC.Iris.exprO` (counterpart dictionary) |
| `allocationO` | Canonical Structure | 742 | identical: `RefinedC.Iris.allocationO` (counterpart dictionary) |

## Source: layout.v

| Coq item | kind | line | status / Lean counterpart |
|---|---|---|---|
| `layout` | Record | 5 | port-reuse: `RefinedC.Caesium.layout`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, layout.v; no W5 transcription |
| `layout.Layout` | constructor | 5 | port-reuse: `RefinedC.Caesium.layout.Layout`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, layout.v; no W5 transcription |
| `layout.ly_size` | field | 5 | port-reuse: `RefinedC.Caesium.layout.ly_size`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, layout.v; no W5 transcription |
| `layout.ly_align_log` | field | 5 | port-reuse: `RefinedC.Caesium.layout.ly_align_log`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, layout.v; no W5 transcription |
| `sizeof` | Definition | 11 | port-reuse: `RefinedC.Caesium.sizeof`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, layout.v; no W5 transcription |
| `ly_align` | Definition | 12 | port-reuse: `RefinedC.Caesium.ly_align`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, layout.v; no W5 transcription |
| `layout_dec_eq` | Instance | 14 | port-reuse: `RefinedC.Caesium.layout_dec_eq`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, layout.v; no W5 transcription |
| `layout_inhabited` | Instance | 17 | port-reuse: `RefinedC.Caesium.layout_inhabited`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, layout.v; no W5 transcription |
| `layout_countable` | Instance | 20 | port-reuse: `RefinedC.Caesium.layout_countable`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, layout.v; no W5 transcription |
| `layout_le` | Instance | 27 | port-reuse: `RefinedC.Caesium.layout_le`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, layout.v; no W5 transcription |
| `layout_le_po` | Instance | 31 | port-reuse: `RefinedC.Caesium.layout_le_po`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, layout.v; no W5 transcription |
| `ly_offset` | Definition | 36 | port-reuse: `RefinedC.Caesium.ly_offset`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, layout.v; no W5 transcription |
| `ly_set_size` | Definition | 44 | port-reuse: `RefinedC.Caesium.ly_set_size`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, layout.v; no W5 transcription |
| `ly_mult` | Definition | 49 | port-reuse: `RefinedC.Caesium.ly_mult`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, layout.v; no W5 transcription |
| `ly_with_align` | Definition | 54 | port-reuse: `RefinedC.Caesium.ly_with_align`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, layout.v; no W5 transcription |
| `max_align_log` | Definition | 64 | port-reuse: `RefinedC.Caesium.max_align_log`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, layout.v; no W5 transcription |
| `ly_max_align` | Definition | 66 | port-reuse: `RefinedC.Caesium.ly_max_align`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, layout.v; no W5 transcription |
| `layout_wf` | Definition | 71 | port-reuse: `RefinedC.Caesium.layout_wf`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, layout.v; no W5 transcription |
| `layout_wf_mod` | Lemma | 73 | port-reuse: `RefinedC.Caesium.layout_wf_mod`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, layout.v; no W5 transcription |
| `LayoutWf` | Class | 80 | port-reuse: `RefinedC.Caesium.LayoutWf`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, layout.v; no W5 transcription |
| `LayoutWf.layout_wf_wf` | field | 80 | port-reuse: `RefinedC.Caesium.LayoutWf.layout_wf_wf`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, layout.v; no W5 transcription |
| `LayoutEq` | Class | 84 | port-reuse: `RefinedC.Caesium.LayoutEq`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, layout.v; no W5 transcription |
| `LayoutEq.layout_eq` | field | 84 | port-reuse: `RefinedC.Caesium.LayoutEq.layout_eq`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, layout.v; no W5 transcription |
| `void_layout` | Definition | 97 | port-reuse: `RefinedC.Caesium.void_layout`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, layout.v; no W5 transcription |
| `mk_array_layout` | Definition | 99 | port-reuse: `RefinedC.Caesium.mk_array_layout`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, layout.v; no W5 transcription |
| `ly_align_log_ly_align_eq_iff` | Lemma | 104 | port-reuse: `RefinedC.Caesium.ly_align_log_ly_align_eq_iff`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, layout.v; no W5 transcription |
| `ly_align_log_ly_align_le_iff` | Lemma | 108 | port-reuse: `RefinedC.Caesium.ly_align_log_ly_align_le_iff`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, layout.v; no W5 transcription |
| `ly_size_ly_with_align` | Lemma | 112 | port-reuse: `RefinedC.Caesium.ly_size_ly_with_align`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, layout.v; no W5 transcription |
| `ly_align_ly_with_align` | Lemma | 116 | port-reuse: `RefinedC.Caesium.ly_align_ly_with_align`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, layout.v; no W5 transcription |
| `ly_align_ly_offset` | Lemma | 120 | port-reuse: `RefinedC.Caesium.ly_align_ly_offset`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, layout.v; no W5 transcription |
| `ly_size_ly_set_size` | Lemma | 128 | port-reuse: `RefinedC.Caesium.ly_size_ly_set_size`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, layout.v; no W5 transcription |
| `ly_align_ly_set_size` | Lemma | 132 | port-reuse: `RefinedC.Caesium.ly_align_ly_set_size`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, layout.v; no W5 transcription |

## Source: lifting.v

| Coq item | kind | line | status / Lean counterpart |
|---|---|---|---|
| `refinedcG` | Class | 9 | identical: `RefinedC.Iris.RefinedCG` (counterpart dictionary) |
| `refinedcG.refinedcG_invG` | field | 9 | identical: `RefinedC.Iris.RefinedCG.invG` (counterpart dictionary) |
| `refinedcG.refinedcG_gen_heapG` | field | 9 | identical: `RefinedC.Iris.RefinedCG.heapG` (counterpart dictionary) |
| `c_irisG` | Instance | 14 | adapted: `RefinedC.Iris.caesiumIrisG`; the candidate separates state interpretation and language instances; caesiumStateInterp supplies the same physical authority, with its explicit later-credit interface |
| `into_val_val` | Instance | 23 | identical: `RefinedC.Iris.into_val_val` (counterpart dictionary); cost 0 (`priority := 1001 - 0`) |
| `wp_expr_wp` | Instance | 26 | adapted: `RefinedC.Caesium.to_rtexpr`; the source expression-WP instance is replaced by explicit embedding into runtime_expr at every use; there is no second WP language instance |
| `solve_atomic` | Ltac | 34 | deferred: Lithium registration/tactic machinery; hand-built derivations use the underlying logical rules |
| `cas_atomic` | Instance | 39 | identical: `RefinedC.Iris.cas_atomic` (counterpart dictionary); cost 0 (`priority := 1001 - 0`) |
| `skipe_atomic` | Instance | 41 | identical: `RefinedC.Iris.skipe_atomic` (counterpart dictionary); cost 0 (`priority := 1001 - 0`) |
| `deref_atomic` | Instance | 43 | identical: `RefinedC.Iris.deref_atomic` (counterpart dictionary); cost 0 (`priority := 1001 - 0`) |
| `use_atomic` | Instance | 45 | identical: `RefinedC.Iris.use_atomic` (counterpart dictionary); cost 0 (`priority := 1001 - 0`) |
| `wp_alloc_failed` | Lemma | 52 | identical: `RefinedC.Iris.wp_alloc_failed` (counterpart dictionary) |
| `wp_c_lift_step_fupd` | Lemma | 61 | identical: `RefinedC.Iris.wp_c_lift_step_fupd` (counterpart dictionary) |
| `wp_lift_expr_step_fupd` | Lemma | 89 | identical: `RefinedC.Iris.wp_lift_expr_step_fupd` (counterpart dictionary) |
| `wp_lift_stmt_step_fupd` | Lemma | 98 | identical: `RefinedC.Iris.wp_lift_stmt_step_fupd` (counterpart dictionary) |
| `wp_c_lift_step` | Lemma | 106 | identical: `RefinedC.Iris.wp_c_lift_step` (counterpart dictionary) |
| `wp_lift_expr_step` | Lemma | 123 | identical: `RefinedC.Iris.wp_lift_expr_step` (counterpart dictionary) |
| `wp_lift_stmt_step` | Lemma | 132 | identical: `RefinedC.Iris.wp_lift_stmt_step` (counterpart dictionary) |
| `wp_binop` | Lemma | 146 | identical: `RefinedC.Iris.wp_binop` (counterpart dictionary) |
| `wp_binop_det` | Lemma | 162 | identical: `RefinedC.Iris.wp_binop_det` (counterpart dictionary) |
| `wp_binop_det_pure` | Lemma | 174 | identical: `RefinedC.Iris.wp_binop_det_pure` (counterpart dictionary) |
| `wp_unop` | Lemma | 184 | identical: `RefinedC.Iris.wp_unop` (counterpart dictionary) |
| `wp_unop_det` | Lemma | 200 | identical: `RefinedC.Iris.wp_unop_det` (counterpart dictionary) |
| `wp_unop_det_pure` | Lemma | 212 | identical: `RefinedC.Iris.wp_unop_det_pure` (counterpart dictionary) |
| `wp_deref` | Lemma | 222 | identical: `RefinedC.Iris.wp_deref` (counterpart dictionary) |
| `wp_cas_fail` | Lemma | 275 | identical: `RefinedC.Iris.wp_cas_fail` (counterpart dictionary) |
| `wp_cas_suc` | Lemma | 306 | identical: `RefinedC.Iris.wp_cas_suc` (counterpart dictionary) |
| `wp_neg_int` | Lemma | 337 | identical: `RefinedC.Iris.wp_neg_int` (counterpart dictionary) |
| `wp_cast_int` | Lemma | 349 | identical: `RefinedC.Iris.wp_cast_int` (counterpart dictionary) |
| `wp_cast_loc` | Lemma | 361 | identical: `RefinedC.Iris.wp_cast_loc` (counterpart dictionary) |
| `wp_cast_bool_int` | Lemma | 372 | identical: `RefinedC.Iris.wp_cast_bool_int` (counterpart dictionary) |
| `wp_cast_ptr_int` | Lemma | 384 | identical: `RefinedC.Iris.wp_cast_ptr_int` (counterpart dictionary) |
| `wp_cast_null_int` | Lemma | 405 | identical: `RefinedC.Iris.wp_cast_null_int` (counterpart dictionary) |
| `wp_cast_int_ptr_weak` | Lemma | 420 | identical: `RefinedC.Iris.wp_cast_int_ptr_weak` (counterpart dictionary) |
| `wp_cast_int_ptr_alive` | Lemma | 436 | identical: `RefinedC.Iris.wp_cast_int_ptr_alive` (counterpart dictionary) |
| `wp_cast_int_null` | Lemma | 457 | identical: `RefinedC.Iris.wp_cast_int_null` (counterpart dictionary) |
| `wp_cast_int_bool` | Lemma | 473 | identical: `RefinedC.Iris.wp_cast_int_bool` (counterpart dictionary) |
| `wp_cast_NULL_bool` | Lemma | 486 | identical: `RefinedC.Iris.wp_cast_NULL_bool` (counterpart dictionary) |
| `wp_cast_ptr_bool` | Lemma | 500 | identical: `RefinedC.Iris.wp_cast_ptr_bool` (counterpart dictionary) |
| `wp_copy_alloc_id` | Lemma | 520 | identical: `RefinedC.Iris.wp_copy_alloc_id` (counterpart dictionary) |
| `int_arithop_result` | Definition | 540 | identical: `RefinedC.Iris.int_arithop_result` (counterpart dictionary) |
| `int_arithop_sidecond` | Definition | 555 | upstream-bug-fixed: `RefinedC.Iris.int_arithop_sidecond`; different: policy A1 (signed remainder), quotient representability; witness `tests/suite/undefined/08-overflow_mod.undef.c`, tray 2026-11-01 / draft 04 |
| `bitwise_op_result_in_range` | Lemma | 570 | identical: `RefinedC.Iris.bitwise_op_result_in_range` (counterpart dictionary) |
| `int_arithop_result_in_range` | Lemma | 598 | upstream-bug-fixed: `RefinedC.Iris.int_arithop_result_in_range`; different: policy A1 (signed remainder), quotient representability; witness `tests/suite/undefined/08-overflow_mod.undef.c`, tray 2026-11-01 / draft 04 |
| `wp_int_arithop` | Lemma | 632 | upstream-bug-fixed: `RefinedC.Iris.wp_int_arithop`; different: policy A1 (signed remainder), quotient representability; witness `tests/suite/undefined/08-overflow_mod.undef.c`, tray 2026-11-01 / draft 04 |
| `wp_ptr_relop` | Lemma | 656 | identical: `RefinedC.Iris.wp_ptr_relop` (counterpart dictionary) |
| `wp_ptr_offset` | Lemma | 697 | identical: `RefinedC.Iris.wp_ptr_offset` (counterpart dictionary) |
| `wp_ptr_neg_offset` | Lemma | 716 | identical: `RefinedC.Iris.wp_ptr_neg_offset` (counterpart dictionary) |
| `wp_ptr_diff` | Lemma | 735 | identical: `RefinedC.Iris.wp_ptr_diff` (counterpart dictionary) |
| `wp_get_member` | Lemma | 767 | identical: `RefinedC.Iris.wp_get_member` (counterpart dictionary) |
| `wp_get_member_union` | Lemma | 785 | identical: `RefinedC.Iris.wp_get_member_union` (counterpart dictionary) |
| `wp_offset_of` | Lemma | 798 | identical: `RefinedC.Iris.wp_offset_of` (counterpart dictionary) |
| `wp_offset_of_union` | Lemma | 813 | identical: `RefinedC.Iris.wp_offset_of_union` (counterpart dictionary) |
| `wp_if_int` | Lemma | 817 | identical: `RefinedC.Iris.wp_if_int` (counterpart dictionary) |
| `wp_if_bool` | Lemma | 830 | identical: `RefinedC.Iris.wp_if_bool` (counterpart dictionary) |
| `wp_if_precond` | Definition | 842 | identical: `RefinedC.Iris.wp_if_precond` (counterpart dictionary) |
| `wp_if_precond_null` | Lemma | 845 | identical: `RefinedC.Iris.wp_if_precond_null` (counterpart dictionary) |
| `wp_if_precond_alloc` | Lemma | 849 | identical: `RefinedC.Iris.wp_if_precond_alloc` (counterpart dictionary) |
| `wp_if_precond_heap_loc_eq` | Lemma | 857 | identical: `RefinedC.Iris.wp_if_precond_heap_loc_eq` (counterpart dictionary) |
| `wp_if_ptr` | Lemma | 869 | identical: `RefinedC.Iris.wp_if_ptr` (counterpart dictionary) |
| `wp_skip` | Lemma | 884 | identical: `RefinedC.Iris.wp_skip` (counterpart dictionary) |
| `wp_concat` | Lemma | 894 | identical: `RefinedC.Iris.wp_concat` (counterpart dictionary) |
| `wps_concat_bind_ind` | Lemma | 905 | identical: `RefinedC.Iris.wp_concat_bind_ind` (counterpart dictionary) |
| `wp_concat_bind` | Lemma | 926 | identical: `RefinedC.Iris.wp_concat_bind` (counterpart dictionary) |
| `wp_struct_init` | Lemma | 932 | identical: `RefinedC.Iris.wp_struct_init` (counterpart dictionary) |
| `wp_call_bind_ind` | Lemma | 945 | identical: `RefinedC.Iris.wp_call_bind_ind` (counterpart dictionary) |
| `wp_call_bind` | Lemma | 966 | identical: `RefinedC.Iris.wp_call_bind` (counterpart dictionary) |
| `wp_alloc` | Lemma | 979 | adapted: `RefinedC.Iris.wp_alloc`; the unused source location binder is removed; the postcondition still quantifies every newly allocated location |
| `stmt_wp_def` | Definition | 1002 | identical: `RefinedC.Iris.stmt_wp` (counterpart dictionary) |
| `stmt_wp_aux` | Definition | 1005 | omitted: Coq sealing wrapper/equality; Lean predicate unfolds by definitional equality |
| `stmt_wp` | Definition | 1006 | identical: `RefinedC.Iris.stmt_wp` (counterpart dictionary) |
| `stmt_wp_eq` | Definition | 1008 | omitted: Coq sealing wrapper/equality; Lean predicate unfolds by definitional equality |
| `stmt_wp_unfold` | Lemma | 1019 | omitted: Coq sealing wrapper/equality; Lean predicate unfolds by definitional equality |
| `fupd_wps` | Lemma | 1023 | identical: `RefinedC.Iris.fupd_stmt` (counterpart dictionary) |
| `elim_modal_bupd_wps` | Instance | 1030 | identical: `RefinedC.Iris.elim_modal_bupd_wps` (`StmtRules.lean`; the Ltac stream's checkpoint 39, O4.1b: the manual proof's `iMod` reaches it through `elim_modal_bupd_typed_stmt`) — the proof as iris-lean's `elimModal_bupd_fupd`'s with `fupd_stmt` at the end (upstream's `(bupd_fupd E) fupd_frame_r wand_elim_r fupd_wps`); until 39 deferred as a proof-mode registration |
| `elim_modal_fupd_wps` | Instance | 1034 | identical: `RefinedC.Iris.elim_modal_fupd_wps` (`StmtRules.lean`; checkpoint 39, O4.1b), `fupd_frame_right`, `wand_elim_right`, `fupd_stmt` |
| `wps_wand` | Lemma | 1038 | identical: `RefinedC.Iris.stmt_wand` (counterpart dictionary) |
| `wp_call` | Lemma | 1046 | identical: `RefinedC.Iris.wp_call` (counterpart dictionary) |
| `wps_return` | Lemma | 1108 | identical: `RefinedC.Iris.stmt_return` (counterpart dictionary) |
| `wps_goto` | Lemma | 1112 | identical: `RefinedC.Iris.stmt_goto` (counterpart dictionary) |
| `wps_free` | Lemma | 1123 | identical: `RefinedC.Iris.stmt_free` (counterpart dictionary) |
| `wps_skip` | Lemma | 1140 | identical: `RefinedC.Iris.stmt_skip` (counterpart dictionary) |
| `wps_exprs` | Lemma | 1152 | identical: `RefinedC.Iris.stmt_exprs` (counterpart dictionary) |
| `wps_annot` | Lemma | 1164 | identical: `RefinedC.Iris.stmt_annot` (counterpart dictionary) |
| `wps_assign` | Lemma | 1171 | identical: `RefinedC.Iris.stmt_assign` (counterpart dictionary) |
| `wps_switch` | Lemma | 1209 | identical: `RefinedC.Iris.stmt_switch` (counterpart dictionary) |
| `wps_switch'` | Lemma | 1222 | identical: `RefinedC.Iris.stmt_switch_cases` (counterpart dictionary) |
| `wps_if` | Lemma | 1237 | identical: `RefinedC.Iris.stmt_if_int` (counterpart dictionary) |
| `wps_if_bool` | Lemma | 1249 | identical: `RefinedC.Iris.stmt_if_bool` (counterpart dictionary) |
| `wps_if_ptr` | Lemma | 1261 | identical: `RefinedC.Iris.stmt_if_ptr` (counterpart dictionary) |
| `wps_assert_bool` | Lemma | 1275 | identical: `RefinedC.Iris.stmt_assert_bool` (counterpart dictionary) |
| `wps_assert_int` | Lemma | 1285 | identical: `RefinedC.Iris.stmt_assert_int` (counterpart dictionary) |
| `wps_assert_ptr` | Lemma | 1295 | identical: `RefinedC.Iris.stmt_assert_ptr` (counterpart dictionary) |
| `wps_block` | Definition | 1306 | identical: `RefinedC.Iris.stmt_block` (counterpart dictionary) |
| `wps_block_rec` | Lemma | 1309 | identical: `RefinedC.Iris.stmt_block_rec` (counterpart dictionary) |

## Source: loc.v

| Coq item | kind | line | status / Lean counterpart |
|---|---|---|---|
| `addr` | Definition | 13 | port-reuse: `RefinedC.Caesium.addr`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, loc.v; no W5 transcription |
| `alloc_id` | Definition | 16 | port-reuse: `RefinedC.Caesium.alloc_id`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, loc.v; no W5 transcription |
| `dummy_alloc_id` | Definition | 17 | port-reuse: `RefinedC.Caesium.dummy_alloc_id`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, loc.v; no W5 transcription |
| `prov` | Inductive | 20 | port-reuse: `RefinedC.Caesium.prov`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, loc.v; no W5 transcription |
| `prov.ProvNull` | constructor | 20 | port-reuse: `RefinedC.Caesium.prov.ProvNull`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, loc.v; no W5 transcription |
| `prov.ProvAlloc` | constructor | 20 | port-reuse: `RefinedC.Caesium.prov.ProvAlloc`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, loc.v; no W5 transcription |
| `prov.ProvFnPtr` | constructor | 20 | port-reuse: `RefinedC.Caesium.prov.ProvFnPtr`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, loc.v; no W5 transcription |
| `prov_inhabited` | Instance | 24 | port-reuse: `RefinedC.Caesium.prov_inhabited`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, loc.v; no W5 transcription |
| `prov_eq_dec` | Instance | 25 | port-reuse: `RefinedC.Caesium.prov_eq_dec`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, loc.v; no W5 transcription |
| `prov_countable` | Instance | 27 | port-reuse: `RefinedC.Caesium.prov_countable`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, loc.v; no W5 transcription |
| `prov_alloc_id` | Definition | 45 | port-reuse: `RefinedC.Caesium.prov_alloc_id`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, loc.v; no W5 transcription |
| `loc` | Definition | 49 | port-reuse: `RefinedC.Caesium.loc`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, loc.v; no W5 transcription |
| `fn_loc` | Definition | 52 | port-reuse: `RefinedC.Caesium.fn_loc`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, loc.v; no W5 transcription |
| `NULL_loc` | Definition | 53 | port-reuse: `RefinedC.Caesium.NULL_loc`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, loc.v; no W5 transcription |
| `shift_loc` | Definition | 57 | port-reuse: `RefinedC.Caesium.shift_loc`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, loc.v; no W5 transcription |
| `offset_loc` | Definition | 63 | port-reuse: `RefinedC.Caesium.offset_loc`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, loc.v; no W5 transcription |
| `aligned_to` | Definition | 69 | port-reuse: `RefinedC.Caesium.aligned_to`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, loc.v; no W5 transcription |
| `has_layout_loc` | Definition | 75 | port-reuse: `RefinedC.Caesium.has_layout_loc`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, loc.v; no W5 transcription |
| `shift_loc_assoc` | Lemma | 82 | port-reuse: `RefinedC.Caesium.shift_loc_assoc`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, loc.v; no W5 transcription |
| `shift_loc_0` | Lemma | 85 | port-reuse: `RefinedC.Caesium.shift_loc_0`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, loc.v; no W5 transcription |
| `shift_loc_assoc_nat` | Lemma | 88 | port-reuse: `RefinedC.Caesium.shift_loc_assoc_nat`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, loc.v; no W5 transcription |
| `shift_loc_0_nat` | Lemma | 91 | port-reuse: `RefinedC.Caesium.shift_loc_0_nat`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, loc.v; no W5 transcription |
| `shift_loc_S` | Lemma | 94 | port-reuse: `RefinedC.Caesium.shift_loc_S`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, loc.v; no W5 transcription |
| `shift_loc_inj1` | Lemma | 97 | port-reuse: `RefinedC.Caesium.shift_loc_inj1`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, loc.v; no W5 transcription |
| `shift_loc_inj2` | Instance | 100 | port-reuse: `RefinedC.Caesium.shift_loc_inj2`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, loc.v; no W5 transcription |
| `shift_loc_block` | Lemma | 103 | port-reuse: `RefinedC.Caesium.shift_loc_block`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, loc.v; no W5 transcription |
| `offset_loc_0` | Lemma | 108 | port-reuse: `RefinedC.Caesium.offset_loc_0`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, loc.v; no W5 transcription |
| `offset_loc_S` | Lemma | 111 | port-reuse: `RefinedC.Caesium.offset_loc_S`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, loc.v; no W5 transcription |
| `offset_loc_1` | Lemma | 114 | port-reuse: `RefinedC.Caesium.offset_loc_1`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, loc.v; no W5 transcription |
| `offset_loc_sz1` | Lemma | 117 | port-reuse: `RefinedC.Caesium.offset_loc_sz1`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, loc.v; no W5 transcription |
| `offset_loc_offset_loc` | Lemma | 120 | port-reuse: `RefinedC.Caesium.offset_loc_offset_loc`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, loc.v; no W5 transcription |
| `ly_with_align_aligned_to` | Lemma | 125 | port-reuse: `RefinedC.Caesium.ly_with_align_aligned_to`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, loc.v; no W5 transcription |
| `has_layout_loc_trans` | Lemma | 134 | port-reuse: `RefinedC.Caesium.has_layout_loc_trans`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, loc.v; no W5 transcription |
| `has_layout_loc_trans'` | Lemma | 143 | port-reuse: `RefinedC.Caesium.has_layout_loc_trans'`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, loc.v; no W5 transcription |
| `has_layout_loc_1` | Lemma | 152 | port-reuse: `RefinedC.Caesium.has_layout_loc_1`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, loc.v; no W5 transcription |
| `has_layout_ly_offset` | Lemma | 159 | port-reuse: `RefinedC.Caesium.has_layout_ly_offset`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, loc.v; no W5 transcription |
| `has_layout_loc_ly_mult_offset` | Lemma | 169 | port-reuse: `RefinedC.Caesium.has_layout_loc_ly_mult_offset`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, loc.v; no W5 transcription |
| `has_layout_loc_offset_loc` | Lemma | 175 | port-reuse: `RefinedC.Caesium.has_layout_loc_offset_loc`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, loc.v; no W5 transcription |
| `aligned_to_offset` | Lemma | 185 | port-reuse: `RefinedC.Caesium.aligned_to_offset`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, loc.v; no W5 transcription |
| `aligned_to_add` | Lemma | 189 | port-reuse: `RefinedC.Caesium.aligned_to_add`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, loc.v; no W5 transcription |
| `aligned_to_mult_eq` | Lemma | 197 | port-reuse: `RefinedC.Caesium.aligned_to_mult_eq`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, loc.v; no W5 transcription |
| `aligned_to_dec` | Instance | 204 | port-reuse: `RefinedC.Caesium.aligned_to_dec`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, loc.v; no W5 transcription |

## Source: notation.v

| Coq item | kind | line | status / Lean counterpart |
|---|---|---|---|
| `string_to_varname` | Definition | 7 | port-reuse: `RefinedC.Caesium.string_to_varname`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, notation.v; no W5 transcription |
| `LogicalAnd` | Definition | 69 | port-reuse: `RefinedC.Caesium.LogicalAnd`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, notation.v; no W5 transcription |
| `LogicalOr` | Definition | 76 | port-reuse: `RefinedC.Caesium.LogicalOr`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, notation.v; no W5 transcription |
| `Assert` | Definition | 83 | port-reuse: `RefinedC.Caesium.Assert`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, notation.v; no W5 transcription |
| `Use` | Definition | 89 | port-reuse: `RefinedC.Caesium.Use`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, notation.v; no W5 transcription |
| `AddrOf` | Definition | 96 | port-reuse: `RefinedC.Caesium.AddrOf`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, notation.v; no W5 transcription |
| `LValue` | Definition | 102 | port-reuse: `RefinedC.Caesium.LValue`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, notation.v; no W5 transcription |
| `AnnotExpr` | Definition | 106 | port-reuse: `RefinedC.Caesium.AnnotExpr`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, notation.v; no W5 transcription |
| `AnnotStmt` | Definition | 109 | port-reuse: `RefinedC.Caesium.AnnotStmt`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, notation.v; no W5 transcription |
| `location_info` | Inductive | 115 | port-reuse: `RefinedC.Caesium.location_info`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, notation.v; no W5 transcription |
| `location_info.LocationInfo` | constructor | 115 | port-reuse: `RefinedC.Caesium.location_info.LocationInfo`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, notation.v; no W5 transcription |
| `LocInfo` | Definition | 118 | port-reuse: `RefinedC.Caesium.LocInfo`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, notation.v; no W5 transcription |
| `LocInfoE` | notation-abbrev | 123 | port-reuse: `RefinedC.Caesium.LocInfoE`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, notation.v; no W5 transcription |
| `MacroE` | Definition | 125 | port-reuse: `RefinedC.Caesium.MacroE`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, notation.v; no W5 transcription |
| `MacroWfSubst` | Class | 133 | port-reuse: `RefinedC.Caesium.MacroWfSubst`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, notation.v; no W5 transcription |
| `MacroWfSubst.macro_wf_subst` | field | 133 | port-reuse: `RefinedC.Caesium.MacroWfSubst.macro_wf_subst`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, notation.v; no W5 transcription |
| `annot_expr_S` | Lemma | 152 | port-reuse: `RefinedC.Caesium.annot_expr_S`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, notation.v; no W5 transcription |
| `annot_expr_S_r` | Lemma | 155 | port-reuse: `RefinedC.Caesium.annot_expr_S_r`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, notation.v; no W5 transcription |
| `annot_stmt_S` | Lemma | 158 | port-reuse: `RefinedC.Caesium.annot_stmt_S`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, notation.v; no W5 transcription |
| `annot_stmt_S_r` | Lemma | 161 | port-reuse: `RefinedC.Caesium.annot_stmt_S_r`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, notation.v; no W5 transcription |
| `StructInit` | Definition | 166 | port-reuse: `RefinedC.Caesium.StructInit`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, notation.v; no W5 transcription |
| `GetMember` | Definition | 173 | port-reuse: `RefinedC.Caesium.GetMember`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, notation.v; no W5 transcription |
| `OffsetOf` | Definition | 179 | port-reuse: `RefinedC.Caesium.OffsetOf`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, notation.v; no W5 transcription |
| `GetMemberUnion` | Definition | 184 | port-reuse: `RefinedC.Caesium.GetMemberUnion`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, notation.v; no W5 transcription |
| `OffsetOfUnion` | Definition | 189 | port-reuse: `RefinedC.Caesium.OffsetOfUnion`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, notation.v; no W5 transcription |
| `CheckedMacroE` | notation-abbrev | 138 | port-reuse: `RefinedC.Caesium.CheckedMacroE`; checks the provider against the source by reflexivity. The reifier then handles the underlying `MacroE` using the provider's existing substitution instance. |

## Source: proofmode.v

| Coq item | kind | line | status / Lean counterpart |
|---|---|---|---|
| `tac_wps_bind` | Lemma | 9 | deferred: wrapper for the W reification/decomposition tactics; the candidate wp_bind law and explicit port-context proofs supply the logical binding used here |
| `wps_bind@22` | Tactic Notation | 22 | deferred: Lithium registration/tactic machinery; hand-built derivations use the underlying logical rules |
| `tac_wp_bind'` | Lemma | 32 | deferred: wrapper for the W reification/decomposition tactics; the candidate wp_bind law and explicit port-context proofs supply the logical binding used here |
| `tac_wp_bind` | Lemma | 43 | deferred: wrapper for the W reification/decomposition tactics; the candidate wp_bind law and explicit port-context proofs supply the logical binding used here |
| `wp_bind@52` | Tactic Notation | 52 | deferred: Lithium registration/tactic machinery; hand-built derivations use the underlying logical rules |

## Source: struct.v

| Coq item | kind | line | status / Lean counterpart |
|---|---|---|---|
| `var_name` | Definition | 6 | port-reuse: `RefinedC.Caesium.var_name`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, struct.v; no W5 transcription |
| `field_list` | Definition | 8 | port-reuse: `RefinedC.Caesium.field_list`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, struct.v; no W5 transcription |
| `field_members` | Definition | 10 | port-reuse: `RefinedC.Caesium.field_members`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, struct.v; no W5 transcription |
| `field_names` | Definition | 12 | port-reuse: `RefinedC.Caesium.field_names`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, struct.v; no W5 transcription |
| `offset_of_idx` | Definition | 13 | port-reuse: `RefinedC.Caesium.offset_of_idx`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, struct.v; no W5 transcription |
| `index_of` | Definition | 15 | port-reuse: `RefinedC.Caesium.index_of`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, struct.v; no W5 transcription |
| `offset_of` | Definition | 17 | port-reuse: `RefinedC.Caesium.offset_of`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, struct.v; no W5 transcription |
| `field_idx_of_idx` | Definition | 19 | port-reuse: `RefinedC.Caesium.field_idx_of_idx`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, struct.v; no W5 transcription |
| `field_index_of` | Fixpoint | 21 | port-reuse: `RefinedC.Caesium.field_index_of`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, struct.v; no W5 transcription |
| `pad_struct` | Fixpoint | 27 | port-reuse: `RefinedC.Caesium.pad_struct`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, struct.v; no W5 transcription |
| `check_fields_aligned` | Fixpoint | 32 | port-reuse: `RefinedC.Caesium.check_fields_aligned`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, struct.v; no W5 transcription |
| `struct_layout` | Record | 38 | port-reuse: `RefinedC.Caesium.struct_layout`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, struct.v; no W5 transcription |
| `struct_layout.Build_struct_layout` | constructor | 38 | port-reuse: `RefinedC.Caesium.struct_layout.mk`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, struct.v; no W5 transcription |
| `struct_layout.sl_members` | field | 38 | port-reuse: `RefinedC.Caesium.struct_layout.sl_members`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, struct.v; no W5 transcription |
| `struct_layout.sl_nodup` | field | 38 | port-reuse: `RefinedC.Caesium.struct_layout.sl_nodup`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, struct.v; no W5 transcription |
| `struct_layout.sl_size` | field | 38 | port-reuse: `RefinedC.Caesium.struct_layout.sl_size`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, struct.v; no W5 transcription |
| `struct_layout.sl_fields_aligned` | field | 38 | port-reuse: `RefinedC.Caesium.struct_layout.sl_fields_aligned`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, struct.v; no W5 transcription |
| `layout_of` | Definition | 45 | port-reuse: `RefinedC.Caesium.layout_of`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, struct.v; no W5 transcription |
| `struct_layout_eq` | Lemma | 52 | port-reuse: `RefinedC.Caesium.struct_layout_eq`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, struct.v; no W5 transcription |
| `field_members_length` | Lemma | 57 | port-reuse: `RefinedC.Caesium.field_members_length`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, struct.v; no W5 transcription |
| `field_members_idx_lookup` | Lemma | 60 | port-reuse: `RefinedC.Caesium.field_members_idx_lookup`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, struct.v; no W5 transcription |
| `field_idx_of_idx_bound` | Lemma | 64 | port-reuse: `RefinedC.Caesium.field_idx_of_idx_bound`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, struct.v; no W5 transcription |
| `index_of_cons` | Lemma | 69 | port-reuse: `RefinedC.Caesium.index_of_cons`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, struct.v; no W5 transcription |
| `field_index_of_leq` | Lemma | 73 | port-reuse: `RefinedC.Caesium.field_index_of_leq`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, struct.v; no W5 transcription |
| `field_index_of_to_index_of` | Lemma | 81 | port-reuse: `RefinedC.Caesium.field_index_of_to_index_of`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, struct.v; no W5 transcription |
| `pad_struct_length` | Lemma | 90 | port-reuse: `RefinedC.Caesium.pad_struct_length`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, struct.v; no W5 transcription |
| `pad_struct_lookup_Some` | Lemma | 93 | port-reuse: `RefinedC.Caesium.pad_struct_lookup_Some`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, struct.v; no W5 transcription |
| `pad_struct_lookup_field` | Lemma | 103 | port-reuse: `RefinedC.Caesium.pad_struct_lookup_field`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, struct.v; no W5 transcription |
| `pad_struct_insert_field` | Lemma | 115 | port-reuse: `RefinedC.Caesium.pad_struct_insert_field`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, struct.v; no W5 transcription |
| `pad_struct_snoc_Some` | Lemma | 127 | port-reuse: `RefinedC.Caesium.pad_struct_snoc_Some`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, struct.v; no W5 transcription |
| `pad_struct_snoc_None` | Lemma | 137 | port-reuse: `RefinedC.Caesium.pad_struct_snoc_None`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, struct.v; no W5 transcription |
| `offset_of_cons'` | Lemma | 141 | port-reuse: `RefinedC.Caesium.offset_of_cons'`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, struct.v; no W5 transcription |
| `offset_of_cons` | Lemma | 145 | port-reuse: `RefinedC.Caesium.offset_of_cons`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, struct.v; no W5 transcription |
| `offset_of_from_in` | Lemma | 154 | port-reuse: `RefinedC.Caesium.offset_of_from_in`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, struct.v; no W5 transcription |
| `offset_of_idx_le_size` | Lemma | 164 | port-reuse: `RefinedC.Caesium.offset_of_idx_le_size`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, struct.v; no W5 transcription |
| `offset_of_bound` | Lemma | 168 | port-reuse: `RefinedC.Caesium.offset_of_bound`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, struct.v; no W5 transcription |
| `check_fields_aligned_alt` | Fixpoint | 176 | port-reuse: `RefinedC.Caesium.check_fields_aligned_alt`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, struct.v; no W5 transcription |
| `check_fields_aligned_alt_correct` | Lemma | 182 | port-reuse: `RefinedC.Caesium.check_fields_aligned_alt_correct`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, struct.v; no W5 transcription |
| `GetMemberLoc` | Definition | 196 | port-reuse: `RefinedC.Caesium.GetMemberLoc`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, struct.v; no W5 transcription |
| `union_layout` | Record | 203 | port-reuse: `RefinedC.Caesium.union_layout`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, struct.v; no W5 transcription |
| `union_layout.Build_union_layout` | constructor | 203 | port-reuse: `RefinedC.Caesium.union_layout.mk`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, struct.v; no W5 transcription |
| `union_layout.ul_members` | field | 203 | port-reuse: `RefinedC.Caesium.union_layout.ul_members`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, struct.v; no W5 transcription |
| `union_layout.ul_nodup` | field | 203 | port-reuse: `RefinedC.Caesium.union_layout.ul_nodup`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, struct.v; no W5 transcription |
| `union_layout.ul_size` | field | 203 | port-reuse: `RefinedC.Caesium.union_layout.ul_size`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, struct.v; no W5 transcription |
| `ul_layout` | Definition | 209 | port-reuse: `RefinedC.Caesium.ul_layout`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, struct.v; no W5 transcription |
| `index_of_union` | Definition | 215 | port-reuse: `RefinedC.Caesium.index_of_union`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, struct.v; no W5 transcription |
| `layout_of_union_member` | Definition | 218 | port-reuse: `RefinedC.Caesium.layout_of_union_member`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, struct.v; no W5 transcription |
| `union_layout_eq` | Lemma | 221 | port-reuse: `RefinedC.Caesium.union_layout_eq`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, struct.v; no W5 transcription |
| `layout_of_union_member_in_ul` | Lemma | 226 | port-reuse: `RefinedC.Caesium.layout_of_union_member_in_ul`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, struct.v; no W5 transcription |
| `index_of_union_lookup` | Lemma | 234 | port-reuse: `RefinedC.Caesium.index_of_union_lookup`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, struct.v; no W5 transcription |
| `GetMemberUnionLoc` | Definition | 245 | port-reuse: `RefinedC.Caesium.GetMemberUnionLoc`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, struct.v; no W5 transcription |
| `op_type` | Inductive | 251 | port-reuse: `RefinedC.Caesium.op_type`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, struct.v; no W5 transcription |
| `op_type.BoolOp` | constructor | 251 | port-reuse: `RefinedC.Caesium.op_type.BoolOp`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, struct.v; no W5 transcription |
| `op_type.IntOp` | constructor | 251 | port-reuse: `RefinedC.Caesium.op_type.IntOp`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, struct.v; no W5 transcription |
| `op_type.PtrOp` | constructor | 251 | port-reuse: `RefinedC.Caesium.op_type.PtrOp`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, struct.v; no W5 transcription |
| `op_type.StructOp` | constructor | 251 | port-reuse: `RefinedC.Caesium.op_type.StructOp`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, struct.v; no W5 transcription |
| `op_type.UntypedOp` | constructor | 251 | port-reuse: `RefinedC.Caesium.op_type.UntypedOp`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, struct.v; no W5 transcription |
| `ot_layout` | Definition | 258 | port-reuse: `RefinedC.Caesium.ot_layout`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, struct.v; no W5 transcription |

## Source: tactics.v

[AGENT 2026-10-21] Ported into `RefinedC/Iris/tactics.lean` as the `W` namespace (W7 run 2, checkpoint 8; the charter's
on-demand rule, pulled by `find_place_ctx`): the reflected syntax, its evaluation, the reifiers, the contexts, the fill
functions and their relation to the port's runtime contexts, the substitutions and their lemmas; the four Ltac items
of the automation stay open. The reflected types live in `Type 1` (the annotation payload's type is a constructor field; a universe is an elaboration artefact the charter does not mirror, so the rows are identical: run 3's checkpoint 14, the run-2 review's finding 10);
stdpp's `Forall` is `∀ x ∈ l, …` and Iris's `ectxi_language.fill` is iris-lean's `EvContext.fill` (the dictionary).

| Coq item | kind | line | status / Lean counterpart |
|---|---|---|---|
| `expr` | Inductive | 9 | identical: `RefinedC.Iris.W.expr`; in `Type 1` (the annotation payload's type is a constructor field; universes are not mirrored) |
| `expr.Var` | constructor | 9 | identical: `RefinedC.Iris.W.expr.Var` |
| `expr.Loc` | constructor | 9 | identical: `RefinedC.Iris.W.expr.Loc` |
| `expr.Val` | constructor | 9 | identical: `RefinedC.Iris.W.expr.Val` |
| `expr.UnOp` | constructor | 9 | identical: `RefinedC.Iris.W.expr.UnOp` |
| `expr.BinOp` | constructor | 9 | identical: `RefinedC.Iris.W.expr.BinOp` |
| `expr.CopyAllocId` | constructor | 9 | identical: `RefinedC.Iris.W.expr.CopyAllocId` |
| `expr.Deref` | constructor | 9 | identical: `RefinedC.Iris.W.expr.Deref` |
| `expr.CAS` | constructor | 9 | identical: `RefinedC.Iris.W.expr.CAS` |
| `expr.Call` | constructor | 9 | identical: `RefinedC.Iris.W.expr.Call` |
| `expr.Concat` | constructor | 9 | identical: `RefinedC.Iris.W.expr.Concat` |
| `expr.IfE` | constructor | 9 | identical: `RefinedC.Iris.W.expr.IfE` |
| `expr.Alloc` | constructor | 9 | identical: `RefinedC.Iris.W.expr.Alloc` |
| `expr.SkipE` | constructor | 9 | identical: `RefinedC.Iris.W.expr.SkipE` |
| `expr.StuckE` | constructor | 9 | identical: `RefinedC.Iris.W.expr.StuckE` |
| `expr.LogicalAnd` | constructor | 9 | identical: `RefinedC.Iris.W.expr.LogicalAnd` |
| `expr.LogicalOr` | constructor | 9 | identical: `RefinedC.Iris.W.expr.LogicalOr` |
| `expr.Use` | constructor | 9 | identical: `RefinedC.Iris.W.expr.Use` |
| `expr.AddrOf` | constructor | 9 | identical: `RefinedC.Iris.W.expr.AddrOf` |
| `expr.LValue` | constructor | 9 | identical: `RefinedC.Iris.W.expr.LValue` |
| `expr.GetMember` | constructor | 9 | identical: `RefinedC.Iris.W.expr.GetMember` |
| `expr.GetMemberUnion` | constructor | 9 | identical: `RefinedC.Iris.W.expr.GetMemberUnion` |
| `expr.OffsetOf` | constructor | 9 | identical: `RefinedC.Iris.W.expr.OffsetOf` |
| `expr.OffsetOfUnion` | constructor | 9 | identical: `RefinedC.Iris.W.expr.OffsetOfUnion` |
| `expr.AnnotExpr` | constructor | 9 | identical: `RefinedC.Iris.W.expr.AnnotExpr`; its `{A : Type}` field puts `W.expr` in `Type 1` (a universe, not mirrored by the charter; Lean-forced before checkpoint 14) |
| `expr.LocInfoE` | constructor | 9 | identical: `RefinedC.Iris.W.expr.LocInfoE` |
| `expr.StructInit` | constructor | 9 | identical: `RefinedC.Iris.W.expr.StructInit` |
| `expr.MacroE` | constructor | 9 | identical: `RefinedC.Iris.W.expr.MacroE` |
| `expr.Expr` | constructor | 9 | identical: `RefinedC.Iris.W.expr.Expr` |
| `expr_ind` | Lemma | 43 | identical: `RefinedC.Iris.W.expr_ind`; stdpp's `Forall P l` as `∀ x ∈ l, P x` (the dictionary's extensional form) |
| `to_expr` | Fixpoint | 90 | identical: `RefinedC.Iris.W.to_expr`; structural since run 3's checkpoint 13 (the run-2 review's finding 4): the `<$>` recursion goes through the auxiliaries `to_expr_list`/`to_expr_fields` of its mutual block (the encoding of that recursion, not items; `to_expr_list_eq_map`/`to_expr_fields_eq_map` give the proofs upstream's form), so it reduces by `rfl` |
| `of_expr` | Ltac | 122 | identical: `RefinedC.Iris.W.of_expr`; a `MetaM` function with upstream's branches in upstream's order, matching the port's constructors and notation constants syntactically (its `[]`/`::` branches are the private `of_expr_list`, its `of_field_expr` is `RefinedC.Iris.W.of_field_expr`); `partial`, as the recursion is on `Lean.Expr` subterms (an artefact of the meta level, upstream's Ltac being untyped) |
| `ectx_item` | Inductive | 197 | identical: `RefinedC.Iris.W.ectx_item` |
| `ectx_item.UnOpCtx` | constructor | 197 | identical: `RefinedC.Iris.W.ectx_item.UnOpCtx` |
| `ectx_item.BinOpLCtx` | constructor | 197 | identical: `RefinedC.Iris.W.ectx_item.BinOpLCtx` |
| `ectx_item.BinOpRCtx` | constructor | 197 | identical: `RefinedC.Iris.W.ectx_item.BinOpRCtx` |
| `ectx_item.CopyAllocIdLCtx` | constructor | 197 | identical: `RefinedC.Iris.W.ectx_item.CopyAllocIdLCtx` |
| `ectx_item.CopyAllocIdRCtx` | constructor | 197 | identical: `RefinedC.Iris.W.ectx_item.CopyAllocIdRCtx` |
| `ectx_item.DerefCtx` | constructor | 197 | identical: `RefinedC.Iris.W.ectx_item.DerefCtx` |
| `ectx_item.CASLCtx` | constructor | 197 | identical: `RefinedC.Iris.W.ectx_item.CASLCtx` |
| `ectx_item.CASMCtx` | constructor | 197 | identical: `RefinedC.Iris.W.ectx_item.CASMCtx` |
| `ectx_item.CASRCtx` | constructor | 197 | identical: `RefinedC.Iris.W.ectx_item.CASRCtx` |
| `ectx_item.CallLCtx` | constructor | 197 | identical: `RefinedC.Iris.W.ectx_item.CallLCtx` |
| `ectx_item.CallRCtx` | constructor | 197 | identical: `RefinedC.Iris.W.ectx_item.CallRCtx` |
| `ectx_item.ConcatCtx` | constructor | 197 | identical: `RefinedC.Iris.W.ectx_item.ConcatCtx` |
| `ectx_item.IfECtx` | constructor | 197 | identical: `RefinedC.Iris.W.ectx_item.IfECtx` |
| `ectx_item.AllocCtx` | constructor | 197 | identical: `RefinedC.Iris.W.ectx_item.AllocCtx` |
| `ectx_item.SkipECtx` | constructor | 197 | identical: `RefinedC.Iris.W.ectx_item.SkipECtx` |
| `ectx_item.UseCtx` | constructor | 197 | identical: `RefinedC.Iris.W.ectx_item.UseCtx` |
| `ectx_item.AddrOfCtx` | constructor | 197 | identical: `RefinedC.Iris.W.ectx_item.AddrOfCtx` |
| `ectx_item.LValueCtx` | constructor | 197 | identical: `RefinedC.Iris.W.ectx_item.LValueCtx` |
| `ectx_item.AnnotExprCtx` | constructor | 197 | identical: `RefinedC.Iris.W.ectx_item.AnnotExprCtx` |
| `ectx_item.LocInfoECtx` | constructor | 197 | identical: `RefinedC.Iris.W.ectx_item.LocInfoECtx` |
| `ectx_item.GetMemberCtx` | constructor | 197 | identical: `RefinedC.Iris.W.ectx_item.GetMemberCtx` |
| `ectx_item.GetMemberUnionCtx` | constructor | 197 | identical: `RefinedC.Iris.W.ectx_item.GetMemberUnionCtx` |
| `fill_item` | Definition | 225 | identical: `RefinedC.Iris.W.fill_item` |
| `fill` | Definition | 251 | identical: `RefinedC.Iris.W.fill` |
| `fill_app` | Lemma | 252 | identical: `RefinedC.Iris.W.fill_app` |
| `find_expr_fill` | Fixpoint | 255 | identical: `RefinedC.Iris.W.find_expr_fill` |
| `find_expr_fill_correct` | Lemma | 318 | identical: `RefinedC.Iris.W.find_expr_fill_correct` |
| `ectx_item_correct` | Lemma | 326 | identical: `RefinedC.Iris.W.ectx_item_correct`; `ectxi_language.fill` ↦ iris-lean's `EvContext.fill` over the W5 language instance (the dictionary) |
| `to_expr_val_list` | Lemma | 370 | identical: `RefinedC.Iris.W.to_expr_val_list` |
| `stmt` | Inductive | 378 | identical: `RefinedC.Iris.W.stmt` |
| `stmt.Goto` | constructor | 378 | identical: `RefinedC.Iris.W.stmt.Goto` |
| `stmt.Return` | constructor | 378 | identical: `RefinedC.Iris.W.stmt.Return` |
| `stmt.IfS` | constructor | 378 | identical: `RefinedC.Iris.W.stmt.IfS` |
| `stmt.Switch` | constructor | 378 | identical: `RefinedC.Iris.W.stmt.Switch` |
| `stmt.Assign` | constructor | 378 | identical: `RefinedC.Iris.W.stmt.Assign` |
| `stmt.Free` | constructor | 378 | identical: `RefinedC.Iris.W.stmt.Free` |
| `stmt.SkipS` | constructor | 378 | identical: `RefinedC.Iris.W.stmt.SkipS` |
| `stmt.StuckS` | constructor | 378 | identical: `RefinedC.Iris.W.stmt.StuckS` |
| `stmt.ExprS` | constructor | 378 | identical: `RefinedC.Iris.W.stmt.ExprS` |
| `stmt.Assert` | constructor | 378 | identical: `RefinedC.Iris.W.stmt.Assert` |
| `stmt.AnnotStmt` | constructor | 378 | identical: `RefinedC.Iris.W.stmt.AnnotStmt`; as `expr.AnnotExpr` |
| `stmt.LocInfoS` | constructor | 378 | identical: `RefinedC.Iris.W.stmt.LocInfoS` |
| `stmt.Stmt` | constructor | 378 | identical: `RefinedC.Iris.W.stmt.Stmt` |
| `stmt_ind` | Lemma | 396 | identical: `RefinedC.Iris.W.stmt_ind`; as `expr_ind` |
| `to_stmt` | Fixpoint | 419 | identical: `RefinedC.Iris.W.to_stmt`; structural since run 3's checkpoint 13 (the run-2 review's finding 4): the `<$>` recursion goes through the auxiliary `to_stmt_list` of its mutual block (the encoding of that recursion, not items; `to_stmt_list_eq_map` give the proofs upstream's form), so it reduces by `rfl` |
| `of_stmt` | Ltac | 436 | identical: `RefinedC.Iris.W.of_stmt`; as `of_expr` (its list branches the private `of_stmt_list`) |
| `stmt_ectx` | Inductive | 487 | identical: `RefinedC.Iris.W.stmt_ectx` |
| `stmt_ectx.AssignRCtx` | constructor | 487 | identical: `RefinedC.Iris.W.stmt_ectx.AssignRCtx` |
| `stmt_ectx.AssignLCtx` | constructor | 487 | identical: `RefinedC.Iris.W.stmt_ectx.AssignLCtx` |
| `stmt_ectx.ReturnCtx` | constructor | 487 | identical: `RefinedC.Iris.W.stmt_ectx.ReturnCtx` |
| `stmt_ectx.IfSCtx` | constructor | 487 | identical: `RefinedC.Iris.W.stmt_ectx.IfSCtx` |
| `stmt_ectx.SwitchCtx` | constructor | 487 | identical: `RefinedC.Iris.W.stmt_ectx.SwitchCtx` |
| `stmt_ectx.ExprSCtx` | constructor | 487 | identical: `RefinedC.Iris.W.stmt_ectx.ExprSCtx` |
| `stmt_ectx.AssertCtx` | constructor | 487 | identical: `RefinedC.Iris.W.stmt_ectx.AssertCtx` |
| `stmt_ectx.FreeCtx` | constructor | 487 | identical: `RefinedC.Iris.W.stmt_ectx.FreeCtx` |
| `stmt_fill` | Definition | 498 | identical: `RefinedC.Iris.W.stmt_fill` |
| `find_stmt_fill` | Definition | 510 | identical: `RefinedC.Iris.W.find_stmt_fill` |
| `find_stmt_fill_correct` | Lemma | 522 | identical: `RefinedC.Iris.W.find_stmt_fill_correct` |
| `stmt_fill_correct` | Lemma | 528 | identical: `RefinedC.Iris.W.stmt_fill_correct`; as `ectx_item_correct` |
| `list_find_fast` | Definition | 544 | identical: `RefinedC.Iris.W.list_find_fast` |
| `anonymous@550` | Instance | 550 | identical: `RefinedC.Iris.W.list_find_fast`; the `Params` instance is a setoid-rewriting artefact (no counterpart needed) |
| `subst_l` | Fixpoint | 552 | identical: `RefinedC.Iris.W.subst_l`; structural since run 3's checkpoint 13 (the run-2 review's finding 4): the `<$>` recursion goes through the auxiliaries `subst_l_list`/`subst_l_fields` of its mutual block (the encoding of that recursion, not items; `subst_l_list_eq_map`/`subst_l_fields_eq_map` give the proofs upstream's form), so it reduces by `rfl` |
| `to_expr_subst` | Lemma | 584 | identical: `RefinedC.Iris.W.to_expr_subst` |
| `Forall_eq_fmap` | Lemma | 627 | identical: `RefinedC.Iris.W.Forall_eq_fmap`; `Forall` as `∀ x ∈ xs, …` |
| `fmap_snd_prod_map` | Lemma | 631 | identical: `RefinedC.Iris.W.fmap_snd_prod_map` |
| `to_expr_subst_l` | Lemma | 636 | identical: `RefinedC.Iris.W.to_expr_subst_l` |
| `subst_stmt` | Fixpoint | 650 | identical: `RefinedC.Iris.W.subst_stmt`; structural since run 3's checkpoint 13 (the run-2 review's finding 4): the `<$>` recursion goes through the auxiliary `subst_stmt_list` of its mutual block (the encoding of that recursion, not items; `subst_stmt_list_eq_map` give the proofs upstream's form), so it reduces by `rfl` |
| `to_stmt_subst` | Lemma | 667 | identical: `RefinedC.Iris.W.to_stmt_subst` |
| `simpl_subst` | Ltac | 681 | identical: `RefinedC.Typing.simpl_subst` with its front, over `RefinedC.Typing.simplSubstExpr` (carried in `RefinedC/Typing/Automation.lean`, where `liRIntroduceTypedStmt` uses it; the Ltac worker's checkpoint 31) — "never call simpl on the goal": each `subst_stmt xs s` of the goal reified (`W.of_stmt`; upstream's first `repeat`: `change_no_check` to `subst_stmt xs (W.to_stmt s')`, a conversion, then `rewrite <-(W.to_stmt_subst xs)`, a rewrite by proof), the reified substitution computed by `simpl` on the term, `W.to_stmt`/`W.to_expr` unfolded (`liUnfoldAll`, to a fixpoint: the host's `unfold` takes one level of the structural recursion where Coq's `eval unfold` takes all), `simpl` again (upstream's second `repeat`, a conversion), the result put in place by the rewrite's own proof — `W.to_stmt_subst xs s'` under `congrArg` on the occurrence (`kabstract`, `replaceTargetEq`), the conversions on either side of it the kernel's to check (the `W` functions are structural); checkpoint 32, the run-19 blocker: checkpoint 31 put the computed statement in place by `replaceTargetDefEq`, which the elaborator accepts and the kernel refuses — `RefinedC.Caesium.subst_stmt` recurses through the nested `expr` by well-founded recursion and does not unfold definitionally (neither `isDefEq` nor the kernel's own decides `subst_stmt xs s = computed`), so the substitution is only ever the rewrite by `W.to_stmt_subst`, as upstream's; a statement that is no constructor is reified as `W.Stmt s` and comes back as `subst_stmt xs s` — a no-op, as upstream's (checkpoint 31 had it fail; the review of 30–31); `caesium/tactics.v:699–703`'s five `Arguments … : simpl never` registered (the rows below), so `simpl` leaves `subst`, `subst_l`, `subst_stmt`, `W.to_expr`, `W.to_stmt` folded as upstream's does (tested: `subst_l` stays under `liSimplTac`); checkpoint 33 (the engine's run-20 finding (i): `init_int_test`, `call_int_ptrs` and `struct_test`, found at 30, stopped at 32 on `typed_val_expr (W.to_expr (W.expr.…))`): upstream's `unfold W.to_stmt, W.to_expr` is δ on the two fixpoints with βι, and the host's structural recursion through the nested lists splits each into a mutual block — `to_stmt`/`to_stmt_list`, `to_expr`/`to_expr_list`/`to_expr_fields`, the encoding of upstream's `to_expr <$> args` and the field pairs — so the counterpart (`liUnfoldW`) unfolds the blocks' members together to a fixpoint, where 32 unfolded the two upstream names alone and a `Call`'s arguments and a `StructInit`'s fields came out of the auxiliaries only under the later `simpl`, `simpl never` leaving the wrapper; tested on the three printed functions (the `AddrOf` of a local in a call's arguments, the initialiser's field list, the function's value); `liUnfoldAll` stops, failing noisily, on an occurrence whose argument is not constructor-headed — Coq's `eval unfold` leaves the `fix` stuck where the host's equations would unfold a `match` on it round after round (the review of 32's finding 5; a reified statement never has one; tested) |
| `Arguments W.to_expr : simpl never` | simpl-never | 699 | identical: `RefinedC.Iris.W.to_expr` registered by `simpl_never W.to_expr` (`RefinedC/Typing/Automation.lean`, beside `simpl_subst`'s counterpart, which unfolds it on the reified term by `liUnfoldAll` as upstream's `eval unfold` does; the Ltac worker's checkpoint 32, the review of 30–31's finding 7) |
| `Arguments W.to_stmt : simpl never` | simpl-never | 700 | identical: `RefinedC.Iris.W.to_stmt` registered by `simpl_never W.to_stmt` (as `W.to_expr`'s) |
| `Arguments subst : simpl never` | simpl-never | 701 | identical: `RefinedC.Caesium.subst` registered by `simpl_never RefinedC.Caesium.subst` (`RefinedC/Typing/Automation.lean`; the `simpl` counterpart leaves it folded, as upstream's `simpl` does; the Ltac worker's checkpoint 32, the review of 30–31's finding 7) |
| `Arguments subst_l : simpl never` | simpl-never | 702 | identical: `RefinedC.Caesium.subst_l` registered by `simpl_never RefinedC.Caesium.subst_l` (as `subst`'s; tested: `subst_l` stays under `liSimplTac`) |
| `Arguments subst_stmt : simpl never` | simpl-never | 703 | identical: `RefinedC.Caesium.subst_stmt` registered by `simpl_never RefinedC.Caesium.subst_stmt` (as `subst`'s) |
| `inv_stmt_step` | Ltac | 705 | open: used only inside `caesium/lifting.v`'s proofs: [AGENT 2026-10-22] reclassified `not-mirrored` (proof-only) in `docs/OBLIGATIONS.md` §C, the status column following at the triage |
| `inv_expr_step` | Ltac | 716 | open: as `inv_stmt_step` (`docs/OBLIGATIONS.md` §C) |
| `solve_struct_obligations` | Ltac | 727 | open: the generated code files' `Solve Obligations with solve_struct_obligations` is rendered by the Lean printer as `by decide` on the layout's three fields (L-struct), so no Lean caller exists: [AGENT 2026-10-22] reclassified `Lean-forced` (the generated interface) in `docs/OBLIGATIONS.md` §C, the status column following at the triage |

## Source: val.v

| Coq item | kind | line | status / Lean counterpart |
|---|---|---|---|
| `mbyte` | Inductive | 7 | port-reuse: `RefinedC.Caesium.mbyte`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, val.v; no W5 transcription |
| `mbyte.MByte` | constructor | 7 | port-reuse: `RefinedC.Caesium.mbyte.MByte`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, val.v; no W5 transcription |
| `mbyte.MPtrFrag` | constructor | 7 | port-reuse: `RefinedC.Caesium.mbyte.MPtrFrag`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, val.v; no W5 transcription |
| `mbyte.MPoison` | constructor | 7 | port-reuse: `RefinedC.Caesium.mbyte.MPoison`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, val.v; no W5 transcription |
| `mbyte_dec_eq` | Instance | 12 | port-reuse: `RefinedC.Caesium.mbyte_dec_eq`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, val.v; no W5 transcription |
| `mbyte_to_byte` | Definition | 15 | port-reuse: `RefinedC.Caesium.mbyte_to_byte`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, val.v; no W5 transcription |
| `val` | Definition | 26 | port-reuse: `RefinedC.Caesium.val`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, val.v; no W5 transcription |
| `VOID` | Definition | 30 | port-reuse: `RefinedC.Caesium.VOID`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, val.v; no W5 transcription |
| `has_layout_val` | Definition | 34 | port-reuse: `RefinedC.Caesium.has_layout_val`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, val.v; no W5 transcription |
| `val_of_loc_n` | Definition | 41 | port-reuse: `RefinedC.Caesium.val_of_loc_n`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, val.v; no W5 transcription |
| `val_of_loc` | Definition | 44 | port-reuse: `RefinedC.Caesium.val_of_loc`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, val.v; no W5 transcription |
| `NULL_bytes_n` | Definition | 48 | port-reuse: `RefinedC.Caesium.NULL_bytes_n`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, val.v; no W5 transcription |
| `NULL_bytes` | Definition | 49 | port-reuse: `RefinedC.Caesium.NULL_bytes`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, val.v; no W5 transcription |
| `val_to_loc_n` | Definition | 51 | port-reuse: `RefinedC.Caesium.val_to_loc_n`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, val.v; no W5 transcription |
| `val_to_loc` | Definition | 62 | port-reuse: `RefinedC.Caesium.val_to_loc`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, val.v; no W5 transcription |
| `NULL` | Definition | 65 | port-reuse: `RefinedC.Caesium.NULL`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, val.v; no W5 transcription |
| `val_of_loc_n_length` | Lemma | 68 | port-reuse: `RefinedC.Caesium.val_of_loc_n_length`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, val.v; no W5 transcription |
| `val_to_of_loc_n` | Lemma | 74 | port-reuse: `RefinedC.Caesium.val_to_of_loc_n`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, val.v; no W5 transcription |
| `val_to_of_loc` | Lemma | 83 | port-reuse: `RefinedC.Caesium.val_to_of_loc`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, val.v; no W5 transcription |
| `val_of_to_loc_n` | Lemma | 89 | port-reuse: `RefinedC.Caesium.val_of_to_loc_n`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, val.v; no W5 transcription |
| `val_of_to_loc` | Lemma | 97 | port-reuse: `RefinedC.Caesium.val_of_to_loc`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, val.v; no W5 transcription |
| `val_to_loc_n_length` | Lemma | 101 | port-reuse: `RefinedC.Caesium.val_to_loc_n_length`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, val.v; no W5 transcription |
| `val_to_loc_length` | Lemma | 111 | port-reuse: `RefinedC.Caesium.val_to_loc_length`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, val.v; no W5 transcription |
| `val_of_loc_inj` | Instance | 115 | port-reuse: `RefinedC.Caesium.val_of_loc_inj`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, val.v; no W5 transcription |
| `val_to_Z_go` | Fixpoint | 130 | port-reuse: `RefinedC.Caesium.val_to_Z_go`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, val.v; no W5 transcription |
| `val_to_Z` | Definition | 137 | port-reuse: `RefinedC.Caesium.val_to_Z`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, val.v; no W5 transcription |
| `val_to_byte_prov` | Definition | 146 | port-reuse: `RefinedC.Caesium.val_to_byte_prov`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, val.v; no W5 transcription |
| `provs_in_bytes` | Definition | 151 | port-reuse: `RefinedC.Caesium.provs_in_bytes`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, val.v; no W5 transcription |
| `val_to_bytes` | Definition | 154 | port-reuse: `RefinedC.Caesium.val_to_bytes`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, val.v; no W5 transcription |
| `val_of_Z_go` | Fixpoint | 157 | port-reuse: `RefinedC.Caesium.val_of_Z_go`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, val.v; no W5 transcription |
| `val_of_Z` | Definition | 165 | port-reuse: `RefinedC.Caesium.val_of_Z`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, val.v; no W5 transcription |
| `i2v` | Definition | 172 | port-reuse: `RefinedC.Caesium.i2v`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, val.v; no W5 transcription |
| `val_of_Z_go_length` | Lemma | 176 | port-reuse: `RefinedC.Caesium.val_of_Z_go_length`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, val.v; no W5 transcription |
| `val_to_of_Z_go` | Lemma | 180 | port-reuse: `RefinedC.Caesium.val_to_of_Z_go`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, val.v; no W5 transcription |
| `val_of_Z_length` | Lemma | 192 | port-reuse: `RefinedC.Caesium.val_of_Z_length`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, val.v; no W5 transcription |
| `i2v_length` | Lemma | 199 | port-reuse: `RefinedC.Caesium.i2v_length`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, val.v; no W5 transcription |
| `val_to_Z_length` | Lemma | 206 | port-reuse: `RefinedC.Caesium.val_to_Z_length`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, val.v; no W5 transcription |
| `val_of_Z_is_Some` | Lemma | 210 | port-reuse: `RefinedC.Caesium.val_of_Z_is_Some`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, val.v; no W5 transcription |
| `val_of_Z_in_range` | Lemma | 214 | port-reuse: `RefinedC.Caesium.val_of_Z_in_range`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, val.v; no W5 transcription |
| `val_to_Z_go_in_range` | Lemma | 218 | port-reuse: `RefinedC.Caesium.val_to_Z_go_in_range`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, val.v; no W5 transcription |
| `val_to_Z_in_range` | Lemma | 233 | port-reuse: `RefinedC.Caesium.val_to_Z_in_range`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, val.v; no W5 transcription |
| `val_to_of_Z` | Lemma | 253 | port-reuse: `RefinedC.Caesium.val_to_of_Z`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, val.v; no W5 transcription |
| `val_of_Z_go_to_prov` | Lemma | 279 | port-reuse: `RefinedC.Caesium.val_of_Z_go_to_prov`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, val.v; no W5 transcription |
| `val_of_Z_to_prov` | Lemma | 290 | port-reuse: `RefinedC.Caesium.val_of_Z_to_prov`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, val.v; no W5 transcription |
| `val_to_Z_val_of_loc_n_None` | Lemma | 298 | port-reuse: `RefinedC.Caesium.val_to_Z_val_of_loc_n_None`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, val.v; no W5 transcription |
| `val_to_Z_val_of_loc_None` | Lemma | 308 | port-reuse: `RefinedC.Caesium.val_to_Z_val_of_loc_None`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, val.v; no W5 transcription |
| `val_to_loc_to_Z_overlap` | Lemma | 312 | port-reuse: `RefinedC.Caesium.val_to_loc_to_Z_overlap`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, val.v; no W5 transcription |
| `val_of_Z_bool_is_Some` | Lemma | 318 | port-reuse: `RefinedC.Caesium.val_of_Z_bool_is_Some`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, val.v; no W5 transcription |
| `val_of_Z_bool` | Lemma | 322 | port-reuse: `RefinedC.Caesium.val_of_Z_bool`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, val.v; no W5 transcription |
| `val_of_bool` | Definition | 326 | port-reuse: `RefinedC.Caesium.val_of_bool`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, val.v; no W5 transcription |
| `val_to_bool` | Definition | 330 | port-reuse: `RefinedC.Caesium.val_to_bool`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, val.v; no W5 transcription |
| `val_to_of_bool` | Lemma | 337 | port-reuse: `RefinedC.Caesium.val_to_of_bool`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, val.v; no W5 transcription |
| `val_to_bool_length` | Lemma | 341 | port-reuse: `RefinedC.Caesium.val_to_bool_length`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, val.v; no W5 transcription |
| `val_to_bool_iff_val_to_Z` | Lemma | 347 | port-reuse: `RefinedC.Caesium.val_to_bool_iff_val_to_Z`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, val.v; no W5 transcription |
| `val_of_bool_iff_val_of_Z` | Lemma | 355 | port-reuse: `RefinedC.Caesium.val_of_bool_iff_val_of_Z`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, val.v; no W5 transcription |
| `i2v_bool_Some` | Lemma | 363 | port-reuse: `RefinedC.Caesium.i2v_bool_Some`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, val.v; no W5 transcription |
| `val_to_Z_ot` | Definition | 368 | port-reuse: `RefinedC.Caesium.val_to_Z_ot`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, val.v; no W5 transcription |
| `val_to_Z_ot_length` | Lemma | 375 | port-reuse: `RefinedC.Caesium.val_to_Z_ot_length`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, val.v; no W5 transcription |
| `val_to_Z_ot_to_Z` | Lemma | 383 | port-reuse: `RefinedC.Caesium.val_to_Z_ot_to_Z`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, val.v; no W5 transcription |
| `val_to_bytes_id` | Lemma | 392 | port-reuse: `RefinedC.Caesium.val_to_bytes_id`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, val.v; no W5 transcription |
| `val_to_bytes_id_bool` | Lemma | 402 | port-reuse: `RefinedC.Caesium.val_to_bytes_id_bool`; inherited from RefinedC/Caesium/CORRESPONDENCE.md, val.v; no W5 transcription |
