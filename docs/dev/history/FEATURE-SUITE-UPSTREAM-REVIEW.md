# Fresh review against upstream RefinedC

An independent reviewer assessed candidate `92589f4` against RefinedC
`2e89846baeaa7f65cbe17e3ae7297a8ed5b4feca`, with unrestricted scope covering
missing cases, misleading claims, proof-workflow correspondence and other issues.
The reviewer checked the published counts and found no inflated theorem totals.
That review found useful breadth but shallow coverage of several defining
RefinedC proof workflows. A subsequent 33-case expansion addresses those gaps;
the current results are in [COVERAGE.md](../../../tests/features/COVERAGE.md), with the follow-up review
recorded in [FEATURE-SUITE-REVIEW.md](FEATURE-SUITE-REVIEW.md). The findings below retain their original
reasoning and update each disposition.

## Findings and disposition

1. **Manual theorem selection forces a root-level Lean name (P2).**
   `frontend/RefinedCFrontend/LeanPp.lean:1477–1481` emits `refine _root_.thm`
   rather than resolving the theorem in the named side module. The existing
   `extensions.manual` example accommodates this with a root declaration.
   Upstream `frontend/coq_pp.ml:1307` resolves the imported module's theorem.
   A normal namespaced Lean side theorem compiled, but its unedited forwarding
   proof failed with `Unknown identifier _root_.feature_manual_body`. This is
   an authoring and composition defect, not a missing mathematical lemma.

   **Fixed 2026-11-25:** the printer writes `refine <side module>.thm`, both
   side files declare the theorem in their own namespace, and both cases are
   proved. The earlier disposition follows.

   **Disposition:** retained as the permanent `extensions.manual_namespaced`
   case, paired with the existing root-level workaround. The two cases use the
   same short side-theorem name in different modules. The inventory and coverage
   assessment expose the distinction. The implementation defect remains open;
   no generator repair is included in this review increment.

2. **Ownership reconstruction is underrepresented (P2).**
   No case exercises `wand`, `wand_val`, `tyfold`,
   `own_constrained`/`tyown_constraint`, or `tylocked_ex` with `rc_unlock`.
   Upstream `tutorial/t03_list.c:83,112`, `tutorial/t08_tree.c:81`,
   `examples/queue.c:15` and `examples/lock.c:55` demonstrate these interfaces.
   Reading/updating a list head, counting a size-indexed tree, and acquiring an
   atomic resource do not establish the same workflows. Lean already has
   corresponding `Wand`, `Tyfold` and `Locked` modules.

   **Disposition:** added `wand_place`, `wand_value`, `reverse_exact`,
   `append_exact`, protected reads/writes and an omitted-unlock case,
   `fold_head`, `folded_queue` and `folded_enqueue`. The positive cases preserve
   exact models and ownership on both backends. Enqueue's attempted reconstruction
   remains blocked and is recorded separately. Reversed invariant order is a
   permanent failed comparison, not a claim that wands are unavailable.

3. **Rules that guide existential inference are missing (P2).**
   The composed extension examples and their omission controls genuinely test
   registration/discovery, but normalize true predicates rather than determine
   a witness or enable a later typing operation. Upstream
   `tutorial/t02_evars.c:108,189` tests constraint order and a rule reducing
   `20 = n * 5` to `n = 4`; `tutorial/proofs/t08_tree/t08_tree_extra.v:19`
   connects recursive constructor views to automation.

   **Disposition:** added `witness_rule` with an omission control, both
   constraint orders, and `shape_tree` with/without constructor-view rules.
   Both backends prove the supported forms and expose the missing-rule or
   ordering obligations. The tree contract preserves shape and keys, and its
   relational result is proved equivalent to the executable mathematical model.

4. **Custom typing rules and macros are absent (P2).**
   No case uses `RC_MACRO` with a `typed_macro_expr` rule. Upstream
   `examples/wrapping_add.c:4` and its `wrapping_rules.v:8` show this route;
   the repository's corresponding `wrapping_rules.lean:49` supplies an existing
   Lean rule and registration. Raw wrapping arithmetic failures therefore do
   not describe the whole available interface.

   **Disposition:** `wrapping_macro` uses the existing proved macro rule on
   both backends. Its omission case has a separate local definition module and
   was measured alone; both stop at the missing typing rule. No arithmetic
   policy or engine implementation changed.

5. **The symbolic bitfield model has no witness (P2).**
   `bits.field_extract` and `bits.field_prepare` are ground integer calculations;
   `bits.symbolic_and` remains an integer bitwise specification. None exercises
   `bitfield_raw`, `BitfieldDesc`, `bf_cons`, `bf_slice`, or descriptor-backed
   updates. Upstream `theories/typing/bitfield.v:48` and
   `linux/casestudies/pgtable.c:72,101` expose these separate features.

   **Disposition:** added symbolic raw extraction/preparation, mixed-operand
   failures and three descriptor-update routes. Both backends prove the upstream
   extraction/preparation route and the field-aligned descriptor update. The
   wider-mask variant reaches an unresolved pure equality; the mixed-operand
   variant stops earlier. Native C bitfields remain a separate frontend feature.

6. **The array-field case is masked and weak (P3).**
   `aggregates.array_field` encounters the already-problematic initializer
   before isolating field access. Its return observes only the untouched
   neighboring element; removing the update would preserve the result.

   **Disposition:** `aggregates.array_field_writes` initializes both entries,
   updates one and observes both in its return value; both backends prove it.
   The original initializer failure remains. Relative unfolding order,
   flexible-array tails and immovability enforcement remain disclosed limits.

The expansion also includes exact-content append/reversal, an exact-shape tree,
a complete tagged-pointer round trip with all helper proofs, interior-owner
recovery followed by writes, and the intentional `rc_stop` workflow. Compact
annotation-macro formatting failures remain beside working multiline specimens.

## Idiomaticity and recommended sequence

Ordinary side lemmas, `@[li_instance]`, `simp_all` and named Mathlib lemmas are
reasonable Lean adaptations. Matching an Ltac tactic's spelling is not required
when the same contract has a short ordinary Lean proof. The root-name
restriction remains a concrete divergence from both Lean module practices and
the upstream interface. The expanded cases exercise the stronger model/rule
workflows directly without adding solver machinery. Implementation repairs
remain separate from this example and diagnostic campaign.

## Validation and reproduction

The reviewer read the suite and relevant upstream interfaces, reconciled its
251-case baseline, reran the original manual case with assumption inspection and
fresh kernel replay on both backends, and reproduced the namespace defect with
a disposable side-file change. The full suite was not rerun for this review.
Rocq's inherited notation warnings remained visible. The original Lean manual
case emitted no warnings. Scratch outputs were removed.

The permanent paired reproduction is:

```sh
python3 tests/features/run.py \
  --case extensions.manual --case extensions.manual_namespaced --jobs 1
```

Interpret a name-resolution failure only after the namespaced side theorem has
compiled successfully. The original root-level case is the positive control.
The raw runner reports the failure; no repository-wide expected-failure gate is
added. The current measured outcome is recorded in `cases.tsv` and `COVERAGE.md`.

Adding the permanent pair exposed a runner defect: prefix-based side-file
discovery copied the namespaced case's module into the original case. Staging
now follows generated local imports. Follow-up review also identified missing
`Require Export` handling. The small `test_run.py` fixture reproduced a missing
transitive module before that correction and passes afterward; it also excludes
the neighboring case's similarly named file. The complete extension family was
remeasured after replacing prefix discovery.
Its eight successful Rocq body proofs were closed under the global context and
passed `coqchk`; its seven successful Lean body proofs used only standard axioms
and passed fresh replay. The namespaced Lean side theorem compiled without
warnings, then its generated forwarding proof failed at the intended lookup.
The reviewer checked the staging correction and its export regression at
`fbaab8e`/`d118c2c` and found no remaining material concern with those corrections.

The follow-up reviewer found the permanent namespaced specimen faithful to the
original failure. It also identified ambiguous provenance wording in commit
`debb8fb`: the user authorized retaining general failures, while the pairing and
phase-separation design were agent choices. Commit `fbaab8e` records the explicit
attribution correction without rewriting that history.
