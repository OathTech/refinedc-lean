# Alpha verification findings and reproductions

These findings explain the [public alpha punch list](../PUBLIC-ALPHA.md). The original
workflow review examined verifier `15f27db`. Later entries identify their own
code revisions and Cerberus pins. Main at `805de4a` used `03c8b4451`. The
annotation and layout fixes reviewed as `4572443` landed with `77229f846` (D19)
and were remeasured after rebasing onto `4e7dcd6`. Main took `9e6cf1b54`
(D20) for the plain-`char` fix; the pin has since moved to `3d07098b8` (test infrastructure, setup scripts, its own driver and build portability).
Run each probe in a built checkout of the verifier revision named for it.
The feature-suite runner also needs the [upstream source](../../tests/features/README.md#run-the-suite), even for its Lean-only cases.

## Annotations and generated contracts

- **Checked macro expansions.** At `a08d5ac` the public checker proved and
  replayed the wrapping-add contract with subtraction in the C body. The
  Lean exporter had discarded the C expansion. Generated code now requires
  the imported provider to agree with the expansion at every use. The
  standalone execution harness refuses provider macros because it cannot
  resolve their definitions. The strict Lean and Rocq map comparisons require
  every function and therefore lack one comparison for `wrapping_add`. Keep
  that function in both denominators. Run `python3 tests/cli/test_consumer_contracts.py`
  for the renamed-provider proof and the rejected subtraction variant.
- **Preserving written postconditions.** At `27b4140`, a function that returned
  zero with the following false postcondition produced a checked, replayed
  theorem. The generated specification had silently replaced the condition
  with `True`.

  ```c
  [[rc::returns("{0} @ int<i32>")]]
  int sample(void) [[rc::ensures("{False}")]] { return 0; }
  ```

  Eight placements lost the condition at the old port pin `03c8b4451`.
  Native RefinedC `2e89846b` also lost all eight. On main since the fixes reviewed as `4572443`, from Cerberus
  `77229f846` on, a postcondition before the function declaration or directly
  after the function name becomes part of its specification. In both forms
  the false control leaves an open goal and the true control checks and
  replays. The other eight of the ten witnesses, including the one above
  and a postcondition attached to a return statement, must give an annotation
  error. Both exporters apply this policy in their shared translator.

  A separate regression places a loop constraint on an empty compound
  statement immediately before a loop. Applying the constraint to that
  unrelated loop would change the proof obligation. The translator refuses
  the compound statement and retains a constraint attached to a C `for`.
  Run `python3 tests/cli/test_discarded_contracts.py`,
  `python3 tests/cli/test_frontend_fidelity.py` and
  `python3 tests/cli/test_consumer_contracts.py` in a built checkout.
- **Annotation combinations repaired.** A tagged
  union accepts an unannotated payload struct with scalar or pointer fields.
  Its model uses the payload's C struct tag even when the union member has
  a different name. The modified coverage example's body theorem checks and
  passes fresh kernel replay. Additional struct annotations or aggregate
  payload fields are refused. A struct typedef must expand its `...` body.
  A struct annotated for inline expansion must have a field wrapper that
  actually emits it. Global parameters require a global model, and a caller
  cannot instantiate the same context name twice. Multiple annotation
  payloads on one call argument are preserved. Run
  `python3 tests/cli/test_frontend_fidelity.py` and
  `python3 tests/cli/test_consumer_frontend.py` in a built checkout.
- **Mixed use of inline struct constraints repaired.**
  A constraint such as `rc::constraints("{False}")` on a struct without a
  named model belongs to each enclosing field model that expands its `...`.
  Both exporters now require that expansion for every direct field of that
  struct type. The translator refuses independent storage and uses of its
  pointer type, including locals, prototypes, casts and escaping addresses.
  Distinct C tags that would generate the same layout name are refused.
  On `1d728c7`, adding an unrelated `box_t` made the independent local
  `struct cell x` pass fresh kernel replay. Both variants now stop during
  translation. The upstream `lock.c` and `mpool.c` still match the native
  frontend. Run `python3 tests/cli/test_inline_struct_constraints.py`.

  The constraint applies when a proof uses the enclosing refinement.
  Raw storage for the enclosing C struct remains available. For example,
  `lock.c:init` writes fields through an uninitialized layout and promises
  the constructed model on return. A function whose contract only promises
  an integer can access raw enclosing storage without proving it inhabits
  that model. In the regression that promises the constructed `box_t`, the
  false constraint leaves the goal `False` open. Changing only that constraint
  to `True` gives a checked theorem and fresh kernel replay.
## C translation and layout

- **Plain `char`.** Fixed on main with the Cerberus D20 pin `9e6cf1b54` and
  the Hafnium profile; the history follows. At the attribute-carriage pin the CLI generated negative switch labels and a
  one-element array in the two maintained examples. Upstream RefinedC
  produces labels 255 and 128 and a two-element array. Cerberus `03c8b4451`
  and `dd0f52fe6` both used signed plain `char` in constant evaluation.
  [Comparison and witnesses](../../frontend/NORMALISATION.md)

  **A false source-level result passed replay before the fix.** In
  [the enumerator witness](../../tests/features/src/semantics/folded_plain_char.c),
  an enumerator stores `(char)255 < 0`. The function compares it with the
  identical expression at run time. Either consistent choice of signedness
  gives equality and returns one. On port `2f8c0a0` with driver `03c8b4451`,
  the contract promising zero produces a checked theorem. Repeated on the
  landed verifier at `a08d5ac` and with the attribute-carriage pin `77229f846`,
  the same theorem passed fresh replay. Native RefinedC
  `2e89846b` refuses the enumerator cast.

  **After the fix.** With the Hafnium profile in translation, the contract
  promising zero stops at the goal `1 = 0` with zero checked theorems. The
  contract promising one checks and passes fresh replay. The switch example
  generates labels 255 and 128 and the array example two elements, RefinedC’s
  printed values. Run
  `python3 tests/cli/test_consumer_contracts.py ConsumerContracts.test_plain_char_is_unsigned_when_folded_and_at_run_time`.

  The comparison driver follows the profile. Export this program with the
  Cabs producer and run `cerberus-lean --batch --impl-profile=PROFILE` on the
  JSON, as `scripts/upstream/differential.py` does: it returns 12 under `hafnium` and
  11 under `default`.

  ```c
  enum { folded = (char)255 < 0 };
  int main(void) { int a[(char)255 > 0 ? 2 : 1]; return (folded == ((char)255 < 0)) * 10 + (int)(sizeof a / sizeof a[0]); }
  ```

  **The preprocessor agreed with neither.** The host preprocessor is outside
  the profile. With RefinedC’s recipe on an x86-64 host, `refinedc-lean cpp`
  turned the body below into `return 1 == ((char)255 < 0);`, which the
  translation evaluates as `1 == 0`. Through the public checker this contract,
  promising zero, was a checked theorem with fresh replay, while GCC returns
  one under either signedness. The port’s recipe now passes `-funsigned-char`:
  the body becomes `return 0 == ((char)255 < 0);`, the contract promising zero
  stops and the one promising one checks. Under `-undef` the flag does not
  define `__CHAR_UNSIGNED__`. Run
  `python3 tests/cli/test_consumer_contracts.py ConsumerContracts.test_preprocessor_and_translation_agree_on_plain_char`.

  ```c
  #if '\377' < 0
  #define HOST_CHAR_NEGATIVE 1
  #else
  #define HOST_CHAR_NEGATIVE 0
  #endif
  [[rc::returns("{0} @ int<i32>")]]
  int cpp_and_expr_agree(void) { return HOST_CHAR_NEGATIVE == ((char)255 < 0); }
  ```

  The upstream byte comparison of the two maintained examples was rerun on
  2026-11-26 (`bash scripts/upstream/check-frontend-acceptance.sh`): a12 and
  a13 are identical to RefinedC's output, and their rows of
  `frontend/tests/acceptance/EXPECTED` now say `accept`. The full execution
  differential was not rerun. Until it is, the `bmc/adhoc/char.c` row of
  `scripts/upstream/differential-filed.tsv` (filed as a char-signedness
  disagreement) is expected to be stale.

### Preprocessor limits and name capture

- **Limit macros in a preprocessor condition.** The pinned `<limits.h>` and
  `<stdint.h>` define each limit as an identifier (`__cerbvar_INT_MAX`) that
  the host preprocessor reads as zero. On main at `412dc02` the following has
  a checked theorem with fresh replay, although `INT_MAX >= 2147483647` holds
  on every supported target:

  ```c
  #include <limits.h>
  #if INT_MAX >= 2147483647
  #define WIDE 1
  #else
  #define WIDE 0
  #endif
  [[rc::returns("{0} @ int<i32>")]]
  int wide(void) { return WIDE; }
  ```

  **Refused now.** A second preprocessor pass with `-Wundef` refuses this
  source, in both modes; the control is "#if on a limit macro" in
  `tests/cli/test_controls.py`
  ([rule, exemptions and limits](../../frontend/NORMALISATION.md#model-differences-and-refusals-in-force)).
  Two checks had been written and withdrawn after independent review.
  Scanning the source text for such conditions was bypassed by ordinary
  preprocessor features (a helper macro undefined after use, token pasting, a
  comment opener in a string). Asking the preprocessor with `-Wundef`, the
  check now in force, can be silenced from the unit itself
  (`#pragma GCC diagnostic ignored`); that is stated and not defended
  against. The same class includes macros describing the target that `-undef`
  removes, such as `__INT_MAX__` and `__LP64__`; the same pass refuses any
  test of one.
- **A local capturing a file-scope name.** The translator keeps one
  function-wide table of locals, filled a block at a time, and treats an
  identifier as global exactly when it is absent. On main at `412dc02` this
  had a checked theorem with fresh replay; C returns seven. Native RefinedC
  `2e89846b` has the same table.

  ```c
  [[rc::global("int<i32>")]]
  int g;
  [[rc::requires("global g : {7} @ int<i32>")]]
  [[rc::returns("{2} @ int<i32>")]]
  [[rc::ensures("global g : {7} @ int<i32>")]]
  int f(void) { { int g = 2; } return g; }
  ```

  Cerberus resolves each identifier to a symbol before translation. The port
  now refuses an identifier whose symbol is not one of the function’s own
  parameters or locals while a local of the same name is in the table: a use
  after the local’s block, or before its declarator. A parameter or local
  that shadows the global for every use is accepted and proves. Run
  `python3 tests/cli/test_consumer_contracts.py ConsumerContracts.test_local_capturing_a_global_is_refused`.
- **A block-scope static sharing a file-scope name.** *Not proved here.*
  Cerberus hoists a block-scope `static` to file scope under its own symbol,
  and generated code names every such object by its C name. On main at
  `412dc02`, `int c;` with `int h(void) { static int c = 5; return c; }`
  translated with exit zero to a function taking `global_c` twice and reading
  the global’s contract; C returns five. The proof was not run. The port now
  refuses a unit in which two declarations with static storage share a name.
  Run
  `python3 tests/cli/test_consumer_contracts.py ConsumerContracts.test_static_local_sharing_a_file_scope_name_is_refused`.

### Layout controls

The next four entries describe the layout fixes reviewed as `4572443` and now
on main. Their six C fixtures live in `tests/features/src/semantics/`.
After the rebase onto `4e7dcd6` the port refused all six false contracts.

- **GNU layout attributes.** Native RefinedC `2e89846b` and the port at
  `d917f86` proved that a five-byte packed struct occupies eight bytes.
  Cerberus D19 carries `gnu::packed` through the frontend and gives it no
  layout semantics. The port now refuses `gnu::packed` and `gnu::aligned`
  wherever they occur, before constant folding or proof generation, including
  the double-underscore aliases for either identifier. The same eight-byte
  contract checks and replays on the ordinary struct. Run
  `python3 tests/cli/test_consumer_contracts.py ConsumerContracts.test_packed_layout`.
  Source fixture: `packed_layout.c`.
- **Aggregate layout refusals.** GCC and both Cerberus
  drivers give 16 for `sizeof(struct S)` with `char c; _Alignas(8) int i;`.
  Native RefinedC accepts a contract promising eight. The port now refuses
  the field at translation and still verifies a size-16 control where a
  preceding `long long` already guarantees the requested alignment.
  The pinned `<stddef.h>` and its `max_align_t` declaration remain usable.
  The port also refuses layout-changing flexible members and unions that
  need tail padding. A separate Cerberus finding covers lost alignment on
  flexible members. Run `python3 tests/cli/test_consumer_contracts.py ConsumerContracts.test_member_alignment`.
  [Layout findings and reproductions](UPSTREAM-TRAY.md)
- **The port now enforces its existing `_Alignof` refusal before folding.**
  GCC gives `_Alignof(_Atomic(struct W)) == 4` for a four-char `W`.
  Both Cerberus engines give one, and native RefinedC proves the false
  contract. The port refuses both this expression and a by-value atomic
  aggregate whose layout it cannot represent.
  Source fixture: `folded_atomic_alignment.c`.
- **Folded sizes are refused. Scheduler regeneration fails.** GCC gives
  `sizeof(long double) == 16` on the target; both Cerberus engines fold it
  to eight in an enum. Native RefinedC proves eight. The port now requires
  every source `sizeof` to reach a translated layout at its source position.
  This also refuses valid sizes that Cerberus folds or discards. Of the
  59 sources in the consumer regeneration report, 58 still regenerate (64 of
  65 before most libxml2 inputs were archived).
  `examples/scheduler/src/fdsched.c` fails because the message buffer's array
  bound folds `sizeof(message_type_t)`, `sizeof(size_t)` and
  `sizeof(struct message *)`. Its 20 committed body proofs can replay, but
  the current checker cannot regenerate them from C. The generated-input report
  must continue to report this failure. To recover the scheduler, the provider
  could carry folded size sites with their resolved operand types and values so
  the exporter can validate them. Run `bash scripts/reports/corpus-drift.sh`
  and `python3 tests/features/run.py --case semantics.folded_layout_size`.
  Source fixture: `folded_layout_size.c`.

### Other frontend findings

- **Strong compare-and-exchange repaired.** The
  pinned RefinedC translator reads the success order twice. The port now
  checks both arguments and refuses a relaxed failure order before generating
  a theorem. The sequentially consistent control still generates CAS. Its
  body proof remains an open coverage item. Run
  `python3 tests/cli/test_consumer_frontend.py`.
  [Permanent CAS specimens](../../tests/features/COVERAGE.md#failures-requiring-investigation)
- **Update expressions and variadics repaired.**
  The port refuses to duplicate a call or a volatile or atomic access when
  computing the destination of a compound assignment or standalone postfix
  update. A plain pointer read remains available across a side-effect-free
  right operand. A destination that needs a load is refused across a call
  that could change that address. Atomic read-modify-write, volatile updates
  and postfix updates requiring integer promotion are also refused. Variadic
  definitions, annotated prototypes, function references and calls are
  refused. An unused unannotated prototype can still appear in a header.
  Run `python3 tests/cli/test_frontend_fidelity.py`.
- **Initialized qualifier-form atomics.** At the Cerberus pin an initialized
  local such as `_Atomic int n=0;` can reach typed AIL as a plain integer.
  The port refuses initialized declarations with this qualifier in the C
  syntax tree before lowering. The `_Atomic(int)` specifier, atomic typedefs,
  and qualifier-form struct members continue through their usual paths.
  [Upstream witness](UPSTREAM-TRAY.md)
## Consumer output cleanup

- **Overlapping source paths repaired.** On the
  baseline, generate `src/model/leaf.c`
  with `check --no-build`, then generate `src/model.c`. Both commands succeed,
  but the second removes the leaf's generated module and scratch directory.
  `clean src/model.c` also removes them. Cleanup now removes only files
  directly inside the source's generated and scratch directories. A nested
  source keeps its modules, copied side files and logs through either order
  of generation, regeneration, translation failure and explicit cleanup.
  A preprocessing or C parser failure also clears the rejected source's
  previous default output.
  Reproduce with `python3 tests/cli/test_consumer_frontend.py`.

## Execution differential

- **Recheck the differential before quoting parity figures.** Of 7,692
  pinned inputs, 1,266 ran through both execution harnesses in main-only
  mode. Baseline `a08d5ac` and candidate `d2499bc` produced identical
  rows and exit codes on those runs. Both comparisons found 669 strict
  value agreements, four below the filed floor. Among the 1,266 comparisons,
  four driver runs overflowed the stack and 20 captures included a shell
  abort diagnostic after the driver's panic frame. The remaining driver
  runs included another four stack overflows and 110 captures classified
  as an unexpected diagnostic after a panic frame. The shell diagnostic
  also breaks two of the 27 dedicated witnesses. Resolve the capture issue
  and account for the floor shortfall before making a new agreement claim.
  The corrected classifier withdraws 16 stuck agreements whose poisoned
  operand has no recorded origin. Reproduce with
  `scripts/upstream/check-differential.sh --fresh`.

## Trust checks in the development history

Dated facts about commits of the development history, which is not published.
None is a claim about a released tree: a release's claimed run is in its
tag's message.

- **2026-12-03.** The owner ran `scripts/check.sh` in its own sandbox,
  outside any other, on development commit `2c24a081` (tree
  `8896de770334b48bca634004930b6edbde631272`): `TRUST: GREEN`. On macOS
  (arm64) the library, its tests and `lake check --inadvisably-no-sandbox`
  ran at the same commit, which claims nothing.
- **Up to `e153947e` (2026-12-09)** no Lean source, lakefile or manifest of
  the root package had changed since that run:
  `git diff --stat 2c24a081 e153947e -- '*.lean' lakefile.toml lake-manifest.json ':!frontend' ':!examples'`
  printed nothing.
- **2026-12-09, after `e153947e`.** 65 Lean files of the root package and its
  `lakefile.toml` changed: comments, module documentation and docstrings (a
  docstring is part of a declaration's metadata, not of its statement),
  source headers that cite upstream, and the package's `description` and
  `licenseFiles`. No statement or proof changed, and no definition except one
  error-message string of a tactic (`RefinedC/Typing/Automation.lean`, "102"
  for "103"). This was checked by removing the comments from both versions of
  each file and comparing what was left. The run of 2026-12-03 therefore does
  not describe the sources after that date.
