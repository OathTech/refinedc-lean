# Optional upstream reports

The trust check is `lake build`, `lake test` and `lake check` at the repository
root (`scripts/check.sh` runs them). It covers the library, its tests and the
example proofs. It does not build the frontend, and the Coq upstream is not an
input to it.

After the normal frontend setup and build, `scripts/report.sh` runs the local
reports: registration shapes, the per-proof table and the example
project. It does not require a Coq installation or upstream source checkout;
when upstream's sources are at `deps/refinedc` it also checks the order table.
Its two optional groups are independent, and `--only NAME` runs one report of
a group. The names are those in `scripts/report.sh`:

| Option | Name | What it reports | What it needs | Time |
| --- | --- | --- | --- | --- |
| `--upstream` | `inventory` | Each Caesium source file of upstream against its Lean counterpart | Upstream's sources; the library built | 2 s |
| `--upstream` | `statements` | Lemma statements and step-relation constructors against upstream's | Upstream's sources, its `coqc` and compiled theories; the library built | 4 s |
| `--differentials` | `frontend-bytes` | The frontend's Coq output against upstream's for its 57 sources | Upstream's sources and Cerberus runtime; the frontend built | 25 s |
| `--differentials` | `frontend-acceptance` | The frontend's verdict on each witness in `frontend/tests/acceptance` beside upstream's | Upstream's built frontend; the frontend built | 10 s |
| `--differentials` | `printer-corpus` | The Caesium code the frontend prints as Lean against the term its syntax map computes, decided by the kernel: for upstream's 57 sources and for the library's examples | The byte comparison's inputs; the frontend and the library built | 6 to 8 minutes |
| `--differentials` | `syntax-map` | The syntax map's term for each function against Coq's normal form of upstream's generated code | The byte comparison's inputs; upstream's `coqc` and compiled theories; the frontend built | 2 minutes |

The times are from one run on the development machine with other work
running, and are a guide only.

A group that is not selected is not run, and nothing is printed for it; the
order table prints `NOT RUN` when upstream's sources are absent. Every selected failed report, including
a missing input, prints `REPORT RED` and makes the command exit nonzero. A green
report means only that the selected comparisons passed; it is not a new upstream
baseline or a substitute for the trust gate. Individual scripts accept narrower
selections.

One of the 57 sources, `examples/scheduler/src/fdsched.c`, is refused by the
frontend for a folded `sizeof`, and the refusal is accepted. It is listed in
`RefinedCExamples/EXPECTED-REFUSALS`, which the drift check and the three
comparisons over the 57 sources read. A listed source that is refused with the
listed text is reported `REFUSED … as expected`; its 22 functions are counted
as not run. Any other failure of it is red, and so is a listed source that
translates. The syntax map does not print `wrapping_add` of
`examples/wrapping_add.c`, whose body comes from a macro expansion: it is
listed in `scripts/upstream/caesium-map-known-gaps.tsv` and counted as a known
gap. A new gap is red, and so is a listed one that the map now prints. The
results read: 56 of 57 sources identical after the normalisations of
`frontend/NORMALISATION.md` (N1 and N2; 7 code files are identical as written) and 1 refused as expected; 369 functions equal, 1 known gap and 22 not run,
of 392. The printer comparison gives the same 369, 1 and 22 for upstream's
sources, and for the library's examples 58 of 59 sources equal throughout
and 1 refused as expected: 350 functions equal and 1 known gap, of 351.

## The run of 2026-12-09

Every report of `scripts/report.sh` was run on `main` at `e153947e` on
2026-12-09, on the development machine (x86-64 Linux, without network
access), in a checkout with the library and the frontend built and with a
built upstream RefinedC at `deps/refinedc` at the baseline commit. The
verdict lines are the scripts' own. All are green; the statement comparison
was red on its first run that day and is green after two rows of its record
were brought up to date (below).

| Report | Selected by | Verdict | Its last line |
| --- | --- | --- | --- |
| `registrations` | default | green | ``registration shapes: 344 combined instance/Lithium commands and 15 `li_hint_resolve` registrations in the port; 0 rejected`` |
| `order-table` | default, with upstream's sources | green | `upstream order table: 753 registrations positioned over 70 files; equals the generated text; effective order within a file 674 consecutive pairs checked, 0 inversions` |
| `proof-table` | default | green | `296 upstream theorems (52 more upstream proof files state none): built 237, open 38, stored 20, absent 1`; by route `upstream-script 205, reverified 20, lean-support 11, addition 10, lean-hole 10, manual 1`; `7 port-owned proof modules: built 6, expected-stop 1`. Upstream's sources were present, so the route and notes columns were computed and not read from the committed table. |
| `example-project` | default | green | `refinedc-frontend: 12 source(s) translated: 41 theorem(s) stated, 5 contract(s) ASSUMED (not proved).`; `Build completed successfully (1750 jobs).`; `examples/project: as expected`. The package was already built, so nothing was compiled again. |
| `inventory` | `--upstream` | green | `census: statuses identical 625, Lean-forced 38, upstream-bug-fixed 1`; `census: 664 items (642 with a Lean check, 22 split); 0 failure(s)` (run again after the two ledger rows below changed; before, `identical 627, Lean-forced 36`) |
| `statements` | `--upstream` | green, after its record was brought up to date (first run: red, `2 drift`) | `check-caesium-statements: 664 rows: 633 equal, 5 different (4 Lean-forced, 1 upstream-bug-fixed), 26 not comparable, 0 error(s), 0 drift` |
| `frontend-bytes` | `--differentials` | green | `check-frontend: 56 identical, 0 differing, 1 refused as expected, 0 failing, 0 stale refusal entries, of 57` |
| `frontend-acceptance` | `--differentials` | green | `check-frontend-acceptance: 26 as expected, 0 not, of 26` |
| `printer-corpus` | `--differentials` | green | `the library's examples: 59 source(s) with committed code: 58 equal throughout, 1 refused as expected, 0 NOT RUN, 0 failing; 350 equal and 1 known gap(s) of 351 function(s) compared`; `upstream's sources: 369 equal (369 rfl, 0 decide), 1 known gap(s), 0 different, 0 stuck, 0 error, 0 unmapped, 0 missing, and 22 not run in 1 source(s) refused as expected (the oracle: 392 impl_ definitions) over 57 source(s)` (335 s) |
| `syntax-map` | `--differentials` | green | `check-caesium-map: 369 equal, 1 known gap(s), 0 different, 0 missing, 0 extra, and 22 not run in 1 source(s) refused as expected (the oracle: 392 impl_ definitions) over 57 source(s), 0 failing, 0 stale or unlisted entries` (109 s) |

**The statement comparison's two rows.** Its first run that day was red, with
two drift rows:

```
DIFFERENT bitfield.v NormalizeBitfield [identical]
       coq:  (Int → (Int → Prop))
       lean: (Int → ((semiOutParam Int) → Prop))
DIFFERENT bitfield.v normalize_bitfield_proof [identical]
       coq:  (Π Int . (Π Int . ((NormalizeBitfield #1 #0) → (Eq #2 #1))))
       lean: (Π Int . (Π (semiOutParam Int) . ((NormalizeBitfield #1 #0) → (Eq #2 #1))))
DRIFT  bitfield.v NormalizeBitfield: recorded equal, now different
DRIFT  bitfield.v normalize_bitfield_proof: recorded equal, now different
```

`scripts/upstream/caesium-statements.tsv` recorded both rows as `equal`. The
port's class has had `norm : semiOutParam Int` since `8b02246a` (2026-11-28),
so that premises posing that argument as a hole pass Lean's synthesis-order
check; the reason is beside the class in `RefinedC/Caesium/bitfield.lean`.
`semiOutParam Int` is definitionally `Int`, and the comparison is of the
text. The annotation stays and is not a change of the model
[USER 2026-11-30]. The rows had drifted unseen because the comparison was not
run again after `8b02246a`.

On 2026-12-09 the two rows were recorded as `different`, with the tool's own
`--record`, which changed those two rows and no other, and a comment line
beside them gives the reason. The run after that is the green line of the
table: 0 drift. The other three differing rows (`layout_le_po`, `ArithOpII`,
`DerefS`) were recorded as different before. The ledger
`RefinedC/Caesium/CORRESPONDENCE.md`, which gave the two rows the status
`identical`, now gives them `Lean-forced` with that reason. The inventory and
this comparison read the ledger, and both were run again after the change:
the inventory counts 625 identical and 38 Lean-forced rows (before, 627 and
36), and the five rows that differ are 4 Lean-forced and 1 upstream-bug-fixed
(before, 2 Lean-forced, 2 identical and 1 upstream-bug-fixed). The default
set was run again too and is green.

Run the same day, outside `scripts/report.sh`:

- `python3 -I scripts/reports/proof-table.py`, with upstream's sources
  present: the lines of `proof-table` above, exit 0. The committed
  `RefinedCExamples/PROOFS.tsv` is what the tree gives.
- The feature suite's Lean side,
  `python3 -I tests/features/run.py --backend lean --jobs 2 --compare`:
  `COMPARED: 304 outcomes with cases.tsv (lean); 0 differ.`, exit 0. Its
  modules were built and not replayed through the kernel, as the runner
  says. The upstream side of the suite was not run.
- Not run: the driver differential and the other tools run by hand (below),
  the trust check (`scripts/check.sh`) and the frontend gate
  (`scripts/check-frontend.sh`).

All paths below are relative to the checkout being checked, including in Git
worktrees. Each checkout owns its `deps`, `.lake` and `.tmp` state;
do not symlink them to another checkout. None of the report commands acquires
dependencies or selects an opam switch.

## Upstream inputs

The recorded source baseline is RefinedC commit
`2e89846baeaa7f65cbe17e3ae7297a8ed5b4feca` from
`https://gitlab.mpi-sws.org/iris/refinedc.git`. Provision an independent clone at
`deps/refinedc` at that commit. Source-only comparisons can then be selected
directly, for example:

```bash
python3 -I scripts/reports/registration-shapes.py --upstream-order-drift
```

That command checks the generated `RefinedC/Typing/UpstreamOrder.lean`
against its generator; `scripts/report.sh` runs it whenever `deps/refinedc` is
present.

The inventory also checks Lean counterpart names, so it needs the library
built (`lake build` at the repository root). The statement comparison and the
differentials additionally require:

- `deps/refinedc/_opam/bin/coqc` and `coqdep` from upstream's own local switch;
- the upstream theories built under
  `deps/refinedc/_build/default/theories/{caesium,lithium,typing}`;
- for frontend comparisons, `deps/refinedc/_build/default/frontend/main.exe`
  and the runtime at `deps/refinedc/_opam/lib/cerberus-lib/runtime`.

The historical upstream environment used Rocq 9.1.0,
`rocq-iris.dev.2026-09-10.3.b3495ef9`,
`rocq-stdpp.dev.2026-09-09.1.c3186aad` and Cerberus library commit
`f11e6b335a687c1b77539f7e5695607d09dfc3ea` (the upstream Makefile's pin). These are
historical versions, not a complete opam lock.

`scripts/setup-upstream.sh [DIRECTORY]` provisions all of this: it clones the
pinned revision into `deps/refinedc` (or DIRECTORY), creates an opam root and a
local switch inside that directory, installs upstream's dependencies with its
own `make builddep`, and runs `dune build frontend/main.exe theories`. It needs
the network and opam's own sandbox, so it cannot run inside another sandbox,
and takes about an hour. It changes nothing outside that directory. The reports fail until those artifacts exist; they do not build the
upstream for you.

The statement comparison (`--only statements`) compares lemma statements and
the constructors of the step relations in full. For a definition it compares
only the type, so the bodies of definitions such as `val_to_Z`, `mem_cast`,
`heap_update` and `subst` are not compared by any script and rest on reading
them against upstream.

## What the stepper's outcomes mean

The driver differential ([below](#tools-run-by-hand)) runs programs with the
executable stepper (`RefinedC/Caesium/Exec.lean`). Its theorem `step_sound` is one-step
soundness: a step the stepper takes is a step of Caesium's relation under an
evaluation context, or a step of a harness hook. A hook step is not a Caesium
step. There is no completeness theorem, no theorem about a whole run, and the
stepper runs one thread. The outcome classes read accordingly:

- `RETURN`: the run ended in a value.
- `STUCK rule`: the stepper found no step for the redex of that rule. In the
  `AGREE/stuck` and `DISAGREE/stepper-stuck` classes this is the stepper's
  report, not a proof that Caesium has no step there.
- `STUCK <hook>: refused`: a hook rejected its arguments.
- `ALLOC-FAILED`: the stepper's allocator refused a block and the run took
  Caesium's `AllocFailS` or `CallFailS` step to the allocation-failure state.
  Caesium is not stuck there.
- `EXTERNAL`, `OUT-OF-FUEL`, `NOT-RUN`: the run stopped without an outcome of
  the program.

The corpus no longer reads a libxml2 source tree: its retained libxml2 inputs are
self-contained extractions from v2.15.4 (`96498992efa48d52b0e8b83058bd88dbdaf153c1`).
Example selections after provisioning:

```bash
scripts/report.sh --upstream
scripts/report.sh --differentials --only frontend-bytes --only syntax-map
```

## Tools run by hand

**The driver differential** is a measurement tool for the model work. It is
not a report, a gate or a release check, and `scripts/report.sh` does not run
it. `scripts/upstream/check-differential.sh` runs the pinned Cerberus driver
and the stepper on every program of cerberus-lean's test suite and on
upstream's 57 sources, and classes each pair of outcomes. A full run takes
about an hour and about 56 GiB of free memory at the default six jobs, and
needs the pinned driver with its tests (`.lake/packages/CerberusLean`; build the driver there with `lake build cerberus-lean`), upstream's sources
(`deps/refinedc`) and the built frontend. `--skip-suite` runs only the
witnesses in `frontend/tests/differential`, in a few minutes. It is a bash
script and its Python part needs bash's environment, so from zsh or another
shell use:

```bash
bash scripts/upstream/check-differential.sh
```

Running `scripts/upstream/differential.py` by itself from another shell stops
with "the `cap` function is not exported: source scripts/env.sh in bash
first". To regenerate the report from records that are already complete,
without running any program:

```bash
bash -c 'source scripts/env.sh && python3 -I scripts/upstream/differential.py report --out DIRECTORY'
```

where `DIRECTORY/records` holds the records (default `.tmp/w3-records`, or
`$W3_RECORDS`).

The report gives the number of programs in each class.
`scripts/upstream/differential-filed.tsv` is the record of known differences:
each class with its target, its smallest witness and a note. The tool exits
nonzero when a disagreement class has no row there, when a run cannot be
classified (a `FAIL` row), when records are incomplete, or when a witness does
not give its expected verdict. A crash of the driver itself (`INVALID`,
`INVARIANT`) is printed as a `DRIVER FINDING` and, once filed, does not change
the exit status. Four programs make the driver overflow its own stack at the
present pin.

**The run on the candidate, 2026-11-27** (33 minutes, six jobs, with records
reused): 8,216 inputs, 1,458 compared, 869 agreements on a value, 36
disagreement classes over 307 programs, no `FAIL` or `INVARIANT` row. The
table was filed again from that run's records on 2026-11-28:

- New class `DISAGREE/stepper-returns:ub:UB071_noreturn`, 4 programs: a
  `_Noreturn` function that returns is undefined behaviour in C, which
  Cerberus reports. Caesium has no `_Noreturn`, as upstream RefinedC has
  none, so the function returns. This is a difference between the model and
  C. It stays, like the rows for a store to a `const` object and a call
  through an incompatible function pointer.
- New class `DISAGREE/stepper-stuck:AssignS:ptr`, 1 program: a scalar
  compound literal, `int *p = &(int){3};`. The frontend translates it as
  upstream's does, into a store of the integer into the pointer's slot. The
  frontend was then being changed to refuse the construct, and refuses it now; the program is then no
  longer compared and the row is removed with that change.
- `DISAGREE/stepper-stuck:UnOpS:CastOp` is 63 (was 62): one more program
  with an integer cast out of the target type's range.
- Three classes shrank: `DISAGREE/value`
  to 69 (was 80), `DISAGREE/stepper-stuck:DerefS:poison` to 65 (was 66),
  `DRIVER-OOM/return` to 4 (was 5).

Not exercised by the suite: three programs that allocate gigabytes
(`z2-probes/mem/malloc_oom_msg.c`, `immaculate/libc/zd-z2m03-malloc_oom_msg.c`,
`noodle-probes/mem/mem_malloc_4gb_lazy.c`) are killed at the harness's memory
cap of 8G before the stepper's allocator can refuse the block. They are
classed `NOT-COMPARABLE/stepper-killed`, so the stepper's allocation-failure
step (`ALLOC-FAILED`, above) is not reached by any program of the suite.
