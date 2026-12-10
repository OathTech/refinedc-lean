# Scripts

Developer scripts of this repository. A user of the tool needs none of them: translating C is
`lake exe refinedc-frontend`, and checking is `lake build` and `lake check` ([setup guide](../docs/SETUP.md)).

| What you want | Run |
|---|---|
| Set up a checkout | Nothing here: `lake build` at the root, and in `frontend/` with OCaml and Lem installed ([setup guide](../docs/SETUP.md)). `scripts/setup-lean-deps.py` clones the Lake dependencies from local copies, for work without network access; `new-worktree.sh` uses it. |
| Create a worktree | `scripts/new-worktree.sh BRANCH` |
| The trust check | `scripts/check.sh`: `lake build` with warnings as errors, `lake test` and `lake check` at the repository root. Nothing else: the result is Lake's. `lake check` runs in Lake's own sandbox, which exists on Linux only; where it cannot start (another system, a container, another sandbox), `scripts/check.sh --no-sandbox` runs it without, and such a run claims nothing ([setup guide](../docs/SETUP.md#requirements)). |
| The frontend gate | `scripts/check-frontend.sh`: the frontend builds, the examples regenerate to the committed modules and the controls in `tests/cli/` pass. Required before landing a change to `frontend/` or `RefinedC/include`. |
| The reports | `scripts/report.sh`: the script is the list, and `--only NAME` runs one (repeatable). By default: registration shapes, the upstream order table (when upstream's sources are at `deps/refinedc`), the per-proof table of the examples and the example project. `--upstream` adds the Caesium source inventory and the statement comparison, which need upstream RefinedC's sources and compiled theories. `--differentials` adds the frontend byte comparison, the acceptance witnesses, the printer against the syntax map and the syntax map against Coq, which need a built upstream and the built frontend ([what each needs and shows](../docs/UPSTREAM-REPORTS.md)). |

The top level holds what a developer runs, plus `env.sh` (sourced by every
script: the pinned Lean on `PATH` and the `cap` wrapper) and `CaesiumRun.lean` (the source of the package's `caesium-run` executable, whose
one mode, `--selftest`, runs hand-written Caesium programs with the executable
stepper; translated programs are run by `caesium-harness` in `frontend/`). What the entry points
call is in two directories:

- [`reports/`](reports/): what `report.sh` runs by default, and related tools
  run by hand. `corpus-drift.sh` regenerates the examples from C and compares
  them with the committed modules (`--refresh` rewrites them); the frontend
  gate runs it.
  `proof-table.py` computes `RefinedCExamples/PROOFS.tsv` (each upstream
  theorem: built or open, and how its proof relates to upstream's) and fails
  when the committed table differs.
  `registration-shapes.py` and `opaque-set.py` generate two tables of the
  library from upstream's sources (`RefinedC/Typing/UpstreamOrder.lean` and
  the `opacity` modules). `corpus-sweep.py` is run by hand:
  `corpus-sweep.py --diff-table` runs every open proof and compares each
  first stop with `corpus-open-stops.tsv` (`--write-table` rewrites it).
- [`upstream/`](upstream/): comparisons with upstream RefinedC and with the
  Cerberus driver, with their data tables. The comparisons with upstream
  need a built upstream RefinedC, which `setup-upstream.sh` provisions
  ([details](../docs/UPSTREAM-REPORTS.md)), and they run under
  `report.sh --upstream` and `--differentials`. The comparisons over
  upstream's 57 sources read `RefinedCExamples/EXPECTED-REFUSALS` (a source
  the frontend is expected to refuse) and `caesium-map-known-gaps.tsv` (a
  function the syntax map does not print). The driver differential
  (`check-differential.sh`, `differential.py`) is a measurement tool for the
  model work, run by hand and not by `report.sh`: it compares the pinned
  Cerberus driver with the stepper, takes about an hour and about 56 GiB of
  free memory, and records known differences in `differential-filed.tsv`.
  From another shell than bash run it as
  `bash scripts/upstream/check-differential.sh`.
  `gen-operator-table.py` is run by hand.

The translator's controls are in [`../tests/cli/`](../tests/cli/README.md).

The scripts are Bash, written to run under Bash 3.2 and with BSD or BusyBox
tools as well as GNU's; `shellcheck -x $(git ls-files '*.sh' | grep -v caesium-exec-common)`
is clean (`caesium-exec-common.sh` is read through the scripts that source
it), with three directives: one in `env.sh`, on the line that only zsh runs,
and one each in `upstream/check-frontend.sh` and
`upstream/check-frontend-acceptance.sh`, where the preprocessor's options are
a word list split on purpose. The comparisons under `upstream/` still call
GNU `timeout`.

Put a new script beside the entry point that calls it. A script that no entry
point, script or document refers to should be deleted, not kept. Do not add a
script that rebuilds, replays or checks axioms on Lake's behalf.
