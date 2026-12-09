# Initial consumer workflow bug pass

Baseline: `b6ce9de608e741cd9b8c5c116a5b93200d677554`, 2026-11-13.
This was a bounded exploratory pass of the public CLI, not a whole-codebase
audit or a new gate. Three defects were reproduced; no producer implementation
was changed in this branch.

Follow-up disposition: all three CLI defects below are repaired in this candidate.
Generated and scratch paths are checked together before deletion; initialization
validates complete module roots; preprocessing preserves consumer/tool paths and
argument boundaries. Independent review also caught a Bash-quoting regression in
the initial path repair; the final source-specific wrapper uses Bash and the same
complete command as the first preprocessing pass. Review of those corrections
found no remaining issue. Focused reproductions are retained in
`scripts/tests/test_consumer_paths.py` and `scripts/tests/test_consumer_frontend.py`;
neither command is added to the repository trust gate.

## Findings

### S0-F1 — High: generated-output and scratch cleanup follow parent symlinks

A consumer with `proofs` linked to a sibling directory loses that sibling's
`src/unit/keep.txt` when `clean src/unit.c` runs. The command exits zero; its
later `rmdir` error does not change the result. `check --no-build src/unit.c`
also deletes the canary and exits zero. Linking `.lake` to a sibling cache
likewise lets both commands delete its
`refinedc-lean/proofs/src/unit/keep.txt`, even when no proof output exists.
Only disposable directories owned by this investigation were used.

The `check` validator tests the final output component for a symlink but does
not reject a resolved default output outside the consumer. Scratch deletion has
no corresponding validation, and `clean` validates neither location. See
[the CLI](../../../scripts/refinedc-lean), lines 301–322, 331, 345 and 573–580 at the
baseline. A symlink at the final output component is correctly refused by
`check` (exit 2; canary preserved), isolating the missing ancestor check.

This is a data-loss defect, not a Lean soundness finding. Prevent accidental
deletion through relocated output/cache paths with a small shared check before
either destructive operation; propagate filesystem failures. Do not rely on
the baseline command with these layouts. The finding was raised immediately;
the follow-up repair and independent review are described above.

From a provisioned baseline checkout, this minimal reproducer uses only its
own temporary files. Change the final two arguments to `check output`,
`clean scratch` or `check scratch` for the other observed variants:

```bash
export CLI="$PWD/scripts/refinedc-lean"
export REFINEDC_LEAN_GIT_URL="file://$PWD"
export REFINEDC_LEAN_REV="$(git rev-parse HEAD)"
export CAPPED_MEM_MAX=6G
python3 - "$CLI" clean output <<'PY'
from pathlib import Path
import subprocess, sys, tempfile
cli, command, area = sys.argv[1:]
with tempfile.TemporaryDirectory(prefix="refinedc-output-repro-") as tmp:
    root = Path(tmp)
    project, sibling = root / "project", root / "sibling"
    project.mkdir()
    subprocess.run([cli, "init"], cwd=project, check=True)
    (project / "src").mkdir()
    (project / "src/unit.c").write_text("int unit(void) { return 0; }\n")
    suffix = "src/unit" if area == "output" else "refinedc-lean/proofs/src/unit"
    target = sibling / suffix
    target.mkdir(parents=True)
    canary = target / "keep.txt"
    canary.write_text("disposable canary\n")
    (project / ("proofs" if area == "output" else ".lake")).symlink_to(sibling)
    args = [cli, command] + (["--no-build"] if command == "check" else [])
    result = subprocess.run(args + ["src/unit.c"], cwd=project)
    print("command exit:", result.returncode)
    print("canary survives:", canary.exists())
PY
```

All four baseline variants print `canary survives: False` and command exit 0.
The `check` variants need the built frontend; the `clean` variants do not.

### S0-F2 — Medium: a project path containing spaces breaks preprocessing

`init` succeeds inside a directory whose parent is named `project with spaces`.
Checking a valid `int unit(void) { return 0; }` with `--no-build` then exits 1:
the Cabs producer tries to execute the wrapper path truncated at the first
space. The CLI calls this a C parser refusal, although the source is valid.
The same input under an ordinary directory translates successfully.

The `--cpp` command at CLI line 341 concatenates the wrapper and argument arrays
without preserving their boundaries. Pass a correctly quoted command or move
the include/define arguments into the wrapper; preserve ordinary spaces in
paths and report process-launch errors accurately. This is an authoring/setup
failure, not evidence that the C syntax is unsupported.

To reproduce, use the environment above, create a temporary directory with a
space in its name, run `"$CLI" init` there, write the one-line C function as
`unit.c`, then run `"$CLI" check --no-build unit.c`. The baseline error names
`create_process` and the truncated wrapper path. No proof build is required.

### S0-F3 — Low: init accepts module roots that its own reader rejects

In a fresh directory, `init --coq-path proofs.` or
`init --coq-path proofs..extra` exits zero and writes all three project files.
After adding `unit.c`, `clean unit.c` immediately rejects the generated
`coq_root` as ill formed. No Lean compilation is involved.

CLI lines 496–498 replace dots with spaces and split shell words, losing empty
segments; `read_project` correctly retains and rejects them at lines 172–174.
Use the same complete identifier-path validation before `init` writes files.
A dotted root with nonempty identifiers should remain supported.

## Exercised workflow and limits

An independent consumer was initialized through the shipped CLI with a local
Git URL and the exact baseline commit. Its manifest was generated by `lake
update` after independent offline clones of the three pinned Lean dependencies
were acquired. All package locations resolved inside the consumer, with no Git
alternates or shared build directories. The first proof was a cold build.

The [setup guide's increment example](../../SETUP.md#minimal-consumer-check) passed
the 436-job dependency/specification build, proof compilation, standard-trio
axiom audit and fresh kernel replay; the CLI exited zero with one theorem.
For side-file and recovery testing, the existing `pick_smaller` example and its
`smaller` definition/two lemmas from
`CaesiumConsumer/examples/tutorial/t01_side.c` and `t01_side_extra.lean` were
copied into that consumer with their module prefix changed to `proofs.src.side`.
Only that function was retained; no hook override or producer change was used.
Changing its true branch to return `b` instead of `a` failed at the expected
side condition `b = smaller a b` under `a < b`: exit 1, zero checked theorems,
and no proof `.olean`. Restoring `return a` and rerunning
`refinedc-lean check src/side.c` regenerated and checked one theorem with only
the standard trio of axioms and a successful fresh kernel replay (exit 0).
The authored side file's SHA-256 stayed unchanged through both runs, and its
generated copy had the same hash.

All heavy commands used a coordinated 6 GiB cap. The pass did not run the full
upstream corpus, test concurrency between CLI invocations, benchmark alternative
solvers or establish frontend correspondence. Known zero-theorem coverage and
inlining limitations were not counted again as new discoveries. Successful
examples are evidence for these workflows, not a claim that the remaining code
has no bugs. Disposable consumers and logs are removed after recording results;
the commands and minimized inputs above reproduce the findings.
