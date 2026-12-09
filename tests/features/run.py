#!/usr/bin/env python3
"""Measure small shared-source cases. Outputs are ephemeral; this is not a gate.

Generation uses the public frontends and compilation their normal provers. The Lean modules of a case are built by
Lake in a scratch package. A Lean case that builds is recorded as built: nothing is replayed through the kernel and no
axioms are inspected, unless --lake-check is given, which runs Lake's own check once over every proof module that
built. The scratch package requires the library by a path outside itself, so that check runs without Lake's sandbox
and is not a claimed result. Rocq proofs are audited with coqchk as before.
No generated proof is edited and no theorem resource option is raised.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import csv
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent
MODULE = "feature_suite"


def execute(command, cwd, env, log, timeout):
    log.parent.mkdir(parents=True, exist_ok=True)
    wrapped = (["capped"] if shutil.which("capped") else []) + list(map(str, command))
    with log.open("w") as output:
        process = subprocess.Popen(wrapped, cwd=cwd, env=env, stdout=output,
                                   stderr=subprocess.STDOUT, start_new_session=True)
        try:
            return process.wait(timeout=timeout)
        except subprocess.TimeoutExpired:
            # This group belongs to this invocation, including capped's child.
            os.killpg(process.pid, signal.SIGKILL)
            process.wait()
            output.write(f"\nSUITE PROCESS TIMEOUT after {timeout}s\n")
            return 124


def read_cases():
    with (HERE / "cases.tsv").open() as source:
        rows = list(csv.DictReader(source, delimiter="\t"))
    seen = set()
    for row in rows:
        name = row["id"]
        if name in seen or not re.fullmatch(r"[a-z][a-z0-9_]*\.[a-z][a-z0-9_]*", name):
            raise ValueError(f"invalid or duplicate case ID: {name}")
        seen.add(name)
        if row["kind"] not in {"valid", "negative", "source-negative", "invalid-c", "annotation", "no-theorem", "semantic"}:
            raise ValueError(f"unknown case kind: {row['kind']}")
        if not (HERE / "src" / (name.replace(".", "/") + ".c")).is_file():
            raise ValueError(f"missing source: {name}")
        if not row["contract"] or not row["reference"]:
            raise ValueError(f"missing contract/reference: {name}")
    return rows


# The outcome `cases.tsv` records for each status the runner measures. A status with no entry is compared under its
# own name, so it can only differ from the record.
# `proved` in cases.tsv: the body theorem's module compiles (Lean: `built`, by Lake; Rocq: `kernel-checked`, by coqc and coqchk).
RECORDED_OUTCOME = {"kernel-checked": "proved", "built": "proved", "proof-failure": "proof-stuck",
                    "frontend-failure": "frontend-refused", "process-failure": "internal-failure"}
SUCCESS = {"kernel-checked", "built"}


def drift(rows, backends):
    """The measured outcomes that differ from `cases.tsv`: (case ID, backend, recorded, measured)."""
    found = []
    for case, result in rows:
        for backend in backends:
            status = result[backend]["status"]
            measured = RECORDED_OUTCOME.get(status, status)
            if measured != case[backend]:
                found.append((case["id"], backend, case[backend], measured))
    return found


def failure(stage, code, log):
    diagnostic = log.read_text(errors="replace")
    if re.search(r"maximum (?:number of heartbeats|recursion depth)|exceeded.*(?:heartbeats|recursion)|deterministic.*timeout", diagnostic):
        return "resource-failure"
    if re.search(r"PANIC|uncaught exception|deep recursion was detected|Segmentation fault|core dumped|unknown free variable", diagnostic):
        return "process-failure"
    if code in {124, 137}:
        return "resource-failure"  # the process timeout or the memory cap: never equal to a recorded outcome
    if code < 0:
        return "process-failure"
    return stage + "-failure"


def first_diagnostic(log):
    lines = log.read_text(errors="replace").splitlines()
    for pattern in [r"error(?:\([^)]*\))?:|Error:|PANIC|Panic|uncaught exception|Forbidden:|Not implemented|timeout", r"refinedc:|refinedc-frontend:", r"Warning:|warning:"]:
        for line in lines:
            if re.search(pattern, line):
                return line[:350]
    return "See phase log."


def prepare_backend(backend, root, upstream, env, timeout):
    root.mkdir(parents=True, exist_ok=True)
    # The inputs are copied so neither frontend writes into the authored suite.
    if (root / "src").exists():
        shutil.rmtree(root / "src")
    shutil.copytree(HERE / "src", root / "src")
    project = (HERE / "rc-project.toml").read_text().splitlines(keepends=True)
    if backend == "rocq":
        # Upstream's project-file reader rejects the `define` key. Its preprocessor command defines those macros itself.
        (root / "rc-project.toml").write_text("".join(line for line in project if not line.startswith("define")))
        (root / "_CoqProject").touch()
        prefix = upstream / "_opam"
        env.update(COQLIB=str(prefix / "lib/coq"), ROCQLIB=str(prefix / "lib/coq"),
                   OCAMLPATH=str(prefix / "lib"), CAML_LD_LIBRARY_PATH=str(prefix / "lib/stublibs"),
                   OPAM_SWITCH_PREFIX=str(prefix), CERB_INSTALL_PREFIX=str(prefix),
                   PATH=str(prefix / "bin") + os.pathsep + env["PATH"])
        required = [upstream / "_build/default/frontend/main.exe", prefix / "bin/coqc",
                    prefix / "bin/coqchk", upstream / "_build/default/theories/typing/typing.vo"]
    else:
        required = [REPO / "frontend/.lake/build/bin/refinedc-frontend"]
        # The translator reads the settings it shares with upstream's file: the macros, and no include directory
        # of its own (the command line names RefinedC/include, as the paired run names upstream's).
        (root / "rc-project.toml").write_text(
            "[cpp]\n" + "".join(line for line in project if line.startswith("define")) + "use_rc_include = false\n")
        rel = os.path.relpath(REPO, root)
        (root / "lean-toolchain").write_text((REPO / "lean-toolchain").read_text())
        # The generated modules are the library `feature_suite`. `FeatureAudit` is the one default target: its root
        # module imports the proof modules that built, for --lake-check.
        (root / "lakefile.toml").write_text(
            'name = "feature-suite"\ndefaultTargets = ["FeatureAudit"]\n'
            f'packagesDir = "{rel}/.lake/packages"\n\n[leanOptions]\nautoImplicit = false\n\n'
            f'[[require]]\nname = "RefinedC"\npath = "{rel}"\n\n[[lean_lib]]\nname = "feature_suite"\n\n'
            '[[lean_lib]]\nname = "FeatureAudit"\n')
        (root / "FeatureAudit.lean").write_text("")
    for path in required:
        if not path.exists():
            raise FileNotFoundError(f"missing {backend} input: {path}")
    if backend == "lean":
        code = execute(["lake", "build", "+RefinedC"], root, env, root / "setup.log", timeout)
        if code:
            raise RuntimeError(f"Lean package setup failed ({code}): {root / 'setup.log'}")


def rocq_flags(upstream, root):
    flags = ["-q"]
    for part, logical in [("caesium", "caesium"), ("lithium", "lithium"), ("typing", "refinedc.typing")]:
        flags += ["-Q", upstream / "_build/default/theories" / part, logical]
    for path in sorted((root / "src").glob("*/proofs/*")):
        if path.is_dir():
            flags += ["-Q", path, f"{MODULE}.src.{path.parent.parent.name}.{path.name}"]
    return flags


def local_imports(path, logical, backend):
    content = path.read_text() if path.exists() else ""
    if backend == "lean":
        return re.findall(r"^import " + re.escape(logical) + r"\.(\w+)", content, re.M)
    return [name for imports in re.findall(
        r"From " + re.escape(logical) + r" Require (?:Import|Export) ([^.]+)\.", content)
        for name in imports.split()]


def stage_rocq_side_modules(source, out, logical):
    # Upstream imports side modules from the generated proof directory.
    # Follow those imports: a filename prefix can match another case's files.
    pending = list(out.glob("generated_*.v"))
    seen = set()
    while pending:
        path = pending.pop()
        if path in seen:
            continue
        seen.add(path)
        for module in local_imports(path, logical, "rocq"):
            target = out / (module + ".v")
            if not target.exists():
                shutil.copy2(source / target.name, target)
            pending.append(target)


def measure(case, backend, root, upstream, env, timeout):
    started = time.monotonic()
    result = measure_body(case, backend, root, upstream, env, timeout)
    logs = root / "logs" / Path(*case["id"].split("."))
    result["seconds"] = round(time.monotonic() - started, 2)
    for log in sorted(logs.glob("*.log")):
        continuation = False
        content = re.sub(r"\x1b\[[0-9;]*m", "", log.read_text(errors="replace"))
        for line in content.splitlines():
            warning = re.search(r"\b[Ww]arning\b|Invalid annotation \(ignored\)|Ignored attribute|non-determinism", line)
            if warning or (continuation and line.strip() and (line.startswith(" ") or line.startswith("["))):
                result["warnings"].append(f"{log.name}: {line[:350]}")
                continuation = True
            else:
                continuation = False
    return result


def lean_build_command(logical, sources):
    """Lake builds the case's modules and fails on a warning, so that `sorry` (a warning) is not a success."""
    return ["lake", "build", "--wfail", *(f"{logical}.{file}" for file in sources)]


def lean_build_failure(text, logical, sources):
    """Read a failed `lake build --wfail`: (stage, warning_only).

    Lake lists the targets that failed after "Some required targets logged failures:". The stage is that of the first
    module of the case, in import order, in that list: `proof` or `spec`; `build` when none is listed (Lake did not get
    as far as the case: not a judgment on it). Lake heads a module's output with a cross when it has an error and with a
    warning sign when it has warnings only, which fail the build under --wfail.
    """
    listed = set(re.findall(r"^- (\S+)$", text.partition("Some required targets logged failures:")[2], re.M))
    first = next((file for file in sources if f"{logical}.{file}" in listed), None)
    if first is None:
        return "build", False
    heads = re.findall(r"^(\S) \[\d+/\d+\] \w+ " + re.escape(f"{logical}.{first}") + r"(?: |$)", text, re.M)
    stage = "proof" if first.startswith("generated_proof_") else "spec"
    return stage, bool(heads) and all(head == "⚠" for head in heads)


def measure_body(case, backend, root, upstream, env, timeout):
    family, name = case["id"].split(".")
    logical = f"{MODULE}.src.{family}.{name}"
    logs = root / "logs" / family / name
    if logs.exists():
        shutil.rmtree(logs)
    logs.mkdir(parents=True, exist_ok=True)
    out = (root / MODULE / "src" / family / name if backend == "lean"
           else root / "src" / family / "proofs" / name)
    if out.exists():
        shutil.rmtree(out)
    if backend == "lean":
        built = root / ".lake/build/lib/lean" / MODULE / "src" / family / name
        if built.exists():
            shutil.rmtree(built)
        command = [REPO / "frontend/.lake/build/bin/refinedc-frontend", "-D", "REFINEDC_LEAN",
                   "-I", REPO / "RefinedC/include", "--out", out,
                   f"src/{family}/{name}.c"]
    else:
        out.mkdir(parents=True)
        command = [upstream / "_build/default/frontend/main.exe", "check", "--no-build", "--nostdinc",
                   "-I", upstream / "_opam/lib/cerberus-lib/runtime/libc/include",
                   "-I", upstream / "include", f"src/{family}/{name}.c"]
    result = {"status": "unmeasured", "theorems": [], "diagnostic": "", "warnings": [],
              "assumptions": {}, "contract_review": "required",
              "control_review": "required" if case["kind"] in {"negative", "source-negative"} else "not-applicable"}
    code = execute(command, root, env, logs / "frontend.log", timeout)
    if code:
        result.update(status=failure("frontend", code, logs / "frontend.log"), diagnostic=first_diagnostic(logs / "frontend.log"))
        return result
    extension = ".lean" if backend == "lean" else ".v"
    for file in ["generated_code", "generated_spec"]:
        if not (out / (file + extension)).exists():
            raise RuntimeError(f"frontend omitted {file}: {case['id']} ({backend})")
    wanted = case["functions"].split(",") if case["functions"] else []
    if backend == "rocq":
        stage_rocq_side_modules(root / "src" / family, out, logical)
    side = sorted(p.stem for p in out.glob("*" + extension) if not p.stem.startswith("generated_"))
    sources = ["generated_code", *side, "generated_spec"] + ["generated_proof_" + f for f in wanted]
    # Respect local imports, including manual proofs that import generated_spec.
    pending = dict.fromkeys(sources)
    sources = []
    while pending:
        ready = []
        for module in pending:
            path = out / (module + extension)
            dependencies = local_imports(path, logical, backend)
            if not set(dependencies) & pending.keys():
                ready.append(module)
        if not ready:
            raise RuntimeError(f"cyclic local module imports: {case['id']}: {list(pending)}")
        for module in ready:
            del pending[module]
            sources.append(module)
    def missing(file):
        path = out / (file + extension)
        if not path.exists():
            return f"Missing {file}{extension}"
        if file.startswith("generated_proof_") and not re.search(r"\b(?:theorem|Lemma) type_", path.read_text()):
            return f"{file} contains no body theorem"
        return None

    if backend == "lean":
        for file in sources:
            if missing(file):
                result.update(status="no-theorem", diagnostic=missing(file))
                return result
        # One Lake build of the case's modules, warnings as errors: a `sorry` is a warning.
        log = logs / "build.log"
        code = execute(lean_build_command(logical, sources), root, env, log, timeout)
        if code:
            stage, warning_only = lean_build_failure(log.read_text(errors="replace"), logical, sources)
            status = "warning-failure" if warning_only else failure(stage, code, log)
            result.update(status=status, diagnostic=first_diagnostic(log))
            return result
    else:
        for file in sources:
            if missing(file):
                result.update(status="no-theorem", diagnostic=missing(file))
                return result
            log = logs / (file + ".log")
            code = execute([upstream / "_opam/bin/coqc", *rocq_flags(upstream, root), out / (file + extension)],
                           root, env, log, timeout)
            if code:
                stage = "proof" if file.startswith("generated_proof_") else "spec"
                result.update(status=failure(stage, code, log), diagnostic=first_diagnostic(log))
                return result
    for file in sources:
        if file.startswith("generated_proof_"):
            result["theorems"].append(f"{logical}.{file}.type_{file.removeprefix('generated_proof_')}")
    if not wanted:
        result["status"] = "no-theorem"
    elif backend == "lean":
        result.update(status="built", assumption_review="not inspected: built by Lake, not replayed")
    else:
        result["status"] = "elaborated"
    return result


def lake_check(rows, root, env, timeout):
    """Lake's own check, once, over every Lean proof module that built. Not a claimed result: no sandbox."""
    modules = [name.rsplit(".", 1)[0] for _, result in rows if result["lean"]["status"] == "built"
               for name in result["lean"]["theorems"]]
    (root / "FeatureAudit.lean").write_text("".join(f"import {m}\n" for m in modules))
    log = root / "lake-check.log"
    # The package's dependencies are outside it, where Lake's sandbox cannot see them.
    code = execute(["lake", "check", "--inadvisably-no-sandbox"], root, env, log, timeout)
    if code:
        raise RuntimeError(f"lake check --inadvisably-no-sandbox failed ({code}): {log}")
    for _, result in rows:
        if result["lean"]["status"] == "built":
            result["lean"]["assumption_review"] = "lake check passed without its sandbox: not a claimed result"
    return len(modules)


def audit_rocq(rows, root, upstream, env, timeout):
    successes = [(case, result["rocq"]) for case, result in rows if result["rocq"]["status"] == "elaborated"]
    if not successes:
        return
    names = [name for _, result in successes for name in result["theorems"]]
    modules = [name.rsplit(".", 1)[0] for name in names]
    audit_dir = root / "audit"
    audit_dir.mkdir(exist_ok=True)
    source = audit_dir / "FeatureAudit.v"
    source.write_text("".join(f"Require Import {m}.\n" for m in modules) +
                      "".join(f'Goal True. idtac "ASSUMPTIONS {n}". Abort.\nPrint Assumptions {n}.\n' for n in names))
    flags = rocq_flags(upstream, root)
    commands = [[upstream / "_opam/bin/coqc", *flags, source],
                [upstream / "_opam/bin/coqchk", "-silent", *flags[1:], "-Q", audit_dir, "", "FeatureAudit"]]
    for index, command in enumerate(commands):
        log = root / ("axioms.log" if index == 0 else "replay.log")
        code = execute(command, root, env, log, timeout)
        if code:
            raise RuntimeError(f"rocq trust audit failed ({code}): {log}")
    sections = re.split(r"^ASSUMPTIONS (\S+)\n", (root / "axioms.log").read_text(), flags=re.M)
    assumptions = dict(zip(sections[1::2], sections[2::2]))
    for _, result in successes:
        for name in result["theorems"]:
            if name not in assumptions:
                raise RuntimeError(f"missing Rocq assumption result: {name}")
            result["assumptions"][name] = assumptions[name].strip()
        result["assumption_review"] = (
            "closed" if all(v == "Closed under the global context" for v in result["assumptions"].values())
            else "required: Rocq reports assumptions")
        result["status"] = "kernel-checked"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--case", action="append", default=[], help="case ID or family prefix; repeatable")
    parser.add_argument("--backend", choices=["both", "lean", "rocq"], default="both")
    parser.add_argument("--list", action="store_true")
    parser.add_argument("--jobs", type=int, default=1, help="independent cases in parallel; budget jobs times CAPPED_MEM_MAX")
    parser.add_argument("--timeout", type=int, default=600, help="wall seconds per process, never a Lean option")
    parser.add_argument("--lake-check", action="store_true",
                        help="after the builds, run `lake check --inadvisably-no-sandbox` once over the Lean proof "
                             "modules that built; allow it several minutes beyond --timeout's default")
    parser.add_argument("--compare", action="store_true",
                        help="compare each measured outcome with cases.tsv and exit 1 when any differs")
    args = parser.parse_args()
    if args.jobs < 1 or args.timeout < 1:
        parser.error("jobs and timeout must be positive")
    if args.lake_check and args.backend == "rocq":
        parser.error("--lake-check needs the lean backend")
    inventory = read_cases()
    for selector in args.case:
        if not any(c["id"] == selector or c["id"].startswith(selector + ".") for c in inventory):
            parser.error(f"no cases match selector: {selector}")
    cases = [c for c in inventory if not args.case or any(c["id"] == s or c["id"].startswith(s + ".") for s in args.case)]
    if not cases:
        parser.error("no cases selected")
    if args.list:
        for case in cases:
            print(f"{case['id']}\t{case['kind']}\t{case['feature']}")
        return 0
    scratch = REPO / ".tmp/feature-coverage"
    scratch.mkdir(parents=True, exist_ok=True)
    upstream = REPO / "deps/refinedc"
    backends = ["rocq", "lean"] if args.backend == "both" else [args.backend]
    report = {"status": "incomplete", "started": datetime.now(timezone.utc).isoformat(),
              "invocation": sys.argv[1:], "limits": {"jobs": args.jobs, "wall_seconds": args.timeout,
              "memory_per_job": os.environ.get("CAPPED_MEM_MAX", "8G")},
              "revision": subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=REPO, text=True).strip(),
              "dirty": subprocess.check_output(["git", "status", "--porcelain"], cwd=REPO, text=True).splitlines(),
              # The Lean measurement reads nothing of upstream; only a run that includes Rocq needs its checkout.
              "upstream_revision": ("absent (not read by --backend lean)" if backends == ["lean"] and not upstream.exists()
                                    else subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=upstream, text=True).strip()),
              "inputs": {str(p.relative_to(HERE)): hashlib.sha256(p.read_bytes()).hexdigest()
                         for p in sorted(HERE.rglob("*")) if p.is_file() and "__pycache__" not in p.parts},
              "tool_versions": {}, "cases": []}
    report_path = scratch / "results.json"
    # A failed invocation leaves an explicitly incomplete report, not yesterday's
    # successful result under the same filename.
    report_path.write_text(json.dumps(report, indent=2) + "\n")
    environments = {}
    for backend in backends:
        env = dict(os.environ, CAPPED_MEM_MAX=os.environ.get("CAPPED_MEM_MAX", "8G"))
        prepare_backend(backend, scratch / backend, upstream, env, args.timeout)
        environments[backend] = env
        command = [upstream / "_opam/bin/coqc", "--version"] if backend == "rocq" else ["lake", "env", "lean", "--version"]
        log = scratch / backend / "version.log"
        if execute(command, scratch / backend, env, log, args.timeout):
            raise RuntimeError(f"cannot identify {backend} version: {log}")
        report["tool_versions"][backend] = log.read_text().strip()
    def measure_case(case):
        result = {backend: {"status": "not-run"} for backend in ["rocq", "lean"]}
        for backend in backends:
            result[backend] = measure(case, backend, scratch / backend, upstream, environments[backend], args.timeout)
            print(f"{case['id']}\t{backend}\t{result[backend]['status']}\t{result[backend]['diagnostic']}", flush=True)
        return case, result
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        rows = list(pool.map(measure_case, cases))
    if "rocq" in backends:
        audit_rocq(rows, scratch / "rocq", upstream, environments["rocq"], args.timeout)
    replayed = None
    if args.lake_check:
        replayed = lake_check(rows, scratch / "lean", environments["lean"], max(args.timeout, 3600))
    for case, result in rows:
        for backend in backends:
            measured = result[backend]
            status = measured["status"]
            findings = []
            if case["kind"] in {"negative", "source-negative", "invalid-c", "annotation", "no-theorem"} and status in SUCCESS:
                findings.append("UNEXPECTED THEOREM: inspect control and generated contract")
            elif case["kind"] == "source-negative" and status not in {"frontend-failure", "proof-failure"}:
                findings.append("SOURCE CONTROL DID NOT REACH A REFUSAL OR FAILED PROOF")
            if case["kind"] in {"valid", "semantic"} and status == "no-theorem":
                findings.append("REQUIRED BODY THEOREM MISSING")
            if status in {"process-failure", "resource-failure"}:
                findings.append("CRASH OR RESOURCE FAILURE: not a support judgment")
            if measured.get("assumption_review", "").startswith("required"):
                findings.append("ROCQ ASSUMPTIONS REQUIRE REVIEW: kernel replay alone is insufficient")
            if case["kind"] == "negative" and status != "proof-failure":
                findings.append("NEGATIVE PROOF CONTROL NOT EXERCISED")
            measured["findings"] = findings
            for finding in findings:
                print(f"FINDING\t{case['id']}\t{backend}\t{finding}")
    report.update(status="completed", cases=[{**case, "results": result} for case, result in rows])
    report_path.write_text(json.dumps(report, indent=2) + "\n")
    print(f"Measurements completed: {scratch / 'results.json'}")
    if "lean" in backends:
        if replayed is None:
            print("Lean: proof modules were built by Lake and NOT replayed; no axioms were inspected "
                  "(--lake-check runs Lake's check once over them).")
        else:
            print(f"Lean: NOT CLAIMED — lake check ran without its sandbox and passed over {replayed} proof module(s).")
    print("Generated-contract review is still required before claiming feature support.")
    failures = sum(r[b]["status"] not in SUCCESS | {"no-theorem"} for _, r in rows for b in backends)
    print(f"REPORTED FAILURES: {failures} backend attempts (includes deliberate controls); see case kinds and phase diagnostics.")
    if args.compare:
        differing = drift(rows, backends)
        for name, backend, recorded, measured in differing:
            print(f"DRIFT\t{name}\t{backend}\trecorded {recorded}\tmeasured {measured}")
        print(f"COMPARED: {len(rows) * len(backends)} outcomes with cases.tsv ({', '.join(backends)}); {len(differing)} differ.")
        return 1 if differing else 0
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as error:
        sys.exit(f"feature suite ERROR: {error}")
