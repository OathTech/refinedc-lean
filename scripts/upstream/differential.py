#!/usr/bin/env python3
"""The driver differential: a measurement tool for the model work, run by hand. It is not a gate and not a release check.

It runs the pinned cerberus-lean driver and the Caesium stepper on the same programs (cerberus-lean's test suite and
upstream RefinedC's 57 sources), one Cabs JSON per source exported once and fed to both, puts each pair of outcomes in a
verdict class, and writes the counts per class to OUT/report.md. scripts/upstream/differential-filed.tsv records the
differences already looked at; the report says which classes seen are not in it.

Run it through scripts/upstream/check-differential.sh (which sources scripts/env.sh: this script needs CC_ROOT, CERB_WS
and the exported `cap` function, and stops without them). Every tool process runs under `cap timeout` with CAPPED_MEM_MAX
set; a timeout (124) or a kill (137) is that program's recorded outcome.

EXIT: 1 when the report has a problem to act on — a program without complete records, a witness whose verdict is not its
EXPECTED row, a FAIL row, a program the port accepts and the harness rejects, or a disagreement class seen in the suite
or the 57 that has no row in the filed table — and 0 otherwise. The driver's own crashes (INVALID, INVARIANT) are
findings about the driver: printed as `DRIVER FINDING`, and a problem only as any other class is, when not filed.

PHASES (each resumable: a per-program record under OUT/<corpus>/<key>/<phase>.json is reused unless --fresh):
  list      the inputs: every tests/**/*.c of the suite (LC_ALL=C order) and the Makefile's C_SRC of deps/refinedc,
            materialised as COPIES under OUT/src with Coq-module-valid names (RefinedC's frontend refuses a file whose
            name is not a Coq module path; the suite's `0001-x.c` names are); the csmith sources with the suite's own
            lane preparation (test_csmith_corpus.sh: the one `#include "csmith.h"` replaced by the CSMITH_MINIMAL shim)
  export    the preprocessed text (cc -E under the recipe) and the Cabs JSON (the OCaml producer `main.exe --cabs-json`)
  classify  from the Cabs JSON: a program with an entry point (`main` with no parameter) / main with arguments (the
            plan's §10 exclusion) / auxiliary (no `main`) / excluded with the reason (cpp or the parser rejects)
  port      the port's verdict (`refinedc-frontend`: accept / the fragment's rejection by class / the semantics' frontend
            error / uncaught / refuse / internal / timeout / killed)
  driver    `cerberus-lean --batch` (exhaustive) on the Cabs JSON of every program with an entry point; on a timeout
            also `--first` (a single trace, recorded as partial); the bound is 60 s
  stepper   `caesium-harness --main-only --compat` (the port's mode, upstream-compatible) on every program with an entry point the port accepts
  compare   the verdict of each program (the mapping of the plan's §2; the classes below)
  report    OUT/report.md and the summary (the exit status above)
  rc-sample RefinedC's own frontend (deps/refinedc, when built) on a sample, its verdict beside the port's

The comparison's classes (the plan's §2 maps a driver UB or error to a stuck Caesium configuration, an OOM to an
allocation failure, normal to normal with the same value):
  AGREE/value              every driver run normal with one value; the stepper returns it
  AGREE/unspecified        the driver's one value is Unspecified and the stepper returns poison: counted apart (the plan
                           states no such correspondence)
  AGREE/stuck:<kind>       every driver run UB (not UB035) or an execution error; the stepper is stuck
  AGREE/external:<f>       the driver stops at an unknown procedure f (no libc under the recipe); the stepper at the
                           same external call — both stop at the library boundary; counted apart, never as agreement
  DISJUNCT/<stepper class> a driver run is killed by UB035_unsequenced_race: the race disjunct; the stepper's outcome
  DRIVER-MULTI/among|not   the driver's runs end normally with SEVERAL values and no UB (the orders of unsequenced
                           sub-expressions); whether the stepper's value is one of them
  DRIVER-MIXED/<stepper>   the driver's runs are both normal and UB/error (not UB035)
  DRIVER-OOM/<stepper>     the driver's allocator fails (its OOM, the image of Caesium's allocation-failure branch,
                           which the stepper takes only when its own allocator refuses a block); the stepper's outcome
  DISAGREE/<shape>         the driver normal and the stepper stuck / external / another value; the driver UB or error
                           and the stepper returning. Global initializer warnings stay in the stepper record.
  NOT-COMPARABLE/<reason>  a side without an outcome: timeout, fuel, kill, unmapped construct, no entry point, the
                           driver's link failure, a poison stop of unknown origin opposite a driver UB/error, or the
                           driver's declared REFUSAL — `driver-refusal:<boundary>[:<item>]` for an envelope (the
                           outcome protocol below), `driver-refusal-legacy:<name>` for one of the three envelope-less
                           refusals matched by their text prefix (LEGACY_REFUSALS: each names its upstream mover)
  UPSTREAM-CRASH/<site>:<stepper class>   the driver's UPSTREAM_CRASH stop (a mirrored crash of upstream Cerberus, cited
                           by the envelope): no outcome of the semantics; filed like a disagreement, with the tray state
  LEGACY-PANIC/<payload>:<stepper class>   an envelope-less LemLib panic frame that is none of the three legacy refusals
                           (the generated model's failures; origin unattributed by design), keyed by its payload's first
                           line (a filing key, never an origin attribution) and the stepper's class: one filed class per
                           distinct failure, so a new envelope-less panic cannot join a filed row unseen
  INVALID/<shape>          the capture is outside the protocol (`decode_stop`'s `problems` non-empty: a malformed
                           envelope, a bad frame, an exit inconsistent with the records, a stop without a declared
                           outcome such as the driver's own stack overflow `driver-stack-overflow`): a finding about
                           the driver
  INVARIANT/<site>         the driver's INVARIANT stop (its own invariant broken): a finding about the driver
  FAIL/<reason>            a run that cannot be classified (the stepper's unreadable output, a record without a decode): a failure
The classes that are differences — the DISAGREE/DRIVER-*/DISJUNCT families and the stop families UPSTREAM-CRASH,
LEGACY-PANIC, INVALID, INVARIANT — are recorded in scripts/upstream/differential-filed.tsv (one row per class: the target,
the smallest witness and a note). The witnesses carry their classes on purpose and are compared with EXPECTED only.

THE OUTCOME PROTOCOL (cerberus-lean at pin 1bb518576;
upstream's consumer note lean_frontend/docs/2026-10-20_consumer-note-cerberus-caesium-outcome-protocol.md): a declared stop
of the driver is one line `cerberus-lean stop <fixed-array JSON>` with the class REFUSAL / UPSTREAM_CRASH / INVARIANT —
driver refusals one envelope per stderr line, empty stdout, exit 2; pure refusals and crashes in the LemLib panic frame,
exit 134; the typed kills as `ModelFailure` records (exit 1 single, exit 0 framed multiple). The driver's capture is taken
as RAW BYTES and decoded FIRST, on the complete streams, by the provider's own decoder — the pinned workspace's
scripts/observations.py (`decode_stop`), loaded by its resolved path (CERB_WS; the consumer note's recipe: the checkout
matching the driver, never a global module; no vendoring) — before any text decoding, the five-line / 500-character
truncation or the batch parser; `ModelFailure` records are never converted to ordinary `Error`s. Ordinary
Defined/Undefined/Error records are read as before. Every cause collection (stops, legacy panics, fuel, problems) is
attached to the summary before any status or resource early return; a non-empty `problems` is INVALID (never a crash
class).
"""
from __future__ import annotations

import argparse
import base64
import collections
import concurrent.futures
import dataclasses
import hashlib
import importlib.util
import json
import os
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

# T4's raw source inventory at the old pin 2b51d2a5 (the archive `cerberus-sl`, branch spike/T4-coverage at 1855b82d,
# docs/notes/2026-10-13_spike-T4-suite-lanes.md "Raw source inventory": `Path.rglob('*.c')` per directory, 6,610 files;
# cited by hash, never a dependency). Beside our denominator at the pin.
T4_RAW = {
    "address_space": 6, "bmc": 201, "bytes": 14, "cheri-ci": 247, "ci": 250, "cn_coverage": 97, "coverage": 212,
    "csmith": 1669, "csmith_findings": 8, "debug": 90, "examples": 5, "failure-probes": 12, "fixtures": 10, "float": 93,
    "freebsd": 2, "gcc-torture": 2858, "hacl-star": 10, "immaculate": 79, "libc_exec": 12, "libxml2": 5,
    "mem-scale-probes": 34, "minimal": 113, "multi_tu": 4, "multi_tu_tray": 14, "noodle-probes": 153,
    "parity-probes": 54, "pnvi_testsuite": 44, "speclab": 39, "suite": 144, "tcc": 70, "verify": 25, "z2-probes": 36,
}
T4_HEADLINE = "6,628 executed keys / 6,773 eligible occurrences (T4's 33-run reconciliation under the suite's own lane recipes, libc included)"

PHASES = ["list", "export", "classify", "port", "driver", "stepper", "compare", "report"]
DEFS = ["-D__refinedc__", "-D__cerb__"]
RC_DEFS = ["-D__refinedc__", "-D__cerb__", "-DDEBUG", "-DMAX_CPUS=4", "-DMAX_VMS=2", "-DHEAP_PAGES=10"]
STEPPER_FUEL = 1000000
PORT_TIMEOUT = 120
EXPORT_TIMEOUT = 300
STEPPER_TIMEOUT = 120
RUN_MEM = "8G"


def die(msg: str, code: int = 2):
    print(f"differential: {msg}", file=sys.stderr)
    sys.exit(code)


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def head(text: str, n: int = 400) -> str:
    return text if len(text) <= n else text[:n] + "…"


class Env:
    """The tools and directories, from env.sh's variables; every path is checked at start (fail closed). `stamp` is the
    identity of the binaries (sha256 of the driver with its decoder, the port, the harness, the producer with its runtime
    prefix, this script): a record carries the stamp of what produced it and is reused only under the same (review 1, F8;
    the export half since O5.10, the candidate-3 stop: an export record whose stamp differs or whose embedded paths do not
    resolve is regenerated, never reused, and its dependent records go with it when the products changed; the export
    stamp names the producer, its runtime prefix and the tests directory, the latter two RESOLVED, and the recipe embeds
    every directory resolved — so a record made in a worktree names the workspace's real paths and outlives the
    worktree, candidate 4's finding)."""

    def __init__(self, out: Path):
        cc_root = os.environ.get("CC_ROOT")
        if not cc_root:
            die("CC_ROOT not set: run through scripts/upstream/check-differential.sh (which sources scripts/env.sh)")
        if "BASH_FUNC_cap%%" not in os.environ:
            die("the `cap` function is not exported: source scripts/env.sh in bash first")
        self.root = Path(cc_root)
        self.out = out
        self.src = out / "src"
        # every semantics input comes from the pinned workspace (env.sh: CERB_*), never from the container's checkout
        # RESOLVED, as the runtime prefix below: the recipe embeds the suite sources' directories as include directories
        # (`-I<dir of the source>`), and CERB_TESTS is `$CERB_WS/tests` through the worktree's symlink, so a record made
        # in a worktree would name that worktree's path and be regenerated (export_stale) once the worktree is removed;
        # the workspace's real path survives it (candidate 4's check: 7027 re-exports, 961 dependents dropped, per removal)
        self.tests = resolved_env("CERB_TESTS")
        self.producer = Path(os.environ["CERB_PRODUCER"])
        # RESOLVED: the recipe embeds this prefix in every Cabs JSON (the include path of the runtime's headers, which the
        # driver's library-location test resolves and refuses when the directory is gone), so the records carry the
        # workspace's real path, not the path of the worktree that produced them (O5.10)
        self.producer_prefix = resolved_env("CERB_PRODUCER_PREFIX")
        self.driver_runtime = self.producer_prefix / "lib/cerberus-lib/runtime"
        self.lean_runtime = Path(os.environ["CERB_LEAN_RUNTIME"])
        self.driver = Path(os.environ["CERB_WS"]) / "lean_frontend/.lake/build/bin/cerberus-lean"
        self.port = self.root / "frontend/.lake/build/bin/refinedc-frontend"
        self.harness = self.root / "frontend/.lake/build/bin/caesium-harness"
        # the provider's decoder at the pin: the workspace's scripts/observations.py (env.sh: CERB_WS), by resolved path
        ws = os.environ.get("CERB_WS")
        if not ws:
            die("CERB_WS not set: run through scripts/upstream/check-differential.sh (which sources scripts/env.sh)")
        self.obs, self.obs_path = load_observations(Path(ws))
        self.rc = self.root / "deps/refinedc"
        self.rc_exe = self.rc / "_build/default/frontend/main.exe"
        self.rc_runtime = self.rc / "_opam/lib/cerberus-lib/runtime"
        for p in [self.tests, self.producer, self.driver_runtime / "libc/include/stddef.h",
                  self.lean_runtime / "libcore/std.core", self.driver, self.port, self.harness, self.rc / "Makefile"]:
            if not p.exists():
                die(f"missing {p} (build the packages and the semantics workspace first)")
        self.cpp_sh = out / "cpp.sh"
        # a driver record carries the stamp of the driver AND of the decoder that read its capture
        self.stamp = {"driver": sha(self.driver) + "+" + sha(self.obs_path), "port": sha(self.port), "harness": sha(self.harness),
                      "differential": sha(Path(__file__)),
                      # an export record carries the producer's sha and the resolved runtime prefix's (O5.10): a record made by
                      # another producer or under another prefix is regenerated, never reused
                      "export": sha(self.producer) + "+" + hashlib.sha256(str(self.producer_prefix).encode()).hexdigest() +
                      "+" + hashlib.sha256(str(self.tests).encode()).hexdigest()}   # … and the resolved tests directory (the corpus)

    def write_cpp_wrapper(self):
        # RefinedC's cpp command (cerb_wrapper.ml cpp_cmd) with the producer's `-include X` pairs dropped (the
        # producer appends `-include <runtime>/libc/include/builtins.h`, which is not part of the recipe: the W2
        # note's F8/F11); `--nostdinc` keeps it from appending its own include dirs after the recipe's.
        self.out.mkdir(parents=True, exist_ok=True)
        self.cpp_sh.write_text(
            "#!/bin/sh\n# RefinedC's cpp command with the producer's `-include X` pairs dropped (scripts/upstream/differential.py).\n"
            "n=$#; skip=0\nwhile [ $n -gt 0 ]; do\n  a=$1; shift; n=$((n-1))\n  if [ \"$skip\" = 1 ]; then skip=0; continue; fi\n"
            "  case \"$a\" in -include) skip=1; continue;; esac\n  set -- \"$@\" \"$a\"\ndone\n"
            "exec cc -E -C -Werror -nostdinc -undef -funsigned-char \"$@\"\n")
        self.cpp_sh.chmod(0o755)


def resolved_env(var: str) -> Path:
    """The directory named by the environment variable `var`, RESOLVED (symlinks followed): the recipe embeds it in the
    records, which outlive the worktree whose symlink named it."""
    return Path(os.environ[var]).resolve()


def run(cmd: list[str], cwd: Path, timeout: int, mem: str, env_extra: dict | None = None, stdin_text: str | None = None,
        raw: bool = False):
    """A tool process under `cap timeout` (the cap outermost, CAPPED_MEM_MAX=mem) with LEAN_ABORT_ON_PANIC=1 and the
    diagnostics unstyled (NO_COLOR=1, TERM=dumb: the protocol's pin for every engine invocation).
    Returns (rc, stdout, stderr, seconds); the streams as text (replacement characters for undecodable bytes) or, with
    `raw`, as the complete BYTES — the driver's capture, decoded by the protocol before any text decoding (the module
    docstring). rc 124 = timeout, 137 = killed by the cap."""
    env = dict(os.environ)
    env["CAPPED_MEM_MAX"] = mem
    env["LEAN_ABORT_ON_PANIC"] = "1"
    env["NO_COLOR"] = "1"
    env["TERM"] = "dumb"
    if env_extra:
        env.update(env_extra)
    full = ["bash", "-c", 'cap timeout "$@"', "_", str(timeout)] + cmd
    t0 = time.monotonic()
    if raw:
        p = subprocess.run(full, cwd=str(cwd), env=env, input=None if stdin_text is None else stdin_text.encode(), capture_output=True)
    else:
        p = subprocess.run(full, cwd=str(cwd), env=env, input=stdin_text, capture_output=True, text=True, errors="replace")
    return p.returncode, p.stdout, p.stderr, round(time.monotonic() - t0, 3)


def load_observations(ws: Path):
    """The provider's decoder at the pin: `scripts/observations.py` of the pinned workspace `ws` (env.sh's CERB_WS), loaded
    by its RESOLVED path and checked to be the module loaded (the consumer note's recipe: the explicitly selected provider
    checkout matching the driver, never an arbitrary global `observations` module; it reads `cap_oom.regex` beside itself,
    one more reason it is called in place and not vendored). Fails closed on a missing file or a missing function."""
    path = (ws / "scripts/observations.py").resolve()
    if not path.is_file():
        die(f"the provider's decoder is missing: {path} (CERB_WS must be the pinned, primed workspace)")
    spec = importlib.util.spec_from_file_location("cerberus_lean_observations", str(path))
    if spec is None or spec.loader is None:
        die(f"the provider's decoder cannot be loaded: {path}")
    mod = importlib.util.module_from_spec(spec)
    sys.modules["cerberus_lean_observations"] = mod
    spec.loader.exec_module(mod)
    resolved = Path(getattr(mod, "__file__", "")).resolve()
    if resolved != path:
        die(f"the decoder loaded is not the workspace's: {resolved} (expected {path})")
    for name in ("decode_stop", "parse_stop", "escape", "Refusal", "UpstreamCrash", "Invariant", "StopDecode", "ProtocolError", "STOP_PREFIX"):
        if not hasattr(mod, name):
            die(f"the provider's decoder {path} lacks `{name}`: not the outcome protocol's observations.py")
    return mod, path


# ---------------------------------------------------------------- the inputs

def sanitise_segment(seg: str) -> str:
    s = re.sub(r"[^A-Za-z0-9_]", "_", seg)
    if not re.match(r"[A-Za-z]", s):
        s = "c_" + s
    return s


def key_of(rel: str) -> str:
    """The Coq-module-valid relative path of a source's copy: every segment a Coq identifier, the stem too."""
    parts = rel.split("/")
    stem = parts[-1][:-2] if parts[-1].endswith(".c") else parts[-1]
    return "/".join(sanitise_segment(p) for p in parts[:-1] + [stem])


class Inputs:
    """The programs: (corpus, rel) with their copies; corpus `suite` (the test suite), `rc` (RefinedC's 57) or
    `witness` (frontend/tests/differential, the check's regression witnesses with their EXPECTED verdicts)."""

    def __init__(self, env: Env, filters: list[str], maximum: int | None, corpora: list[str]):
        self.env = env
        self.rows: list[dict] = []
        self.witness_dir = (env.root / "frontend/tests/differential").resolve()   # embedded in the witness records as the suite's directory is
        corp = []
        if "suite" in corpora:
            corp.append(("suite", sorted(p.relative_to(env.tests).as_posix() for p in env.tests.rglob("*.c"))))
        if "rc" in corpora:
            corp.append(("rc", self.rc_sources()))
        if "witness" in corpora:
            corp.append(("witness", sorted(p.name for p in self.witness_dir.glob("*.c"))))
        seen = {}
        for corpus, rels in corp:
            for rel in rels:
                if filters and not any(f in rel for f in filters):
                    continue
                key = key_of(rel)
                if (corpus, key) in seen:
                    die(f"the sanitised names collide: {rel} and {seen[(corpus, key)]}")
                seen[(corpus, key)] = rel
                self.rows.append({"corpus": corpus, "rel": rel, "key": key})
        if maximum is not None:
            self.rows = self.rows[:maximum]
        if not self.rows:
            die("no input matched")

    def rc_sources(self) -> list[str]:
        """The Makefile's C_SRC of deps/refinedc, evaluated by make in a scratch copy (the W2 differential's way)."""
        scratch = self.env.out / "rc-src"
        if not (scratch / "Makefile").exists():
            scratch.mkdir(parents=True, exist_ok=True)
            for d in ["examples", "tutorial", "linux", "include", "rc-project.toml", "Makefile"]:
                src = self.env.rc / d
                dst = scratch / d
                if src.is_dir():
                    shutil.copytree(src, dst)
                else:
                    shutil.copy2(src, dst)
        p = subprocess.run(["make", "-s", "-f", "Makefile", "--eval=w3-c-src: ; @echo $(C_SRC)", "w3-c-src"],
                           cwd=str(scratch), capture_output=True, text=True)
        if p.returncode != 0 or not p.stdout.split():
            die(f"C_SRC could not be evaluated: {p.stderr}")
        return p.stdout.split()

    def original(self, row: dict) -> Path:
        base = {"suite": self.env.tests, "rc": self.env.out / "rc-src", "witness": self.witness_dir}[row["corpus"]]
        return base / row["rel"]

    def expected(self) -> dict[str, str]:
        """The witnesses' EXPECTED verdicts (name → verdict); a malformed row is a failure."""
        out = {}
        for line in (self.witness_dir / "EXPECTED").read_text().splitlines():
            if not line.strip() or line.startswith("#"):
                continue
            f = line.split("\t")
            if len(f) != 2 or not f[1].strip():
                die(f"malformed EXPECTED row: {line!r}")
            out[f[0]] = f[1].strip()
        return out

    def copy_path(self, row: dict) -> Path:
        # the 57 are run IN the scratch copy of deps/refinedc (their names are Coq module paths already, and their
        # includes are relative to the tree: exactly the W2 differential's setting); the others get a copy
        if row["corpus"] == "rc":
            return self.env.out / "rc-src" / row["rel"]
        return self.env.src / row["corpus"] / (row["key"] + ".c")

    def record_dir(self, row: dict) -> Path:
        return self.env.out / "records" / row["corpus"] / row["key"]

    def materialise(self, row: dict) -> dict:
        """The copy of a source under its Coq-valid name; csmith sources with the suite lane's shim."""
        orig = self.original(row)
        dst = self.copy_path(row)
        dst.parent.mkdir(parents=True, exist_ok=True)
        text = orig.read_bytes()
        prep = "copy"
        if dst == orig:
            prep = "in place (the scratch copy of deps/refinedc)"
        if row["corpus"] == "suite" and row["rel"].startswith("csmith/") and b'#include "csmith.h"' in text:
            # the suite's own preparation (scripts/test_csmith_corpus.sh): the one `#include "csmith.h"` becomes
            # `#define CSMITH_MINIMAL` + `#include "csmith_cerberus.h"`, the shim and safe_math.h beside the copy
            if text.count(b'#include "csmith.h"') != 1:
                die(f"{row['rel']}: not exactly one #include \"csmith.h\"")
            text = text.replace(b'#include "csmith.h"', b'#define CSMITH_MINIMAL\n#include "csmith_cerberus.h"')
            for h in ["csmith_cerberus.h", "safe_math.h"]:
                hdst = dst.parent / h
                if not hdst.exists():
                    shutil.copy2(self.env.tests / "csmith" / h, hdst)
            prep = "csmith-shim (the suite's test_csmith_corpus.sh preparation)"
        if dst != orig and (not dst.exists() or dst.read_bytes() != text):
            dst.write_bytes(text)
        return {"original": str(orig), "copy": str(dst), "original_sha256": hashlib.sha256(orig.read_bytes()).hexdigest(),
                "copy_sha256": hashlib.sha256(text).hexdigest(), "preparation": prep, "bytes": len(orig.read_bytes())}


# ---------------------------------------------------------------- the records

def load(path: Path):
    return json.loads(path.read_text()) if path.exists() else None


def save(path: Path, rec: dict):
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(".tmp")
    tmp.write_text(json.dumps(rec, indent=1, sort_keys=True))
    tmp.replace(path)


# ---------------------------------------------------------------- export

def include_dirs(env: Env, inputs: Inputs, row: dict) -> list[str]:
    """The recipe's include directories: the driver's runtime libc headers (byte-identical to RefinedC's pinned
    Cerberus's, but under the directory the driver classifies as its library) and, for the suite, the source's own
    directory (the project include dir of a one-file project; sibling headers and `#include "x.c"` resolve there); for
    the 57, RefinedC's rc-project.toml include dirs of the scratch copy, as main.ml builds them."""
    inc = [f"-I{env.driver_runtime}/libc/include"]
    if row["corpus"] != "rc":
        inc.append(f"-I{inputs.original(row).parent}")
    else:
        root = env.out / "rc-src"
        for d in ["include", "examples/include", "linux/pkvm/include", "examples/scheduler/include"]:
            inc.append(f"-I{root / d}")
    return inc


REGENERATED: collections.Counter = collections.Counter()   # the export phase's regenerations of PRESENT records, by reason
REUSED: collections.Counter = collections.Counter()        # … and its reuses of present records (the export line states both)
DEPENDENT_RECORDS = ["classify.json", "port.json", "driver.json", "stepper.json", "compare.json"]


def export_stale(rec: dict, stamp: str) -> str | None:
    """Why a present export record must be regenerated, or None when it is reusable (O5.10; fail closed): its stamp is
    not this producer's under this runtime prefix (a missing stamp included), or a path it embeds — the recipe's include
    directories, the producer's runtime prefix and cpp wrapper, the working directory — does not resolve on this machine
    (the Cabs JSON embeds the same include path, which the driver's library-location test refuses when it is gone)."""
    if rec.get("stamp") != stamp:
        return "stamp"
    paths = [rec.get("cwd", "")] + [a[2:] for a in rec.get("cpp_cmd", []) if a.startswith("-I")]
    for a in rec.get("producer_cmd", []):
        if a.startswith("--runtime="):
            paths.append(a[len("--runtime="):])
        elif a.startswith("--cpp="):
            words = a[len("--cpp="):].split(" ")
            paths.append(words[0])
            paths += [w[2:] for w in words[1:] if w.startswith("-I")]
    for q in paths:
        if not q or not Path(q).exists():
            return f"path: {q or '(empty)'}"
    return None


def products_changed(old: dict, new: dict) -> bool:
    """Whether a regenerated export's products differ from the record they replace: the dependent records (classify, port,
    driver, stepper, compare) ran on the old products and are stale then."""
    return (old.get("cpp_rc") != new.get("cpp_rc") or old.get("producer_rc") != new.get("producer_rc") or
            old.get("json_sha256") != new.get("json_sha256") or
            (old.get("i_sha256") is not None and old.get("i_sha256") != new.get("i_sha256")))


def phase_export(env: Env, inputs: Inputs, row: dict, fresh: bool) -> dict:
    rd = inputs.record_dir(row)
    rec_path = rd / "export.json"
    old = load(rec_path)
    # a present record is reused only when its stamp is this producer's under this runtime prefix and every path it embeds
    # resolves (export_stale; O5.10); its products (the Cabs JSON is large: 13 GB over the suite) may be removed between runs
    # and are regenerated by `ensure_products` when a later phase has to run on them
    if old and not fresh:
        why = export_stale(old, env.stamp["export"])
        if why is None:
            REUSED["reused"] += 1
            return old
        REGENERATED[why.split(":")[0]] += 1
    mat = inputs.materialise(row)
    copy = Path(mat["copy"])
    cwd = env.out / "rc-src" if row["corpus"] == "rc" else env.src / row["corpus"]
    cwd = cwd.resolve()   # embedded in the record (`cwd`): the records root's real path, as the include directories are
    rel_copy = copy.relative_to(cwd).as_posix()
    inc = include_dirs(env, inputs, row)
    defs = RC_DEFS if row["corpus"] == "rc" else DEFS
    rd.mkdir(parents=True, exist_ok=True)
    cpp_cmd = ["cc", "-E", "-C", "-Werror", "-nostdinc", "-undef", "-funsigned-char"] + inc + defs + [rel_copy]
    rc, out, err, _ = run(cpp_cmd, cwd, EXPORT_TIMEOUT, RUN_MEM)
    rec = {**mat, "rel_copy": rel_copy, "cwd": str(cwd), "cpp_cmd": cpp_cmd, "cpp_rc": rc, "cpp_err": head(err), "stamp": env.stamp["export"]}
    if rc == 0:
        (rd / "src.i").write_text(out)
        rec["i_sha256"] = hashlib.sha256(out.encode()).hexdigest()
        prod = [str(env.producer), f"--runtime={env.producer_prefix}", "--nostdinc", "--nolibc", "--cabs-json",
                "--cpp=" + " ".join([str(env.cpp_sh)] + inc + defs), rel_copy]
        qrc, qout, qerr, _ = run(prod, cwd, EXPORT_TIMEOUT, RUN_MEM)
        rec["producer_cmd"] = prod
        rec["producer_rc"] = qrc
        rec["producer_err"] = head(qerr)
        if qrc == 0:
            (rd / "src.json").write_text(qout)
            rec["json_sha256"] = hashlib.sha256(qout.encode()).hexdigest()
    save(rec_path, rec)
    # the cascade: the records of the later phases ran on the replaced record's products; when those changed, they are
    # stale and go (recomputed by their phases), never reused under their own stamps
    if old is not None and products_changed(old, rec):
        for f in DEPENDENT_RECORDS:
            (rd / f).unlink(missing_ok=True)
        REGENERATED["dependents dropped"] += 1
    return rec


def ensure_products(env: Env, inputs: Inputs, row: dict) -> dict:
    """The export record with its products present: a successful export whose `src.i`/`src.json` were removed is redone
    (the same recipe; the record's hashes must agree, else it is a failure)."""
    rd = inputs.record_dir(row)
    rec = load(rd / "export.json")
    if rec is None:
        die(f"{row['rel']}: no export record")
    if rec["cpp_rc"] == 0 and rec.get("producer_rc") == 0 and not ((rd / "src.i").exists() and (rd / "src.json").exists()):
        new = phase_export(env, inputs, row, fresh=True)
        if new.get("json_sha256") != rec.get("json_sha256") or new.get("copy_sha256") != rec.get("copy_sha256"):
            die(f"{row['rel']}: the regenerated Cabs JSON differs from the recorded one (the recipe or the producer moved)")
        return new
    return rec


def execution_cwd(env: Env, inputs: Inputs, row: dict, exported: dict) -> Path:
    """Resolve a reusable export under the current records root.

    Export commands retain their original provenance, including absolute paths.
    Those paths may name a deleted worktree after the records directory moves.
    Check the current copy against the export before using its current directory.
    """
    cwd = (env.out / "rc-src" if row["corpus"] == "rc" else env.src / row["corpus"]).resolve()
    copy = inputs.copy_path(row)
    if copy.relative_to(cwd).as_posix() != exported["rel_copy"]:
        die(f"{row['rel']}: current source name differs from the export")
    if not copy.exists():
        inputs.materialise(row)
    if sha(copy) != exported["copy_sha256"]:
        die(f"{row['rel']}: current source copy differs from the export")
    return cwd


# ---------------------------------------------------------------- classify

def find_main(tu: dict):
    """The `main` definition of a Cabs translation unit: (found, params) where params is the list of parameter
    declarations of the outermost function declarator; None when no definition named main exists."""
    for d in tu.get("decls", []):
        if d.get("tag") != "EDecl_func":
            continue
        decl = d["def"]["declarator"]
        name, params = declarator_name_params(decl)
        if name == "main":
            return params
    return None


def declarator_name_params(decl: dict):
    """The identifier and the parameter list of a function declarator (`int main(void)`, `int (main)(void)`)."""
    params = None
    node = decl.get("direct") if isinstance(decl, dict) else None
    name = None
    while isinstance(node, dict):
        tag = node.get("tag")
        if tag == "DDecl_identifier":
            name = node["id"]["name"]
            break
        if tag == "DDecl_function":
            params = node.get("params")
            node = node.get("direct")
        elif tag == "DDecl_declarator":
            node = node.get("declarator", {}).get("direct")
        elif tag in ("DDecl_array",):
            node = node.get("direct")
        else:
            break
    return name, params


def classify_main(params) -> str:
    """`program` for `main()` / `main(void)`, else `main-args`."""
    if params is None:
        return "program"
    plist = params.get("params", []) if isinstance(params, dict) else []
    if not plist:
        return "program"
    if len(plist) == 1 and plist[0].get("tag") == "PDeclaration_abs_decl":
        specs = plist[0].get("specifiers", {}).get("type_specifiers", [])
        if len(specs) == 1 and specs[0].get("spec") == "TSpec_void" and plist[0].get("abstract_declarator") is None:
            return "program"
    return "main-args"


def phase_classify(env: Env, inputs: Inputs, row: dict, fresh: bool) -> dict:
    rd = inputs.record_dir(row)
    rec_path = rd / "classify.json"
    rec = load(rec_path)
    if rec and not fresh:
        return rec
    ex = load(rd / "export.json")
    if ex is None:
        die(f"{row['rel']}: no export record")
    if ex["cpp_rc"] != 0:
        rec = {"class": "excluded", "reason": "cpp rejects under the recipe", "detail": ex["cpp_err"]}
    elif ex.get("producer_rc") != 0:
        rec = {"class": "excluded", "reason": "the C parser rejects", "detail": ex.get("producer_err")}
    else:
        try:
            tu = json.loads((rd / "src.json").read_text())
            params = find_main(tu)
        except Exception as e:  # a JSON the reader cannot walk is a failure row, never a default
            rec = {"class": "FAIL", "reason": f"the Cabs JSON cannot be read: {e}"}
            save(rec_path, rec)
            return rec
        if params is None and find_main_present(tu) is False:
            rec = {"class": "auxiliary", "reason": "no definition of main"}
        else:
            c = classify_main(params)
            rec = {"class": c, "reason": "main with no parameter" if c == "program" else "main with parameters (the plan's §10: `main` with arguments is excluded)",
                   "params": json.dumps(params)[:300] if params else "()"}
    rec["name_class"] = name_class(row["rel"])
    save(rec_path, rec)
    return rec


def find_main_present(tu: dict) -> bool:
    for d in tu.get("decls", []):
        if d.get("tag") == "EDecl_func":
            name, _ = declarator_name_params(d["def"]["declarator"])
            if name == "main":
                return True
    return False


def name_class(rel: str) -> str:
    """The suite's own file-name conventions (expectations, not exclusions), shown beside the classification."""
    for suf in [".syntax-only.c", ".exhaust.c", ".fail.c", ".undef.c", ".unsup.c", ".unsupported.c", ".error.c", ".libc.c", ".exec.c"]:
        if rel.endswith(suf):
            return suf
    return ""


# ---------------------------------------------------------------- the port

def port_verdict(rc: int, err: str) -> tuple[str, str]:
    """The verdict class and its message (the W2 note's exits: 0 accept; 1 Panic.panic — RefinedC's rejection or a
    Cerberus frontend error — or the port's refusal on a finding; 125 an uncaught exception / an internal error)."""
    # the verdict is read from the refusal line: the analyses' `[loc] Warning: …` lines come before it
    lines = [l for l in err.splitlines() if l.strip() and not l.startswith("Ignored attribute") and not re.match(r"^\[[^\]]*\] Warning: ", l)]
    first = lines[0] if lines else ""
    if rc == 0:
        return "accept", ""
    if rc == 124:
        return "timeout", ""
    if rc == 137:
        return "killed", ""
    if rc == 2 and first.startswith("unsupported-extension:"):
        return "unsupported-extension", first
    if rc == 1:
        if any("finding(s) above" in l for l in lines):
            return "refuse", first
        m = re.match(r"^\[[^\]]*\] (.*)$", first)
        msg = m.group(1) if m else first
        if msg.startswith("Frontend error."):
            return "frontend-error", (lines[1] if len(lines) > 1 else msg)
        if msg.startswith("Not implemented:"):
            return "not_impl", msg
        if msg.startswith("Forbidden:"):
            return "forbidden", msg
        return "panic", msg
    if rc == 125:
        return "uncaught", " ".join(lines[:2])
    if rc == 134:
        panic = next((l for l in lines if l.startswith("PANIC at")), first)
        return "abort", panic
    return f"exit{rc}", first


def phase_port(env: Env, inputs: Inputs, row: dict, fresh: bool) -> dict:
    rd = inputs.record_dir(row)
    rec_path = rd / "port.json"
    rec = load(rec_path)
    if rec and not fresh and (rec.get("verdict") == "not-run" or rec.get("stamp") == env.stamp["port"]):
        return rec
    cl = load(rd / "classify.json")
    ex = load(rd / "export.json")
    if cl is None or ex is None:
        die(f"{row['rel']}: records missing")
    if cl["class"] in ("excluded", "FAIL"):
        rec = {"verdict": "not-run", "message": cl["reason"]}
        save(rec_path, rec)
        return rec
    ex = ensure_products(env, inputs, row)
    outdir = rd / "port-out"
    shutil.rmtree(outdir, ignore_errors=True)
    outdir.mkdir(parents=True)
    cwd = execution_cwd(env, inputs, row, ex)
    cmd = [str(env.port), "--runtime", str(env.lean_runtime), "--root", str(cwd), "--source", ex["rel_copy"],
           "--cpp", str(rd / "src.i"), "--coq-root", "refinedc", "--out", str(outdir),
           "--labeled-locs", str(outdir / "labeled.locs"), str(rd / "src.json")]
    rc, out, err, secs = run(cmd, cwd, PORT_TIMEOUT, RUN_MEM)
    v, msg = port_verdict(rc, err)
    rec = {"verdict": v, "message": head(msg, 300), "rc": rc, "seconds": secs, "stderr": head(err, 600),
           "wrote": (outdir / "generated_code.v").exists(), "cmd": cmd, "stamp": env.stamp["port"]}
    save(rec_path, rec)
    return rec


# ---------------------------------------------------------------- the driver

DRIVER_TIMEOUT = 60
RE_DEFINED = re.compile(r'^Defined \{value: "((?:[^"\\]|\\.)*)", stdout: "((?:[^"\\]|\\.)*)", stderr: "((?:[^"\\]|\\.)*)", blocked: "([^"]*)"\}$')
RE_UNDEF = re.compile(r'^Undefined \{ub: "(.*)", stderr: "((?:[^"\\]|\\.)*)", loc: "([^"]*)"\}$')
RE_ERROR = re.compile(r'^Error \{msg: "(.*)"\}$')
RE_MODEL = re.compile(r'^ModelFailure \{msg: "(.*)"\}$')
RE_EXEC = re.compile(r"^EXECUTION \d+:$")


def parse_driver(out: str) -> tuple[list[dict], list[str]]:
    """The batch output's records (one per execution) and the lines it could not read."""
    runs, bad = [], []
    for line in out.splitlines():
        if not line.strip() or RE_EXEC.match(line):
            continue
        m = RE_DEFINED.match(line)
        if m:
            runs.append({"kind": "Defined", "value": m.group(1), "stdout": m.group(2), "stderr": m.group(3), "blocked": m.group(4)})
            continue
        m = RE_UNDEF.match(line)
        if m:
            runs.append({"kind": "Undefined", "ub": m.group(1), "loc": m.group(3)})
            continue
        m = RE_ERROR.match(line)
        if m:
            runs.append({"kind": "Error", "msg": m.group(1)})
            continue
        m = RE_MODEL.match(line)
        if m:
            # a typed kill: its envelope is read by the protocol's decoder (driver_record), never converted to an Error
            runs.append({"kind": "ModelFailure", "msg": m.group(1)})
            continue
        bad.append(line)
    return runs, bad


CAPTURE_KEEP = 1 << 20   # the raw streams kept in the record up to this many bytes each (the decode already ran on all of them)


def outcome_record(decoded) -> dict:
    """The decoder's `StopDecode` serialised for the record: every occurrence with its channel, execution index, source
    position and complete constructor (`kind` is a property, added by hand); a legacy panic's payload losslessly as hex."""
    def pos(p) -> dict:
        return {"line": p.line, "offset": p.offset}

    def stop(st) -> dict:
        d = dataclasses.asdict(st)
        d["kind"] = st.kind
        return d
    return {"stops": [{"channel": o.channel, "execution": o.execution, "position": pos(o.position), "stop": stop(o.stop)} for o in decoded.stops],
            "legacy_panics": [{"payload_hex": p.payload.hex(), "position": pos(p.position)} for p in decoded.legacy_panics],
            "fuel": [{"form": f.form, "execution": f.execution, "position": pos(f.position)} for f in decoded.fuel],
            "problems": [{"channel": p.channel, "position": pos(p.position), "reason": p.reason} for p in decoded.problems]}


def driver_record(obs, rc: int, out_b: bytes, err_b: bytes, secs: float, cmd: list[str]) -> dict:
    """One driver run's record from its RAW capture: the outcome protocol decoded FIRST, on the complete bytes and the
    original exit status (the module docstring); then the text, the batch records and the display truncations."""
    decoded = obs.decode_stop(out_b, err_b, rc)
    out = out_b.decode("utf-8", errors="replace")
    err = err_b.decode("utf-8", errors="replace")
    runs, bad = parse_driver(out)
    return {"rc": rc, "seconds": secs, "runs": runs, "unparsed": bad[:5], "stderr": head(err, 500),
            "outcome": outcome_record(decoded),
            "stdout_b64": base64.b64encode(out_b[:CAPTURE_KEEP]).decode("ascii"), "stderr_b64": base64.b64encode(err_b[:CAPTURE_KEEP]).decode("ascii"),
            "capture_bytes": [len(out_b), len(err_b)], "cmd": cmd}


def run_driver(env: Env, json_path: Path, cwd: Path, first: bool) -> dict:
    # The port translates under HafniumImpl (RefinedCFrontend.Pipeline); the driver must run the same profile (D20).
    cmd = [str(env.driver), "--batch", "--impl-profile=hafnium"] + (["--first"] if first else []) + ["--runtime", str(env.producer_prefix), str(json_path)]
    rc, out_b, err_b, secs = run(cmd, cwd, DRIVER_TIMEOUT, RUN_MEM, raw=True)
    return driver_record(env.obs, rc, out_b, err_b, secs, cmd)


def phase_driver(env: Env, inputs: Inputs, row: dict, fresh: bool) -> dict:
    rd = inputs.record_dir(row)
    rec_path = rd / "driver.json"
    rec = load(rec_path)
    if rec and not fresh and (rec["status"] == "not-run" or rec.get("stamp") == env.stamp["driver"]):
        return rec
    cl = load(rd / "classify.json")
    ex = load(rd / "export.json")
    if cl["class"] != "program":
        rec = {"status": "not-run", "reason": f"class {cl['class']}"}
        save(rec_path, rec)
        return rec
    ex = ensure_products(env, inputs, row)
    cwd = execution_cwd(env, inputs, row, ex)
    r = run_driver(env, rd / "src.json", cwd, first=False)
    rec = {"status": "run", "exhaustive": r, "stamp": env.stamp["driver"]}
    if r["rc"] == 124:
        rec["first"] = run_driver(env, rd / "src.json", cwd, first=True)
    save(rec_path, rec)
    return rec


# ---------------------------------------------------------------- the stepper

def phase_stepper(env: Env, inputs: Inputs, row: dict, fresh: bool) -> dict:
    rd = inputs.record_dir(row)
    rec_path = rd / "stepper.json"
    rec = load(rec_path)
    if rec and not fresh and (rec["status"] == "not-run" or rec.get("stamp") == env.stamp["harness"]):
        return rec
    cl = load(rd / "classify.json")
    ex = load(rd / "export.json")
    po = port_record(rd)
    if cl["class"] != "program":
        rec = {"status": "not-run", "reason": f"class {cl['class']}"}
    elif po["verdict"] != "accept":
        rec = {"status": "not-run", "reason": f"the port's verdict is {po['verdict']}"}
    else:
        ex = ensure_products(env, inputs, row)
        # --compat: the port step is the Coq back-end, always in the upstream-compatible mode; the harness translates
        # in the same mode (the default mode refuses the programs whose evaluation order matters)
        cmd = [str(env.harness), "--main-only", "--compat", "--runtime", str(env.lean_runtime), "--source", ex["rel_copy"],
               "--cpp", str(rd / "src.i"), "--fuel", str(STEPPER_FUEL), "--globals", str(rd / "src.json")]
        rc, out, err, secs = run(cmd, execution_cwd(env, inputs, row, ex), STEPPER_TIMEOUT, RUN_MEM)
        rows, globals_, externals, bad = [], [], [], []
        for line in out.splitlines():
            if not line.strip():
                continue
            if line.startswith("global:\t"):
                globals_.append(line.split("\t")[1:])
            elif line.startswith("external:\t"):
                externals.append(line.split("\t")[1:])
            else:
                f = line.split("\t")
                if len(f) == 7:
                    rows.append({"function": f[1], "mode": f[2], "outcome": f[4], "steps": f[5], "hooks": f[6]})
                else:
                    bad.append(line)
        findings = [l for l in err.splitlines() if l.startswith("finding:")]
        rec = {"status": "run", "rc": rc, "seconds": secs, "rows": rows, "unparsed": bad[:5], "externals": externals,
               "globals": len(globals_), "findings": findings[:20], "stderr": head("\n".join(l for l in err.splitlines() if not l.startswith("Ignored attribute")), 500),
               "cmd": cmd, "stamp": env.stamp["harness"]}
    save(rec_path, rec)
    return rec


# ---------------------------------------------------------------- compare

RE_RETURN_INT = re.compile(r"^RETURN (-?\d+) \(([iu]\d+)\)(?: / (\d+) \(u\d+\))?$")
RE_RETURN_POISON = re.compile(r"^RETURN poison\((\d+)\)$")
RE_SPECIFIED = re.compile(r"^Specified\((-?\d+)\)$")
RE_UNSPEC = re.compile(r"^Unspecified\(")
RE_OOM = re.compile(r"out of memory|allocator: failed")
RE_UNKNOWN_PROC = re.compile(r'calling an unknown procedure: Symbol\(\d+, SD_Id\("([^"]+)"\)\)')


def stepper_outcome(rec: dict) -> tuple[str, str, object]:
    """(class, detail, value) of the stepper's main row: class RETURN / STUCK / EXTERNAL / OUT-OF-FUEL / ALLOC-FAILED /
    NOT-RUN / TIMEOUT / KILLED / FAIL; value an int, "poison", or the rendered text for a RETURN."""
    if rec["status"] != "run":
        return "NOT-RUN", rec["reason"], None
    if rec["rc"] == 124:
        return "TIMEOUT", "", None
    if rec["rc"] == 137:
        return "KILLED", "", None
    if rec["rc"] == 134:
        panic = next((l for l in rec["stderr"].splitlines() if l.startswith("PANIC at")), rec["stderr"][:200])
        return "ABORT", panic, None
    if rec["rc"] >= 2 and rec["rc"] not in (124, 137):
        return "FAIL", f"the harness exited {rec['rc']}: {rec['stderr'][:200]}", None
    if rec["unparsed"]:
        return "FAIL", f"unparseable harness line: {rec['unparsed'][0][:200]}", None
    mains = [r for r in rec["rows"] if r["mode"] == "main"]
    unmapped = [r for r in rec["rows"] if r["outcome"].startswith("NOT-RUN unmapped")]
    if len(mains) != 1:
        return "FAIL", f"{len(mains)} main rows", None
    o = mains[0]["outcome"]
    if unmapped:
        return "NOT-RUN", "unmapped construct in " + ", ".join(f"{r['function']}: {r['outcome'][len('NOT-RUN unmapped: '):][:80]}" for r in unmapped), None
    m = RE_RETURN_INT.match(o)
    if m:
        return "RETURN", o, int(m.group(1))
    m = RE_RETURN_POISON.match(o)
    if m:
        return "RETURN", o, "poison"
    if o.startswith("RETURN "):
        return "RETURN", o, o[len("RETURN "):]
    if o.startswith("EXTERNAL "):
        return "EXTERNAL", o[len("EXTERNAL "):].split()[0], None
    if o.startswith("STUCK "):
        return "STUCK", o[len("STUCK "):], None
    if o.startswith("OUT-OF-FUEL"):
        return "OUT-OF-FUEL", o, None
    if o == "ALLOC-FAILED":
        return "ALLOC-FAILED", o, None
    if o.startswith("NOT-RUN"):
        return "NOT-RUN", o, None
    return "FAIL", f"an outcome outside the classes: {o[:100]}", None


def stuck_shape(sdet: str) -> str:
    """The shape of a STUCK outcome for the filing: `<rule>:<op>[:poison|:NULL|:ptr]` from the harness's
    `STUCK <rule>: <redex>` text (`UnOpS: CastOp on 2748 (u32)` ↦ `UnOpS:CastOp`, `BinOpS: BinOp & on poison(4) and
    0 (u32)` ↦ `BinOpS:&:poison`, `DerefS: Deref (…) at NULL` ↦ `DerefS:NULL`, `CallS: … = free` ↦ `CallS:free`)."""
    rule, _, redex = sdet.partition(":")
    redex = redex.strip()
    op = ""
    m = re.match(r"^(?:UnOp|BinOp)?\s*(\S+) on ", redex)
    if rule in ("UnOpS", "BinOpS") and m:
        op = m.group(1)
    elif rule == "CallS":
        m2 = re.search(r" = (\S+)$", redex)
        op = m2.group(1) if m2 else ("NULL" if "NULL" in redex else "")
    tag = ""
    if rule == "CallS":
        pass  # the callee's name is the shape
    elif shape_is_poison(sdet):
        return f"{rule}:poison"  # one cause whatever the operator: an operand is poison
    elif " at NULL" in redex or (rule in ("UnOpS", "BinOpS") and " NULL" in redex):
        tag = "NULL"
    elif "ptr(" in redex or "void" in redex:
        tag = "ptr" if "ptr(" in redex else "void"
    return ":".join(x for x in [rule, op, tag] if x)


def shape_is_poison(sdet: str) -> bool:
    """Recognize renderVal's all-poison value or MPoison bytes in a mixed value."""
    redex = sdet.partition(":")[2]
    if re.search(r"(?<!\S)poison\(\d+\)(?!\S)", redex):
        return True
    return any("??" in raw.split() for raw in re.findall(r"(?<!\S)bytes\[([^\]]*)\](?!\S)", redex))


# The three refusals that stay envelope-less at the pin (the consumer note: "unmigrated: legacy, origin unattributed"),
# matched by their text prefixes on the panic payload — name, prefix, the upstream mover named on each row.
LEGACY_REFUSALS = (
    ("memcpy-overlap", b"Concrete.memcpy: refused - memcpy on overlapping objects",
     "cerberus-lean's memory-model refusal metadata extension (the consumer note's migration map, structural-outcome WP2; item G1)"),
    ("invalid-alignment", b"Concrete.allocator: refused - allocation with an invalid alignment",
     "cerberus-lean's memory-model refusal metadata extension (the consumer note's migration map, structural-outcome WP2; item G2)"),
    ("union-initializer", b"Desugaring_init.moveTo_aux: refused - union initializer designating a member other than the first",
     "cerberus-lean's shared-desugarer refusal mapping (the consumer note's migration map, structural-outcome WP2; item U, contract D11)"),
)
STACK_OVERFLOW = b"Stack overflow detected. Aborting."   # the Lean runtime's line: a stop without a declared outcome (no stack class upstream)
STOP_FAMILIES = ("UPSTREAM-CRASH/", "LEGACY-PANIC/", "INVALID/", "INVARIANT/")
DRIVER_FINDINGS = ("INVALID/", "INVARIANT/")   # the driver's own crashes: reported as findings about the driver


def legacy_name(payload: bytes) -> str | None:
    for name, prefix, _ in LEGACY_REFUSALS:
        if payload.startswith(prefix):
            return name
    return None


def legacy_mover(name: str) -> str:
    return next(m for n, _, m in LEGACY_REFUSALS if n == name)


def stop_key(st: dict) -> str:
    """The class key of a decoded stop: REFUSAL by boundary and item, the others by site."""
    if st["kind"] == "REFUSAL":
        return "REFUSAL:" + st["boundary"] + (":" + st["item"] if st.get("item") else "")
    return st["kind"] + ":" + st["site"]


def key_text(text: str) -> str:
    return re.sub(r"[^A-Za-z0-9]+", "-", text).strip("-")[:60]


def stack_overflow(r: dict) -> bool:
    """Whether the capture is the driver's own stack overflow: exit 134 and the runtime's line first on stderr."""
    err = base64.b64decode(r.get("stderr_b64", ""))
    lines = [l for l in err.split(b"\n") if l.strip()]
    return r["rc"] == 134 and bool(lines) and lines[0] == STACK_OVERFLOW


def driver_summary(rec: dict) -> dict:
    """The driver's outcome set: kinds, the distinct normal values, the UB codes, the errors, the status — after the
    protocol's cause collections, attached before any status or resource early return (the module docstring)."""
    if rec["status"] != "run":
        return {"status": "not-run", "reason": rec["reason"]}
    r = rec["exhaustive"]
    s = {"status": "run", "rc": r["rc"], "partial": False}
    oc = r.get("outcome")
    if oc is None:
        s["status"] = "FAIL"
        s["detail"] = "the record carries no outcome decode (made before the protocol): re-run the driver phase"
        return s
    s["stops"] = [[o["stop"]["kind"], stop_key(o["stop"]), o["channel"]] for o in oc["stops"]]
    s["problems"] = [p["reason"] for p in oc["problems"]]
    s["legacy"] = [legacy_name(bytes.fromhex(p["payload_hex"])) for p in oc["legacy_panics"]]
    s["fuel"] = [f["form"] for f in oc["fuel"]]
    s["invariant"] = [k for kind, k, _ in s["stops"] if kind == "INVARIANT"]
    if r["rc"] == 124:
        s["status"] = "timeout"
        f = rec.get("first")
        fo = (f or {}).get("outcome")
        if f and f["rc"] != 124 and not f["unparsed"] and f["runs"] and fo and not (fo["stops"] or fo["problems"] or fo["legacy_panics"] or fo["fuel"]):
            s["first"] = summarise_runs(f["runs"], f)
        return s
    if r["rc"] == 137:
        s["status"] = "killed"
        return s
    if s["problems"]:
        # INVALID, never a crash class: the capture is outside the protocol
        s["status"] = "INVALID"
        s["key"] = "driver-stack-overflow" if stack_overflow(r) else key_text(s["problems"][0])
        s["detail"] = f"{len(s['problems'])} problem(s): " + "; ".join(s["problems"][:3]) + (f"; stops {[k for _, k, _ in s['stops']]}" if s["stops"] else "")
        return s
    if s["stops"]:
        kinds = [kind for kind, _, _ in s["stops"]]
        keys = [k for _, k, _ in s["stops"]]
        if "INVARIANT" in kinds:
            s["status"] = "invariant"
            s["key"] = s["invariant"][0]
        elif "UPSTREAM_CRASH" in kinds:
            s["status"] = "upstream-crash"
            s["key"] = keys[kinds.index("UPSTREAM_CRASH")]
        else:
            s["status"] = "refusal"
            s["key"] = keys[0]
        s["detail"] = "; ".join(keys) + (f"; beside {len(r['runs'])} ordinary record(s)" if any(x["kind"] != "ModelFailure" for x in r["runs"]) else "")
        return s
    if s["legacy"]:
        if all(s["legacy"]):
            s["status"] = "refusal-legacy"
            s["key"] = s["legacy"][0]
            s["detail"] = f"the envelope-less refusal `{s['key']}` (its mover: {legacy_mover(s['key'])})"
        else:
            payload = bytes.fromhex(oc["legacy_panics"][0]["payload_hex"]).decode("utf-8", errors="replace")
            s["status"] = "panic-legacy"
            s["key"] = key_text(payload.split("\n")[0])
            s["detail"] = "an envelope-less LemLib panic (origin unattributed by design): " + head(payload.split("\n")[0], 200)
        return s
    if s["fuel"]:
        s["status"] = "fuel"
        return s
    if r["rc"] >= 128:
        s["status"] = "FAIL"
        s["detail"] = f"exit {r['rc']} without a decoded cause (the decoder reports a problem on every abnormal capture): {r['stderr'][:200]}"
        return s
    if r["unparsed"]:
        s["status"] = "FAIL"
        s["detail"] = f"unparseable driver line: {r['unparsed'][0][:200]}"
        return s
    if any(x["kind"] == "ModelFailure" for x in r["runs"]):
        s["status"] = "FAIL"
        s["detail"] = "a ModelFailure record without a decoded stop (the decoder reports a missing envelope as a problem)"
        return s
    if not r["runs"]:
        s["status"] = "FAIL"
        s["detail"] = f"no execution record (rc {r['rc']}): {r['stderr'][:200]}"
        return s
    s.update(summarise_runs(r["runs"], r))
    # the exit-code convention (main.ml runM): one Defined → 0, one Undefined/Error → 1, several → 0
    expected = 0 if len(r["runs"]) > 1 or r["runs"][0]["kind"] == "Defined" else 1
    if r["rc"] != expected:
        s["status"] = "FAIL"
        s["detail"] = f"the driver's exit {r['rc']} contradicts its {len(r['runs'])} record(s) (expected {expected})"
    return s


def summarise_runs(runs: list[dict], r: dict) -> dict:
    values, ubs, errors = [], [], []
    for x in runs:
        if x["kind"] == "Defined":
            m = RE_SPECIFIED.match(x["value"])
            v = int(m.group(1)) if m else ("poison" if RE_UNSPEC.match(x["value"]) else x["value"])
            if v not in values:
                values.append(v)
        elif x["kind"] == "Undefined":
            if x["ub"] not in ubs:
                ubs.append(x["ub"])
        else:
            if x["msg"] not in errors:
                errors.append(x["msg"])
    return {"runs": len(runs), "values": values, "ubs": ubs, "errors": errors,
            "stdout": any(x.get("stdout") for x in runs if x["kind"] == "Defined")}


FRONTEND_ERROR = re.compile(r"^(typechecking failed|desugaring failed|no startup function|ill-formed program: `calling an unknown procedure)")
LINK_ERROR = re.compile(r"^unresolved symbol")


def compare_one(cl: dict, po: dict, dr: dict, st: dict) -> dict:
    """The verdict of one program (the classes in the module's docstring)."""
    if cl["class"] == "FAIL":
        return {"verdict": "FAIL/classify", "detail": cl["reason"]}
    if cl["class"] != "program":
        return {"verdict": f"NOT-RUN/{cl['class']}", "detail": cl["reason"]}
    if po["verdict"] != "accept":
        return {"verdict": f"NOT-RUN/port-{po['verdict']}", "detail": po.get("message", "")}
    d = driver_summary(dr)
    sc, sdet, sval = stepper_outcome(st)
    base = {"driver": d, "stepper": (sc, sdet, sval)}
    if sc == "FAIL":
        return {**base, "verdict": "FAIL/stepper", "detail": sdet}
    if d["status"] == "FAIL":
        return {**base, "verdict": "FAIL/driver", "detail": d.get("detail", "")}
    if d["status"] in ("timeout", "killed", "fuel"):
        v = f"NOT-COMPARABLE/driver-{d['status']}"
        detail = d.get("detail", "")
        if d["status"] == "timeout" and d.get("first"):
            detail = f"first trace: {d['first']}; stepper: {sc} {sdet}"
        return {**base, "verdict": v, "detail": detail}
    # the outcome protocol's stops (the module docstring): REFUSAL is not comparable; the rest are filed families
    if d["status"] == "refusal":
        return {**base, "verdict": f"NOT-COMPARABLE/driver-refusal:{d['key'].split(':', 1)[1]}", "detail": f"the driver's declared refusal {d['detail']}; stepper {sc} {sdet}"}
    if d["status"] == "refusal-legacy":
        return {**base, "verdict": f"NOT-COMPARABLE/driver-refusal-legacy:{d['key']}", "detail": f"{d['detail']}; stepper {sc} {sdet}"}
    if d["status"] == "upstream-crash":
        return {**base, "verdict": f"UPSTREAM-CRASH/{d['key'].split(':', 1)[1]}:{sc.lower()}", "detail": f"the driver's {d['detail']}; stepper {sc} {sdet}"}
    if d["status"] == "panic-legacy":
        return {**base, "verdict": f"LEGACY-PANIC/{d['key']}:{sc.lower()}", "detail": f"{d['detail']}; stepper {sc} {sdet}"}
    if d["status"] == "INVALID":
        return {**base, "verdict": f"INVALID/{d['key']}", "detail": f"the driver's capture is outside the protocol: {d['detail']}; stepper {sc} {sdet}"}
    if d["status"] == "invariant":
        return {**base, "verdict": f"INVARIANT/{d['key'].split(':', 1)[1]}", "detail": f"the driver's invariant broken: {d['detail']}; stepper {sc} {sdet}"}
    if sc in ("TIMEOUT", "KILLED", "OUT-OF-FUEL", "ALLOC-FAILED", "NOT-RUN", "ABORT"):
        return {**base, "verdict": f"NOT-COMPARABLE/stepper-{sc.lower()}", "detail": sdet}
    # the driver ran: its outcome set
    if any(RE_OOM.search(e) for e in d["errors"]) and not d["ubs"] and not d["values"] and all(RE_OOM.search(e) for e in d["errors"]):
        return {**base, "verdict": f"DRIVER-OOM/{sc.lower()}", "detail": f"driver {d['errors']}; stepper {sc} {sdet} (Caesium's AllocFailS branch exists; the stepper takes it only when its own allocator refuses the block)"}
    if "UB035_unsequenced_race" in d["ubs"]:
        return {**base, "verdict": f"DISJUNCT/{sc.lower()}", "detail": f"driver: values {d['values']} ubs {d['ubs']} errors {d['errors']}; stepper: {sdet}"}
    normal = bool(d["values"]) and not d["ubs"] and not d["errors"]
    abnormal = not d["values"] and (d["ubs"] or d["errors"])
    if normal and len(d["values"]) == 1:
        v = d["values"][0]
        if sc == "RETURN":
            if sval == v == "poison":
                return {**base, "verdict": "AGREE/unspecified", "detail": "the driver's Unspecified value, the stepper's poison: a correspondence the plan does not state"}
            if sval == v:
                return {**base, "verdict": "AGREE/value", "detail": f"{v}"}
            return {**base, "verdict": "DISAGREE/value", "detail": f"driver {v}, stepper {sdet}"}
        if sc == "EXTERNAL":
            return {**base, "verdict": f"DISAGREE/stepper-external:{sdet}", "detail": f"driver {v}; the stepper's run reaches a call to `{sdet}` the harness has no hook for"}
        return {**base, "verdict": f"DISAGREE/stepper-stuck:{stuck_shape(sdet)}", "detail": f"driver {v}; stepper STUCK {sdet}"}
    if normal:
        among = sc == "RETURN" and sval in d["values"]
        return {**base, "verdict": f"DRIVER-MULTI/{'among' if among else 'not-among'}:{sc.lower()}", "detail": f"driver values {d['values']} over {d['runs']} runs; stepper {sdet}"}
    if abnormal:
        errs = d["errors"]
        if errs and any(LINK_ERROR.match(e) for e in errs):
            return {**base, "verdict": "NOT-COMPARABLE/driver-link-error", "detail": f"the driver's link fails ({errs[0][:80]}): the program never ran; stepper {sc} {sdet}"}
        unknown = [RE_UNKNOWN_PROC.search(e) for e in errs]
        if not d["ubs"] and errs and all(unknown):
            names = sorted({m.group(1) for m in unknown})
            if sc == "EXTERNAL" and sdet in names:
                return {**base, "verdict": f"AGREE/external:{sdet}", "detail": "both stop at the same unknown procedure (no libc under the recipe)"}
            if sc == "EXTERNAL":
                return {**base, "verdict": f"DISAGREE/external-other:{sdet}", "detail": f"driver stops at {names}, the stepper at {sdet}"}
            if sc == "STUCK":
                shape = stuck_shape(sdet)
                return {**base, "verdict": f"DISAGREE/stepper-stuck:{shape}", "detail": f"driver runs on to unknown procedure {names}; stepper STUCK {sdet} before it"}
            return {**base, "verdict": f"DISAGREE/stepper-returns-vs-external", "detail": f"driver stops at unknown procedure {names}; stepper {sdet}"}
        frontend = [e for e in errs if FRONTEND_ERROR.match(e)]
        kind = "ub:" + ",".join(d["ubs"]) if d["ubs"] else ("error:" + ("frontend" if frontend else "execution"))
        if sc == "STUCK" and shape_is_poison(sdet):
            # The outcome identifies the poisoned operand, but does not trace its origin.
            return {**base, "verdict": "NOT-COMPARABLE/stepper-poison-origin", "detail": f"driver {kind}; stepper STUCK {sdet}"}
        if sc == "STUCK":
            return {**base, "verdict": f"AGREE/stuck:{kind}", "detail": f"driver {d['ubs'] or errs}; stepper STUCK {sdet} [shape {stuck_shape(sdet)}]"}
        if sc == "EXTERNAL":
            return {**base, "verdict": f"NOT-COMPARABLE/stepper-external-before-driver-{kind.split(':')[0]}:{sdet}", "detail": f"driver {d['ubs'] or errs}; the stepper stops earlier at external `{sdet}`"}
        return {**base, "verdict": f"DISAGREE/stepper-returns:{kind}", "detail": f"driver {d['ubs'] or errs}; stepper {sdet}"}
    # mixed: normal and abnormal runs
    return {**base, "verdict": f"DRIVER-MIXED/{sc.lower()}", "detail": f"driver values {d['values']} ubs {d['ubs']} errors {d['errors']} over {d['runs']} runs; stepper {sdet}"}


def port_record(rd: Path):
    """The port's record with its verdict derived afresh from the stored exit and stderr."""
    po = load(rd / "port.json")
    if po and "rc" in po:
        v, msg = port_verdict(po["rc"], po.get("stderr", ""))
        po = {**po, "verdict": v, "message": head(msg, 300)}
    return po


RE_PLAIN_CHAR = re.compile(r"(?<![A-Za-z0-9_])(?<!unsigned )(?<!signed )char(?![A-Za-z0-9_])")


def plain_char_flag(rd: Path, rel_copy: str) -> bool:
    """Whether the program's own lines (not the headers') of the preprocessed text use plain `char`: the flag of the
    char-signedness class (the plan's §10; the hand analysis decides, the flag only points)."""
    text_path = rd / "src.i"
    if not text_path.exists():
        return False
    own = False
    name = Path(rel_copy).name
    for line in text_path.read_text(errors="replace").splitlines():
        m = re.match(r'^# \d+ "([^"]*)"', line)
        if m:
            own = Path(m.group(1)).name == name
            continue
        if own and not line.startswith("#"):
            code = re.sub(r'"(?:[^"\\]|\\.)*"', '""', line)
            if RE_PLAIN_CHAR.search(code):
                return True
    return False


def phase_compare(env: Env, inputs: Inputs, row: dict, fresh: bool) -> dict:
    rd = inputs.record_dir(row)
    rec_path = rd / "compare.json"
    rec = load(rec_path)
    cl, dr, st = (load(rd / f) for f in ["classify.json", "driver.json", "stepper.json"])
    po = port_record(rd)
    if cl is None or po is None or dr is None or st is None:
        die(f"{row['rel']}: records missing for compare")
    # the verdict is reused only when the records it compared are the ones present now (the stamps of the binaries
    # that produced them): a stepper record re-run under a changed harness must be compared again, or the check
    # reports yesterday's verdicts over today's outcomes (W1-exec-3's F-6: the stale compare after the hooks landed)
    # … and of this script (the comparison itself): a changed verdict family recomputes every compare record (seconds)
    stamps = {"port": po.get("stamp"), "driver": dr.get("stamp"), "harness": st.get("stamp"), "differential": env.stamp["differential"]}
    if rec and not fresh and rec.get("stamps") == stamps:
        return rec
    rec = compare_one(cl, po, dr, st)
    rec["stamps"] = stamps
    ex = load(rd / "export.json")
    if is_disagreement(rec["verdict"]) and ex and "rel_copy" in ex:
        rec["plain_char"] = plain_char_flag(rd, ex["rel_copy"])
    save(rec_path, rec)
    return rec


# ---------------------------------------------------------------- report

def is_disagreement(verdict: str) -> bool:
    """The classes the filed table records: the disagreements and the driver's stop families (the module docstring)."""
    return verdict.startswith(("DISAGREE/", "DRIVER-MULTI/", "DRIVER-MIXED/", "DISJUNCT/", "DRIVER-OOM/") + STOP_FAMILIES)


def filed_classes(root: Path) -> dict[str, dict]:
    """The filed table, the record of known differences: `class  target  witness  note`."""
    path = root / "scripts/upstream/differential-filed.tsv"
    out = {}
    for line in path.read_text().splitlines():
        if not line.strip() or line.startswith("#"):
            continue
        f = line.split("\t")
        if len(f) != 4:
            die(f"malformed row in {path} (class, target, witness, note): {line!r}")
        out[f[0]] = {"target": f[1], "witness": f[2], "note": f[3]}
    return out


def phase_report(env: Env, inputs: Inputs, rows: list[dict]) -> int:
    recs = []
    for row in rows:
        rd = inputs.record_dir(row)
        recs.append({"row": row, "port": port_record(rd), **{k: load(rd / f"{k}.json") for k in ["export", "classify", "driver", "stepper", "compare"]}})
    missing = [r["row"]["rel"] for r in recs if any(r[k] is None for k in ["export", "classify", "port", "driver", "stepper", "compare"])]
    lines = []
    problems = []
    lines.append("# The differential — the report (ephemeral; generated by scripts/upstream/differential.py)\n")
    lines.append("The outcomes with a bound (the driver's 60 s, the stepper's 120 s and 8G, the port's 120 s) depend on the machine and its load: a timeout "
                 "or a kill moves a program to NOT-COMPARABLE; a run on a loaded box is re-run on a quiet one before its numbers are read.\n")
    if missing:
        problems.append(f"{len(missing)} program(s) without complete records (run every phase): {missing[:5]}")
    # (1) the denominator
    lines.append("## (1) The denominator at the pin\n")
    for corpus in ["suite", "rc"]:
        rs = [r for r in recs if r["row"]["corpus"] == corpus]
        if not rs:
            continue
        cnt = collections.Counter((r["classify"] or {}).get("class", "?") for r in rs)
        lines.append(f"**{corpus}**: {len(rs)} C files — " + ", ".join(f"{k} {v}" for k, v in sorted(cnt.items())) + "\n")
        if corpus == "suite":
            bydir = collections.defaultdict(collections.Counter)
            for r in rs:
                d = r["row"]["rel"].split("/")[0]
                bydir[d][(r["classify"] or {}).get("class", "?")] += 1
            lines.append("| directory | C files at the pin | T4's raw count (old pin) | program | main-args | auxiliary | excluded | FAIL |\n|---|---:|---:|---:|---:|---:|---:|---:|")
            for d in sorted(set(bydir) | set(T4_RAW)):
                c = bydir.get(d, collections.Counter())
                lines.append(f"| {d} | {sum(c.values())} | {T4_RAW.get(d, '—')} | {c['program']} | {c['main-args']} | {c['auxiliary']} | {c['excluded']} | {c['FAIL']} |")
            lines.append(f"| **total** | **{len(rs)}** | **{sum(T4_RAW.values())}** | {cnt['program']} | {cnt['main-args']} | {cnt['auxiliary']} | {cnt['excluded']} | {cnt['FAIL']} |\n")
            lines.append(f"T4's headline: {T4_HEADLINE}.\n")
            exc = collections.Counter((r["classify"] or {}).get("reason", "") for r in rs if (r["classify"] or {}).get("class") == "excluded")
            lines.append("Excluded, by reason: " + "; ".join(f"{k}: {v}" for k, v in exc.most_common()) + "\n")
            nc = collections.Counter(((r["classify"] or {}).get("name_class", "") or "(none)", (r["classify"] or {}).get("class", "?")) for r in rs)
            lines.append("The suite's file-name conventions beside the classes: " + "; ".join(f"`{k[0]}` {k[1]} {v}" for k, v in sorted(nc.items()) if k[0] != "(none)") + "\n")
    # (2) acceptance
    lines.append("## (2) Acceptance by the port\n")
    for corpus in ["suite", "rc"]:
        rs = [r for r in recs if r["row"]["corpus"] == corpus and r["classify"] and r["classify"]["class"] in ("program", "main-args", "auxiliary")]
        if not rs:
            continue
        ver = collections.Counter(r["port"]["verdict"] for r in rs if r["port"])
        fe = ver.get("frontend-error", 0)
        fragment = [r for r in rs if r["port"] and r["port"]["verdict"] != "frontend-error"]
        acc = sum(1 for r in fragment if r["port"]["verdict"] == "accept")
        progs = [r for r in fragment if r["classify"]["class"] == "program"]
        accp = sum(1 for r in progs if r["port"]["verdict"] == "accept")
        lines.append(f"**{corpus}**: of {len(rs)} parsed files, {fe} are rejected by the semantics' own frontend (desugar/typing: not C under the pin); "
                     f"of the {len(fragment)} the semantics accepts the port ACCEPTS {acc} ({100.0 * acc / max(1, len(fragment)):.1f} %); "
                     f"over the {len(progs)} programs with an entry point: {accp} accepted ({100.0 * accp / max(1, len(progs)):.1f} %).\n")
        nonv = sum(ver.get(k, 0) for k in ("timeout", "killed", "abort", "uncaught", "exit134"))
        lines.append(f"Of the rejections, {ver.get('timeout', 0)} timeouts and {ver.get('killed', 0)} kills are resource limits, {ver.get('abort', 0)} aborts the port's own or the semantics' panic and {ver.get('uncaught', 0)} RefinedC's own uncaught exceptions mirrored: {nonv} files without a verdict of the fragment.\n")
        lines.append("| verdict | files |\n|---|---:|")
        for k, v in ver.most_common():
            lines.append(f"| {k} | {v} |")
        lines.append("")
        msgs = collections.Counter(r["port"]["message"] for r in rs if r["port"] and r["port"]["verdict"] in ("not_impl", "forbidden", "panic", "uncaught", "refuse"))
        lines.append("| rejection (the fragment's), by message | files |\n|---|---:|")
        for k, v in msgs.most_common():
            lines.append(f"| `{k[:120]}` | {v} |")
        lines.append("")
    # (3)-(5) the comparison
    lines.append("## (3)–(5) The comparison (programs with an entry point the port accepts)\n")
    cmp_rows = [r for r in recs if r["compare"] and not r["compare"]["verdict"].startswith("NOT-RUN/")]
    verd = collections.Counter(r["compare"]["verdict"] for r in cmp_rows)
    def driver_kind(r):
        d = r["compare"].get("driver") or {}
        if d.get("status") != "run":
            return "not-run"
        if d["values"] and not d["ubs"] and not d["errors"]:
            return "normal-one" if len(d["values"]) == 1 else "normal-multi"
        return "abnormal" if not d["values"] else "mixed"
    kinds = collections.Counter(driver_kind(r) for r in cmp_rows)
    normal = [r for r in cmp_rows if driver_kind(r) == "normal-one"]
    agree = verd.get("AGREE/value", 0)
    multi_among = sum(v for k, v in verd.items() if k.startswith("DRIVER-MULTI/among"))
    disj = sum(v for k, v in verd.items() if k.startswith("DISJUNCT/"))
    disagreements = {k: v for k, v in verd.items() if is_disagreement(k)}
    fails = {k: v for k, v in verd.items() if k.startswith("FAIL/")}
    lines.append(f"Compared: {len(cmp_rows)} programs — the driver's runs: {kinds['normal-one']} normal with one value, {kinds['normal-multi']} normal with several values, "
                 f"{kinds['abnormal']} UB/error only, {kinds['mixed']} mixed, {kinds['not-run']} without an outcome (a stop, a timeout, a kill). (3) AGREEMENT: of the **{len(normal)}** the driver runs to one normal value "
                 f"the stepper returns the same value on **{agree}** ({100.0 * agree / max(1, len(normal)):.1f} %) (+ {multi_among} where the driver's runs end with several values, the stepper's among them). "
                 f"(4) THE DISJUNCT: **{disj}** program(s) the driver kills with UB035, each run by the stepper (below). "
                 f"(5) {sum(disagreements.values())} disagreement rows in {len(disagreements)} classes; {sum(fails.values())} FAIL rows.\n")
    lines.append("| verdict class | programs | of which plain-`char` (flag) | smallest witness (bytes) | its detail |\n|---|---:|---:|---|---|")
    for k, v in sorted(verd.items(), key=lambda kv: (-kv[1], kv[0])):
        ws = sorted((r for r in cmp_rows if r["compare"]["verdict"] == k), key=lambda r: (r["export"]["bytes"], r["row"]["rel"]))
        w = ws[0]
        flagged = sum(1 for r in ws if r["compare"].get("plain_char"))
        lines.append(f"| `{k}` | {v} | {flagged if is_disagreement(k) else ''} | `{w['row']['corpus']}:{w['row']['rel']}` ({w['export']['bytes']}) | {w['compare'].get('detail', '')[:160].replace('|', '/')} |")
    lines.append("")
    # the disjunct rows, one by one
    dj = [r for r in cmp_rows if r["compare"]["verdict"].startswith("DISJUNCT/")]
    if dj:
        lines.append("### (4) The disjunct, one row each\n| program | the driver's runs | the stepper |\n|---|---|---|")
        for r in dj:
            lines.append(f"| `{r['row']['rel']}` | {r['compare']['detail'][:200].replace('|', '/')} | {r['compare']['stepper'][0]} {r['compare']['stepper'][1][:80].replace('|', '/')} |")
        lines.append("")
    # (6) the driver's stops under the outcome protocol: the compared rows by verdict class; then EVERY driver record —
    # the driver runs on every program-class input while the port accepts a third of them, so the NOT-RUN rows' stops are
    # listed under their own heading, and an INVARIANT anywhere is a finding about the driver
    lines.append("### (6) The driver's stops (the outcome protocol at the pin), by class\n")
    stop_rows = collections.Counter()
    for r in cmp_rows:
        v = r["compare"]["verdict"]
        if v.startswith(("NOT-COMPARABLE/driver-refusal", "NOT-COMPARABLE/driver-fuel") + STOP_FAMILIES):
            stop_rows[v] += 1
    lines.append("On the compared rows (the verdict class):\n\n| class | programs | reading |\n|---|---:|---|")
    for k, v in sorted(stop_rows.items(), key=lambda kv: (-kv[1], kv[0])):
        reading = ("not comparable: the driver's declared refusal" if k.startswith("NOT-COMPARABLE/driver-refusal:") else
                   f"not comparable: the envelope-less refusal, mover {legacy_mover(k.split(':')[-1])}" if k.startswith("NOT-COMPARABLE/driver-refusal-legacy:") else
                   "not comparable: fuel" if k.startswith("NOT-COMPARABLE/driver-fuel") else
                   "filed: a mirrored upstream crash, no outcome of the semantics" if k.startswith("UPSTREAM-CRASH/") else
                   "filed: an envelope-less panic, origin unattributed" if k.startswith("LEGACY-PANIC/") else
                   "a finding about the driver: the capture is outside the protocol" if k.startswith("INVALID/") else
                   "a finding about the driver: its invariant broken")
        lines.append(f"| `{k}` | {v} | {reading} |")
    lines.append("")
    notrun_stops = collections.Counter()
    notrun_witness = {}
    invariants = []
    driver_runs = 0
    for r in recs:
        dr = r["driver"]
        if not dr or dr.get("status") != "run":
            continue
        driver_runs += 1
        s = driver_summary(dr)
        v = (r["compare"] or {}).get("verdict", "(no compare)")
        if s.get("invariant"):
            invariants.append((r["row"]["rel"], s["invariant"], v))
        if v.startswith("NOT-RUN/") and s["status"] in ("refusal", "refusal-legacy", "upstream-crash", "panic-legacy", "INVALID", "invariant", "fuel"):
            key = s.get("key", "")
            if s["status"] in ("refusal", "upstream-crash", "invariant"):
                key = key.split(":", 1)[1]   # the stop kind is the status already
            k = s["status"] + (":" + key if key else "")
            notrun_stops[k] += 1
            notrun_witness.setdefault(k, r["row"]["rel"])
    lines.append(f"On the NOT-RUN rows (the port rejects, or the program is excluded; the driver ran on {driver_runs} inputs in all): the driver's "
                 "status and key with a witness — not compared, listed so that no stop is invisible:\n\n| driver status:key | programs | a witness |\n|---|---:|---|")
    for k, v in sorted(notrun_stops.items(), key=lambda kv: (-kv[1], kv[0])):
        lines.append(f"| `{k}` | {v} | `{notrun_witness[k]}` |")
    lines.append("")
    findings = []   # about the driver, not the comparison: printed, never the exit status
    if invariants:
        lines.append("INVARIANT stops in the driver records, compared or not (a defect of the driver): " + "; ".join(f"`{a}` {b} ({v})" for a, b, v in invariants[:20]) + "\n")
        findings += [f"INVARIANT stop in `{a}` ({v}): {b}" for a, b, v in invariants if not v.startswith("INVARIANT/")]
    else:
        lines.append(f"INVARIANT: none in any of the {driver_runs} driver records.\n")
    # the witnesses against EXPECTED (a verdict other than the expected one is a problem; a witness without a row too)
    wit = [r for r in recs if r["row"]["corpus"] == "witness"]
    exp = inputs.expected() if wit else {}
    if wit:
        lines.append("## The witnesses (frontend/tests/differential) against EXPECTED\n| witness | expected | got |\n|---|---|---|")
        got = {r["row"]["key"]: (r["compare"] or {}).get("verdict", "(no record)") for r in wit}
        for name, e in exp.items():
            g = got.get(name, "(no witness file)")
            lines.append(f"| {name} | `{e}` | `{g}` |")
            if g != e:
                problems.append(f"witness {name}: expected {e}, got {g}")
        for name in got:
            if name not in exp:
                problems.append(f"witness {name} has no EXPECTED row")
        lines.append("")
    # the filing
    filed = filed_classes(env.root)
    # the witnesses carry their classes by design: the filing covers the suite and the 57
    seen_real = {r["compare"]["verdict"] for r in cmp_rows if r["row"]["corpus"] != "witness"}
    unfiled = sorted(k for k in disagreements if k not in filed and k in seen_real)
    lines.append("### (5) The filing\n")
    lines.append(f"Filed classes (scripts/upstream/differential-filed.tsv): {len(filed)}; disagreement classes seen: {len(disagreements)}; UNFILED: {len(unfiled)}.\n")
    for k in unfiled:
        problems.append(f"unfiled disagreement class {k} ({disagreements[k]} program(s))")
    unseen = sorted(k for k in filed if k not in verd)
    if unseen and "witness" not in {r["row"]["corpus"] for r in recs}:
        lines.append("Filed classes not seen in this run (fixed, or moved to another class): " + ", ".join(f"`{k}`" for k in unseen) + "\n")
    for k, v in fails.items():
        problems.append(f"FAIL rows: {k} × {v}")
    # the driver's own crashes on the compared rows, with the filed row's note when there is one
    for k, v in sorted(verd.items()):
        if k.startswith(DRIVER_FINDINGS):
            findings.append(f"{k} × {v}: " + ("a capture outside the protocol" if k.startswith("INVALID/") else "the driver's invariant broken") +
                            (f" — filed: {filed[k]['note'][:200]}" if k in filed else " — not filed"))
    # the port/harness cross-check: the harness's rc 2 where the port accepted
    incons = [r["row"]["rel"] for r in recs if r["port"] and r["stepper"] and r["port"]["verdict"] == "accept" and r["stepper"]["status"] == "run" and r["stepper"]["rc"] == 2]
    if incons:
        problems.append(f"the harness rejects {len(incons)} program(s) the port accepted (inconsistent verdicts): {incons[:5]}")
    lines.append("## Stepper externals met (the harness has no hook; the driver implements the ones it ran normally)\n")
    ext = collections.Counter()
    for r in cmp_rows:
        v = r["compare"]["verdict"]
        if ":" in v and ("external" in v):
            ext[v.split(":")[-1]] += 1
    lines.append(", ".join(f"`{k}` {v}" for k, v in ext.most_common()) + "\n")
    outside = [(r["row"]["rel"], driver_summary(r["driver"]).get("detail", "")) for r in recs if r["driver"] and r["driver"]["status"] == "run" and driver_summary(r["driver"])["status"] == "FAIL" and not (r["compare"] and not r["compare"]["verdict"].startswith("NOT-RUN/"))]
    lines.append("## Driver outputs the reader could not parse, on programs outside the compared set (not comparable, listed for hygiene)\n")
    lines.append(f"{len(outside)}: " + "; ".join(f"`{a}` ({b[:80]})" for a, b in outside[:20]) + "\n")
    lines.append("## Timing\n")
    secs = {"port": 0.0, "driver": 0.0, "stepper": 0.0}
    for r in recs:
        if r["port"] and "seconds" in r["port"]:
            secs["port"] += r["port"]["seconds"]
        if r["driver"] and r["driver"]["status"] == "run":
            secs["driver"] += r["driver"]["exhaustive"]["seconds"] + (r["driver"].get("first") or {}).get("seconds", 0)
        if r["stepper"] and r["stepper"]["status"] == "run":
            secs["stepper"] += r["stepper"]["seconds"]
    lines.append("Process seconds: " + ", ".join(f"{k} {v:.0f}" for k, v in secs.items()) + "\n")
    if problems:
        lines.append("## Problems\n" + "\n".join(f"- {x}" for x in problems) + "\n")
    if findings:
        lines.append("## Findings about the driver\n" + "\n".join(f"- {x}" for x in findings) + "\n")
    (env.out / "report.md").write_text("\n".join(lines))
    # the summary
    print(f"== differential: {len(recs)} inputs; compared {len(cmp_rows)}; AGREE/value {agree}; multi-among {multi_among}; disjunct {disj}; "
          f"disagreement classes {len(disagreements)} ({sum(disagreements.values())} rows); FAIL {sum(fails.values())}; unfiled {len(unfiled)} (report: {env.out / 'report.md'}) ==")
    for x in problems:
        print(f"PROBLEM: {x}")
    for x in findings:
        print(f"DRIVER FINDING: {x}")
    return 1 if problems else 0


# ---------------------------------------------------------------- RefinedC's own frontend on a sample

def phase_rc_sample(env: Env, inputs: Inputs, rows: list[dict], every: int, fresh: bool) -> int:
    """RefinedC's built frontend (`refinedc check`, deps/refinedc) on every `every`-th parsed suite file, in a scratch
    RefinedC project (the acceptance differential's recipe), its verdict beside the port's: accept / panic (exit 1) /
    uncaught (125). Its Cerberus is the older f11e6b33 with its own parser, so a parse-time difference is expected and
    recorded, never reconciled."""
    if not env.rc_exe.exists():
        print("== rc-sample: RefinedC's frontend is not built (deps/refinedc/_build/default/frontend/main.exe): the sample is not run ==")
        return 0
    proj = env.out / "rc-sample/proj"
    proj.mkdir(parents=True, exist_ok=True)
    if not (proj / "include").exists():
        shutil.copytree(env.rc / "include", proj / "include")
    (proj / "rc-project.toml").write_text('coq_root = "refinedc"\nno_build = true\n\n[cpp]\ninclude = [ "include" ]\nuse_rc_include = false\n\n[coq]\nextra_theories = []\n')
    (proj / "_CoqProject").write_text("")
    sample = [r for i, r in enumerate(rows) if r["corpus"] == "suite" and i % every == 0]
    agree = disagree = skipped = 0
    table = []
    for row in sample:
        rd = inputs.record_dir(row)
        cl, po, ex = load(rd / "classify.json"), load(rd / "port.json"), load(rd / "export.json")
        if not cl or cl["class"] in ("excluded", "FAIL") or not po:
            skipped += 1
            continue
        rec_path = rd / "rc-frontend.json"
        rec = load(rec_path)
        if not rec or fresh:
            name = row["key"].replace("/", "_") + ".c"
            # the copy in the project root; the headers (and included .c files) of the source's own directory and of
            # the copy's directory (the csmith shim) linked beside it, so `#include "x"` resolves as under the recipe
            execution_cwd(env, inputs, row, ex)
            copy = inputs.copy_path(row)
            shutil.copy2(copy, proj / name)
            linked = []
            for d in {inputs.original(row).parent, copy.parent}:
                for h in d.iterdir():
                    if h.is_file() and h.suffix in (".h", ".c") and h.name != name and not (proj / h.name).exists():
                        (proj / h.name).symlink_to(h)
                        linked.append(proj / h.name)
            shutil.rmtree(proj / "proofs", ignore_errors=True)
            rc, out, err, secs = run([str(env.rc_exe), "check", name], proj, PORT_TIMEOUT, RUN_MEM, {"CERB_INSTALL_PREFIX": str(env.rc / "_opam")})
            for l in linked:
                l.unlink(missing_ok=True)
            text = re.sub(r"\x1b\[[0-9;]*m", "", out + err)
            lines = [l for l in text.splitlines() if l.strip() and not l.startswith("Ignored attribute")]
            v = {0: "accept", 1: "panic", 125: "uncaught", 124: "timeout", 137: "killed"}.get(rc, f"exit{rc}")
            msg = " ".join(lines[:2])
            if v == "panic":
                # the rejection line (RefinedC prints warnings before it); the port's own classes
                verdict_line = next((l for l in lines if re.match(r"^\[[^\]]*\] (Not implemented:|Forbidden:|Frontend error)", l)), lines[0] if lines else "")
                m = re.match(r"^\[[^\]]*\] (.*)$", verdict_line)
                msg = m.group(1) if m else verdict_line
                v = "not_impl" if msg.startswith("Not implemented:") else "forbidden" if msg.startswith("Forbidden:") else "frontend-error" if msg.startswith("Frontend error") or "fatal error:" in msg or "error:" in msg else "panic"
            rec = {"verdict": v, "rc": rc, "seconds": secs, "message": head(msg, 300)}
            save(rec_path, rec)
            (proj / name).unlink(missing_ok=True)
        same = rec["verdict"] == po["verdict"]
        agree += 1 if same else 0
        disagree += 0 if same else 1
        table.append((row["rel"], po["verdict"], rec["verdict"], "" if same else rec["message"][:120]))
    out = [f"# RefinedC's own frontend on a sample of {len(table)} suite files (every {every}th; {skipped} skipped as unparsed): {agree} same verdict, {disagree} different\n",
           "| file | the port | RefinedC's frontend | RefinedC's message when different |", "|---|---|---|---|"]
    out += [f"| `{a}` | {b} | {c} | {d.replace('|', '/')} |" for a, b, c, d in table]
    (env.out / "rc-sample.md").write_text("\n".join(out) + "\n")
    print(f"== rc-sample: {len(table)} files, {agree} same verdict, {disagree} different (table: {env.out / 'rc-sample.md'}) ==")
    return 0


# ---------------------------------------------------------------- main

def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("phases", nargs="*", help="phases to run in order (default: all of " + " ".join(PHASES) + ")")
    ap.add_argument("--out", default=None, help="the output directory (default: $W3_RECORDS, else this checkout's .tmp/w3-records)")
    ap.add_argument("--jobs", type=int, default=6)
    ap.add_argument("--filter", action="append", default=[], help="only inputs whose relative path contains this")
    ap.add_argument("--max", type=int, default=None)
    ap.add_argument("--corpus", action="append", default=[], choices=["suite", "rc", "witness"], help="the corpora (default: suite and rc)")
    ap.add_argument("--fresh", action="store_true", help="recompute the records of the phases run")
    ap.add_argument("--rc-sample", type=int, default=None, metavar="EVERY", help="RefinedC's frontend on every EVERY-th suite file")
    a = ap.parse_args()
    # absolute: the tools run in the sources' directories and are handed paths under it (the cpp wrapper)
    out = (Path(a.out) if a.out
           else Path(os.environ["W3_RECORDS"]) if os.environ.get("W3_RECORDS")
           else Path(__file__).resolve().parents[2] / ".tmp/w3-records").resolve()
    env = Env(out)
    env.write_cpp_wrapper()
    inputs = Inputs(env, a.filter, a.max, a.corpus or ["suite", "rc"])
    rows = inputs.rows
    phases = a.phases or PHASES
    for ph in phases:
        if ph not in PHASES:
            die(f"unknown phase {ph}")
    print(f"== differential: {len(rows)} inputs ({', '.join(f'{c} ' + str(sum(1 for r in rows if r['corpus'] == c)) for c in ['suite', 'rc', 'witness'] if any(r['corpus'] == c for r in rows))}); phases {' '.join(phases)}; jobs {a.jobs}; out {out} ==")
    rc = 0
    for ph in phases:
        if ph == "list":
            for row in rows:
                inputs.materialise(row)
            print(f"== list: {len(rows)} copies under {env.src} ==")
            continue
        if ph == "report":
            rc = phase_report(env, inputs, rows)
            continue
        fn = {"export": phase_export, "classify": phase_classify, "port": phase_port, "driver": phase_driver,
              "stepper": phase_stepper, "compare": phase_compare}[ph]
        t0 = time.monotonic()
        done = 0
        jobs = a.jobs if ph in ("port", "driver", "stepper", "export") else 1
        with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as ex:
            futs = {ex.submit(fn, env, inputs, row, a.fresh): row for row in rows}
            for f in concurrent.futures.as_completed(futs):
                f.result()
                done += 1
                if done % 500 == 0:
                    print(f"   {ph}: {done}/{len(rows)} ({time.monotonic() - t0:.0f}s)", flush=True)
        # the export line states the present records' fate: how many were reused (the stamp matching, every embedded path
        # resolving) and how many regenerated, by reason — so a run's claim that the export half was reused is in the log
        print(f"== {ph}: {done} records ({time.monotonic() - t0:.0f}s) ==" +
              (f" reused {REUSED['reused']} present record(s)" if ph == "export" else "") +
              (f"; regenerated {sum(v for k, v in REGENERATED.items() if k != 'dependents dropped')} present record(s): " +
               ", ".join(f"{k} {v}" for k, v in sorted(REGENERATED.items())) if ph == "export" and REGENERATED else ""), flush=True)
    if a.rc_sample:
        phase_rc_sample(env, inputs, rows, a.rc_sample, a.fresh)
    sys.exit(rc)


if __name__ == "__main__":
    main()
