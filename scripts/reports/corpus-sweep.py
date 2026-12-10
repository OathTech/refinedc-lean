#!/usr/bin/env python3
# THE SWEEP (a measurement, a speedbump, never a gate). Every printed proof module the consumer carries
# (RefinedCExamples/**/generated_proof_*.lean) is run
# as printed through the library (`lake env lean -DautoImplicit=false` at the repository root, each process through
# `capped` when the box provides it), its first stop harvested (the first error line, the `Location:` and the first
# goal's head after it), and classified against scripts/reports/corpus-sweep-classes.tsv — one row per stop class pointing
# at its obligation row (the ordered table: the first matching pattern wins). The figures are printed with their
# denominators apart. The libxml2 sources are excluded here:
#   closed      — exit 0 with an EMPTY log (no error, no warning, no output at all: a `declaration uses 'sorry'`
#                 warning is never closed): the theorem is the kernel's (the module belongs in
#                 the imports of RefinedCExamples.lean; the ones not yet scheduled are listed);
#   stopped     — a first stop, by class (the obligation row), never a row per function; UNCLASSIFIED stops are
#                 listed with their signature: each needs a row (filed with one witness) or a pattern on an existing one;
#   not elaborating — the module cannot run because a module it imports is not built (its source's spec or side
#                 module stopped): listed with the module that is missing, for that module to be built and read;
#   not printed — a source the printer is expected to refuse (RefinedCExamples/EXPECTED-REFUSALS): outside the
#                 proof denominator;
#   trusted     — a proof file with no theorem (upstream's `rc::trust_me`): outside the denominator.
# Usage: scripts/reports/corpus-sweep.py [--out DIR] [--timeout S] [--timeout-test] [--open] [--cut-holes]
#            [--write-table | --diff-table] [MODULE…]   (MODULE: a path under RefinedCExamples/)
#   --open        the open proofs: every committed proof module with a theorem that RefinedCExamples.lean does not
#                 schedule, but for the deliberate stop. It also
#                 lists the rows of the classes table that no stop of the run matches.
#   --cut-holes   a module whose first stop is a parse error on an `rc::tactics` hole (a tactic with no Lean syntax)
#                 is run again on a scratch copy under DIR/cut/ with that hole line blanked, until its first stop is
#                 something else: the stop the parse error hides. Committed files are never changed. The harvest then
#                 carries four more fields: holes cut, and the status, class and signature of the stop with holes cut.
#   --write-table write scripts/reports/corpus-open-stops.tsv from this run (implies --open --cut-holes; no MODULE)
#   --diff-table  compare this run with that table and exit 1 when any row differs (the same implications); with
#                 --write-table the differences are listed, the table rewritten and the exit is 0
#   Each run is its own process group (`start_new_session`) and the timeout kills the group — `capped`, `lake` and `lean`
#   together — then scans /proc for a `lean` left with its cwd in the package (`subprocess.run`'s
#   timeout killed the wrapper alone and left `lean` running for hours); a leftover is a process failure named in the
#   log. `--timeout-test` forces a 2 s timeout on the first module and exits 0 iff nothing is left — the test of the kill.
# Outputs: DIR/harvest.tsv (one line per module: module, status, class, row, seconds, signature), the per-module logs
# DIR/logs/, the summary on stdout. Default DIR .tmp/sweep (ephemeral). Exit 0 always but for a process failure
# (a cap kill or a timeout is `process`, never a status), a missing input or a difference under --diff-table; the
# figures are the result.
import os, re, shutil, signal, subprocess, sys, time
from pathlib import Path
REPO = Path(__file__).resolve().parents[2]
PKG = REPO / "RefinedCExamples"
CAP = ["capped"] if shutil.which("capped") else []
args = sys.argv[1:]
out = REPO / ".tmp" / "sweep"; timeout = 900; mods = []; timeout_test = False
open_only = cut_holes = write_table = diff_table = False
TABLE = REPO / "scripts/reports/corpus-open-stops.tsv"
DELIBERATE_STOP = "extra/t01_stop/generated_proof_int_id_stop.lean"
while args:
    a = args.pop(0)
    if a == "--out": out = Path(args.pop(0))
    elif a == "--timeout": timeout = int(args.pop(0))
    elif a == "--timeout-test": timeout_test = True; timeout = 2
    elif a == "--open": open_only = True
    elif a == "--cut-holes": cut_holes = True
    elif a == "--write-table": write_table = open_only = cut_holes = True
    elif a == "--diff-table": diff_table = open_only = cut_holes = True
    elif a.startswith("--"): sys.exit(f"corpus-sweep: unknown option {a}")
    else: mods.append(a)
def leftover_lean():
    """Every `lean` whose cwd is the package (ours: nothing else runs `lean` from this worktree's package dir)."""
    found = []
    for d in os.listdir("/proc"):
        if not d.isdigit(): continue
        try:
            if os.readlink(f"/proc/{d}/cwd") != str(REPO): continue
            with open(f"/proc/{d}/comm") as f: comm = f.read().strip()
        except OSError: continue
        if comm == "lean": found.append(int(d))
    return found
def run_capped(cmd):
    """The run in its own process group; on the timeout the whole group is killed and the leftover scan reported."""
    p = subprocess.Popen(cmd, cwd=REPO, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, start_new_session=True)
    try:
        so, se = p.communicate(timeout=timeout)
        return so + se, p.returncode
    except subprocess.TimeoutExpired:
        try: os.killpg(os.getpgid(p.pid), signal.SIGKILL)
        except ProcessLookupError: pass
        so, se = p.communicate()
        time.sleep(0.5)
        left = leftover_lean()
        note = f"\nSWEEP: timeout after {timeout} s (the process group killed; lean left behind: {len(left)}{' PIDs ' + ' '.join(map(str, left)) if left else ''})\n"
        return (so or "") + (se or "") + note, -1
out = out.resolve()
(out / "logs").mkdir(parents=True, exist_ok=True)
table = []
for line in (REPO / "scripts/reports/corpus-sweep-classes.tsv").read_text().splitlines():
    if not line.strip() or line.startswith("#"): continue
    cid, row, pat, desc = line.split("\t", 3)
    table.append((cid, row, re.compile(pat), desc))
if open_only and mods: sys.exit("corpus-sweep: --open selects the modules itself; name none")
ROOT_IMPORTS = set(re.findall(r"^import (\S+)", (REPO / "RefinedCExamples.lean").read_text(), re.M))
def scheduled(m): return "RefinedCExamples." + ".".join(m[:-len(".lean")].split("/")) in ROOT_IMPORTS
if open_only:
    mods = sorted(str(p.relative_to(PKG)) for p in PKG.rglob("generated_proof_*.lean")
                  if ".lake" not in p.parts and not p.relative_to(PKG).as_posix().startswith("libxml2/"))
    mods = [m for m in mods if m != DELIBERATE_STOP and not scheduled(m) and re.search(r"^\s*theorem ", (PKG / m).read_text(), re.M)]
    if not mods: sys.exit("corpus-sweep: no open proof module found")
if not mods:
    mods = sorted(str(p.relative_to(PKG)) for p in PKG.rglob("generated_proof_*.lean")
                  if ".lake" not in p.parts and not p.relative_to(PKG).as_posix().startswith("libxml2/"))
if any((PKG / m).resolve().is_relative_to((PKG / "libxml2").resolve()) for m in mods):
    sys.exit("corpus-sweep: the libxml2 sources are a separate workload")
ERR = re.compile(r"error(\([A-Za-z0-9_.]+\))?: ")
LAKE_INFO = re.compile(r"^info: [A-Za-z0-9_.-]+: remote URL changed\n(?:  (?:old|new): .*\n)+", re.M)
def signature(log):
    """The first stop: `<first error> | <Location:> | <goal head>` — the goal head the first lines after the first `⊢`
    following the error (a type-system stop), else the first lines after the first `-----` separator of the first
    `Goal:` block (a side-condition stop prints the goal without a turnstile)."""
    lines = log.splitlines()
    i = next((k for k, l in enumerate(lines) if ERR.search(l)), None)
    if i is None: return None, None
    err = lines[i]
    head = err[ERR.search(err).end():].strip()
    if head.endswith("nested error:"):
        # the cause of a host tactic's nested error is the next non-empty line (a `simp` whose inner call met the
        # command's budget: "Tactic `simp` failed with a nested error:" then the timeout — carriers-sweep-3's fsm_probe)
        cause = next((l.strip() for l in lines[i + 1:i + 4] if l.strip()), "")
        head = f"{head} {cause}"
    loc = next((l.strip() for l in lines[i:i + 6] if l.startswith("Location:")), "")
    goal = ""
    g = next((k for k in range(i, len(lines)) if lines[k].startswith("⊢")), None)
    if g is not None:
        goal = " ".join(x.strip() for x in lines[g:g + 8] if x.strip())
    else:
        gb = next((k for k in range(i, len(lines)) if lines[k].startswith("Goal:")), None)
        if gb is not None:
            sep = next((k for k in range(gb, len(lines)) if lines[k].startswith("-----")), None)
            if sep is not None: goal = " ".join(x.strip() for x in lines[sep + 1:sep + 4] if x.strip())
    goal = re.sub(r"\s+", " ", goal)[:600]
    return head, f"{head[:200]} | {loc} | {goal}"
HOLE_PARSE = re.compile(r"^(unknown tactic|unexpected token)")
ERR_AT = re.compile(r"^(.*?):(\d+):(\d+): error(\([A-Za-z0-9_.]+\))?: ")
def hole_lines(text):
    """The 0-based lines of the printed `rc::tactics` holes: the hints of `generated_proof_script … [`, one to a
    line, up to the list's closing bracket (frontend/LEAN-PRINTER.md, P-script and P-hints-list)."""
    found, inside = set(), False
    for k, l in enumerate(text.splitlines()):
        if l.lstrip().startswith("generated_proof_script ") and l.rstrip().endswith(" ["): inside = True
        elif l.strip() == "]": inside = False
        elif inside: found.add(k)
    return found
def judge(m, target, tag):
    """Run one file (the committed module, or a scratch copy of it) and judge its log: (status, class, row, seconds,
    signature, log)."""
    t0 = time.time()
    log, code = run_capped(CAP + ["lake", "env", "lean", "-DautoImplicit=false", str(target if Path(target).is_absolute() else PKG / target)])
    if timeout_test:
        left = leftover_lean(); print(f"timeout test on {m}: {'GREEN, no lean left' if not left else 'RED, lean left: ' + str(left)} (log: {log.strip().splitlines()[-1] if log.strip() else ''})")
        sys.exit(0 if not left and 'timeout' in log else 1)
    secs = round(time.time() - t0, 1)
    # Lake's package-resolution chatter at Lean 4.35.0 under the mirror redirects (`info: iris: remote URL changed` with its
    # `old:`/`new:` lines, printed by every `lake env` in every checkout, nothing written) is not the module's output: dropped
    # before the log is judged — the sweep's `closed` is still exit 0 with NOTHING else in the log
    log = LAKE_INFO.sub("", log)
    (out / "logs" / (m.replace("/", "__") + tag + ".log")).write_text(log)
    head, sig = signature(log)
    if code == 0 and sig is None and not log.strip():
        # closed: exit 0 AND an empty log — a non-empty log (a warning such as `declaration uses 'sorry'`, any output) is
        # never `closed`: it is a stop of its own, listed as UNCLASSIFIED with its first line
        if tag:
            # a scratch copy with its holes cut is not the committed proof: nothing to schedule until the hole is written
            return ("closed", "-", "-", secs, "closes with its holes cut: the committed hole is the stop (not a proof)", log)
        return ("closed", "-", "-", secs, "scheduled" if scheduled(m) else "NOT SCHEDULED: import it in RefinedCExamples.lean", log)
    if code == 0 and sig is None:
        return ("stopped", "UNCLASSIFIED", "-", secs, "exit 0 with output (never closed): " + (log.strip().splitlines() or [""])[0][:160], log)
    if code == 137 or "KILLED" in log or sig is None or "SWEEP: timeout" in log:
        return ("process", "-", "-", secs, (log.strip().splitlines() or ["no output"])[-1][:200], log)
    if ("object file" in head and "does not exist" in head) or "unknown module" in head:
        dep = re.search(r"module ([A-Za-z0-9_.]+)", head)
        depname = dep.group(1) if dep else "?"
        return ("not-elaborating", "UNCLASSIFIED", "-", secs, f"{depname} is not built: build it and read its stop", log)
    cls = next(((cid, row) for cid, row, pat, _ in table if pat.search(sig)), ("UNCLASSIFIED", "-"))
    return ("stopped", cls[0], cls[1], secs, sig, log)
def cut(m, first):
    """The stop behind the unparsable holes: (holes cut, status, class, signature). While the first error is a parse
    error on a hole line, that line is blanked in a scratch copy (the line numbers kept) and the copy run again."""
    text = (PKG / m).read_text()
    lines, holes, n, res = text.split("\n"), hole_lines(text), 0, first
    scratch = out / "cut" / m
    while res[0] == "stopped":
        at = next((ERR_AT.match(l) for l in res[5].splitlines() if ERR_AT.match(l)), None)
        k = int(at.group(2)) - 1 if at else None
        if at is None or k not in holes or not HOLE_PARSE.match(res[4]): break
        holes.discard(k); lines[k] = ""; n += 1
        scratch.parent.mkdir(parents=True, exist_ok=True)
        scratch.write_text("\n".join(lines))
        res = judge(m, scratch.resolve(), f".cut{n}")
    return (n, res[0], res[1], res[4])
rows = []
for m in mods:
    if not re.search(r"^\s*theorem ", (PKG / m).read_text(), re.M):
        rows.append((m, "trusted", "-", "-", 0.0, "no theorem (upstream's rc::trust_me)") + ((0, "trusted", "-", "-") if cut_holes else ())); continue
    res = judge(m, m, "")
    rows.append((m,) + res[:5] + (cut(m, res) if cut_holes else ()))
with open(out / "harvest.tsv", "w") as f:
    for r in rows: f.write("\t".join(str(x) for x in r) + "\n")
# not printed: sources whose code or spec module the printer refuses
refused = dict(line.split("\t")[:2] for line in (PKG / "EXPECTED-REFUSALS").read_text().splitlines()
               if line and not line.startswith("#"))
closed = [r for r in rows if r[1] == "closed"]; stopped = [r for r in rows if r[1] == "stopped"]
notel = [r for r in rows if r[1] == "not-elaborating"]; trusted = [r for r in rows if r[1] == "trusted"]
proc = [r for r in rows if r[1] == "process" or (cut_holes and r[7] == "process")]
denom = len(rows) - len(trusted)
print(f"== consumer sweep: {len(rows)} printed proof modules over {len(set('/'.join(r[0].split('/')[:-1]) for r in rows))} sources; "
      f"denominator {denom} (the {len(trusted)} trusted outside it) ==")
print(f"closed by the kernel: {len(closed)} of {denom}" + ("" if all('scheduled' == r[5] for r in closed) else f"  (NOT SCHEDULED: {[r[0] for r in closed if r[5] != 'scheduled']})"))
by = {}
for r in stopped + notel: by.setdefault((r[1], r[2], r[3]), []).append(r)
print(f"stopped at a first stop: {len(stopped)} of {denom}; not elaborating (the spec's or side module's stop): {len(notel)} of {denom}")
for (st, cid, row), rs in sorted(by.items(), key=lambda kv: (kv[0][0], kv[0][2], kv[0][1])):
    print(f"  {st:16} {cid:24} {row:8} {len(rs):3}  " + ", ".join(r[0].split('/')[-1][len('generated_proof_'):-5] for r in rs))
for r in stopped + notel:
    if r[2] == "UNCLASSIFIED": print(f"  UNCLASSIFIED {r[0]}: {r[5]}")
print(f"not printed (the printer's refusal): {len(refused)} source(s)" + (": " + "; ".join(f"{k}: {v[:80]}" for k, v in refused.items()) if refused else ""))
print(f"trusted by the upstream (outside the denominator): {len(trusted)}: " + ", ".join(r[0].split('/')[-1][len('generated_proof_'):-5] for r in trusted))
if cut_holes:
    was = [r for r in rows if r[6] > 0]
    print(f"with unparsable holes cut ({len(was)} modules, {sum(r[6] for r in was)} hole lines): the stop behind the parse error")
    byc = {}
    for r in was: byc.setdefault((r[7], r[8]), []).append(r)
    for (st, cid), rs in sorted(byc.items()):
        print(f"  {st:16} {cid:24} {len(rs):3}  " + ", ".join(r[0].split('/')[-1][len('generated_proof_'):-5] for r in rs))
    for r in was:
        if r[8] == "UNCLASSIFIED": print(f"  UNCLASSIFIED (holes cut) {r[0]}: {r[9]}")
if open_only:
    used = {r[2] for r in rows} | ({r[8] for r in rows} if cut_holes else set())
    dead = [cid for cid, _, _, _ in table if cid not in used]
    print(f"rows of the classes table no open proof's stop matches: {len(dead)}" + (": " + ", ".join(dead) if dead else ""))
def table_rows():
    """The open-stops table of this run: module, function, class as printed, stop as printed, holes cut, class with
    holes cut, stop with holes cut. A stop is the first error with the goal's head, the host's free-variable numbers
    blanked and each part cut short; a module that closes is `closed`."""
    def short(sig):
        parts = [re.sub(r"_fvar\.[0-9.]+", "_fvar.N", x.strip()) for x in sig.split(" | ")]
        # which host function meets the heartbeat budget first, and whether a host tactic wraps the message, varies
        # between two runs of one module (measured on `__find_buddy`, 2026-11-25): the budget stop is one stop
        if "maximum number of heartbeats" in parts[0]:
            parts[0] = re.sub(r"^.*\(deterministic\) timeout at `[^`]*`", "(deterministic) timeout", parts[0])
        return " | ".join([parts[0][:160]] + ([parts[-1][:160]] if len(parts) > 2 and parts[-1] else []))
    lines = []
    for r in rows:
        fn = r[0].split("/")[-1][len("generated_proof_"):-len(".lean")]
        a = r[2] if r[1] in ("stopped", "not-elaborating") else r[1]
        b = r[8] if r[7] in ("stopped", "not-elaborating") else r[7]
        lines.append("\t".join([r[0], fn, a, short(r[5]), str(r[6]), b, short(r[9])]))
    return lines
TABLE_HEAD = ("# The first stop of every open proof of the corpus: scripts/reports/corpus-sweep.py --write-table writes this\n"
              "# file and --diff-table compares a new run with it. Fields: module (under RefinedCExamples/), function, class as printed,\n"
              "# first stop as printed, holes cut, class with the unparsable holes cut, first stop with them cut. The classes\n"
              "# are those of corpus-sweep-classes.tsv. Never edited by hand.\n")
drift = 0
if diff_table and not proc:
    if not TABLE.is_file(): sys.exit(f"corpus-sweep: no table at {TABLE}")
    old = {l.split("\t")[0]: l for l in TABLE.read_text().splitlines() if l and not l.startswith("#")}
    new = {l.split("\t")[0]: l for l in table_rows()}
    for m in sorted(old.keys() | new.keys()):
        if old.get(m) == new.get(m): continue
        drift += 1
        if m not in new: print(f"TABLE DIFF {m}: no longer an open proof (was: {old[m].split(chr(9))[2]})")
        elif m not in old: print(f"TABLE DIFF {m}: a new open proof: {new[m].split(chr(9), 2)[2]}")
        else: print(f"TABLE DIFF {m}:\n  table: {old[m].split(chr(9), 2)[2]}\n  run:   {new[m].split(chr(9), 2)[2]}")
    print(f"table: {len(new)} rows of this run against {len(old)} of {TABLE.relative_to(REPO)}: {drift} differ")
if write_table and not proc:
    TABLE.write_text(TABLE_HEAD + "".join(l + "\n" for l in table_rows()))
    print(f"table: {len(rows)} rows written to {TABLE.relative_to(REPO)}")
if write_table: drift = 0
if proc:
    print(f"PROCESS FAILURES (not statuses): {len(proc)}: " + "; ".join(f"{r[0]}: {r[5]}" for r in proc)); sys.exit(1)
print(f"harvest: {out / 'harvest.tsv'}; logs: {out / 'logs'}")
if drift: sys.exit(1)
