#!/usr/bin/env python3
"""census-caesium.py — the correspondence census of the port.

Every named item of RefinedC's Caesium semantics files (deps/refinedc/theories/caesium: the eleven files, config/, and
notation.v as the recorded twelfth module) is extracted from the Coq text — Definition, Fixpoint, Lemma, Theorem,
Instance, Canonical Structure, Class, Inductive (with its constructors), Record (with its constructor and fields),
named `Notation x := y` abbreviations — and checked twice:
  1. it has a row in RefinedC/Caesium/CORRESPONDENCE.md (section `## <file>`; row `| <item> | <kind> | <status> |`) whose status
     is one of the correspondence ledger's five: `identical`, `Lean-forced: <why>`,
     `upstream-bug-fixed: …`, `driver-aligned: …`, `open: <why>` (each may carry a parenthesised note after the word; any other status, or no
     row, fails the census); the counts by status are printed;
  2. unless the status is a recorded split (`Lean-forced (split): …`, the Iris/Lithium side of an item), the Lean environment of
     RefinedC/Caesium/ has it under the dictionary's name: `RefinedC.Caesium.<name>` for a top-level item, `RefinedC.Caesium.<parent>.<name>` for a
     constructor or field (Coq's `Build_R` ↦ `R.mk`), `RefinedC.Caesium.<module>.<name>` for config/'s modules — checked by
     elaborating `#check @<name>` lines under `lake env lean --json` (under the memory cap where the box provides it) from RefinedC/Caesium/ (one Lean process) AFTER
     `lake build RefinedC.Caesium` there (a no-op when fresh: `lake env lean` never rebuilds, so without it the check
     would read stale `.olean`s — the environment checked is the one the sources produce).
     The check FAILS CLOSED (CLAUDE.md): every message Lean emits is mapped to its `#check`
     by line, and
     the census fails on a non-zero exit, on a message outside the checks (a failed `import`, a broken build), on a
     check without exactly one `information` result (an aborted elaboration), on output that is not a Lean message,
     on anything written to stderr, and on the memory cap's kill.
This is a speedbump (CLAUDE.md): it checks names and statuses; statements are checked by the dictionary, the operator
table and the transcription audit. Usage: scripts/upstream/census-caesium.py [--draft | --items | --selftest]; exit 0 iff the
census passes.
  --items     print the extracted items (file, kind, parent, name, lean name) and stop
  --draft     print a CORRESPONDENCE.md skeleton (every item as `pending`) and stop
  --selftest  run the Lean check with its import broken (`import CaesiumNope`) and with one name that is not in the
              environment; exit 0 iff BOTH runs fail for the stated reason (the fail-closed path, demonstrated)
"""
import json, os, re, subprocess, sys
import shutil

REPO = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
COQ = os.path.join(REPO, "deps", "refinedc", "theories", "caesium")
FILES = ["base.v", "byte.v", "layout.v", "int_type.v", "loc.v", "struct.v", "val.v", "heap.v", "lang.v",
         "notation.v", "builtins_specs.v", "bitfield.v"]
CONFIG_ITEMS = [  # config/: Module Type / Module / Parameter / Axiom / Class, by hand (the policy D-9)
    ("config/config.v", "module-type", "", "config_sig", "RefinedC.Caesium.config_sig"),
    ("config/config.v", "parameter", "config_sig", "enforce_alignment", "RefinedC.Caesium.config_sig.enforce_alignment"),
    ("config/config.v", "axiom", "config_sig", "enforce_alignment_value", "RefinedC.Caesium.config_sig.enforce_alignment_value"),
    ("config/config.v", "module", "", "caesium_config", "RefinedC.Caesium.caesium_config"),
    ("config/config.v", "class", "", "CaesiumConfigEnforceAlignment", "RefinedC.Caesium.CaesiumConfigEnforceAlignment"),
    ("config/config.v", "field", "CaesiumConfigEnforceAlignment", "caesium_config_enforce_alignment",
     "RefinedC.Caesium.CaesiumConfigEnforceAlignment.caesium_config_enforce_alignment"),
    ("config/selected_config.v", "definition", "", "enforce_alignment", "RefinedC.Caesium.selected_config.enforce_alignment"),
    ("config/default_config.v", "definition", "", "enforce_alignment", "RefinedC.Caesium.default_config.enforce_alignment"),
    ("config/no_align_config.v", "definition", "", "enforce_alignment", "RefinedC.Caesium.no_align_config.enforce_alignment"),
]

def strip_comments(text):
    out, depth, i = [], 0, 0
    while i < len(text):
        if text.startswith("(*", i):
            depth += 1; i += 2; continue
        if depth and text.startswith("*)", i):
            depth -= 1; i += 2; continue
        if depth == 0:
            out.append(text[i])
        elif text[i] == "\n":
            out.append("\n")
        i += 1
    return "".join(out)

KEYWORDS = r"(?:Global Program Instance|Global Instance|#\[export\] Instance|Instance|Program Definition|Program Fixpoint|Definition|Fixpoint|CoFixpoint|Lemma|Theorem|Corollary|Class|Record|Inductive|Canonical Structure)"
HEAD = re.compile(r"^\s*(" + KEYWORDS + r")\s+([A-Za-z_][A-Za-z0-9_']*)")
NOTATION_ABBREV = re.compile(r"^\s*Notation\s+([A-Za-z_][A-Za-z0-9_']*)\s*:=")
IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")

def block_from(lines, i):
    """the sentence starting at line i: up to the first line ending in '.' (braces balanced)"""
    buf, depth = [], 0
    for j in range(i, len(lines)):
        ln = lines[j]
        depth += ln.count("{") - ln.count("}")
        buf.append(ln)
        s = ln.rstrip()
        if s.endswith(".") and not s.endswith("..") and depth <= 0:
            return "\n".join(buf), j
    return "\n".join(buf), len(lines) - 1

def constructors(body):
    """constructor names of an Inductive body (text after ':=' up to the final '.'): the identifiers after a `|` at
    parenthesis depth 0 outside any `match … end`, and the identifier the body starts with"""
    names, depth, mdepth, cur, first = [], 0, 0, [], True
    tokens = re.findall(r"\{\||\|\}|match\b|end\b|[()|]|[A-Za-z_][A-Za-z0-9_']*|\S", body)
    pieces, piece = [], []
    for t in tokens:
        if t == "(":
            depth += 1
        elif t == ")":
            depth -= 1
        elif t == "match" and depth == 0:
            mdepth += 1
        elif t == "end" and depth == 0 and mdepth > 0:
            mdepth -= 1
        elif t == "|" and depth == 0 and mdepth == 0:
            pieces.append(piece); piece = []; continue
        piece.append(t)
    pieces.append(piece)
    for pc in pieces:
        if pc and IDENT.fullmatch(pc[0]) and pc[0] not in ("match", "end"):
            names.append(pc[0])
    return names

def fields(body):
    """field names of a Record/Class body inside braces"""
    inner = body[body.index("{") + 1: body.rindex("}")]
    names = []
    for piece in inner.split(";"):
        m = re.match(r"\s*([A-Za-z_][A-Za-z0-9_']*)\s*(?::|\()", piece)
        if m:
            names.append(m.group(1))
    return names

def extract(fname):
    text = strip_comments(open(os.path.join(COQ, fname), encoding="utf-8").read())
    lines = text.split("\n")
    items = []  # (file, kind, parent, name, lean)
    i = 0
    while i < len(lines):
        ln = lines[i]
        m = HEAD.match(ln)
        mn = NOTATION_ABBREV.match(ln)
        if mn and not m:
            items.append((fname, "notation-abbrev", "", mn.group(1), "RefinedC.Caesium." + mn.group(1)))
            i += 1; continue
        if not m:
            i += 1; continue
        kw, name = m.group(1), m.group(2)
        block, j = block_from(lines, i)
        kind = {"Definition": "definition", "Program Definition": "definition", "Fixpoint": "fixpoint",
                "Program Fixpoint": "fixpoint",
                "CoFixpoint": "fixpoint", "Lemma": "lemma", "Theorem": "lemma", "Corollary": "lemma",
                "Class": "class", "Record": "record", "Inductive": "inductive",
                "Canonical Structure": "canonical"}.get(kw, "instance")
        items.append((fname, kind, "", name, "RefinedC.Caesium." + name))
        if kind == "inductive":
            # mutual: split on `with <name>`
            parts = re.split(r"\n\s*with\s+", block)
            for k, part in enumerate(parts):
                pname = name if k == 0 else IDENT.match(part).group(0)
                if k > 0:
                    items.append((fname, "inductive", "", pname, "RefinedC.Caesium." + pname))
                if ":=" not in part:
                    continue
                body = part[part.index(":=") + 2:]
                body = body.rstrip().rstrip(".")
                for c in constructors(body):
                    items.append((fname, "constructor", pname, c, "RefinedC.Caesium.%s.%s" % (pname, c)))
        elif kind in ("record", "class"):
            body = block[block.index(":=") + 2:] if ":=" in block else ""
            if "{" in body:
                ctor = IDENT.match(body.strip())
                cname = ctor.group(0) if ctor and body.strip().index("{") > 0 else None
                if kind == "record":
                    items.append((fname, "constructor", name, cname or ("Build_" + name),
                                  "RefinedC.Caesium.%s.%s" % (name, cname or "mk")))
                for f in fields(body):
                    items.append((fname, "field", name, f, "RefinedC.Caesium.%s.%s" % (name, f)))
            else:  # `Class C … := field : T.`
                f = IDENT.match(body.strip())
                if f:
                    items.append((fname, "field", name, f.group(0), "RefinedC.Caesium.%s.%s" % (name, f.group(0))))
        i = j + 1
    return items

def all_items():
    items = []
    for f in FILES:
        items.extend(extract(f))
    items.extend(CONFIG_ITEMS)
    return items

ROW = re.compile(r"^\|\s*`?([^|`]+?)`?\s*\|\s*([^|]*?)\s*\|\s*([^|]*?)\s*\|")
def read_record():
    path = os.path.join(REPO, "RefinedC", "Caesium", "CORRESPONDENCE.md")
    rows, section = {}, None
    if not os.path.exists(path):
        return rows
    for ln in open(path, encoding="utf-8"):
        if ln.startswith("## "):
            section = ln[3:].strip()
            continue
        m = ROW.match(ln)
        if m and section and m.group(1) not in ("Coq item", "---") and not m.group(1).startswith("-"):
            rows[(section, m.group(1))] = m.group(3)
    return rows

# The memory cap: `capped` when the box provides it (CLAUDE.md "Building"), the bare command elsewhere.
CAP = ["capped"] if shutil.which("capped") else []

FIRST = 3  # Check.lean: line 1 `import`, line 2 `set_option`, line 3 check 0

def build():
    """`lake build RefinedC.Caesium` (under the memory cap) from RefinedC/Caesium/ (a no-op when the build is fresh), so that the Lean check reads the
    environment the sources produce and not a stale one; False (with the build's tail) when it fails or is killed."""
    proc = subprocess.run(CAP + ["lake", "build", "RefinedC.Caesium"], cwd=REPO,
                          capture_output=True, text=True, env=dict(os.environ))
    if proc.returncode != 0 or "KILLED" in proc.stderr or "KILLED" in proc.stdout:
        print("census: the build of Caesium failed (exit %d) — FAIL" % proc.returncode, file=sys.stderr)
        print((proc.stdout + proc.stderr)[-3000:], file=sys.stderr)
        return False
    return True

def lean_check(checks, import_name="RefinedC.Caesium"):
    """Elaborate `#check @<lean>` for every check in ONE Lean process (`lake env lean --json` from RefinedC/Caesium/, under the memory cap) and
    return the failures. Every message is mapped to its check by line; the check fails closed: the memory cap's kill, a
    non-zero exit, output that is not a Lean message, a message outside the checks (an `import` or build failure at
    line 1), a check without exactly one `information` result, anything on stderr. Warnings are printed, not failures."""
    tmpdir = os.path.join(REPO, ".tmp", "census"); os.makedirs(tmpdir, exist_ok=True)
    chk = os.path.join(tmpdir, "Check.lean")
    with open(chk, "w", encoding="utf-8") as out:
        out.write("import %s\nset_option autoImplicit false\n" % import_name)
        for k, (f, name, lean) in enumerate(checks):
            out.write("#check @%s -- %d\n" % (lean, k))
    # `lake -q`: Lake 5.0.0 (Lean 4.35.0) reports the redirected remote of every git dependency on each invocation
    # (`info: <pkg>: remote URL changed`, the mirror path against the manifest's URL under scripts/gitconfig.in's
    # insteadOf rules); the informational log hidden so that the fail-closed stderr rule below reads Lean's stderr alone
    proc = subprocess.run(CAP + ["lake", "-q", "env", "lean", "--json", chk], cwd=REPO,
                          capture_output=True, text=True, env=dict(os.environ))
    failures = []
    if proc.returncode == 137 or "KILLED" in proc.stderr or "KILLED" in proc.stdout:
        failures.append("the Lean check was killed (memory cap; exit %d)" % proc.returncode)
    results = [0] * len(checks)
    errors = [[] for _ in checks]
    for ln in proc.stdout.splitlines():
        if not ln.strip():
            continue
        try:
            msg = json.loads(ln)
            line, sev, data = msg["pos"]["line"], msg["severity"], msg["data"]
        except (ValueError, KeyError, TypeError):
            failures.append("output that is not a Lean message: %s" % ln[:200]); continue
        head = data.splitlines()[0] if data else ""
        k = line - FIRST
        if not (0 <= k < len(checks)):
            failures.append("%s at Check.lean:%d, outside the checks: %s" % (sev, line, head)); continue
        if sev == "error":
            errors[k].append(head)
        elif sev == "information":
            results[k] += 1
        elif sev == "warning":
            print("  note: warning at check %d (%s %s): %s" % (k, checks[k][0], checks[k][1], head))
        else:
            failures.append("message of unknown severity %r at Check.lean:%d: %s" % (sev, line, head))
    for k, (f, name, lean) in enumerate(checks):
        if errors[k]:
            failures.append("not in the Lean environment: %s %s (%s): %s" % (f, name, lean, errors[k][0]))
        elif results[k] != 1:
            failures.append("%d #check results instead of 1: %s %s (%s)" % (results[k], f, name, lean))
    if proc.stderr.strip():
        failures.append("the Lean check wrote to stderr: %s" % proc.stderr.strip().splitlines()[0][:200])
    if proc.returncode != 0:
        failures.append("the Lean check exited %d" % proc.returncode)
    return failures

def selftest(checks):
    """The fail-closed path, demonstrated: (a) the import broken, (b) one name not in the environment."""
    ok = True
    fa = lean_check(checks, import_name="CaesiumNope")
    good_a = (any(x.startswith("error at Check.lean:1,") for x in fa)
              and sum(x.startswith("0 #check results") for x in fa) == len(checks)
              and any(x.startswith("the Lean check exited") for x in fa))
    ok &= good_a
    print("selftest (a) `import CaesiumNope`: %d failure(s) — %s" % (len(fa), "fails as required" if good_a else "DOES NOT FAIL AS REQUIRED"))
    for x in fa[:2] + fa[-1:]:
        print("    FAIL " + x)
    bogus = ("selftest", "no_such_item", "RefinedC.Caesium.no_such_item")
    fb = lean_check(checks + [bogus])
    good_b = (len(fb) == 2 and fb[0].startswith("not in the Lean environment: selftest no_such_item")
              and fb[1].startswith("the Lean check exited"))
    ok &= good_b
    print("selftest (b) a name not in the environment: %d failure(s) — %s" % (len(fb), "fails as required" if good_b else "DOES NOT FAIL AS REQUIRED"))
    for x in fb:
        print("    FAIL " + x)
    print("selftest: %s" % ("PASS (both runs fail as required)" if ok else "FAIL"))
    return 0 if ok else 1

def main():
    items = all_items()
    if "--items" in sys.argv:
        for it in items:
            print("\t".join(it))
        return 0
    if "--draft" in sys.argv:
        cur = None
        for f, kind, parent, name, lean in items:
            if f != cur:
                print("\n## %s\n\n| Coq item | kind | status |\n|---|---|---|" % f); cur = f
            print("| `%s` | %s%s | pending |" % (name, kind, (" of " + parent) if parent else ""))
        return 0
    rows = read_record()
    failures, checks, split, counts = [], [], 0, {}
    for f, kind, parent, name, lean in items:
        st = rows.get((f, name))
        if st is None:
            failures.append("no row in CORRESPONDENCE.md: %s %s" % (f, name)); continue
        word = re.match(r"(identical|Lean-forced|upstream-bug-fixed|driver-aligned|open)(?:\s*\(|:|$)", st)
        if not word:
            failures.append("status not one of identical / Lean-forced / upstream-bug-fixed / driver-aligned / open: %s %s: %s" % (f, name, st)); continue
        counts[word.group(1)] = counts.get(word.group(1), 0) + 1
        if st.startswith("Lean-forced (split)"):
            split += 1; continue
        checks.append((f, name, lean))
    print("census: statuses " + ", ".join("%s %d" % (k, counts[k]) for k in ("identical", "Lean-forced", "upstream-bug-fixed", "driver-aligned", "open") if k in counts))
    if not build():
        return 1
    if "--selftest" in sys.argv:
        return selftest(checks)
    failures.extend(lean_check(checks))
    print("census: %d items (%d with a Lean check, %d split); %d failure(s)" % (len(items), len(checks), split, len(failures)))
    for x in failures:
        print("  FAIL " + x)
    return 0 if not failures else 1

if __name__ == "__main__":
    sys.exit(main())
