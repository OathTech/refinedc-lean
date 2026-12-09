#!/usr/bin/env python3
"""Compute RefinedCExamples/PROOFS.tsv: one row per upstream RefinedC function theorem and per proof module here.

Without arguments the table is recomputed and compared with the committed one (exit 1 on a difference, on a proof
module that is neither imported by RefinedCExamples.lean nor listed in corpus-open-stops.tsv, or on an import of a
module that is not committed); `--write` rewrites it. The columns and the rules are described in the table's header,
which is HEADER below. Upstream's C sources and side files are read from deps/refinedc (scripts/setup-upstream.sh);
without them the route and notes columns are taken from the committed table and only the others are recomputed.
"""
import collections
import re
import sys
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
EX, REF, UP = REPO / "RefinedCExamples", REPO / "tests/upstream-reference", REPO / "deps/refinedc"
TABLE = EX / "PROOFS.tsv"
DELIBERATE_STOP = ("extra/t01_stop.c", "int_id_stop")  # meant to fail
INCLUDES = {EX: [EX / "linux/pkvm/include", EX / "examples/scheduler/include", REPO / "RefinedC/include"],
            UP: [UP / d for d in ("include", "examples/include", "linux/pkvm/include", "examples/scheduler/include")]}
ORDER = ["reverified", "addition", "manual", "lean-support", "lean-hole", "upstream-script"]
CONTRACT = set("parameters args requires ensures returns exists inv_vars constraints field refined_by ptr_type size "
               "typedef global let".split())
BINDERS = {"parameters", "exists", "refined_by", "let"}
# Tactic words that are one tactic in Coq and in the port's Lean counterparts; words dropped are goal selectors and closers.
SAME = {w: ws[0] for ws in ("try liTry", "apply eapply liApply", "lia liLia liOmega omega", "rewrite erewrite liRw rw",
                            "exists eexists liExists liEexists", "split liSplit", "repeat liRepeat", "unfold liUnfold",
                            "constructor econstructor liConstructor", "exact liExact")
        for ws in [ws.split()] for w in ws}
DROPPED = {"all", "liAllGoals", "by", "done", "_", "in", "at", "first", "liFirst"}
HEADER = """\
# One row per function theorem of upstream RefinedC's examples (every tests/upstream-reference/**/generated_proof_<f>.v
# that states a theorem), and one per proof module here without an upstream theorem. Written by
# scripts/reports/proof-table.py --write and compared with the tree by scripts/report.sh; never edited by hand.
# source, function: the C file, relative to RefinedCExamples/ (to upstream's root for a source not ported), and the function.
# upstream: yes when upstream states this theorem.
# status: built (RefinedCExamples.lean imports the proof module, so `lake build` and `lake check` cover it); stored
#   (built, but the frontend refuses the source, EXPECTED-REFUSALS, so the module cannot be regenerated); open (not
#   imported; scripts/reports/corpus-open-stops.tsv gives the stop); absent (no proof module states the theorem);
#   expected-stop (the one module that is meant to fail, extra/t01_stop).
# route: how the proof script here relates to upstream's; the strongest departure, in this order:
#   reverified: an annotation of kind parameters, args, requires, ensures, returns, exists, inv_vars, constraints,
#     field, refined_by, ptr_type, size, typedef, global or let differs from upstream's C file for this function, or for
#     a type or global of the source (then `types-differ`). Compared after: joining an annotation's strings, keeping
#     only the name of a binder, emptying each `{...}` and `[...]` term, replacing `@@` by `@`, dropping a leading `_`
#     of a name and all white space. A change inside a `{...}` or `[...]` term is therefore not seen: those are the
#     Coq terms rewritten in Lean, and comparing them needs the dictionary (RefinedC/Caesium/COUNTERPART-DICTIONARY.md).
#   addition: the source imports a side module for which upstream has no file of that path, or a ported side file
#     declares an instance or an attributed declaration under a name upstream's file does not contain (both
#     `source-level`: every function of the source), or one of the function's holes names a declaration upstream's
#     file does not contain. An unregistered lemma that only other lemmas of the side file use is not an addition.
#   manual: the function has rc::manual_proof. Notes say whether upstream's is manual too and whether upstream's
#     side file states a theorem of the same name; whether the Lean proof follows upstream's is not checked.
#   lean-support: the source imports a module of RefinedC.LeanSupport or RefinedC.Lithium.Multiset and SUPPORT-NEEDED.tsv
#     lists the function as measured to need it; when no function of the source is listed for the module, every one
#     is taken to need it (`unmeasured`). `support-imported` marks the other functions of a measured source.
#   lean-hole: the function's rc::tactics and rc::lemmas items are not upstream's. They are upstream's when both have
#     the same items and each pair has the same words, after dropping punctuation, `all:`/`liAllGoals`, `by`, `done`,
#     `_`, `in`, `at`, `first`, `(liTry done)` (Coq's `//`), and reading Coq's and the port's spelling of a tactic as
#     one (`try`/`liTry`, `apply`/`eapply`/`liApply`, `lia`/`liLia`/`liOmega`/`omega`, `rewrite`/`erewrite`/`liRw`/`rw`,
#     `exists`, `split`, `repeat`, `unfold`, `constructor`, `exact`). A renamed lemma, a restructured item or a
#     `FIXME` stand-in counts as different.
#   upstream-script: none of the above: upstream's generated script with upstream's holes and contract.
#   port-owned: upstream states no such theorem. `-`: no proof module here.
# PROOFS-ALLOW.tsv withdraws one class from one function (or `*`, a whole source) with a reason; notes then say `allowed:`.
# heartbeats: the raised maxHeartbeats of the directory's recipe.env, or the `set_option maxHeartbeats N in` beside a
#   hand-written `theorem type_<f>` in a side file of the source; `budget-unmeasured` in notes when its reason
#   gives no closing figure.
# notes: the other classes that apply, then the qualifiers above.
source\tfunction\tupstream\tstatus\troute\theartbeats\tnotes
"""
ANNOTATION = re.compile(r'\[\[\s*rc::(\w+)\s*(?:\((.*?)\))?\s*\]\]|^[ \t]*//@[ \t]*rc::(\w+)[ \t]*([^\n]*)', re.S | re.M)
STRING = re.compile(r'"((?:[^"\\]|\\.)*)"')
DECL = re.compile(r"^[ \t]*((?:@\[[^\n]*\]\s*)*)(?:set_option \S+ \S+ in\s*)*(?:private |protected |noncomputable )*"
                  r"(theorem|lemma|def|abbrev|instance|structure|inductive|class)\s+(?:\(priority[^)]*\)\s*)?([^\s:({\[]+)", re.M)


def rows_of(path):
    return [line.split("\t") for line in path.read_text().splitlines() if line and not line.startswith("#")]


def annotations(path, includes, out, seen):
    """The rc:: annotations of a C file and of the headers it includes, by owner: a function's name, or "" for a
    type or global. An annotation belongs to the function it precedes or whose body holds it."""
    if path in seen or not path.is_file():
        return out
    seen.add(path)
    text = re.sub(r"/\*.*?\*/", "", path.read_text(), flags=re.S)
    for name in re.findall(r'^\s*#\s*include\s*[<"]([^>"]+)[>"]', text, re.M):
        for directory in [path.parent] + includes:
            annotations(directory / name, includes, out, seen)
    pending, owner, depth, position = [], None, 0, 0

    def code(chunk):
        nonlocal pending, owner, depth
        chunk = re.sub(r'"(?:[^"\\]|\\.)*"|//[^\n]*|^[ \t]*#(?:\\\n|[^\n])*', "", chunk, flags=re.M)
        for token in re.finditer(r"(\w+)\s*\(|[{};]", chunk):
            if token.group(1):
                if depth == 0 and owner is None and token.group(1) != "__attribute__":
                    owner = token.group(1)
            elif token.group() == "{":
                owner, depth = owner or "", depth + 1
            elif token.group() == "}":
                depth -= 1
                owner = owner if depth or owner == "" else None
            elif depth == 0:
                owner = owner or ""
            if owner is not None:
                out[owner] += pending
                pending = []
            if token.group() == ";" and depth == 0:
                owner = None

    for match in ANNOTATION.finditer(text):
        code(text[position:match.start()])
        position = match.end()
        raw = match.group(2) or match.group(4) or ""
        entry = (match.group(1) or match.group(3), STRING.findall(raw) if match.group(1) else [raw.strip()], raw)
        (out[owner] if depth and owner is not None else pending).append(entry)
    code(text[position:])
    out[""] += pending
    return out


def contract(entries):
    result = []
    for kind, items, _ in entries:
        if kind in CONTRACT:
            text, level = "", 0
            for char in "".join(i.split(":")[0] + "," for i in items) if kind in BINDERS else "".join(items):
                if char in "{[" and level == 0 or char in "}]" and level == 1 or level == 0:
                    text += char
                level += (char in "{[") - (char in "}]")
            text = re.sub(r"(∃\s*\w+)\s*:[^.<>]*\.", r"\1.", text.replace("@@", "@"))
            result.append((kind, re.sub(r"\s+|\b_(?=\w)", "", text)))
    return result


def words(text):
    found = re.findall(r"[A-Za-z_][\w.']*|\d+", text.replace("(liTry done)", ""))  # `(liTry done)` is Coq's `//`
    return [SAME.get(w, w) for w in (w.rstrip(".") for w in found) if w not in DROPPED]


def holes(entries):
    return [(kind, "FIXME" if "FIXME" in raw else words(" ".join(items))) for kind, items, raw in entries
            if kind in ("tactics", "lemmas")]


def imports(found):
    return [tuple(re.match(r"(\S+) from (\S+)", items[0]).groups()) for entries in found.values()
            for kind, items, _ in entries if kind == "import"]


def source_facts(source, needed):
    """Both sides' annotations of a source, and what holds for every function of it: the support modules it imports,
    those with no measured function, its source-level additions, the names its side files add, and whether a type or
    global annotation differs."""
    ours = annotations(EX / source, INCLUDES[EX], collections.defaultdict(list), set())
    theirs = annotations(UP / source, INCLUDES[UP], collections.defaultdict(list), set())
    support, extra, registered, added = [], [], [], set()
    for name, origin in dict.fromkeys(imports(ours)):
        if origin.startswith("RefinedC."):
            support.append(f"{origin}.{name}")
        elif origin.startswith("RefinedCExamples."):
            directory = Path(*origin.split(".")[1:])
            original = UP / directory.parent / "proofs" / directory.name / f"{name}.v"
            if not original.is_file():
                extra.append(name)
                continue
            original, side = original.read_text().lower(), (EX / directory / f"{name}.lean").read_text()
            for attributes, kind, declared in DECL.findall(side):
                short = declared.split(".")[-1].strip("`«»")
                if not re.search(rf"(?<![\w']){re.escape(short.lower())}(?![\w'])", original):
                    added.add(short)
                    if kind == "instance" or re.sub(r"@\[(irreducible|reducible)\]", "", attributes).strip() \
                            or re.search(rf"^\s*attribute \[[^\n]*\b{re.escape(short)}\b", side, re.M):
                        registered.append(short)
    additions = "; ".join(f"{verb} {', '.join(names)}" for verb, names in (("imports", extra), ("registers", registered)) if names)
    unmeasured = [m for m in support if not any(s == source and m == module for s, _, module in needed)]
    return ours, theirs, support, unmeasured, additions, added, contract(ours[""]) != contract(theirs[""])


def classify(source, function, facts, needed, allowed):
    ours, theirs, support, unmeasured, additions, added, types_differ = facts
    mine, upstream = ours.get(function, []), theirs.get(function, [])
    classes, notes = [], []
    if contract(mine) != contract(upstream) or types_differ:
        classes.append("reverified")
        notes += ["types-differ"] if contract(mine) == contract(upstream) else []
    named = sorted(added & {w for _, ws in holes(mine) if ws != "FIXME" for w in ws})
    if additions or named:
        classes.append("addition")
        notes += ([f"names {', '.join(named)}"] if named else []) + ([f"source-level ({additions})"] if additions else [])
    if any(kind == "manual_proof" for kind, _, _ in mine):
        classes.append("manual")
        theorem = next(items for kind, items, _ in mine if kind == "manual_proof")[-1].split(",")[-1].strip()
        notes.append("upstream-manual" if any(kind == "manual_proof" for kind, _, _ in upstream) else "upstream-automatic")
        stated = any(re.search(rf"Lemma {theorem}\b", p.read_text()) for p in (UP / source).parent.glob("proofs/**/*.v"))
        notes.append(f"upstream's side files {'state' if stated else 'do not state'} {theorem}")
    if unmeasured or any(s == source and f == function for s, f, _ in needed):
        classes.append("lean-support")
        notes += [f"unmeasured: {', '.join(m.split('.')[-1] for m in unmeasured)}"] if unmeasured else []
    elif support:
        notes.append("support-imported")
    if holes(mine) != holes(upstream):
        classes.append("lean-hole")
        notes += ["stand-in"] if any(ws == "FIXME" for _, ws in holes(mine)) else []
    waived = [c for c in classes if (source, function, c) in allowed or (source, "*", c) in allowed]
    classes = [c for c in ORDER if c in classes and c not in waived] or ["upstream-script"]
    return classes[0], "; ".join(classes[1:] + notes + [f"allowed: {c}" for c in waived])


def theorems(root, suffix, word):
    """(source, function) of every generated proof file under root that states a theorem, and the count of those that state none."""
    found, without = set(), 0
    for path in root.rglob(f"generated_proof_*{suffix}"):
        if re.search(rf"^\s*{word} ", path.read_text(), re.M):
            found.add((f"{path.parent.relative_to(root)}.c", path.stem[len("generated_proof_"):]))
        else:
            without += 1
    return found, without


def main():
    imported = set(re.findall(r"^import RefinedCExamples\.(\S+)", (REPO / "RefinedCExamples.lean").read_text(), re.M))
    stops = {(str(Path(module).parent) + ".c", function) for module, function, *_ in rows_of(REPO / "scripts/reports/corpus-open-stops.tsv")}
    refused = {row[0] for row in rows_of(EX / "EXPECTED-REFUSALS")}
    needed, allowed = rows_of(EX / "SUPPORT-NEEDED.tsv"), {tuple(row[:3]) for row in rows_of(EX / "PROOFS-ALLOW.tsv")}
    budgets = {}
    for recipe in EX.rglob("recipe.env"):
        for name, function, figure, reason in re.findall(r"^heartbeats=(\S+):(\S+) (\d+) (.*)", recipe.read_text(), re.M):
            budgets[str(recipe.parent.relative_to(EX) / name), function] = figure, re.search(r"closes? at (about )?\d", reason)
    for side in EX.rglob("*.lean"):
        if not side.name.startswith("generated_"):
            for reason, figure, function in re.findall(r"((?:^--.*\n)*)^set_option maxHeartbeats (\d+) in\n(?:(?!theorem |lemma |def |instance |example ).*\n)*?theorem type_(\w+)", side.read_text(), re.M):
                budgets[str(side.parent.relative_to(EX)) + ".c", function] = figure, re.search(r"closes? at (about )?\d", reason)
    (stated, silent), (here, _) = theorems(REF, ".v", "(?:Lemma|Theorem)"), theorems(EX, ".lean", "theorem")
    committed = {tuple(row[:2]): row for row in rows_of(TABLE)} if TABLE.is_file() else {}
    red, facts, rows = [], {}, []
    module = lambda source, function: f"{source[:-2].replace('/', '.')}.generated_proof_{function}"
    hollow = sorted(m for m in imported if "generated_proof_" in m and m not in {module(*key) for key in here})
    red += [f"imported but not committed: {m}" for m in hollow if not (EX / (m.replace(".", "/") + ".lean")).is_file()]
    red += [f"{source} {function}: in the open-stops table, but no proof module states it" for source, function in sorted(stops - here)]
    for key in sorted(stated | here):
        source, function = key
        figure, measured = budgets.get(key, ("", True))
        if key not in here:
            status = "absent"
        elif module(*key) in imported:
            status = "stored" if source in refused else "built"
        else:
            status = "open" if key in stops else "expected-stop" if key == DELIBERATE_STOP else "?"
        if status == "?" or (key in stops) != (status == "open"):
            red.append(f"{source} {function}: not imported, and the open-stops table disagrees")
        if key not in here:
            route, notes = "-", "source not ported" if not (EX / source).is_file() else "no theorem stated here"
        elif key not in stated:
            route, notes = "port-owned", ""
        elif not UP.is_dir():
            route, notes = committed.get(key, [""] * 7)[4::2]
        else:
            if source not in facts:
                facts[source] = source_facts(source, needed)
            route, notes = classify(source, function, facts[source], needed, allowed)
            if not (facts[source][0].get(function) and facts[source][1].get(function)):
                red.append(f"{source} {function}: no annotations found on one side, so nothing was compared")
        notes = "; ".join(filter(None, [notes, "" if measured or "budget-unmeasured" in notes else "budget-unmeasured"]))
        rows.append([source, function, "yes" if key in stated else "no", status, route, figure, notes])
    text = HEADER + "".join("\t".join(row) + "\n" for row in rows)
    if "--write" in sys.argv[1:]:
        TABLE.write_text(text)
    elif not TABLE.is_file() or TABLE.read_text() != text:
        red.append(f"{TABLE.relative_to(REPO)} differs from the tree: run scripts/reports/proof-table.py --write and review the diff")
    upstream = [row for row in rows if row[2] == "yes"]
    count = lambda items: ", ".join(f"{name} {n}" for name, n in sorted(collections.Counter(items).items(), key=lambda kv: -kv[1]))
    print(f"{len(upstream)} upstream theorems ({silent} more upstream proof files state none): {count(r[3] for r in upstream)}")
    print(f"  built or stored, by route: {count(r[4] for r in upstream if r[3] in ('built', 'stored'))}")
    print(f"  open, by route of the script as it stands: {count(r[4] for r in upstream if r[3] == 'open')}")
    print(f"{len(rows) - len(upstream)} port-owned proof modules: {count(r[3] for r in rows if r[2] == 'no')}")
    if hollow:
        print(f"imported proof modules that state no theorem, so are no row: {', '.join(hollow)}")
    if not UP.is_dir():
        print("NOT CHECKED: route and notes (upstream's sources are not at deps/refinedc; docs/UPSTREAM-REPORTS.md)")
    for line in red:
        print(f"RED  {line}")
    return 1 if red else 0


if __name__ == "__main__":
    sys.exit(main())
