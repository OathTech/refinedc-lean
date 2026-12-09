#!/usr/bin/env python3
"""Upstream's `typeclass_instances` opaque set as the port's table.

Coq's `Print HintDb typeclass_instances` over the compiled RefinedC theories (the oracle's import line) lists the database's opaque set ("Unfoldable constant definitions: all except: ..."); `Print
Typeclasses` lists the classes, one entry per class (both probes run with `-w -all`: a warning's prose must not read as names), which the port's table makes opaque by rule (`LiHintDb.canUnfold`, `base.lean`). The
remaining names are definitions: this script maps each through `scripts/reports/opaque-set.map` (upstream name, Lean name or
`-` for no counterpart on this tree, the module side, provenance) and writes the registrations as the generated modules
`RefinedC/Lithium/opacity.lean` (the names RefinedC.Lithium can see: Lean core's, iris-lean's, `RefinedC.Caesium.base`'s,
its own) and `RefinedC/Typing/Opacity.lean` (the rest of Caesium's, RefinedC.Iris's and RefinedC.Typing's), `hint_opaque n :
typeclass_instances` each. An upstream definition missing from the map, or a map entry upstream no longer lists, is
drift: reported and exit 1 (a re-pin shows here). Run: `python3 -I scripts/reports/opaque-set.py` (check) or `--write`
(regenerate the modules and the registry `scripts/reports/opaque-set.registry.tsv`; without it both are checked against the
probes). Needs the switch's coqc and the built theories (CLAUDE.md, Building); without them a red
message and exit 2. Scratch under .tmp/opaque-set/, ephemeral."""
import os, re, subprocess, sys
REPO = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
RC = os.path.join(REPO, 'deps', 'refinedc'); COQC = os.path.join(RC, '_opam', 'bin', 'coqc'); TH = os.path.join(RC, '_build', 'default', 'theories')
SCRATCH = os.path.join(REPO, '.tmp', 'opaque-set'); MAP = os.path.join(REPO, 'scripts', 'reports', 'opaque-set.map')
OUT = {'lithium': os.path.join(REPO, 'RefinedC', 'Lithium', 'opacity.lean'),
       'typing': os.path.join(REPO, 'RefinedC', 'Typing', 'Opacity.lean')}
REGISTRY = os.path.join(REPO, 'scripts', 'reports', 'opaque-set.registry.tsv')
IMPORT = 'From refinedc.typing Require Import typing adequacy malloc annotations.\n'

def red(msg, code):
    print(f"opaque-set: RED — {msg}", file=sys.stderr); sys.exit(code)

def probe(name, command):
    os.makedirs(SCRATCH, exist_ok=True)
    src = os.path.join(SCRATCH, f'{name}.v')
    with open(src, 'w') as f: f.write(IMPORT + command + '\n')
    r = subprocess.run([COQC, '-q', '-w', '-all', '-Q', f'{TH}/caesium', 'caesium', '-Q', f'{TH}/lithium', 'lithium', '-Q', f'{TH}/typing', 'refinedc.typing', src],
                       cwd=SCRATCH, capture_output=True, text=True)
    if r.returncode != 0: red(f"coqc failed on {name}.v: {r.stderr[-400:]}", 2)
    with open(os.path.join(SCRATCH, f'{name}.out'), 'w') as f: f.write(r.stdout + r.stderr)
    return r.stdout + r.stderr

def class_entries(text):
    """`Print Typeclasses` prints one entry per class, `Name : type` at column 0 with the type's continuation lines
    indented, a universe-polymorphic class with its universes (`Unconvertible@{u} : …`); the names are the entries'
    heads (a token inside a type — `coPset` in a class's signature — is not a class)."""
    return set(re.findall(r"^([\w.']+)(?:@\{[^}]*\})? :", text, re.M))

def main():
    write = '--write' in sys.argv
    if not os.access(COQC, os.X_OK): red(f"no coqc at {COQC}", 2)
    for d in ('caesium', 'lithium', 'typing'):
        if not any(f.endswith('.vo') for f in os.listdir(os.path.join(TH, d)) if os.path.isdir(os.path.join(TH, d))) if os.path.isdir(os.path.join(TH, d)) else True:
            red(f"{TH}/{d} not built", 2)
    hintdb = probe('hintdb', 'Print HintDb typeclass_instances.')
    m = re.search(r"Unfoldable constant definitions: all except:(.*?)\n(?:Unfoldable projection definitions|Cut:|For )", hintdb, re.S)
    if not m: red("the opaque set was not found in Print HintDb's output", 1)
    opaque = {t for t in m.group(1).split() if re.fullmatch(r"[\w.']+", t)}
    classes = class_entries(probe('classes', 'Print Typeclasses.'))
    cls_short = {c.split('.')[-1] for c in classes}
    defs = sorted(n for n in opaque if not (n in classes or n.split('.')[-1] in cls_short))
    # the registry: `Locate` on each definition gives its library and kind
    located = probe('locate', ''.join(f'Locate {d}.\n' for d in defs))
    registry = {}
    def library(full):
        head = full.split('.')[0]
        if head == 'refinedc':
            sub = full.split('.')[1] if '.' in full else ''
            return {'caesium': 'RefinedC/caesium', 'typing': 'RefinedC/typing'}.get(sub, 'RefinedC')
        if head == 'lithium': return 'RefinedC/lithium'
        if head == 'caesium': return 'RefinedC/caesium'
        if head == 'iris': return 'Iris'
        if head == 'stdpp': return 'stdpp'
        if head in ('Corelib', 'Stdlib', 'Coq', 'Ltac2'): return 'stdlib'
        return head
    pos = 0
    for d in defs:
        short = d.split('.')[-1]
        m2 = re.compile(r"^(Constant|Inductive|Constructor|Notation|Abbreviation|Projection|Definition|Record|Variant|Ltac|Module Type|Module) ([\w.']*?)" + re.escape(short) + r"(?=\s|$)", re.M).search(located, pos)
        if not m2: red(f"Locate gave no answer for {d}", 1)
        kind, full = m2.group(1), m2.group(2) + short
        registry[d] = (library(full), kind, full)
        pos = m2.end()
    registry_text = ("# generated by scripts/reports/opaque-set.py: upstream's opaque definitions (Print HintDb typeclass_instances under the oracle's import), located\n# name <TAB> library <TAB> kind <TAB> full name\n"
                     + ''.join(f"{d}\t{registry[d][0]}\t{registry[d][1]}\t{registry[d][2]}\n" for d in defs))
    if write:
        with open(REGISTRY, 'w') as f: f.write(registry_text)
    elif (open(REGISTRY).read() if os.path.exists(REGISTRY) else '') != registry_text:
        red(f"{REGISTRY} differs from the located registry (run with --write)", 1)
    counts = {}
    for d in defs: counts[registry[d][0]] = counts.get(registry[d][0], 0) + 1
    print("opaque-set: by library " + ", ".join(f"{k} {v}" for k, v in sorted(counts.items())), file=sys.stderr)
    entries = {}
    with open(MAP) as f:
        for line in f:
            if not line.strip() or line.startswith('#'): continue
            upstream, lean, side, src = (line.rstrip('\n').split('\t') + ['', '', ''])[:4]
            entries[upstream] = (lean, side, src)
    missing = [n for n in defs if n not in entries]
    stale = [n for n in entries if n not in defs]
    print(f"opaque-set: {len(opaque)} opaque names, {len(opaque) - len(defs)} classes (by rule), {len(defs)} definitions; "
          f"map: {sum(1 for d in defs if entries.get(d, ('-',))[0] != '-')} registered, {sum(1 for d in defs if entries.get(d, ('-',))[0] == '-')} without a counterpart", file=sys.stderr)
    if missing or stale:
        if missing: print(f"opaque-set: RED — upstream definitions missing from the map: {' '.join(missing)}", file=sys.stderr)
        if stale: print(f"opaque-set: RED — map entries upstream no longer lists: {' '.join(stale)}", file=sys.stderr)
        sys.exit(1)
    # an upstream wrapper and its `_type` are two opaque names (`Typeclasses Opaque tyexists_type tyexists`): a wrapper row
    # sent to its `_type`'s Lean constant registers that constant twice and leaves the port's wrapper transparent where
    # upstream declares both opaque (fourteen rows)
    collapsed = [d for d in defs if entries[d][0] != '-' and any(
        d2 in entries and entries[d2][0] == entries[d][0] for d2 in (d + '_type', d + '_inner_type'))]
    if collapsed:
        red(f"upstream wrappers mapped to their `_type` constant alone (the port's wrapper stays transparent): {' '.join(collapsed)}", 1)
    groups = {'lithium': [], 'typing': []}
    none = []
    for d in defs:
        lean, side, src = entries[d]
        if lean == '-': none.append(d); continue
        if side not in groups: red(f"map entry {d}: side must be lithium or typing, got {side!r}", 1)
        groups[side].append((d, lean, src))
    # each generated module imports every module of its package's root but itself and the test modules
    def imports(root, skip):
        lines = [l for l in open(root).read().splitlines() if l.startswith('import ') and not any(l.endswith(x) for x in skip)]
        return '\n'.join(lines) + '\n'
    head = {'lithium': (imports(os.path.join(REPO, 'RefinedC', 'Lithium.lean'), ('.opacity', '_tests')), "RefinedC.Lithium",
                        "the names RefinedC.Lithium can see: Lean core's, iris-lean's, Caesium's base and its own"),
            'typing': (imports(os.path.join(REPO, 'RefinedC', 'Typing.lean'), ('.Opacity', '.UpstreamOrder')), "RefinedC.Typing",
                       "the rest of Caesium's, RefinedC.Iris's and RefinedC.Typing's names")}
    for g, rows in groups.items():
        imports, ns, what = head[g]
        body = [imports, "",
                "/-! # Upstream's `typeclass_instances` opaque set (generated by `scripts/reports/opaque-set.py`; do not edit)", "",
                f"The `Typeclasses Opaque` definitions of upstream's `Print HintDb typeclass_instances` ({what}), each registered",
                "in the `typeclass_instances` database's opaque set (`base.lean`'s tables; the classes are opaque by rule). The map is",
                "`scripts/reports/opaque-set.map`; the script checks upstream's list against it (a re-pin flags drift) and rewrites this",
                "module with `--write`. -/", "", f"namespace {ns}", ""]
        for d, lean, src in rows:
            body.append(f"hint_opaque {lean} : typeclass_instances  -- {d} [{registry[d][0]}, {registry[d][1]}]" + (f" ({src})" if src else ""))
        if g == 'lithium' and none:
            body += ["", "/-! Upstream's opaque definitions without a counterpart on this tree (listed, not registered; the library", "in brackets):", ""]
            body += [f"{d} [{registry[d][0]}]" for d in none]
            body += ["-/"]
        body += ["", f"end {ns}", ""]
        text = '\n'.join(body)
        if write:
            with open(OUT[g], 'w') as f: f.write(text)
            print(f"opaque-set: wrote {OUT[g]} ({len(rows)} registrations)", file=sys.stderr)
        else:
            cur = open(OUT[g]).read() if os.path.exists(OUT[g]) else ''
            if cur != text: red(f"{OUT[g]} differs from the generated text (run with --write)", 1)
    print("opaque-set: ok", file=sys.stderr)

if __name__ == '__main__':
    main()
