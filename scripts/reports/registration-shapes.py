#!/usr/bin/env python3
"""The registration-shape audit:
the engine reads one registration sequence across explicit Lithium instances and externs per module as the declaration order of the
registrations, which is the registration order only when every registration is at its declaration. The host records
no order across the two kinds, so the discipline is checked here on the port's sources: every
`attribute [instance …, li_instance] n` must follow `n`'s declaration (the next command, or a constructor's inductive block) with no
other registration between — the late shape (an instance declared, an extern registered, the instance
registered after it) is what the engine cannot see and this audit rejects. `instance` declarations,
`@[li_hint_extern …]` and `@[li_hint_resolve …]` are at their declarations by construction; the two hint kinds (the
tactics extraction's boundary fix: a `Hint Resolve` registration carries its term) must sit on the declaration of
their kind — an extern on a `def` (a tactic), a resolve on a `theorem` (a term). A speedbump,
never a gate. This source-shape check reads the combined registration convention;
ordinary Lean registrations and separate policy opt-ins are not audited here.

Usage: scripts/reports/registration-shapes.py            the port's sources (exit 1 on a rejected shape)
       scripts/reports/registration-shapes.py --write-upstream-order   (the generated RefinedC/Typing/UpstreamOrder.lean)
       scripts/reports/registration-shapes.py --upstream-order-drift
           the committed RefinedC/Typing/UpstreamOrder.lean against the generated text, and the effective order within
           each upstream file: needs upstream's sources at deps/refinedc and nothing built (exit 2 without them).
           the split modules' effective order against upstream's: for each upstream file, consecutive named instance
           registrations must keep their order in the port's effective order (import linearisation, then line)
"""
import os, re, sys, glob, subprocess

REPO = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
PORT = ['RefinedC/Lithium', 'RefinedC/Typing', 'RefinedC/Iris']  # the layers audited: a layer's modules are the files of its directory
DECL = r'(?:private |protected |noncomputable |@\[[^\]]*\]\s*)*(?:def|theorem|abbrev|instance|structure|class inductive|class|inductive|opaque)\s+'

def explicit_instance_command(line):
    """Names in the conventional combined Lean/Lithium registration, if any."""
    m = re.match(r'^attribute \[([^\]]*)\]\s+(.*)$', line)
    if not m: return None
    attrs = [a.strip() for a in m.group(1).split(',')]
    if not any(re.fullmatch(r'(?:local |scoped )?li_instance', a) for a in attrs): return None
    if not any(re.match(r'(?:local |scoped )?instance\b', a) for a in attrs): return None
    return m.group(2).split()

def audit_source(lines, where=''):
    """The rejected combined instance/rule registration shapes, as messages."""
    bad = []
    for i, l in enumerate(lines):
        names = explicit_instance_command(l)
        if names is None: continue
        for name in names:
            short = name.split('.')[-1]
            parent = name.split('.')[-2] if '.' in name else None
            decl_at = None
            # the declaration: scan the preceding commands in a bounded window
            for k in range(i - 1, max(-1, i - 60), -1):
                lk = lines[k]
                if re.match(r'^' + DECL + re.escape(short) + r'\b', lk) or re.match(r'^' + DECL + re.escape(name) + r'\b', lk):
                    decl_at = k; break
                if parent and (re.match(r'^\s*\|\s*' + re.escape(short) + r'\b', lk) or re.match(r'^\s+' + re.escape(short) + r'\s*[(:]', lk)):
                    # a constructor (`| c …`) or a structure's field (`  f : …`): its block must be the parent's, above
                    for k2 in range(k - 1, max(-1, k - 80), -1):
                        if re.match(r'^' + DECL + re.escape(parent) + r'\b', lines[k2]): decl_at = k2; break
                    break
            if decl_at is None:
                bad.append(f'{where}:{i+1}: `{name}` registered without its declaration in the 60 lines above (a late registration, or a shape the audit does not read)')
                continue
            between = lines[decl_at + 1:i]
            # the sequence the engine reads is by declaration line across the kinds, each kind in its own
            # registration order: what breaks the reading is a registration of the *other* kind between this
            # instance's declaration and its registration — an extern declared between (the late shape); a
            # theorem, a docstring or another instance's registration between leaves every relative order as the
            # host records it
            externs_between = [b for b in between if re.match(r'^@\[li_hint_(?:extern|resolve)', b)]
            if externs_between:
                bad.append(f'{where}:{i+1}: `{name}` registered {i - decl_at} lines after its declaration with a hint registered between: a late registration across kinds (the engine cannot order it)')
    return bad

def audit_hint_kinds(lines, where=''):
    """Each hint registration on the declaration of its kind: `@[li_hint_extern …]` on a `def` (its tactic),
    `@[li_hint_resolve …]` on a `theorem` (its term); the declaration is the next line."""
    bad = []; n = 0
    for i, l in enumerate(lines):
        m = re.match(r'^@\[li_hint_(extern|resolve)\b', l)
        if not m: continue
        kind = m.group(1); nxt = lines[i + 1] if i + 1 < len(lines) else ''
        if kind == 'resolve': n += 1
        want = 'theorem' if kind == 'resolve' else 'def'
        if not re.match(r'^(?:private |protected )?' + want + r'\s', nxt):
            bad.append(f'{where}:{i+1}: a `li_hint_{kind}` registration on `{nxt.split(" ")[0] or "(nothing)"}`, not a `{want}` ({"a term" if kind == "resolve" else "a tactic"})')
    return bad, n

def audit_port():
    bad = []; n = 0; nres = 0
    for d in PORT:
        for f in sorted(glob.glob(os.path.join(REPO, d, '*.lean'))):
            lines = open(f).read().split('\n')
            n += sum(1 for l in lines if explicit_instance_command(l) is not None)
            bad += audit_source(lines, os.path.relpath(f, REPO))
            b, k = audit_hint_kinds(lines, os.path.relpath(f, REPO)); bad += b; nres += k
    return bad, n, nres

# ---- the upstream order of the split modules ------------------------------------------------------------------------
def upstream_registrations(vfile):
    """The named instance registrations of an upstream file in order: `Global Instance n`, `Instance n`, `Existing Instance
    n`, `Global Existing Instance n | p`, `(Global) Program Instance n` (24 registrations
    under theories/typing); the `_inst` definitions are registered by their `Existing Instance`. Comment
    blocks are skipped (`typing/array.v:532–538`'s commented-out `simplify_array_ptr_hyp_learn_loc_inst` registers
    nothing)."""
    return upstream_registrations_of_text(open(vfile, errors='replace').read())

def upstream_stripped_lines(text):
    """The file's lines with the comment blocks blanked (the line count kept)."""
    depth, i, stripped = 0, 0, []
    while i < len(text):
        if text.startswith('(*', i): depth += 1; i += 2; continue
        if text.startswith('*)', i) and depth > 0: depth -= 1; i += 2; continue
        if depth == 0: stripped.append(text[i])
        elif text[i] == '\n': stripped.append('\n')  # the line count kept
        i += 1
    return ''.join(stripped).split('\n')

def upstream_registrations_with_lines(text, exported=None):
    """The named instance registrations of an upstream file in order, each with its 1-based line; `exported`, when a
    set, collects the names declared `#[export]` (registered into the hint database when the consumer's `Import`
    activates the module — `open_autohint`, `hints.ml:1213–1222`: the non-superglobal hints added at `Import`,
    filtered by `statustable`, with `hints.ml`'s insertion counter `hintdb_max_id`, the first activation standing by
    the `uid` check — so after every `Global` registration of every file; a measurement
    found `aligned_to_dec` more recent than `heap_state_loc_in_bounds_dec` of the later file)."""
    out = []
    for k, l in enumerate(upstream_stripped_lines(text)):
        m = re.match(r'^\s*((?:Global |Local |#\[[^\]]*\]\s*)*)(?:Program )?(?:Existing )?Instance\s+([A-Za-z_][A-Za-z0-9_\']*)', l)
        if m:
            out.append((m.group(2), k + 1))
            if exported is not None and '#[export]' in m.group(1): exported.add(m.group(2))
    return out

def upstream_registrations_of_text(text):
    """`upstream_registrations` on a file's text (the self-tests' entry)."""
    return [n for n, _ in upstream_registrations_with_lines(text)]

def upstream_extern_lines(text):
    """The 1-based lines of an upstream file's `Hint Extern`/`Hint Resolve`/`Hint Immediate` registrations (the first line
    of each; a `Global`/`#[export]` prefix allowed)."""
    out = set()
    for k, l in enumerate(upstream_stripped_lines(text)):
        if re.match(r'^\s*(?:Global |Local |#\[[^\]]*\]\s*)*Hint (?:Extern|Resolve|Immediate)\b', l): out.add(k + 1)
    return out

def port_registrations_of_lines(lines):
    """The registration names of one port module's lines, each with the 1-based line of its registration: an
    `attribute [instance …]` command's names (its indented continuation lines included — `base.lean`'s `TCOneIsSome3`
    registration names its third constructor on a second line) and the `instance` declarations'."""
    out = []
    in_comment = False
    for i, l in enumerate(lines):
        # a `/- … -/` block (docstrings included) holds no registration: its prose lines beginning `instance …` are
        # skipped (five such lines had once been read as registrations)
        if in_comment:
            if '-/' in l: in_comment = False
            continue
        if l.lstrip().startswith('/-') and '-/' not in l:
            in_comment = True
            continue
        m = re.match(r'^attribute \[instance[^\]]*\]\s+(.*)$', l)
        if m:
            names = m.group(1).split()
            for k in range(i + 1, len(lines)):
                if re.match(r'^\s+[A-Za-z_][A-Za-z0-9_.\']*(\s+[A-Za-z_][A-Za-z0-9_.\']*)*\s*$', lines[k]): names += lines[k].split()
                else: break
            for name in names: out.append((name.split('.')[-1], i + 1, name))
            continue
        m = re.match(r'^(?:@\[[^\]]*\]\s*)?instance\s+(?:\([^)]*\)\s*)*([A-Za-z_][A-Za-z0-9_\'.]*)', l)
        if m: out.append((m.group(1).split('.')[-1], i + 1, m.group(1)))
    return [(n, i) for n, i, _ in out] if False else out

PORT_ROOTS = ('RefinedC.Typing', 'RefinedC.Lithium', 'RefinedC.Iris', 'RefinedC.Caesium')  # the port's layers

# the declaration namespace of each layer: the layers kept the namespaces they had as packages
NAMESPACE = {'RefinedC.Typing': 'RefinedC.Typing', 'RefinedC.Lithium': 'RefinedC.Lithium', 'RefinedC.Iris': 'RefinedC.Iris', 'RefinedC.Caesium': 'RefinedC.Caesium'}

def layer_of(mod):
    """The layer of a module of the library (`RefinedC.<Layer>`), or the module's first component."""
    parts = mod.split('.')
    return '.'.join(parts[:2]) if parts[0] == 'RefinedC' and len(parts) > 1 else parts[0]

def port_import_order(roots):
    """The modules in Lean's import linearisation (each module's imports first, in order, depth-first), restricted to
    the port's sources."""
    order, seen = [], set()
    def path_of(mod):
        return os.path.join(REPO, *mod.split('.')) + '.lean'
    def visit(mod):
        if mod in seen: return
        seen.add(mod)
        p = path_of(mod)
        if not os.path.isfile(p): return
        for l in open(p):
            m = re.match(r'^import\s+([A-Za-z0-9_.]+)', l)
            if m and layer_of(m.group(1)) in PORT_ROOTS:
                visit(m.group(1))
        order.append(mod)
    for r in roots: visit(r)
    return order

def port_registrations(order):
    """The port's effective registration positions by name: (module index, line)."""
    pos = {}
    for idx, mod in enumerate(order):
        p = os.path.join(REPO, *mod.split('.')) + '.lean'
        if not os.path.isfile(p): continue
        for name, line, written in port_registrations_of_lines(open(p).read().split('\n')):
            pos.setdefault(name, (idx, line, mod, written))
    return pos


# ---- the upstream positions (`RefinedC/Lithium/base.lean`'s `upstream_registration`) ----
# The module standing for each upstream file under theories/typing in the port's import order: a split file's forwarder
# `RefinedC.Typing.typing.<file>`, else the file's one module (the root's import list, typing.v's order); `automation/*.v`
# through their own modules (the automation forwarder imports them in automation.v's export order). A file without a
# module registers nothing here (`automation/normalize.v`, `automation/enable_debug.v`).
STANDING = {  # typing/<stem> → the module standing for the file (documentary)
    'programs': 'RefinedC.Typing.typing.programs', 'type': 'RefinedC.Typing.typing.type',
    'boolean': 'RefinedC.Typing.typing.boolean', 'int': 'RefinedC.Typing.typing.int', 'intptr': 'RefinedC.Typing.IntPtr',
    'function': 'RefinedC.Typing.typing.function', 'bytes': 'RefinedC.Typing.typing.bytes', 'own': 'RefinedC.Typing.typing.own',
    'struct': 'RefinedC.Typing.typing.struct', 'optional': 'RefinedC.Typing.typing.optional',
    'singleton': 'RefinedC.Typing.Singleton', 'fixpoint': 'RefinedC.Typing.Fixpoint',
    'automation/solvers': 'RefinedC.Typing.AutomationSolvers', 'automation/simplification': 'RefinedC.Typing.AutomationSimplification',
    'automation/proof_state': 'RefinedC.Typing.AutomationProofState', 'automation/loc_eq': 'RefinedC.Typing.AutomationLocEq',
    'automation': 'RefinedC.Typing.Automation', 'padded': 'RefinedC.Typing.Padded', 'exist': 'RefinedC.Typing.Exist',
    'immovable': 'RefinedC.Typing.Immovable', 'constrained': 'RefinedC.Typing.Constrained', 'union': 'RefinedC.Typing.Union',
    'array': 'RefinedC.Typing.typing.array', 'wand': 'RefinedC.Typing.Wand', 'globals': 'RefinedC.Typing.Globals',
    'tyfold': 'RefinedC.Typing.Tyfold', 'atomic_bool': 'RefinedC.Typing.AtomicBool', 'locked': 'RefinedC.Typing.Locked',
    'tagged_ptr': 'RefinedC.Typing.TaggedPtr', 'bitfield': 'RefinedC.Typing.Bitfield', 'adequacy': 'RefinedC.Typing.typing.adequacy',
    'malloc': 'RefinedC.Typing.Malloc', 'base': 'RefinedC.Typing.Base', 'annotations': 'RefinedC.Typing.Annotations',
}
UPSTREAM_ORDER_MODULE = os.path.join(REPO, 'RefinedC', 'Typing', 'UpstreamOrder.lean')

UPSTREAM_THEORIES = os.path.join(REPO, 'deps/refinedc/theories')

def upstream_file(stem):
    """The upstream file of a stem `lithium/<f>`, `caesium/<f>`, `caesium/config/<f>`, `typing/<f>`, `typing/automation/<f>`."""
    return os.path.join(UPSTREAM_THEORIES, stem + '.v')

def upstream_load_order():
    """Coq's load order of RefinedC's files for the hint-db print's consumer (`From refinedc.typing Require Import
    typing adequacy malloc annotations`): the DFS post-order over every `From lithium`/`From caesium`/`From
    caesium.config`/`From refinedc.typing[.automation] Require` statement, each file once — the order in which the
    upstream's registration counter advances across files (neither
    typing.v's flat list nor the port's linearisation; Lithium's `simpl_instances … all` load after `typing/fixpoint.v`,
    Caesium's `builtins_specs`/`bitfield` after `tagged_ptr.v`; 70 files). Stems `lithium/<f>`, `caesium/<f>`,
    `caesium/config/<f>`, `typing/<f>`, `typing/automation/<f>`."""
    def requires(stem):
        v = upstream_file(stem)
        if not os.path.isfile(v): raise SystemExit(f'FAIL: upstream_load_order: no file {v}')
        text = '\n'.join(upstream_stripped_lines(open(v, errors='replace').read()))
        out = []
        for m in re.finditer(r'From (lithium|caesium|caesium\.config|refinedc\.typing|refinedc\.typing\.automation) Require(?: Export| Import)?\s+([^.]*?)\.', text, re.S):
            sub = {'lithium': 'lithium/', 'caesium': 'caesium/', 'caesium.config': 'caesium/config/',
                   'refinedc.typing': 'typing/', 'refinedc.typing.automation': 'typing/automation/'}[m.group(1)]
            out += [sub + n for n in m.group(2).split()]
        return out
    order, seen = [], set()
    def visit(stem):
        if stem in seen: return
        seen.add(stem)
        for d in requires(stem): visit(d)
        order.append(stem)
    for stem in ['typing/typing', 'typing/adequacy', 'typing/malloc', 'typing/annotations']: visit(stem)
    return order

def module_path(mod):
    return os.path.join(REPO, *mod.split('.')) + '.lean'

def port_externs(order):
    """The port's extern/resolve registrations with the upstream line each cites: for every `@[li_hint_extern …]` /
    `@[li_hint_resolve …]` attribute, the declaration it decorates (the `def`/`theorem` on the following lines) and,
    among the citations `<file>.v:<line>` of the docstring block just above the attribute, the first whose upstream line is
    a `Hint Extern`/`Hint Resolve` registration of an upstream file (under the package's upstream directory; see `extern_file`);
    (module, decl, upstream stem, upstream line),
    or a loud failure naming the extern without one."""
    out, failures = [], []
    cache = {}
    DIRS = {'RefinedC.Typing': ('typing/', 'typing/automation/'), 'RefinedC.Lithium': ('lithium/',),
            'RefinedC.Iris': ('caesium/', 'caesium/config/'), 'RefinedC.Caesium': ('caesium/', 'caesium/config/')}
    def extern_file(pkg, prefix, stem):
        """The cited upstream file: by the citation's directory when it names one (`lithium/proof_state.v:202`), else
        under the port package's upstream directories — `typing/<stem>.v` then `typing/automation/<stem>.v` for a
        typing module (a docstring cites `loc_eq.v:69` bare), `lithium/<stem>.v` for a Lithium module, the caesium
        directories for the Iris instance and the semantics (every zone's externs positioned)."""
        for d in ((prefix,) if prefix else DIRS[pkg]):
            v = upstream_file(d + stem)
            if os.path.isfile(v): return d + stem, v
        return stem, None
    def extern_lines(pkg, prefix, stem):
        key = (pkg, prefix, stem)
        if key not in cache:
            cand, v = extern_file(pkg, prefix, stem)
            cache[key] = (cand, upstream_extern_lines(open(v, errors='replace').read()) if v else set())
        return cache[key]
    for mod in order:
        pkg = layer_of(mod)
        if pkg not in PORT_ROOTS: continue
        pth = module_path(mod)
        if not os.path.isfile(pth): continue
        lines = open(pth).read().split('\n')
        for i, l in enumerate(lines):
            if not re.match(r'^@\[li_hint_(extern|resolve)\b', l): continue
            decl = None
            for k in range(i + 1, min(i + 4, len(lines))):
                m = re.match(r"^(?:private |protected |@\[[^\]]*\]\s*)*(?:def|theorem|instance)\s+([A-Za-z_][A-Za-z0-9_'.]*)", lines[k])
                if m: decl = m.group(1); break
            j = i - 1
            while j >= 0 and re.match(r'^@\[', lines[j]): j -= 1
            block = []
            if j >= 0 and lines[j].rstrip().endswith('-/'):
                while j >= 0:
                    block.insert(0, lines[j])
                    if lines[j].lstrip().startswith('/--'): break
                    j -= 1
            cites = re.findall(r'(typing/|lithium/|caesium/)?((?:automation/)?[a-z_]+)\.v:(\d+)', '\n'.join(block))
            found = None
            for prefix, stem, line in cites:
                cand, ls = extern_lines(pkg, prefix, stem)
                if int(line) in ls: found = (cand, int(line)); break
            if decl is not None and found is None and re.search(r'\b(Coq|stdpp|Iris|iris)\s+`[^`]*\.v(:\d+(–\d+)?)?`', '\n'.join(block)):
                # a dependency's hint (Coq's standard library, stdpp, Iris's proof mode — the `core` hints and stdpp's
                # `TCFastDone` extern), cited as such: registered before every file of upstream's, no upstream position
                # (the engine's region 0 is the dependencies' own modules; this counterpart of the port's is region 2)
                continue
            if decl is None or found is None:
                failures.append(f'{mod}:{i + 1}: `{decl}` cites no `Hint Extern`/`Hint Resolve` line of an upstream file in its docstring ({cites})')
            else:
                out.append((mod, decl, found[0], found[1]))
    return out, failures

def upstream_dirs_registrations():
    """Every upstream file of the load order with its instance registrations (name, line): the typing files through
    STANDING (their standing module), the lithium and caesium files one by one (the registration's own port module
    stands as the table's third field)."""
    out = []
    for stem in upstream_load_order():
        v = upstream_file(stem)
        if not os.path.isfile(v): continue
        out.append((stem, upstream_registrations_with_lines(open(v, errors='replace').read())))
    return out

def upstream_exported():
    """Upstream's `#[export] Instance`s (three in caesium: `byte_eq_dec`, `aligned_to_dec`, `mbyte_dec_eq`), each
    positioned after every file's `Global` registrations: the table's file field is the file count plus the file's
    load index. The activation that registers them is the consumer's `Import`'s walk of the `Require Export` chain
    (`open_autohint`, `hints.ml:1213–1222`), not the load order: in that walk
    `byte`, `loc` and `val` are 4, 7 and 9 against 9, 12 and 14 in the load order, and five loaded files are never
    activated for the print's consumer — `lithium/hooks`, `caesium/config/selected_config`, `typing/type_options`,
    `typing/axioms`, `caesium/builtins_specs` — so `typing/type_options.v`'s `#[export] Typeclasses Transparent ty_own
    ty_own_val` never takes effect there (the print's "all except" list has `ty_own ty_own_val`, and the port's map
    has both opaque: `scripts/reports/opaque-set.map`). The load index is right for the three today because they keep
    their relative order in both walks; a fourth export, or a change to the export chain, re-derives this."""
    out = set()
    for stem in upstream_load_order():
        v = upstream_file(stem)
        if os.path.isfile(v): upstream_registrations_with_lines(open(v, errors='replace').read(), out)
    return out

def upstream_order_table():
    """The table's lines: for each upstream file under theories/typing (Coq's load order, `upstream_load_order`), its
    registrations present in the port — the instances by name, the externs by the cited line — each
    `upstream_registration <the file's load index> <upstream line> <standing module> <port full name>`, in upstream's
    order: the file index and the line are the global upstream sequence the engine keys a positioned hint by
    (independent of the environment's linearisation); (lines, failures)."""
    roots = list(PORT_ROOTS)
    order = port_import_order(roots)
    pos = port_registrations(order)
    externs, failures = port_externs(order)
    by_stem = {}
    for mod, decl, stem, line in externs:
        ns = NAMESPACE[layer_of(mod)]
        full = decl if decl.startswith(ns + '.') else ns + '.' + decl
        by_stem.setdefault(stem, []).append((line, full))
    lines = []
    load = upstream_load_order()
    for stem, standing in STANDING.items():
        if 'typing/' + stem not in load:
            failures.append(f'STANDING: typing/{stem}.v is not in upstream\'s load order'); continue
        if not os.path.isfile(module_path(standing)):
            failures.append(f'STANDING: no module {standing} for typing/{stem}.v'); continue
    exported = upstream_exported()
    for stem, regs in upstream_dirs_registrations():
        standing = STANDING.get(stem[len('typing/'):]) if stem.startswith('typing/') else None
        entries = []
        for name, line in regs:
            if name in pos:
                ns, written = NAMESPACE[layer_of(pos[name][2])], pos[name][3]
                entries.append((line, written if written.startswith(ns + '.') else f'{ns}.{written}', standing or pos[name][2], name in exported))
        entries += [(line, full, standing or full.rsplit('.', 1)[0], False) for line, full in by_stem.get(stem, [])]
        entries.sort()
        for line, full, mod, late in entries:
            lines.append(f'upstream_registration {load.index(stem) + (len(load) if late else 0)} {line} {mod} {full}')
    lines.sort(key=lambda l: (int(l.split()[1]), int(l.split()[2])))
    return lines, failures

def upstream_order_module_text(lines):
    imports = []
    for l in open(os.path.join(REPO, 'RefinedC', 'Typing.lean')):
        m = re.match(r'^import\s+(\S+)', l)
        if m and m.group(1) not in ('RefinedC.Typing.UpstreamOrder', 'RefinedC.Typing.Opacity'): imports.append(m.group(1))  # the two generated modules import neither
    head = [f'import {m}' for m in imports] + ['',
        "/-! GENERATED by `scripts/reports/registration-shapes.py --write-upstream-order`:",
        "the upstream positions of the port's registrations — for each file of RefinedC's theories (lithium, caesium, typing)",
        "in Coq's load order (the DFS post-order of the `Require`s for the hint-db print's consumer; 70 files), its instance",
        'registrations matched by name and its hint externs by the upstream line their docstrings cite, each',
        "`upstream_registration <the file's load index> <upstream line> <the module standing for the file, or the registration's own>",
        "<the port's registered name>` (`RefinedC/Lithium/base.lean`: the table the engine's key reads — the file index and",
        "the line are upstream's registration sequence across files, so the port's registration order is upstream's by",
        "construction, within a file and across files and zones;",
        "an `#[export] Instance`, registered when the consumer imports the module, after every `Global` registration",
        "of every file, carries the file count plus its file's index).",
        "Never edited by hand: `--upstream-order-drift` checks it against the text generated from upstream's sources",
        "(drift is red). -/", '']
    return '\n'.join(head + lines) + '\n'

def upstream_order_effective_audit(lines):
    """The effective order within a file: each positioned registration at (the file's load index, the upstream line);
    consecutive upstream pairs both positioned must be in order — 0 inversions by construction, checked anyway."""
    eff = {}
    for l in lines:
        _, file, line, _, full = l.split()
        eff[full.split('.')[-1]] = (int(file), int(line))
    inversions, checked = [], 0
    exported = upstream_exported()
    for stem, regs in upstream_dirs_registrations():
        present = [(n, eff[n]) for n, _ in regs if n in eff and n not in exported]
        for (a, pa), (b, pb) in zip(present, present[1:]):
            checked += 1
            if pa > pb: inversions.append(f'{stem}.v: `{a}` before `{b}` in upstream, after it effectively')
    return inversions, checked





UPSTREAM_PIN = '2e89846baeaa7f65cbe17e3ae7297a8ed5b4feca'  # the RefinedC revision this port follows (docs/UPSTREAM-REPORTS.md)

def require_upstream_sources():
    if not os.path.isdir(os.path.join(UPSTREAM_THEORIES, 'typing')):
        print(f'FAIL: no upstream sources at {os.path.relpath(UPSTREAM_THEORIES, REPO)} (docs/UPSTREAM-REPORTS.md, Upstream inputs)')
        sys.exit(2)
    # a table generated from another revision would order this port's rules by someone else's files
    checkout = os.path.dirname(UPSTREAM_THEORIES)
    r = subprocess.run(['git', '-C', checkout, 'rev-parse', 'HEAD'], capture_output=True, text=True)
    if r.returncode != 0 or r.stdout.strip() != UPSTREAM_PIN:
        print(f'FAIL: {os.path.relpath(checkout, REPO)} is at {r.stdout.strip() or "no revision"}, not the pinned {UPSTREAM_PIN}')
        sys.exit(2)
    dirty = subprocess.run(['git', '-C', checkout, 'status', '--porcelain', '--', 'theories'], capture_output=True, text=True)
    if dirty.returncode != 0 or dirty.stdout.strip():
        print(f'FAIL: {os.path.relpath(UPSTREAM_THEORIES, REPO)} differs from the pinned revision')
        sys.exit(2)

if __name__ == '__main__':
    if '--upstream-order-drift' in sys.argv:
        require_upstream_sources()
        lines, failures = upstream_order_table()
        for f in failures: print(f'FAIL: {f}')
        drift = not os.path.isfile(UPSTREAM_ORDER_MODULE) or open(UPSTREAM_ORDER_MODULE).read() != upstream_order_module_text(lines)
        if drift: print(f'FAIL: {os.path.relpath(UPSTREAM_ORDER_MODULE, REPO)} differs from the generated text (run with --write-upstream-order)')
        einv, echecked = upstream_order_effective_audit(lines)
        for l in einv: print('  ' + l)
        print(f'upstream order table: {len(lines)} registrations positioned over {len(upstream_load_order())} files; '
              f'{"differs from" if drift else "equals"} the generated text; effective order within a file {echecked} consecutive pairs checked, '
              f'{len(einv)} inversions')
        sys.exit(1 if (drift or einv or failures) else 0)
    if '--write-upstream-order' in sys.argv:
        require_upstream_sources()
        lines, failures = upstream_order_table()
        for f in failures: print(f'FAIL: {f}')
        if failures: sys.exit(1)
        open(UPSTREAM_ORDER_MODULE, 'w').write(upstream_order_module_text(lines))
        print(f'upstream order: {len(lines)} registrations positioned, written to {os.path.relpath(UPSTREAM_ORDER_MODULE, REPO)}')
        sys.exit(0)
    bad, n, nres = audit_port()
    for l in bad: print('  REJECTED: ' + l)
    print(f'registration shapes: {n} combined instance/Lithium commands and {nres} `li_hint_resolve` registrations in the port; {len(bad)} rejected')
    sys.exit(1 if bad else 0)
