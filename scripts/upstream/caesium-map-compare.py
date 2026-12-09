#!/usr/bin/env python3
"""The comparator of the map check (scripts/upstream/check-caesium-map.sh): the port term the map produced
(caesium-map-sexp's `fn` lines) against Coq's vm_compute normal form of the oracle's impl_<f> (the Eval results of a
Check.v), both in the S-expression grammar of frontend/CaesiumHarness/SExp.lean and scripts/upstream/caesium-map-sexp.v.

  gen ORACLE.v LEAN.sexp MODULE CHECK.v   writes CHECK.v: one `Eval vm_compute in (s_tagged "f" (impl_f locs...))` per
                                          impl_ of the oracle, each `global_<x>` parameter resolved by the harness's
                                          environment (LEAN.sexp's `env` lines); an unresolvable name fails (exit 1)
  compare ORACLE.v LEAN.sexp COQ.out      per impl_ of the oracle: EQUAL / DIFFERENT / MISSING (and EXTRA for a term on
                                          one side the oracle has no impl_ for), then one summary line; exit 0 iff every
                                          impl_ is EQUAL and nothing is extra
  --selftest                              the parser, the canonicalisation and the comparison on synthetic terms: an
                                          altered atom, a reordered Switch branch list, a missing or extra function and
                                          an unbalanced term are caught; reordered blocks and map entries compare equal

Canonicalisation: the children of a `(code ...)` node (a function's blocks: a gmap over labels) and of a `(map ...)`
node (a Switch's gmap over Z) are sorted — the only places where Coq's gmap and the port's enumerate in different
orders. Everything else is compared token for token. Any malformed input is an error, never a pass.
"""
import re
import sys

HEADER = re.compile(r'^\s*Definition impl_(\w+)\s*(?:\(([^)]*?)\s*:\s*loc\s*\))?\s*:\s*function\s*:=', re.M)
RESULT = re.compile(r'=\s*"((?:[^"]|"")*)"\s*:\s*string', re.S)


class Malformed(Exception):
    pass


def oracle_functions(text):
    """The impl_ definitions of a generated_code.v, in order: (name, [global_* parameter names])."""
    out = []
    for m in HEADER.finditer(text):
        params = m.group(2).split() if m.group(2) else []
        for p in params:
            if not p.startswith("global_"):
                raise Malformed("impl_%s: a parameter that is not a global_*: %s" % (m.group(1), p))
        out.append((m.group(1), params))
    if not out:
        raise Malformed("no `Definition impl_` in the oracle file")
    return out


def tokenize(s):
    return re.findall(r'\(|\)|[^\s()]+', s)


def parse(s):
    """One S-expression to a tree (lists and atoms); anything left over or unbalanced is malformed."""
    toks = tokenize(s)
    pos = 0

    def node():
        nonlocal pos
        if pos >= len(toks):
            raise Malformed("unbalanced: input ends inside a term")
        t = toks[pos]
        pos += 1
        if t == "(":
            items = []
            while pos < len(toks) and toks[pos] != ")":
                items.append(node())
            if pos >= len(toks):
                raise Malformed("unbalanced: missing `)`")
            pos += 1
            return items
        if t == ")":
            raise Malformed("unbalanced: unexpected `)`")
        return t

    tree = node()
    if pos != len(toks):
        raise Malformed("trailing tokens after the term: %r" % toks[pos:pos + 5])
    return tree


def ser(t):
    return "(" + " ".join(ser(c) for c in t) + ")" if isinstance(t, list) else t


def canon(t):
    if not isinstance(t, list):
        return t
    items = [canon(c) for c in t]
    if items and items[0] in ("code", "map"):
        return [items[0]] + sorted(items[1:], key=ser)
    return items


def read_lean(text):
    """caesium-map-sexp's output: the environment (first binding wins: the functions precede the globals) and the terms."""
    env, fns = {}, {}
    for line in text.splitlines():
        if not line.strip():
            continue
        parts = line.split("\t")
        if len(parts) != 3 or parts[0] not in ("env", "fn"):
            raise Malformed("a line that is neither `env` nor `fn`: %r" % line[:80])
        kind, name, body = parts
        if kind == "env":
            env.setdefault(name, body)
        else:
            if name in fns:
                raise Malformed("the function %s printed twice" % name)
            fns[name] = body
    return env, fns


def read_coq(text):
    """The Eval results of a Check.v: `= "fn <name> <term>"` ... `: string`, the doubled quotes undone."""
    fns = {}
    for m in RESULT.finditer(text):
        body = m.group(1).replace('""', '"')
        parts = body.split(" ", 2)
        if len(parts) != 3 or parts[0] != "fn":
            raise Malformed("an Eval result that is not a tagged function: %r" % body[:80])
        if parts[1] in fns:
            raise Malformed("the function %s evaluated twice" % parts[1])
        fns[parts[1]] = parts[2]
    return fns


def loc_coq(sexp):
    """`(loc <prov> <addr>)` as a Coq `loc` literal."""
    t = parse(sexp)
    if not (isinstance(t, list) and len(t) == 3 and t[0] == "loc"):
        raise Malformed("not a location: %s" % sexp)
    prov, addr = t[1], t[2]
    if prov == "null":
        p = "ProvNull"
    elif prov == "fnptr":
        p = "ProvFnPtr"
    elif isinstance(prov, list) and len(prov) == 2 and prov[0] == "alloc":
        p = "ProvAlloc None" if prov[1] == "none" else "ProvAlloc (Some (%s)%%Z)" % prov[1]
    else:
        raise Malformed("not a provenance: %s" % ser(prov))
    if not re.fullmatch(r'-?\d+', addr if isinstance(addr, str) else ""):
        raise Malformed("not an address: %s" % ser(addr))
    return "(%s, (%s)%%Z)" % (p, addr)


def gen(oracle_path, lean_path, module, check_path):
    fns = oracle_functions(open(oracle_path).read())
    env, _ = read_lean(open(lean_path).read())
    lines = ["(* generated by scripts/upstream/caesium-map-compare.py: every impl_ of the oracle at the harness's locations *)",
             "From mapcheck Require Import SExp.", "From %s Require Import generated_code." % module]
    for name, params in fns:
        args = []
        for p in params:
            x = p[len("global_"):]
            if x not in env:
                raise Malformed("impl_%s: the parameter %s names nothing in the harness's environment" % (name, p))
            args.append(loc_coq(env[x]))
        lines.append('Eval vm_compute in (s_tagged "%s" (impl_%s%s)).' % (name, name, "".join(" " + a for a in args)))
    with open(check_path, "w") as out:
        out.write("\n".join(lines) + "\n")
    print("== gen: %d impl_ of the oracle, Check.v written" % len(fns))


def first_difference(a, b):
    ta, tb = tokenize(a), tokenize(b)
    for i, (x, y) in enumerate(zip(ta, tb)):
        if x != y:
            return "token %d: %s | %s (context: %s)" % (i, x, y, " ".join(ta[max(0, i - 6):i + 4]))
    return "token %d: one side ends (%d vs %d tokens)" % (min(len(ta), len(tb)), len(ta), len(tb))


def compare_sets(oracle, lean_fns, coq_fns):
    """Per impl_ of the oracle a verdict line; the counts (equal, different, missing, extra)."""
    lines, counts = [], {"EQUAL": 0, "DIFFERENT": 0, "MISSING": 0, "EXTRA": 0}
    names = [n for n, _ in oracle]
    for name in names:
        if name not in lean_fns and name not in coq_fns:
            lines.append("MISSING   %s: on neither side" % name)
        elif name not in lean_fns:
            lines.append("MISSING   %s: not printed by the map (caesium-map-sexp)" % name)
        elif name not in coq_fns:
            lines.append("MISSING   %s: no Coq normal form (the Eval result is absent)" % name)
        else:
            try:
                a, b = ser(canon(parse(lean_fns[name]))), ser(canon(parse(coq_fns[name])))
            except Malformed as e:
                lines.append("DIFFERENT %s: a malformed term (%s)" % (name, e))
            else:
                if a == b:
                    lines.append("EQUAL     %s" % name)
                else:
                    lines.append("DIFFERENT %s: %s" % (name, first_difference(a, b)))
        counts[lines[-1].split()[0]] += 1
    for name in sorted(set(lean_fns) - set(names)):
        lines.append("EXTRA     %s: printed by the map, no impl_ in the oracle" % name)
        counts["EXTRA"] += 1
    for name in sorted(set(coq_fns) - set(names)):
        lines.append("EXTRA     %s: a Coq result, no impl_ in the oracle" % name)
        counts["EXTRA"] += 1
    return lines, counts


def compare(oracle_path, lean_path, coq_path):
    oracle = oracle_functions(open(oracle_path).read())
    _, lean_fns = read_lean(open(lean_path).read())
    coq_fns = read_coq(open(coq_path).read())
    lines, c = compare_sets(oracle, lean_fns, coq_fns)
    for l in lines:
        print(l)
    print("== compare: %d impl_, %d equal, %d different, %d missing, %d extra"
          % (len(oracle), c["EQUAL"], c["DIFFERENT"], c["MISSING"], c["EXTRA"]))
    return c["EQUAL"] == len(oracle) and c["DIFFERENT"] == 0 and c["MISSING"] == 0 and c["EXTRA"] == 0


def selftest():
    base = ("(fn (args (a x (ly 4 2))) (locals) (init #0) (code (block #0 (goto #1)) (block #1 (switch (it 2 t) (var x) "
            "(map (e 1 0) (e 2 1)) (bs stucks (goto #0)) stucks))))")
    oracle = [("f", []), ("g", [])]
    fails = []

    def check(label, lean_fns, coq_fns, expect):
        _, c = compare_sets(oracle, lean_fns, coq_fns)
        got = (c["EQUAL"], c["DIFFERENT"], c["MISSING"], c["EXTRA"])
        if got != expect:
            fails.append("%s: expected %s (equal, different, missing, extra), got %s" % (label, expect, got))

    two = {"f": base, "g": base}
    check("identical terms", two, dict(two), (2, 0, 0, 0))
    check("an altered atom", two, {"f": base.replace("(ly 4 2)", "(ly 4 3)"), "g": base}, (1, 1, 0, 0))
    check("blocks reordered", two,
          {"f": base.replace("(block #0 (goto #1)) (block #1", "(block #1").replace("stucks))))", "stucks)) (block #0 (goto #1))))"), "g": base},
          (2, 0, 0, 0))
    check("map entries reordered", two, {"f": base.replace("(e 1 0) (e 2 1)", "(e 2 1) (e 1 0)"), "g": base}, (2, 0, 0, 0))
    check("a Switch branch list reordered", two, {"f": base.replace("(bs stucks (goto #0))", "(bs (goto #0) stucks)"), "g": base}, (1, 1, 0, 0))
    check("a function missing on the map's side", {"f": base}, dict(two), (1, 0, 1, 0))
    check("a function missing on Coq's side", two, {"f": base}, (1, 0, 1, 0))
    check("an extra function", dict(two, h=base), dict(two), (2, 0, 0, 1))
    check("a longer term", two, {"f": base.replace("(locals)", "(locals (a y (ly 1 0)))"), "g": base}, (1, 1, 0, 0))
    check("an unbalanced term", {"f": base[:-1], "g": base}, dict(two), (1, 1, 0, 0))
    check("a second top-level term", {"f": base + " (extra)", "g": base}, dict(two), (1, 1, 0, 0))
    try:
        parsed = read_coq('     = "fn f (fn (init #0) (code))"\n     : string\n     = "fn g (fn (init ""q""))"\n     : string\n')
        if parsed != {"f": "(fn (init #0) (code))", "g": '(fn (init "q"))'}:
            fails.append("the Coq output was read wrongly: %r" % parsed)
    except Malformed as e:
        fails.append("the Coq output was rejected: %s" % e)
    try:
        oracle_functions("  Definition impl_f : function := {|\n  Definition impl_g (global_a global_b : loc): function := {|\n")
    except Malformed as e:
        fails.append("the oracle headers were rejected: %s" % e)
    else:
        got = oracle_functions("  Definition impl_f : function := {|\n  Definition impl_g (global_a global_b : loc): function := {|\n")
        if got != [("f", []), ("g", ["global_a", "global_b"])]:
            fails.append("the oracle headers were read wrongly: %r" % got)
    if loc_coq("(loc (alloc 3) 24)") != "(ProvAlloc (Some (3)%Z), (24)%Z)" or loc_coq("(loc fnptr 268435456)") != "(ProvFnPtr, (268435456)%Z)":
        fails.append("a location literal was rendered wrongly")
    for f in fails:
        print("SELFTEST FAIL: " + f)
    print("== selftest: %d checks, %d failed" % (15, len(fails)))
    return not fails


def main(argv):
    try:
        if argv[1:] == ["--selftest"]:
            return 0 if selftest() else 1
        if len(argv) == 6 and argv[1] == "gen":
            gen(*argv[2:])
            return 0
        if len(argv) == 5 and argv[1] == "compare":
            return 0 if compare(*argv[2:]) else 1
    except Malformed as e:
        print("MALFORMED: %s" % e)
        return 1
    except OSError as e:
        print("ERROR: %s" % e)
        return 1
    print(__doc__)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))
