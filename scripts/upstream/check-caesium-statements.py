#!/usr/bin/env python3
"""check-caesium-statements.py — the port's statements compared with upstream's (a speedbump).

For every row of the ledger RefinedC/Caesium/CORRESPONDENCE.md with a Lean counterpart (the census's items, scripts/upstream/census-caesium.py),
the upstream item's statement is printed by the switch's coqc (`Check @item.` in a scratch module importing RefinedC's
compiled theories under deps/refinedc/_build/default/theories, as the map check does; notations, records and implicit
arguments off, coercions on, so that the term is applicative) and the Lean counterpart's type by `#check @name` (from
RefinedC/Caesium/ through `lake env lean --json`, notations, field notation, coercions and structure instances off). Both texts
are parsed into one tree grammar (binders, applications, matches with their arms' patterns, conditionals, lets), bound
variables are replaced by their binding depth, and upstream's tree is carried into the port's vocabulary by the
counterpart dictionary's renamings (RefinedC/Caesium/COUNTERPART-DICTIONARY.md: the table RENAME below, one entry per dictionary row, and
the structural rows STRUCT — `S n ↦ n + 1`, `zip ↦ zip_with pair`, `Inj (=) (=) f ↦ Function.Injective f`, the boolean
`if`, the module encoding — plus the printers' own artefacts: Lean's matcher applications read as `match`, numerals,
constructor and field names qualified by their parent, `Nat.succ n` in a Lean pattern as `n + 1`).
A `match` is compared arm by arm, patterns included. Upstream's patterns are in coqc's text (`| EqOp rit => …`); Lean
prints a matcher without them (`eval_bin_op.match_1 motive op (fun rit => …) …`), so every matcher named in the Lean
output is printed a second time (`#check @eval_bin_op.match_1`): its type carries each alternative's variables and
pattern (`(rit : int_type) → motive (EqOp rit)`; `Unit → motive AddOp` for a pattern without variables), and the
alternative's lambdas bind those variables in that order. An arm compares by its patterns (constructors as constants,
variables and wildcards by position) and its body (references to the pattern's variables by position): a swapped pair
of patterns with the bodies kept in place is `different` (self-test (d)).
What `equal` compares: a lemma's or a constructor's statement in full (the whole proposition); for every other kind
(definitions, fixpoints, instances, fields, inductives, records, classes, notation-abbrevs) the coqc-printed signature
only — `Check @item` prints the type — so a definition's body (`heap_at`, `val_to_Z`, `mem_cast`, `heap_loc_eq`,
`cast_to_bool`, …) is not compared here and remains on the human audit.
The verdict per row is
  equal           the two trees coincide;
  different       they do not (the two forms are printed; a `different` on an `identical` row is a finding, never a fix;
                  a Lean-forced row may differ by its recorded reason);
  not comparable  no statement exists on one side: a recorded split (the Iris and Lithium sides), a canonical
                  structure, the configuration module's module-type items (D-9).
The comparison is syntactic: it does not decide equivalence (an `equal` says the two statements are the same term up to
the dictionary; a `different` says they are not, and why is for a reader). Coarser than the terms, by design, so that
the printers' differences do not count: binder names (bound variables by depth), implicit and instance arguments (hidden
by both printers), the port's type abbreviations (addr, alloc_id, loc, val, field_list, var_name, label, heap, allocs:
unfolded on both sides, as Coq's printer sometimes does), η-redexes (`fun x y => R x y` is `R`), a `let` by its
substitution (zeta, on both sides: upstream's `let`s in a constructor's type are inlined in the port, D-8), list and
option `<$>` under one name, `EqDecision`/`DecidableEq` without their type (the item's name pins it), a positive literal
as its number, a `Notation x := y` by its expansion `y`. Not normalised: a two-discriminant `match` upstream prints as
nested matches, or one Lean's elaborator gives an extra discriminant — such a row is `different`, its reason in the
ledger (`DerefS`). Fail-closed: a row the Coq side cannot print (coqc stops at the first failing `Check`), a row the Lean
side cannot elaborate, or a matcher whose second print the grammar cannot read is an ERROR and the check is red.
THE RECORD: scripts/upstream/caesium-statements.tsv holds every row's verdict (`--record` writes it; the first run's counts are
the record); without `--record` the check is red when a row's verdict differs from the record (drift:
a re-pin, an edited statement) or when the record is missing. Scratch under .tmp/stmts/, ephemeral.
Usage: scripts/upstream/check-caesium-statements.py [--record] [--show NAME ...] [--verbose] [--selftest]
  --record        write scripts/upstream/caesium-statements.tsv from this run instead of comparing with it
  --show NAME     print the raw and normalised forms of the rows whose name contains NAME
  --verbose       print the normalised forms of every `different` row (default: the first 300 characters of each)
  --selftest      demonstrate the fail-closed paths (a row the Lean side cannot find, a row coqc cannot find, a
                  statement the grammar cannot read, a swapped pair of match patterns) and stop; exit 0 iff all four
                  fail as required (an uncompiled upstream is reported as such — (b) and (d) not run — and is red)
Exit 0 iff no ERROR and no drift from the record (a `different` recorded as such is not red).
"""
import importlib.util, json, os, re, shutil, subprocess, sys, time

REPO = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
SCRIPTS = os.path.join(REPO, "scripts", "upstream")
CENSUS_PATH = os.path.join(SCRIPTS, "census-caesium.py")
RECORD = os.path.join(SCRIPTS, "caesium-statements.tsv")
SCRATCH = os.path.join(REPO, ".tmp", "stmts")

sys.dont_write_bytecode = True   # the census is imported from the scripts directory; no __pycache__ beside it
spec = importlib.util.spec_from_file_location("census_caesium", CENSUS_PATH)
census = importlib.util.module_from_spec(spec)
spec.loader.exec_module(census)

CAP = ["capped"] if shutil.which("capped") else []
TIMEOUT = 600

# ---------------------------------------------------------------------------------------------------------------------
# The dictionary's renamings (RefinedC/Caesium/COUNTERPART-DICTIONARY.md; Coq name ↦ Lean name, as the printers spell them with
# notations off). One entry per row; the row is named in the comment.
RENAME = {
    # Syntactic rows
    "Z": "Int", "nat": "Nat", "bool": "Bool", "string": "String", "option": "Option", "list": "List",  # types
    "Z.of_nat": "Nat.cast",                      # the nat → Z coercion
    "bool_decide": "decide", "Decision": "Decidable", "EqDecision": "DecidableEq",
    "Z.divide": "Dvd.dvd",                       # (a | b)
    "Build_": None,                              # Build_R ↦ R.mk (structural, below)
    "Some": "some", "None": "none",              # option's constructors
    "fmap": "List.map",                          # f <$> l (lists); options: the same name (noted in the header)
    "length": "List.length", "repeat": "List.replicate",
    "Z.div": "Z.div", "Z.modulo": "Z.modulo", "Z.quot": "Z.quot", "Z.rem": "Z.rem",   # the operator table
    "Empty_set": "Empty", "inhabitant": "default", "unit": "Unit", "tt": "Unit.unit",
    "positive": "Pos", "xH": "Pos.xH", "xO": "Pos.xO", "xI": "Pos.xI", "Pos.of_succ_nat": "Pos.ofNat",
    "Pos.to_nat": "Pos.toNat", "Zpos": "Z.pos",
    # The primitive-operator table (Z operations on Int): the counterparts keep Coq's names (Z.pow, Z.testbit, Z.land, …);
    # core's operations are spelled by their class methods with notations off
    "Z.add": "HAdd.hAdd", "Z.sub": "HSub.hSub", "Z.mul": "HMul.hMul", "Z.opp": "Neg.neg",
    "Z.le": "LE.le", "Z.lt": "LT.lt", "Z.ge": "GE.ge", "Z.gt": "GT.gt", "Z.max": "Max.max", "Z.min": "Min.min",
    "Z.to_nat": "Z.to_nat", "Z.succ": "Z.succ", "Z.pred": "Z.pred",   # named counterparts, the names kept
    "Z.abs": "Int.natAbs", "Z.lnot": "Z.lnot",
    "Nat.add": "HAdd.hAdd", "plus": "HAdd.hAdd", "Nat.sub": "HSub.hSub", "minus": "HSub.hSub",
    "Nat.mul": "HMul.hMul", "mult": "HMul.hMul", "Nat.le": "LE.le", "le": "LE.le", "Nat.lt": "LT.lt", "lt": "LT.lt",
    "Nat.pow": "HPow.hPow", "Nat.div": "HDiv.hDiv", "Nat.modulo": "HMod.hMod", "Nat.max": "Max.max",
    "max": "Max.max", "Nat.min": "Min.min", "min": "Min.min", "Nat.ltb": "Nat.blt", "Nat.leb": "Nat.ble",
    "Nat.eqb": "BEq.beq", "Z.eqb": "BEq.beq",
    # Generic operations (stdpp base.v, fin_maps.v, sets.v, countable.v; Coq RelationClasses)
    "lookup": "Lookup.lookup", "insert": "MapInsert.insert", "delete": "MapDelete.delete",
    "partial_alter": "MapPartialAlter.partial_alter", "empty": "EmptyCollection.emptyCollection",
    "elem_of": "Membership.mem",                 # the argument order is swapped below (STRUCT)
    "disjoint": "disjoint", "sqsubseteq": "SqSubsetEq.sqsubseteq",
    "PreOrder": "PreOrder", "Inj": None,         # Inj eq eq f ↦ Function.Injective f (structural)
    "Inj2": "Inj2", "Countable": "Pos.Countable", "encode": "Pos.Countable.encode", "decode": "Pos.Countable.decode",
    "Inhabited": "Inhabited", "populate": "Inhabited.mk",
    # Finite maps and sets
    "gmap": "gmap", "gset": "gset", "dom": "dom", "list_to_map": "list_to_map",
    # Lists (the abbrevs keep Coq's names: replicate, seq, rev, take, drop, zip, zip_with, NoDup, mapM, omap, mjoin,
    # sum_list, max_list, resize, reshape, list_find)
    "app": "HAppend.hAppend", "nil": "List.nil", "cons": "List.cons", "Forall": "Forall", "Forall2": "Forall2",
    "head": "List.head?", "tail": "List.tail",
    # Options
    "is_Some": "is_Some",
    # Coq's logic and data (the counterpart is Lean core's)
    "eq": "Eq", "and": "And", "or": "Or", "not": "Not", "iff": "Iff", "ex": "Exists", "True": "True", "False": "False",
    "andb": "and", "orb": "or", "negb": "not", "xorb": "xor", "Is_true": None,  # structural
    "pair": "Prod.mk", "fst": "Prod.fst", "snd": "Prod.snd", "prod": "Prod", "Set": "Type",
    "S": None, "O": None,  # structural
    "mbind": None,         # x ← o; e (stdpp's mbind f o) ↦ o >>= fun x => e (structural)
    "sum": "Sum", "inl": "Sum.inl", "inr": "Sum.inr",
    "-": "Neg.neg",                              # Coq prints a negative literal as `- 1`
    "ElemOf": "Membership",                      # the class (x ∈ X)
    "RelDecision": None,                         # RelDecision eq (Coq's EqDecision unfolded) ↦ DecidableEq (structural)
    "sum_list_with": None, "max_list_with": None, "from_option": None,   # structural (below)
    "if": None,
}
RENAME = {k: v for k, v in RENAME.items() if v is not None}

# Lean's own spellings normalised (the printers' artefacts, not dictionary rows)
LEAN_RENAME = {
    "Int.ofNat": "Nat.cast",          # the same coercion written differently
    "Functor.map": "List.map", "Option.map": "List.map",   # f <$> o (options): the same name as on lists (noted)
    "Decidable.decide": "decide",
    "min": "Min.min", "max": "Max.max", "Nat.min": "Min.min", "Nat.max": "Max.max",
    "delete": "MapDelete.delete", "insert": "MapInsert.insert", "partial_alter": "MapPartialAlter.partial_alter",
    "Iris.Std.disjoint": "disjoint", "Iris.Std.Disjoint.disjoint": "disjoint",
}

# The port's type abbreviations, unfolded on both sides (Coq's printer shows some binders by their unfolded type)
UNFOLD = {
    "addr": ("c", "Int"), "alloc_id": ("c", "Int"), "var_name": ("c", "String"), "label": ("c", "String"),
    "loc": ("app", ("c", "Prod"), [("c", "prov"), ("c", "Int")]),
    "val": ("app", ("c", "List"), [("c", "mbyte")]),
    "field_list": ("app", ("c", "List"), [("app", ("c", "Prod"), [("app", ("c", "Option"), [("c", "String")]), ("c", "layout")])]),
    "heap": ("app", ("c", "gmap"), [("c", "Int"), ("c", "heap_cell")]),
    "allocs": ("app", ("c", "gmap"), [("c", "Int"), ("c", "allocation")]),
}

# Coq's constructors that are not variables in a `match` pattern (the census's constructors are added at run time)
COQ_CTORS = {"Some", "None", "S", "O", "pair", "nil", "cons", "true", "false", "tt", "inl", "inr", "Zpos", "Zneg",
             "Z0", "xO", "xI", "xH", "Build_"}


# ---------------------------------------------------------------------------------------------------------------------
# The grammar: one parser for both printers' applicative output.
TOKEN = re.compile(r"\s+|(?P<id>@?(?:«[^»]*»|[^\W\d])[\w'.₀-₉ᵢⱼ✝!?«»]*)|(?P<num>\d+)|(?P<sym>:=|=>|->|→|∀|∃|λ|\(|\)|\{|\}|\[|\]|⦃|⦄|,|:|\||\S)",
                   re.UNICODE)


class ParseError(Exception):
    pass


def tokenize(text):
    toks = []
    text = re.sub(r"%[A-Za-z_]+", "", text)   # Coq's scope annotations (`1%nat`)
    for m in TOKEN.finditer(text):
        if m.group("id"):
            t = m.group("id")
            if t.startswith("@"):
                t = t[1:]
            t = t.replace("«", "").replace("»", "")
            toks.append(t)
        elif m.group("num"):
            toks.append(("num", int(m.group("num"))))
        elif m.group("sym"):
            toks.append(m.group("sym"))
    return toks


STOP = {")", ",", ":", "=>", "|", "end", "then", "else", "in", "with", "→", "->", ":=", "]", "}", "⦄", None}
OPENERS = {"(": ")", "{": "}", "[": "]", "⦃": "⦄"}


class Parser:
    def __init__(self, text):
        self.t = tokenize(text)
        self.i = 0

    def peek(self, k=0):
        return self.t[self.i + k] if self.i + k < len(self.t) else None

    def next(self):
        if self.i >= len(self.t):
            raise ParseError("unexpected end")
        x = self.t[self.i]
        self.i += 1
        return x

    def expect(self, s):
        x = self.next()
        if x != s:
            raise ParseError("expected %r, got %r at %d" % (s, x, self.i))

    @staticmethod
    def is_id(x):
        return isinstance(x, str) and x not in STOP and x not in ("(", ")", "{", "}", "[", "]", "⦃", "⦄", "fun", "λ",
                                                                     "forall", "∀", "match", "if", "let", "@")

    def parse_expr(self):
        t = self.peek()
        if t in ("forall", "∀"):
            self.next()
            groups = self.parse_binders({","})
            self.expect(",")
            body = self.parse_expr()
            return self.mk_pi(groups, body)
        if t in ("fun", "λ"):
            self.next()
            groups = self.parse_binders({"=>", ","})
            self.next()
            body = self.parse_expr()
            return self.mk_lam(groups, body)
        if t == "let":
            self.next()
            name = self.next()
            if self.peek() == ":":
                self.next()
                self.parse_expr()
            self.expect(":=")
            val = self.parse_expr()
            self.expect("in")
            body = self.parse_expr()
            return ("let", name, val, body)
        if t == "if":
            self.next()
            c = self.parse_expr()
            self.expect("then")
            a = self.parse_expr()
            self.expect("else")
            b = self.parse_expr()
            return ("ite", c, a, b)
        if t == "match":
            return self.parse_match()
        left = self.parse_app()
        if self.peek() in ("→", "->"):
            self.next()
            right = self.parse_expr()
            return self.mk_arrow(left, right)
        return left

    def starts_atom(self):
        t = self.peek()
        if t is None or t in STOP:
            return False
        return True

    def parse_app(self):
        head = self.parse_atom()
        args = []
        while self.starts_atom():
            args.append(self.parse_atom())
        return ("app", head, args) if args else head

    def parse_atom(self):
        t = self.peek()
        if t in ("fun", "λ", "match", "let", "if", "forall", "∀"):
            return self.parse_expr()
        if isinstance(t, tuple):
            self.next()
            return ("num", t[1])
        if t in OPENERS and t != "[":
            closer = OPENERS[t]
            self.next()
            # a binder group `(x y : T)`, `{x : T}`, `⦃x : T⦄` ?
            j = self.i
            names = []
            while self.is_id(self.peek(j - self.i)):
                names.append(self.peek(j - self.i))
                j += 1
            if names and self.peek(j - self.i) == ":":
                self.i = j + 1
                ty = self.parse_expr()
                self.expect(closer)
                return ("bg", names, ty)
            if t != "(":
                raise ParseError("unexpected %r at %d" % (t, self.i))
            e = self.parse_expr()
            self.expect(")")
            return e
        if t == "[" and self.is_id(self.peek(1)) and self.peek(2) == ":":
            # an instance binder `[inst : C]` in arrow position
            self.next()
            names = [self.next()]
            self.next()
            ty = self.parse_expr()
            self.expect("]")
            return ("bg", names, ty)
        if t == "[":
            self.next()
            elems = []
            while self.peek() != "]":
                elems.append(self.parse_expr())
                if self.peek() == ",":
                    self.next()
            self.expect("]")
            lst = ("c", "List.nil")
            for e in reversed(elems):
                lst = ("app", ("c", "List.cons"), [e, lst])
            return lst
        if self.is_id(t):
            self.next()
            return ("c", t)
        raise ParseError("unexpected token %r at %d" % (t, self.i))

    def parse_binders(self, stop):
        groups = []
        while self.peek() not in stop:
            t = self.peek()
            if t in OPENERS:
                closer = OPENERS[t]
                self.next()
                names = []
                j = self.i
                while self.is_id(self.peek(j - self.i)):
                    j += 1
                if self.peek(j - self.i) == ":":
                    while self.peek() != ":":
                        names.append(self.next())
                    self.next()
                    ty = self.parse_expr()
                else:  # an anonymous instance binder `[C]`
                    names = ["_"]
                    ty = self.parse_expr()
                self.expect(closer)
                groups.append((names, ty))
            else:
                names = []
                while self.is_id(self.peek()):
                    names.append(self.next())
                if self.peek() == ":":
                    self.next()
                    ty = self.parse_expr()
                else:
                    ty = None
                if not names:
                    raise ParseError("empty binder at %d" % self.i)
                groups.append((names, ty))
        return groups

    def parse_match(self):
        self.expect("match")
        discs = [self.parse_expr()]
        while self.peek() == ",":
            self.next()
            discs.append(self.parse_expr())
        self.expect("with")
        arms = []
        while self.peek() == "|":
            self.next()
            # the arm's patterns, one per discriminant: the tokens up to `=>`, split at the top-level commas
            groups, cur, depth = [], [], 0
            while not (depth == 0 and self.peek() == "=>"):
                x = self.next()
                if x == "(":
                    depth += 1
                elif x == ")":
                    depth -= 1
                if x == "," and depth == 0:
                    groups.append(cur)
                    cur = []
                else:
                    cur.append(x)
            groups.append(cur)
            self.expect("=>")
            pats = [Parser.of_tokens(g).parse_pattern() for g in groups]
            body = self.parse_expr()
            arms.append((pats, body))
        if self.peek() == "end":
            self.next()
        return ("match", discs, arms)

    @classmethod
    def of_tokens(cls, toks):
        p = cls.__new__(cls)
        p.t, p.i = list(toks), 0
        return p

    def parse_pattern(self):
        """a pattern: an applicative term of constructors, variables, numerals and `_`, nothing else"""
        if not self.t:
            raise ParseError("empty pattern")
        e = self.parse_app()
        if self.peek() is not None:
            raise ParseError("trailing tokens in a pattern: %r" % (self.t[self.i:self.i + 5],))
        return e

    @staticmethod
    def mk_pi(groups, body):
        for names, ty in reversed(groups):
            for n in reversed(names):
                body = ("pi", n, ty, body)
        return body

    @staticmethod
    def mk_lam(groups, body):
        for names, _ in reversed(groups):
            for n in reversed(names):
                body = ("lam", n, body)
        return body

    @staticmethod
    def mk_arrow(left, right):
        if left[0] == "bg":
            return Parser.mk_pi([(left[1], left[2])], right)
        return ("pi", "_", left, right)


def parse(text):
    p = Parser(text)
    e = p.parse_expr()
    if p.peek() is not None:
        raise ParseError("trailing tokens from %d: %r" % (p.i, p.t[p.i:p.i + 5]))
    return e


# ---------------------------------------------------------------------------------------------------------------------
# Normalisation: the tree in the port's vocabulary, bound variables by depth.

def app(head, args):
    return ("app", head, list(args)) if args else head


def free_in(name, node):
    k = node[0]
    if k == "c":
        return node[1] == name
    if k == "num":
        return False
    if k == "app":
        return free_in(name, node[1]) or any(free_in(name, a) for a in node[2])
    if k == "pi":
        return free_in(name, node[2]) or (node[1] != name and free_in(name, node[3]))
    if k == "lam":
        return node[1] != name and free_in(name, node[2])
    if k == "let":
        return free_in(name, node[2]) or (node[1] != name and free_in(name, node[3]))
    if k == "ite":
        return any(free_in(name, x) for x in node[1:])
    if k == "match":
        # an arm is (patterns, body) as parsed, (patterns, binder names, body) after `rewrite`
        return any(free_in(name, d) for d in node[1]) or \
            any(name not in (arm[1] if len(arm) == 3 else []) and free_in(name, arm[-1]) for arm in node[2])
    if k == "bg":
        return free_in(name, node[2])
    return False


class Normaliser:
    def __init__(self, side, parents, ctors, matchers=None):
        self.side = side          # "coq" or "lean"
        self.parents = parents    # Lean "Parent.name" ↦ "name" (constructors and fields)
        self.ctors = ctors        # Coq constructor names (for match patterns)
        self.matchers = matchers or {}   # Lean matcher ↦ (discriminants, alternatives), from the second print

    def is_pattern_var(self, name, vars):
        if vars is not None:      # Lean: the alternative's variables, named by the matcher's type
            return name in vars
        return name == "_" or (name not in self.ctors and not name[0].isupper())   # Coq: not a constructor

    def pattern(self, node, binders, vars):
        """a pattern in normal form: constructors as constants, variables and wildcards by position (Lean: the
        position among the alternative's variables, which its lambdas bind in that order; Coq: the order of appearance,
        which is the order the body's references count, `binders` collecting the names, None for a wildcard)"""
        k = node[0]
        if k == "c":
            name = node[1]
            if self.is_pattern_var(name, vars):
                if vars is not None:
                    return ("pv", vars.index(name))
                binders.append(None if name == "_" else name)
                return ("pv", len(binders) - 1)
            return ("k", self.const(name))
        if k == "num":
            return node
        if k == "app":
            return ("app", self.pattern(node[1], binders, vars), [self.pattern(a, binders, vars) for a in node[2]])
        raise ParseError("not a pattern: %s" % (node,))

    def matcher(self, h, args):
        """a Lean matcher application read as a `match`: the motive, then as many discriminants as the motive takes,
        then one alternative per pattern of the matcher's type (its lambdas bind the pattern's variables, in order; one
        `Unit` lambda for a pattern without variables), then any further arguments (a match returning a function)"""
        key = h[len("RefinedC.Caesium."):] if h.startswith("RefinedC.Caesium.") else h
        info = self.matchers.get(key)
        if info is None:
            raise ParseError("the matcher %s was not printed (its patterns are unknown)" % h)
        n, alts = info
        if len(args) < 1 + n + len(alts):
            raise ParseError("the matcher %s has %d arguments for a motive, %d discriminants and %d alternatives"
                             % (h, len(args), n, len(alts)))
        discs = args[1:1 + n]
        arms = []
        for (vars, pats, dummy), alt in zip(alts, args[1 + n:1 + n + len(alts)]):
            binders = []
            for _ in range(1 if dummy else len(vars)):
                if alt[0] != "lam":
                    raise ParseError("an alternative of %s has fewer lambdas than its pattern has variables" % h)
                binders.append(alt[1])
                alt = alt[2]
            if dummy:
                binders = []
            npats = [self.pattern(self.rewrite(p), [], vars) for p in pats]
            arms.append((npats, binders, alt))
        m = ("match", discs, arms)
        extra = args[1 + n + len(alts):]
        return app(m, extra) if extra else m

    def const(self, name):
        if self.side == "lean":
            if name.startswith("RefinedC.Caesium."):
                name = name[len("RefinedC.Caesium."):]
            name = LEAN_RENAME.get(name, name)
            name = self.parents.get(name, name)
            return name
        if name.startswith("Build_"):
            return name[len("Build_"):] + ".mk"
        for pre in ("Init.", "Coq.", "Stdlib.", "Corelib."):
            if name.startswith(pre):
                name = name[len(pre):]
        if name == "S":
            return "Nat.succ"
        return RENAME.get(name, name)

    def rewrite(self, node):
        """side-specific structural rules, before the de Bruijn pass (names intact)"""
        k = node[0]
        if k == "app":
            head = self.rewrite(node[1])
            args = [self.rewrite(a) for a in node[2]]
            if head[0] == "c":
                h = head[1]
                if self.side == "coq":
                    if h == "S" and len(args) == 1:
                        return app(("c", "HAdd.hAdd"), [args[0], ("num", 1)])
                    if h == "mbind" and len(args) == 2:
                        return app(("c", "bind"), [args[1], args[0]])
                    if h == "zip_with" and args and args[0] == ("c", "pair"):
                        return app(("c", "zip"), args[1:])
                    if h == "Inj" and len(args) == 3 and args[0] == ("c", "eq") and args[1] == ("c", "eq"):
                        return app(("c", "Function.Injective"), args[2:])
                    if h == "Is_true" and len(args) == 1:
                        return app(("c", "Eq"), [args[0], ("c", "true")])
                    if h == "elem_of" and len(args) == 2:
                        return app(("c", "Membership.mem"), [args[1], args[0]])
                    if h.startswith("caesium_config."):   # the module encoding (D-9): the field of the opaque value
                        return app(("c", h[len("caesium_config."):]), [("c", "caesium_config")] + args)
                    if h == "RelDecision" and len(args) == 1 and args[0] == ("c", "eq"):
                        return app(("c", "DecidableEq"), [("c", "_")])
                    if h in ("sum_list_with", "max_list_with") and args and args[0] == ("c", "id"):
                        return app(("c", h[:-len("_with")]), args[1:])
                    if h == "from_option" and len(args) == 3 and args[0] == ("c", "id"):
                        return app(("c", "Option.getD"), [args[2], args[1]])
                else:
                    if h == "OfNat.ofNat" and len(args) == 1 and args[0][0] == "num":
                        return args[0]
                    if h == "DecidableEq" and len(args) == 1:
                        return app(("c", "DecidableEq"), [("c", "_")])
                    if h == "Z.pos" and len(args) == 1:
                        lit = pos_literal(args[0])
                        if lit is not None:
                            return ("num", lit)
                    if h == "Ne" and len(args) == 2:
                        return app(("c", "Not"), [app(("c", "Eq"), args)])
                    if h == "ite" and len(args) == 3:
                        return ("ite", args[0], args[1], args[2])
                    if h == "Nat.succ" and len(args) == 1:   # a matcher's type shows the pattern `n + 1` as `Nat.succ n`
                        return app(("c", "HAdd.hAdd"), [args[0], ("num", 1)])
                    if re.search(r"\.match_\d+$", h):
                        return self.matcher(h, args)
            return app(head, args)
        if k == "c":
            name = node[1]
            if self.side == "coq" and name.startswith("caesium_config."):
                return app(("c", name[len("caesium_config."):]), [("c", "caesium_config")])
            if self.side == "coq" and name == "O":
                return ("num", 0)
            return node
        if k == "num":
            return node
        if k == "pi":
            return ("pi", node[1], self.rewrite(node[2]), self.rewrite(node[3]))
        if k == "lam":
            return ("lam", node[1], self.rewrite(node[2]))
        if k == "let":
            return ("let", node[1], self.rewrite(node[2]), self.rewrite(node[3]))
        if k == "ite":
            c, a, b = (self.rewrite(x) for x in node[1:])
            if self.side == "coq":
                # Coq's `if` is on a bool (Lean: `if b = true`), unless the condition is a `decide` (a sumbool)
                if c[0] == "app" and c[1] == ("c", "decide") and len(c[2]) == 1:
                    return ("ite", c[2][0], a, b)
                return ("ite", app(("c", "Eq"), [c, ("c", "true")]), a, b)
            return ("ite", c, a, b)
        if k == "match":
            # a printed `match` (Coq's): the patterns' variables, in order of appearance, are the arm's binders
            discs = [self.rewrite(d) for d in node[1]]
            arms = []
            for pats, body in node[2]:
                binders = []
                npats = [self.pattern(self.rewrite(p), binders, None) for p in pats]
                arms.append((npats, binders, self.rewrite(body)))
            return ("match", discs, arms)
        if k == "bg":
            return ("bg", node[1], self.rewrite(node[2]))
        return node

    def debruijn(self, node, env):
        k = node[0]
        if k == "c":
            name = node[1]
            for d, n in enumerate(reversed(env)):
                if n == name:
                    return ("v", d)
            return ("k", self.const(name))
        if k == "num":
            return node
        if k == "app":
            return ("app", self.debruijn(node[1], env), [self.debruijn(a, env) for a in node[2]])
        if k == "pi":
            name = node[1]
            used = name != "_" and free_in(name, node[3])
            return ("pi", used, self.debruijn(node[2], env), self.debruijn(node[3], env + [name if used else None]))
        if k == "lam":
            return ("lam", self.debruijn(node[2], env + [node[1]]))
        if k == "let":
            return ("let", self.debruijn(node[2], env), self.debruijn(node[3], env + [node[1]]))
        if k == "ite":
            return ("ite",) + tuple(self.debruijn(x, env) for x in node[1:])
        if k == "match":
            # an arm binds every variable of its patterns (a wildcard too), in order: (patterns, their number, body)
            arms = []
            for pats, binders, body in node[2]:
                arms.append((pats, len(binders), self.debruijn(body, env + binders)))
            return ("match", [self.debruijn(d, env) for d in node[1]], arms)
        if k == "bg":
            return self.debruijn(node[2], env)
        raise ParseError("unknown node %r" % (k,))

    def run(self, text):
        return eta(unfold(zeta(self.debruijn(self.rewrite(parse(text)), []))))


def pos_literal(node):
    """the value of a positive written with the constructors (Coq's printer shows `Zpos xH` as `1`)"""
    if node == ("c", "Pos.xH") or node == ("c", "xH"):
        return 1
    if node[0] == "app" and node[1][0] == "c" and node[1][1] in ("Pos.xO", "xO", "Pos.xI", "xI") and len(node[2]) == 1:
        v = pos_literal(node[2][0])
        if v is not None:
            return 2 * v + (1 if node[1][1].endswith("xI") else 0)
    return None


def shift(node, by, cutoff=0):
    """the variables bound outside (at depth ≥ cutoff) moved by `by`"""
    k = node[0]
    if k == "v":
        return ("v", node[1] + by) if node[1] >= cutoff else node
    if k in ("k", "num"):
        return node
    if k == "app":
        return ("app", shift(node[1], by, cutoff), [shift(a, by, cutoff) for a in node[2]])
    if k == "pi":
        return ("pi", node[1], shift(node[2], by, cutoff), shift(node[3], by, cutoff + 1))
    if k == "lam":
        return ("lam", shift(node[1], by, cutoff + 1))
    if k == "let":
        return ("let", shift(node[1], by, cutoff), shift(node[2], by, cutoff + 1))
    if k == "ite":
        return ("ite",) + tuple(shift(x, by, cutoff) for x in node[1:])
    if k == "match":
        return ("match", [shift(d, by, cutoff) for d in node[1]], [(p, nb, shift(b, by, cutoff + nb)) for p, nb, b in node[2]])
    return node


def subst(node, val, depth=0):
    """node with the variable at `depth` replaced by `val` (bound outside the binder) and the binder removed"""
    k = node[0]
    if k == "v":
        if node[1] == depth:
            return shift(val, depth)
        return ("v", node[1] - 1) if node[1] > depth else node
    if k in ("k", "num"):
        return node
    if k == "app":
        return ("app", subst(node[1], val, depth), [subst(a, val, depth) for a in node[2]])
    if k == "pi":
        return ("pi", node[1], subst(node[2], val, depth), subst(node[3], val, depth + 1))
    if k == "lam":
        return ("lam", subst(node[1], val, depth + 1))
    if k == "let":
        return ("let", subst(node[1], val, depth), subst(node[2], val, depth + 1))
    if k == "ite":
        return ("ite",) + tuple(subst(x, val, depth) for x in node[1:])
    if k == "match":
        return ("match", [subst(d, val, depth) for d in node[1]], [(p, nb, subst(b, val, depth + nb)) for p, nb, b in node[2]])
    return node


def zeta(node):
    """ζ-reduction: `let x := v in b` is `b[v/x]`, on both sides (upstream's `let`s in a constructor's type are inlined
    in the port, D-8); a Π's used-flag is recomputed, a substitution can leave a binder unused"""
    k = node[0]
    if k in ("k", "v", "num"):
        return node
    if k == "app":
        return ("app", zeta(node[1]), [zeta(a) for a in node[2]])
    if k == "pi":
        body = zeta(node[3])
        return ("pi", mentions(body, 0), zeta(node[2]), body)
    if k == "lam":
        return ("lam", zeta(node[1]))
    if k == "let":
        return subst(zeta(node[2]), zeta(node[1]))
    if k == "ite":
        return ("ite",) + tuple(zeta(x) for x in node[1:])
    if k == "match":
        return ("match", [zeta(d) for d in node[1]], [(p, nb, zeta(b)) for p, nb, b in node[2]])
    return node


def unfold(node):
    """the port's type abbreviations, unfolded (UNFOLD) on a normalised tree"""
    k = node[0]
    if k == "k":
        if node[1] in UNFOLD:
            return unfold(Normaliser("lean", {}, set()).debruijn(UNFOLD[node[1]], []))
        return node
    if k in ("v", "num", "pv"):
        return node
    if k == "app":
        return ("app", unfold(node[1]), [unfold(a) for a in node[2]])
    if k == "pi":
        return ("pi", node[1], unfold(node[2]), unfold(node[3]))
    if k == "lam":
        return ("lam", unfold(node[1]))
    if k == "let":
        return ("let", unfold(node[1]), unfold(node[2]))
    if k == "ite":
        return ("ite",) + tuple(unfold(x) for x in node[1:])
    if k == "match":
        return ("match", [unfold(d) for d in node[1]], [(p, nb, unfold(b)) for p, nb, b in node[2]])
    return node


def mentions(node, i):
    """does the bound variable at depth i occur in node"""
    k = node[0]
    if k == "v":
        return node[1] == i
    if k in ("k", "num"):
        return False
    if k == "app":
        return mentions(node[1], i) or any(mentions(a, i) for a in node[2])
    if k == "pi":
        return mentions(node[2], i) or mentions(node[3], i + 1)
    if k == "lam":
        return mentions(node[1], i + 1)
    if k == "let":
        return mentions(node[1], i) or mentions(node[2], i + 1)
    if k == "ite":
        return any(mentions(x, i) for x in node[1:])
    if k == "match":
        return any(mentions(d, i) for d in node[1]) or any(mentions(b, i + nb) for _, nb, b in node[2])
    return False


def shift_down(node, i):
    """remove the (unused) binder at depth i"""
    k = node[0]
    if k == "v":
        return ("v", node[1] - 1) if node[1] > i else node
    if k in ("k", "num"):
        return node
    if k == "app":
        return ("app", shift_down(node[1], i), [shift_down(a, i) for a in node[2]])
    if k == "pi":
        return ("pi", node[1], shift_down(node[2], i), shift_down(node[3], i + 1))
    if k == "lam":
        return ("lam", shift_down(node[1], i + 1))
    if k == "let":
        return ("let", shift_down(node[1], i), shift_down(node[2], i + 1))
    if k == "ite":
        return ("ite",) + tuple(shift_down(x, i) for x in node[1:])
    if k == "match":
        return ("match", [shift_down(d, i) for d in node[1]], [(p, nb, shift_down(b, i + nb)) for p, nb, b in node[2]])
    return node


def eta(node):
    """η-reduction: `fun x => f x` is `f` (both printers write an unapplied relation either way)"""
    k = node[0]
    if k == "lam":
        body = eta(node[1])
        if body[0] == "app" and body[2] and body[2][-1] == ("v", 0):
            rest = ("app", body[1], body[2][:-1]) if len(body[2]) > 1 else body[1]
            if not mentions(rest, 0):
                return eta(shift_down(rest, 0))
        return ("lam", body)
    if k in ("k", "v", "num"):
        return node
    if k == "app":
        return ("app", eta(node[1]), [eta(a) for a in node[2]])
    if k == "pi":
        return ("pi", node[1], eta(node[2]), eta(node[3]))
    if k == "let":
        return ("let", eta(node[1]), eta(node[2]))
    if k == "ite":
        return ("ite",) + tuple(eta(x) for x in node[1:])
    if k == "match":
        return ("match", [eta(d) for d in node[1]], [(p, nb, eta(b)) for p, nb, b in node[2]])
    return node


def show(node):
    k = node[0]
    if k == "k":
        return node[1]
    if k == "v":
        return "#%d" % node[1]
    if k == "pv":
        return "?%d" % node[1]
    if k == "num":
        return str(node[1])
    if k == "app":
        return "(" + " ".join([show(node[1])] + [show(a) for a in node[2]]) + ")"
    if k == "pi":
        return ("(Π %s . %s)" if node[1] else "(%s → %s)") % (show(node[2]), show(node[3]))
    if k == "lam":
        return "(λ. %s)" % show(node[1])
    if k == "let":
        return "(let %s in %s)" % (show(node[1]), show(node[2]))
    if k == "ite":
        return "(if %s then %s else %s)" % tuple(show(x) for x in node[1:])
    if k == "match":
        return "(match %s with %s)" % (" ".join(show(d) for d in node[1]),
                                       " | ".join("%s => %s" % (", ".join(show(p) for p in pats), show(b))
                                                  for pats, _, b in node[2]))
    return repr(node)


# ---------------------------------------------------------------------------------------------------------------------
# The two printers.

COQ_IMPORTS = ("From caesium Require Import base byte layout int_type loc struct val heap lang notation builtins_specs bitfield.\n"
               "From caesium.config Require Import config selected_config default_config no_align_config.\n"
               "Unset Printing Notations.\nSet Printing Coercions.\nUnset Printing Records.\n"
               "Set Printing Width 100000.\nSet Printing Depth 100000.\n")
LEAN_HEADER = ("import RefinedC.Caesium\nopen RefinedC.Caesium\nset_option pp.notation false\nset_option pp.fieldNotation false\n"
               "set_option pp.coercions false\nset_option pp.deepTerms true\nset_option pp.maxSteps 1000000\n"
               "set_option pp.structureInstances false\n")
LEAN_FIRST = LEAN_HEADER.count("\n") + 1


def coq_ref(item):
    f, kind, parent, name, lean = item
    if f.startswith("config/"):
        module = os.path.basename(f)[:-2]
        if module != "config":
            return "@" + module + "." + name
    if kind == "notation-abbrev":
        return name
    return "@" + name


def run_coq(checks):
    # Every worktree owns its upstream source, compiler and compiled theories.
    rc_dir = os.path.join(REPO, "deps", "refinedc")
    coqc = os.path.join(rc_dir, "_opam", "bin", "coqc")
    th = os.path.join(rc_dir, "_build", "default", "theories")
    for vo in ("caesium/lang.vo", "caesium/notation.vo", "caesium/bitfield.vo", "caesium/config/config.vo"):
        if not os.path.isfile(os.path.join(th, vo)):
            return None, "RED: RefinedC's theories are not built: no %s (the user: cd deps/refinedc && dune build theories/caesium theories/lithium, in its switch)" % os.path.join(th, vo)
    if not os.access(coqc, os.X_OK):
        return None, "RED: no coqc at %s (RefinedC's opam switch)" % coqc
    os.makedirs(SCRATCH, exist_ok=True)
    src = os.path.join(SCRATCH, "Statements.v")
    with open(src, "w", encoding="utf-8") as out:
        out.write(COQ_IMPORTS)
        for ref in checks:
            out.write("Check %s.\n" % ref)
    first = COQ_IMPORTS.count("\n") + 1
    proc = subprocess.run(CAP + ["timeout", str(TIMEOUT), coqc, "-Q", os.path.join(th, "caesium"), "caesium",
                                 "-Q", os.path.join(th, "lithium"), "lithium", "Statements.v"],
                          cwd=SCRATCH, capture_output=True, text=True)
    if proc.returncode != 0:
        m = re.search(r'File "[^"]*", line (\d+)', proc.stderr)
        where = ""
        if m:
            k = int(m.group(1)) - first
            if 0 <= k < len(checks):
                where = " (the row `%s`)" % checks[k]
        return None, "ERROR: coqc exited %d%s: %s" % (proc.returncode, where, proc.stderr.strip()[-800:])
    # blocks: a line without leading space followed by an indented `: …` line starts a statement (the name line is the
    # item's name, or its expansion for a notation); every other line continues the current statement's type
    lines = proc.stdout.splitlines()
    results = []
    name, ty = None, []
    for i, ln in enumerate(lines):
        nxt = lines[i + 1] if i + 1 < len(lines) else ""
        if ln and not ln[0].isspace() and nxt[:1].isspace() and nxt.strip().startswith(":"):
            if name is not None:
                results.append((name, " ".join(ty)))
            name, ty = ln.strip(), []
        else:
            s = ln.strip()
            if s.startswith(":") and not ty:
                s = s[1:].strip()
            ty.append(s)
    if name is not None:
        results.append((name, " ".join(ty)))
    if len(results) != len(checks):
        return None, "ERROR: coqc printed %d statements for %d Checks" % (len(results), len(checks))
    return [(n.lstrip("@"), t) for n, t in results], None


def run_lean(checks):
    os.makedirs(SCRATCH, exist_ok=True)
    src = os.path.join(SCRATCH, "Statements.lean")
    with open(src, "w", encoding="utf-8") as out:
        out.write(LEAN_HEADER)
        for k, lean in enumerate(checks):
            out.write("#check @%s -- %d\n" % (lean, k))
    # `lake -q`: Lake 5.0.0 (Lean 4.35.0) reports the redirected remote of every git dependency on each invocation
    # (`info: <pkg>: remote URL changed`, the mirror path against the manifest's URL under scripts/gitconfig.in's
    # insteadOf rules); the informational log hidden so that the fail-closed stderr rule below reads Lean's stderr alone
    proc = subprocess.run(CAP + ["lake", "-q", "env", "lean", "--json", src], cwd=REPO,
                          capture_output=True, text=True, env=dict(os.environ))
    if proc.returncode == 137 or "KILLED" in proc.stderr or "KILLED" in proc.stdout:
        return None, "ERROR: the Lean check was killed (memory cap; exit %d)" % proc.returncode
    results = [None] * len(checks)
    errors = []
    for ln in proc.stdout.splitlines():
        if not ln.strip():
            continue
        try:
            msg = json.loads(ln)
            line, sev, data = msg["pos"]["line"], msg["severity"], msg["data"]
        except (ValueError, KeyError, TypeError):
            errors.append("output that is not a Lean message: %s" % ln[:200])
            continue
        k = line - LEAN_FIRST
        if not (0 <= k < len(checks)):
            errors.append("%s at Statements.lean:%d, outside the checks: %s" % (sev, line, data.splitlines()[0]))
            continue
        if sev == "error":
            errors.append("the row `%s`: %s" % (checks[k], data.splitlines()[0]))
        elif sev == "information":
            results[k] = data
    for k, lean in enumerate(checks):
        if results[k] is None and not any(lean in e for e in errors):
            errors.append("the row `%s`: no #check result" % lean)
    if proc.stderr.strip():
        errors.append("stderr: %s" % proc.stderr.strip().splitlines()[0][:200])
    if proc.returncode != 0 and not errors:
        errors.append("lean exited %d" % proc.returncode)
    if errors:
        return None, "ERROR: the Lean side: " + "; ".join(errors[:6])
    out = []
    for data in results:
        text = " ".join(data.split())
        i = text.find(" : ")
        out.append(text[i + 3:] if i >= 0 else text)
    return out, None


def matcher_info(text):
    """a matcher's printed type read for its patterns: `(motive : D₁ → … → Dₙ → Sort u) → (d₁ : D₁) → … → (dₙ : Dₙ) →
    alt₁ → … → altₖ → motive d₁ … dₙ`, each alternative `(x₁ : A₁) → … → motive p₁ … pₙ` (its variables, then its
    patterns), `Unit → motive p₁ … pₙ` for a pattern without variables; returns (n, [(variables, patterns, dummy)])"""
    t = parse(text)
    if t[0] != "pi" or t[1] != "motive":
        raise ParseError("no motive binder")
    chain, node = [], t[3]
    while node[0] == "pi":
        chain.append((node[1], node[2]))
        node = node[3]
    if node[0] == "app" and node[1] == ("c", "motive"):
        n = len(node[2])
    elif node == ("c", "motive"):
        n = 0
    else:
        raise ParseError("the conclusion is not the motive applied to the discriminants")
    if len(chain) < n:
        raise ParseError("fewer binders than the motive's %d discriminants" % n)
    alts = []
    for _, ty in chain[n:]:
        vars, u = [], ty
        while u[0] == "pi":
            vars.append((u[1], u[2]))
            u = u[3]
        if not (u[0] == "app" and u[1] == ("c", "motive") and len(u[2]) == n) and not (n == 0 and u == ("c", "motive")):
            raise ParseError("an alternative's conclusion is not the motive applied to %d patterns" % n)
        dummy = len(vars) == 1 and vars[0] == ("_", ("c", "Unit"))
        alts.append(([] if dummy else [v for v, _ in vars], u[2] if u[0] == "app" else [], dummy))
    return n, alts


def lean_matchers(texts):
    """the second print: every matcher named in the Lean output (`X.match_N`), its type printed by `#check @X.match_N`
    and read by `matcher_info`; a table matcher ↦ (discriminants, alternatives)"""
    names = []
    for t in texts:
        for tok in tokenize(t):
            if isinstance(tok, str) and re.search(r"\.match_\d+$", tok) and tok not in names:
                names.append(tok)
    if not names:
        return {}, None
    out, err = run_lean(names)
    if err:
        return None, err
    table = {}
    for name, ty in zip(names, out):
        key = name[len("RefinedC.Caesium."):] if name.startswith("RefinedC.Caesium.") else name
        try:
            table[key] = matcher_info(ty)
        except ParseError as e:
            return None, "ERROR: the matcher %s: %s: %s" % (name, e, ty[:300])
    return table, None


def swap_patterns(text, c1, c2):
    """the review's probe: the arms `| c1 x =>` and `| c2 x =>` of a printed Coq `match` with their constructors
    exchanged, the bodies kept in place; returns the text and the number of arms rewritten"""
    other = {c1: c2, c2: c1}
    rx = re.compile(r"\| (%s|%s) (\w+) =>" % (re.escape(c1), re.escape(c2)))
    return rx.sub(lambda m: "| %s %s =>" % (other[m.group(1)], m.group(2)), text), len(rx.findall(text))


def tables(items):
    """the census's items read for the Lean parents (constructors and fields by their parent) and Coq's constructors"""
    parents = {}
    ctors = set(COQ_CTORS)
    for f, kind, parent, name, lean in items:
        if parent:
            short = lean[len("RefinedC.Caesium."):]
            target = short if name.startswith("Build_") else name   # Build_R ↦ R.mk (the census's rule)
            parents[parent + "." + name] = target
            parents[short] = target
        if kind == "constructor":
            ctors.add(name)
    return parents, ctors


# ---------------------------------------------------------------------------------------------------------------------

def selftest():
    """the fail-closed paths, demonstrated"""
    ok = True
    _, err = run_lean(["RefinedC.Caesium.no_such_item"])
    a = err is not None and "no_such_item" in err
    ok &= a
    print("selftest (a) a row the Lean side cannot find: %s" % ("fails as required" if a else "DOES NOT FAIL AS REQUIRED"))
    _, err = run_coq(["@no_such_item"])
    upstream = not (err is not None and err.startswith("RED:"))   # upstream's theories compiled, coqc present
    if not upstream:
        ok = False
        print("selftest (b) a row coqc cannot find: NOT RUN — %s" % err[len("RED: "):])
    else:
        b = err is not None and "no_such_item" in err
        ok &= b
        print("selftest (b) a row coqc cannot find: %s" % ("fails as required" if b else "DOES NOT FAIL AS REQUIRED"))
    try:
        Normaliser("coq", {}, set()).run("forall (x : A")
        c = False
    except ParseError:
        c = True
    ok &= c
    print("selftest (c) a statement the grammar cannot read: %s" % ("fails as required" if c else "DOES NOT FAIL AS REQUIRED"))
    # (d) the review's probe: upstream's `CmpOpPP` with its `EqOp`/`NeOp` patterns swapped, the bodies in place, against
    # the port's — equal as printed, different once swapped
    if not upstream:
        print("selftest (d) a swapped pair of match patterns: NOT RUN — upstream's theories are not compiled")
    else:
        d, why = False, ""
        coq, err = run_coq(["@CmpOpPP"])
        lean, err2 = run_lean(["RefinedC.Caesium.CmpOpPP"]) if not err else (None, None)
        matchers, err3 = lean_matchers(lean) if not err and not err2 else (None, None)
        if err or err2 or err3:
            why = err or err2 or err3
        else:
            parents, ctors = tables(census.all_items())
            try:
                ln = Normaliser("lean", parents, ctors, matchers).run(lean[0])
                cn = Normaliser("coq", parents, ctors).run(coq[0][1])
                swapped, k = swap_patterns(coq[0][1], "EqOp", "NeOp")
                cs = Normaliser("coq", parents, ctors).run(swapped)
                if cn != ln:
                    why = "CmpOpPP is not equal as printed"
                elif k != 2:
                    why = "the probe rewrote %d arms, not 2" % k
                elif cs == ln:
                    why = "the swapped patterns compare equal"
                else:
                    d = True
            except ParseError as e:
                why = "cannot parse: %s" % e
        ok &= d
        print("selftest (d) a swapped pair of match patterns: %s" % ("fails as required" if d else "DOES NOT FAIL AS REQUIRED (%s)" % why))
    print("selftest: %s" % ("PASS (all four fail as required)" if ok else
                            "FAIL (upstream's theories are not compiled: (b) and (d) not run)" if not upstream else "FAIL"))
    return 0 if ok else 1


def main():
    if "--selftest" in sys.argv:
        return selftest()
    record = "--record" in sys.argv
    verbose = "--verbose" in sys.argv
    shows = [sys.argv[i + 1] for i, a in enumerate(sys.argv) if a == "--show" and i + 1 < len(sys.argv)]
    t0 = time.time()
    items = census.all_items()
    rows = census.read_record()
    parents, ctors = tables(items)
    rowlist = []
    for it in items:
        f, kind, parent, name, lean = it
        st = rows.get((f, name))
        if st is None:
            print("ERROR: no ledger row for %s %s" % (f, name))
            return 2
        reason = None
        if st.startswith("Lean-forced (split)"):
            reason = "a recorded split"
        elif kind == "canonical":
            reason = "a canonical structure (split)"
        elif f == "config/config.v" and kind in ("module-type", "parameter", "axiom", "module"):
            reason = "the configuration module's encoding (D-9)"
        rowlist.append([f, name, kind, st, lean, coq_ref(it), reason])
    comparable = [r for r in rowlist if r[6] is None]
    coq_named, err = run_coq([r[5] for r in comparable])
    if err:
        print("check-caesium-statements: " + err)
        return 2
    coq_out = [t for _, t in coq_named]
    lean_out, err = run_lean([r[4] for r in comparable])
    if err:
        print("check-caesium-statements: " + err)
        return 2
    matchers, err = lean_matchers(lean_out)   # the second print: the patterns of every matcher the statements use
    if err:
        print("check-caesium-statements: " + err)
        return 2
    # a `Notation x := y` item prints as its expansion `y`: the Lean abbreviation `x` is unfolded to it on the Lean side
    for r, (cname, _) in zip(comparable, coq_named):
        if r[2] == "notation-abbrev" and cname and cname != r[1]:
            UNFOLD[r[1]] = ("c", cname)
    verdicts = {}
    different = []
    errors = 0
    for r, ctext, ltext in zip(comparable, coq_out, lean_out):
        f, name = r[0], r[1]
        try:
            cn = Normaliser("coq", parents, ctors).run(ctext)
            ln = Normaliser("lean", parents, ctors, matchers).run(ltext)
        except ParseError as e:
            errors += 1
            verdicts[(f, name)] = "ERROR"
            print("ERROR  %s %s: cannot parse: %s\n       coq:  %s\n       lean: %s" % (f, name, e, ctext[:300], ltext[:300]))
            continue
        v = "equal" if cn == ln else "different"
        verdicts[(f, name)] = v
        if v == "different":
            different.append((r, ctext, ltext, cn, ln))
        if any(s in name for s in shows):
            print("SHOW   %s %s [%s]\n       coq raw:  %s\n       lean raw: %s\n       coq:  %s\n       lean: %s"
                  % (f, name, v, ctext, ltext, show(cn), show(ln)))
    for r in rowlist:
        if r[6] is not None:
            verdicts[(r[0], r[1])] = "not comparable"
    for r, ctext, ltext, cn, ln in different:
        status = r[3].split(":")[0].split("(")[0].strip()
        a, b = show(cn), show(ln)
        if not verbose:
            a, b = a[:300], b[:300]
        print("DIFFERENT %s %s [%s]\n       coq:  %s\n       lean: %s" % (r[0], r[1], status, a, b))
    counts = {}
    for v in verdicts.values():
        counts[v] = counts.get(v, 0) + 1
    by_status = {}
    for r in rowlist:
        if verdicts[(r[0], r[1])] == "different":
            st = r[3].split(":")[0].split("(")[0].strip()
            by_status[st] = by_status.get(st, 0) + 1
    drift = 0
    if record:
        with open(RECORD, "w", encoding="utf-8") as out:
            out.write("# check-caesium-statements.py: the verdict per ledger row (file, item, verdict); the record of the first run\n")
            for r in rowlist:
                out.write("%s\t%s\t%s\n" % (r[0], r[1], verdicts[(r[0], r[1])]))
        print("== the record written: %s" % RECORD)
    else:
        if not os.path.exists(RECORD):
            print("check-caesium-statements: RED — no record %s (run with --record once)" % RECORD)
            return 2
        recorded = {}
        for ln in open(RECORD, encoding="utf-8"):
            if ln.startswith("#") or not ln.strip():
                continue
            f, name, v = ln.rstrip("\n").split("\t")
            recorded[(f, name)] = v
        for key, v in verdicts.items():
            if recorded.get(key) != v:
                drift += 1
                print("DRIFT  %s %s: recorded %s, now %s" % (key[0], key[1], recorded.get(key), v))
        for key in recorded:
            if key not in verdicts:
                drift += 1
                print("DRIFT  %s %s: recorded %s, now absent" % (key[0], key[1], recorded[key]))
    print("== check-caesium-statements: %d rows: %d equal, %d different (%s), %d not comparable, %d error(s), %d drift; %d s =="
          % (len(rowlist), counts.get("equal", 0), counts.get("different", 0),
             ", ".join("%d %s" % (n, s) for s, n in sorted(by_status.items())) or "none",
             counts.get("not comparable", 0), errors, drift, int(time.time() - t0)))
    return 0 if errors == 0 and drift == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
