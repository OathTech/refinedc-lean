#!/usr/bin/env python3
"""The translator's controls: `refinedc-frontend` and `lake build` on small C sources.

`Controls` builds: a false contract must fail in `lake build` and its true twin must build. `Refusals` only
translates: each source in `REFUSED` must make `refinedc-frontend` exit 1. What a message says is not tested.
Needs a built checkout and the built frontend; `scripts/check-frontend.sh` runs this file.
"""
import os
from pathlib import Path
import re
import subprocess
import tempfile
import unittest

from fixture import REPO, TRANSLATOR, temporary_buildable_project, write_unbuilt_project

FEATURES = REPO / "tests/features/src"
RET0 = '[[rc::returns("{0} @ int<i32>")]]'
SAMPLE = RET0 + "\nint sample(void) { return 0; }\n"
BOUNDS = "//@rc::import GroundBounds from RefinedC.LeanSupport (for proofs only)\n"
CELL = 'struct [[rc::constraints("{False}")]] cell { [[rc::field("int<i32>")]] int n; };\n'
BOX = 'struct [[rc::typedef("box_t : ...")]] box { [[rc::field("...")]] struct cell member; };\n'
TAGGED = (FEATURES / "models/tagged_union.c").read_text()


def run(command, project):
    return subprocess.run(command, cwd=project, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          env={**os.environ, "CAPPED_MEM_MAX": os.environ.get("CAPPED_MEM_MAX", "8G"),
                               # the project shares the repository's packages: nothing is fetched for it
                               "MATHLIB_NO_CACHE_ON_UPDATE": "1"})


def translate(project, source, *options):
    (project / "unit.c").write_text(source)
    return run([str(TRANSLATOR), *options, "unit.c"], project)


def build(project):
    capped = ["capped"] if subprocess.run(["sh", "-c", "command -v capped"], capture_output=True).returncode == 0 else []
    return run([*capped, "lake", "build"], project)


class Controls(unittest.TestCase):
    def setUp(self):
        self.project = temporary_buildable_project(self, "test-controls-")

    def twins(self, false, true):
        """The false contract is translated and does not build; its true twin does."""
        for source, builds in ((false, False), (true, True)):
            result = translate(self.project, source)
            self.assertEqual(result.returncode, 0, result.stdout)
            result = build(self.project)
            self.assertEqual(result.returncode == 0, builds, result.stdout)

    def test_postcondition_after_the_function_name(self):
        source = '[[rc::returns("{0} @ int<i32>")]] int sample [[rc::ensures("{False}")]] (void) { return 0; }'
        self.twins(source, source.replace("False", "True"))

    def test_plain_char_is_unsigned(self):
        # a folded and a run-time conversion of plain char must agree
        source = (FEATURES / "semantics/folded_plain_char.c").read_text()
        self.twins(source, source.replace('"{0} @ int<i32>"', '"{1} @ int<i32>"'))

    def test_negative_enumerator(self):
        source = ('enum sign { NEG = -1, POS = 1 };\n[[rc::returns("{1} @ int<i32>")]]\n'
                  "int sample(void) { enum sign s = NEG; return s < 0; }\n")
        self.twins(source.replace("{1}", "{0}"), source)

    def test_builtin_contract_is_the_library_s(self):
        # a redeclaration of the builtin with a precondition the caller never establishes
        caller = ('#include <refinedc.h>\nREDECLARED[[rc::parameters("y : Int")]]\n[[rc::args("y @ int<u64>")]]\n'
                  '[[rc::returns("{Z_least_significant_one y + 1} @ int<i32>")]]\n'
                  "int sample(unsigned long long y) { return __builtin_ffsll(y); }\n")
        stronger = '[[rc::requires("{x ≠ 0}")]]\nint __builtin_ffsll(unsigned long long x);\n'
        self.twins(caller.replace("REDECLARED", stronger), caller.replace("REDECLARED", ""))

    def test_inline_struct_local_has_no_model(self):
        # with the enclosing struct this previously produced a kernel-checked theorem
        local = RET0 + " int sample(void) { struct cell x; x.n=0; return x.n; }\n"
        for enclosing in ("", BOX):
            result = translate(self.project, CELL + enclosing + local)
            if result.returncode == 0:
                result = build(self.project)
            self.assertNotEqual(result.returncode, 0, result.stdout)

    def test_an_assumed_contract_is_reported(self):
        declared = (RET0 + "\nint elsewhere(void);\n" + RET0 + "\nint here(void) { return elsewhere(); }\n")
        skipped = "//@rc::skip_body elsewhere\n" + declared + "int elsewhere(void) { return 0; }\n"
        for source in (declared, skipped):
            result = translate(self.project, source)
            self.assertEqual(result.returncode, 0, result.stdout)
            self.assertRegex(result.stdout, r"(?m)^  elsewhere +ASSUMED ")


# Each of these must be refused: (what it is, the translator's options, the source).
EVALUATION = (BOUNDS +
              '[[rc::parameters("p : loc", "n : Int")]]\n[[rc::args("p @ &own<n @ int<i32>>")]]\n'
              '[[rc::requires("{0 ≤ n}", "{n ≤ 100}")]]\n[[rc::returns("n @ int<i32>")]]\n'
              '[[rc::ensures("own p : {n + 1} @ int<i32>")]]\nint next(int *p) { int n = *p; *p = n + 1; return n; }\n'
              '[[rc::parameters("a : Int", "b : Int")]]\n[[rc::args("a @ int<i32>", "b @ int<i32>")]]\n'
              '[[rc::requires("{-100 ≤ a}", "{a ≤ 100}", "{-100 ≤ b}", "{b ≤ 100}")]]\n'
              '[[rc::returns("{a - b} @ int<i32>")]]\nint sub(int a, int b) { return a - b; }\n'
              '[[rc::returns("{-1} @ int<i32>")]]\nint f(void) { int n = 0; BODY }\n')
GLOBAL = ('[[rc::global("int<i32>")]]\nint g;\n[[rc::requires("global g : {7} @ int<i32>")]]\n'
          '[[rc::returns("{2} @ int<i32>")]]\n[[rc::ensures("global g : {7} @ int<i32>")]]\n')
FIVE = BOUNDS + '[[rc::returns("{5} @ int<i32>")]]\nint f(void) '
LOOP = ('{ int i = 0;\n[[rc::inv_vars("i : {1} @ int<i32>", "x : {5} @ int<i32>")]]\n'
        "do { int x; if (i == 0) x = 5; else return x; i = 1; } while (1);\n  return 5; }\n")
LIMIT = ("#include <limits.h>\nCONDITION\n#define WIDE 1\n#else\n#define WIDE 0\n#endif\n"
         + RET0 + "\nint wide(void) { return WIDE; }\n")


def body(statements):
    return RET0 + "\nint sample(void) { " + statements + " return 0; }\n"


REFUSED = [
    # layout
    ("packed struct", (), (FEATURES / "semantics/packed_layout.c").read_text()),
    ("aligned struct", (), (FEATURES / "semantics/packed_layout.c").read_text().replace("gnu::packed", "gnu::aligned")),
    ("member alignment", (), (FEATURES / "semantics/member_alignment.c").read_text()),
    ("sizeof without a translated layout", (), (FEATURES / "semantics/folded_layout_size.c").read_text()),
    ("alignof", (), "int sample(void) { return _Alignof(int); }\n"),
    ("flexible member raising the alignment", (), "struct S { char c; int tail[]; };\n" + SAMPLE),
    # names and lifetimes
    ("local capturing a global, after its block", (), GLOBAL + "int f(void) { { int g = 2; } return g; }\n"),
    ("local capturing a global, before its declarator", (), GLOBAL + "int f(void) { int r = g; int g = 2; return r + g; }\n"),
    ("static local sharing a file-scope name", (),
     "int a(void) { static int n; return n; }\nint b(void) { static int n; return n; }\n"),
    ("block-local whose address escapes its block", (), FIVE + "{ int *p; { int n = 5; p = &n; } return *p; }\n"),
    ("block-local kept across a backward goto", (),
     FIVE + "{ int i = 0;\nagain:\n  { int x; if (i == 0) { x = 5; i = 1; goto again; } return x; } }\n"),
    ("jump into a scope past the declaration", (),
     FIVE + "{ int i = 0;\nagain: if (i == 1) goto in;\n  { int x = 5; i = 1; goto again; in: return x; } }\n"),
    ("loop-local named by rc::inv_vars", (), FIVE + LOOP),
    ("loop-local of a do loop annotated rc::block", (), FIVE + re.sub(r"rc::inv_vars\(.*\)", "rc::block", LOOP)),
    ("loop-local of an rc::block loop entered by a jump", (),
     FIVE + "{ int i = 0; goto in;\n[[rc::block]]\nwhile (1) { in: ; int x; if (i == 0) x = 5; else return x; i = 1; }\n  return 5; }\n"),
    ("cast removing const", (),
     BOUNDS + '[[rc::returns("{8} @ int<i32>")]]\nint f(void) { const int n = 7; int *p = (int *)&n; *p = 8; return n; }\n'),
    # evaluation
    ("unspecified order of call arguments", (), EVALUATION.replace("BODY", "return sub(next(&n), next(&n));")),
    ("unspecified order of binary operands", (), EVALUATION.replace("BODY", "return next(&n) - next(&n);")),
    ("update evaluating its place twice", (),
     "int *choose(int **pp);\n" + body("int n=0; int *p=&n; *choose(&p) += 1;")),
    ("volatile read-modify-write", (), body("volatile int n=0; n++;")),
    ("atomic read-modify-write", (), body("_Atomic(int) n=0; n++;")),
    ("postfix update needing a promotion", (), body("signed char n=127; n++;")),
    ("unary operator on a narrow operand, compat", ("--compat",), body("unsigned char a = 0; int r = ~a;")),
    ("compare-exchange with a relaxed failure order", (), (FEATURES / "atomics/cas_relaxed_failure.c").read_text()),
    # the preprocessor
    ("#if on a limit macro", (), LIMIT.replace("CONDITION", "#if INT_MAX >= 2147483647")),
    ("#if on an undefined macro", (), LIMIT.replace("CONDITION", "#if FEATURE")),
    ("#if on a target macro", (), LIMIT.replace("CONDITION", "#if defined(__LP64__)")),
    ("#ifdef on a target macro", (), LIMIT.replace("CONDITION", "#ifdef __CHAR_UNSIGNED__")),
    # attributes and annotations
    ("gnu::weak", (), RET0 + " [[gnu::weak]] int sample(void) { return 0; }\n"),
    ("gnu::alias", (), RET0 + ' [[gnu::alias("other")]] int sample(void) { return 0; }\n'),
    ("_Noreturn definition", (), "_Noreturn void stop(void) { for (;;) {} }\n" + SAMPLE),
    ("[[noreturn]] definition", (), "[[noreturn]] void stop(void) { for (;;) {} }\n" + SAMPLE),
    ("postcondition on a return statement", (),
     '[[rc::returns("{0} @ int<i32>")]]\nint sample(void) {\n[[rc::ensures("{False}")]] return 0;\n}\n'),
    ("annotation on a typedef", (), 'typedef int item_t [[rc::ensures("{False}")]];\n' + SAMPLE),
    ("annotation on a local", (), body('int x [[rc::requires("{False}")]] = 0;')),
    ("annotation argument that is not a plain string", (), '[[rc::ensures(("{False}"))]] ' + SAMPLE),
    ("loop annotation on a compound statement", (), body('[[rc::constraints("{False}")]] {} while (0) {}')),
    ("rc::args shorter than the parameters", (),
     RET0 + '[[rc::args("int<i32>")]]\nint sample(int a, int b) { return 0; }\n'),
    ("manual proof in a library module", (),
     RET0 + '\n[[rc::manual_proof("caesium:lang, some_lemma")]]\nint sample(void) { return 0; }\n'),
    ("skip_body naming no function", (), "//@rc::skip_body nosuch\n" + SAMPLE),
    ("tagged union with another annotation", (),
     TAGGED.replace('[[rc::tagged_union("Variant")]]', '[[rc::constraints("{False}")]] [[rc::tagged_union("Variant")]]')),
    ("annotated tagged-union payload", (),
     TAGGED.replace("struct value {", 'struct [[rc::constraints("{False}")]] value {')),
    ("inline struct with no wrapper", (), CELL),
    ("inline struct behind a pointer", (), CELL + BOX + "extern struct cell *p;\n"),
    ("inline struct in an array field", (), CELL + BOX + "struct other { struct cell items[2]; };\n"),
    # C the translation does not implement, or implements differently from upstream
    ("case label after default", (), body("int n = 0; switch (n) { default: n = 1; case 5: n = 2; }")),
    ("scalar compound literal", (), body("int *p = &(int){3};")),
    ("scalar compound literal, compat", ("--compat",), body("int *p = &(int){3};")),
    ("local array with an initialiser", (), body("int a[4] = {1};")),
    ("failed static assertion", (), '_Static_assert(sizeof(int) == 8, "int is eight bytes");\n' + SAMPLE),
    ("variadic definition", (), '[[rc::args("int<i32>")]] ' + RET0 + "\nint sample(int x, ...) { return 0; }\n"),
    ("variadic call", (), "extern int v(int,...);\n" + RET0 + "\nint sample(void) { return v(1); }\n"),
    ("syntax error", (), "int sample( {\n"),
]


class Refusals(unittest.TestCase):
    def test_refused(self):
        with tempfile.TemporaryDirectory(dir=REPO / ".tmp") as tmp:
            project = write_unbuilt_project(Path(tmp))
            # the feature suite's sources select their Lean annotations with this macro
            accepted = translate(project, SAMPLE, "-DREFINEDC_LEAN")
            self.assertEqual(accepted.returncode, 0, accepted.stdout)
            for name, options, source in REFUSED:
                with self.subTest(name=name):
                    result = translate(project, source, "-DREFINEDC_LEAN", *options)
                    self.assertEqual(result.returncode, 1, result.stdout)
                    self.assertEqual(list((project / "proofs/unit").glob("generated_*.lean")), [], name)

    def test_a_refusal_does_not_stop_the_next_source(self):
        # the refused source has no module directory yet; the source after it is still translated
        with tempfile.TemporaryDirectory(dir=REPO / ".tmp") as tmp:
            project = write_unbuilt_project(Path(tmp))
            (project / "first.c").write_text("int sample( {\n")
            (project / "unit.c").write_text(SAMPLE)
            result = run([str(TRANSLATOR), "first.c", "unit.c"], project)
            self.assertEqual(result.returncode, 1, result.stdout)
            self.assertTrue((project / "proofs/unit/generated_spec.lean").exists(), result.stdout)

    def test_each_mode_imports_its_library(self):
        with tempfile.TemporaryDirectory(dir=REPO / ".tmp") as tmp:
            project = write_unbuilt_project(Path(tmp))
            for options, library in (((), "import RefinedC "), (("--compat",), "import RefinedC.Compat ")):
                result = translate(project, SAMPLE, *options)
                self.assertEqual(result.returncode, 0, result.stdout)
                spec = (project / "proofs/unit/generated_spec.lean").read_text()
                self.assertTrue(spec.startswith(library), spec.splitlines()[0])


if __name__ == "__main__":
    (REPO / ".tmp").mkdir(exist_ok=True)
    unittest.main()
