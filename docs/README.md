# Documentation

| Document | What it tells you |
| --- | --- |
| [SETUP.md](SETUP.md) | How to build the library and the C frontend, check a first function in a project of your own, and inspect which C program was checked. |
| [WRITING-LEAN.md](WRITING-LEAN.md) | How to write a type, a typing rule, a function, its specification and its proof by hand in Lean, around one checked file. |
| [PUBLIC-ALPHA.md](PUBLIC-ALPHA.md) | Known limits and open items: known wrong results, limits and missing pieces. Read it before relying on a result. |
| [UPSTREAM-REPORTS.md](UPSTREAM-REPORTS.md) | The upstream RefinedC revision this port follows, and how to run the comparisons with it. |
| [upstream-baseline.md](upstream-baseline.md) | Upstream RefinedC's own outcome on each of its example sources, with this port's outcome beside it as first measured. |
| [PACKAGING-DESIGN.md](PACKAGING-DESIGN.md) | A dated record (2026-11-25) of the packaging design: who uses the project, and why it is one Lake package that a project requires. The user flow it describes was replaced on 2026-12-03; the note at its top says so, and the current flow is in SETUP.md. |
| [licenses/](licenses/) | The texts of the licences of third-party material. [NOTICE.md](../NOTICE.md) says which applies where. |

Documentation that sits with what it describes:

| Topic | Where |
| --- | --- |
| A first example | [examples/project](../examples/project/README.md), and the other [examples](../examples/README.md) |
| A recursive data structure with your own model and lemmas | [examples/tree-model](../examples/tree-model/README.md) |
| Small examples of one annotation or construct | [tests/features](../tests/features/README.md), with the outcome of each case in [COVERAGE.md](../tests/features/COVERAGE.md) |
| The library and its layers | [RefinedC](../RefinedC/README.md) |
| The upstream examples and their proofs | [RefinedCExamples](../RefinedCExamples/README.md) |
| What adequacy states | [RefinedC/Adequacy](../RefinedC/Adequacy/README.md) |
| How the semantics corresponds to upstream Caesium, declaration by declaration | [RefinedC/Caesium/CORRESPONDENCE.md](../RefinedC/Caesium/CORRESPONDENCE.md) |
| Coq library names and their Lean counterparts | [RefinedC/Caesium/COUNTERPART-DICTIONARY.md](../RefinedC/Caesium/COUNTERPART-DICTIONARY.md) |
| How C is translated, and where the translation departs from upstream's frontend | [frontend/NORMALISATION.md](../frontend/NORMALISATION.md), [frontend/SYNTAX-MAP.md](../frontend/SYNTAX-MAP.md), [frontend/LEAN-PRINTER.md](../frontend/LEAN-PRINTER.md) |
| The scripts | [scripts](../scripts/README.md) |

Development records and plans (charters, review findings, investigations and
history) are in [dev/](dev/README.md). They are not user documentation.
