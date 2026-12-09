# Tests

- [`features/`](features/README.md): about 300 one-feature C cases, each run
  through this port and through upstream RefinedC. `cases.tsv` lists each
  case and its outcome; `run.py` runs them, by hand. Add a case here when a C
  construct or annotation gains or loses support.
- [`cli/`](cli/README.md): the controls that drive `refinedc-frontend` and
  `lake build` on small sources: false contracts that must fail to build, and sources
  that must be refused. `scripts/check-frontend.sh` runs them. A closed
  false result gets a control or a line of the refusal table.
- [`upstream-reference/`](upstream-reference/README.md): upstream RefinedC's
  generated Coq for the example sources, which the frontend comparison reads.
  Regenerate it, never edit it.

Tests of Lean code are Lean modules: the library's are in `../RefinedCTest/`
(`lake test` builds them), and the frontend's inputs are in
`../frontend/tests/`.
