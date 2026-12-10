# CaesiumHarness

The execution harness: it runs a translated C program with Caesium's
executable stepper, so that the outcome can be compared with the Cerberus
driver's on the same program. It is a library of the `frontend/` package,
beside `RefinedCFrontend`, and uses the `RefinedC.Caesium` layer of the
`RefinedC` package.

- `SyntaxMap.lean` maps the frontend's output syntax (`CoqAst`) into Caesium
  terms. [SYNTAX-MAP.md](../SYNTAX-MAP.md) describes the mapping.
- `Synth.lean`, `Globals.lean` and `Requires.lean` prepare a program to run;
  `Load.lean` reads the frontend's output; `Harness.lean` runs it.
- `LeanQuote.lean` and `SExp.lean` print mapped Caesium terms, as Lean and as
  S-expressions, for comparison with the generated code and with upstream
  RefinedC's.

The executables are `caesium-harness`, `caesium-map-sexp` and
`caesium-map-lean`. Build them after the frontend setup of
[the setup guide](../../docs/SETUP.md#build-the-library):

```sh
source scripts/env.sh
(cd frontend && cap lake build)
```

What an outcome means. The stepper is proved sound one step at a time
(`RefinedC.Caesium.Exec.step_sound`): a step it takes is a step of Caesium's
relation under an evaluation context, or a hook's step. There is no
completeness theorem and no theorem about a whole run, and the stepper runs
one thread. So `RETURN v` is backed step by step when no hook ran, while
`STUCK rule: …` reports that the stepper found no step for that redex and is
not a proof that Caesium has none. The hooks (`malloc`, `free`, `memcpy` and
the others in `Harness.lean`) are the harness's own semantics for functions
without a body. They are not Caesium steps, and `STUCK <hook>: refused` is a
hook's refusal. `ALLOC-FAILED` is Caesium's allocation-failure state
(`AllocFailS`, `CallFailS`), reached when the stepper's allocator refuses a
block. It is not stuck.

The harness is a tool. No proof depends on it, and `lake check` at the
repository root does not replay it. The programs it is run on are in
[`../tests/differential`](../tests/differential), and
[upstream reports](../../docs/UPSTREAM-REPORTS.md) says how to run the
comparisons (`scripts/report.sh --differentials`, and by hand
`scripts/upstream/check-differential.sh` for those programs).
