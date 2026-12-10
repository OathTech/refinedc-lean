# Examples

- [`project/`](project/README.md): a complete user
  project and the place to start: `lake exe refinedc-frontend src/example.c`
  from that directory translates two functions, and `lake build` checks
  their proofs.
- [`tree-model/`](tree-model/README.md): a tutorial on a recursive data
  structure, with a model and side lemmas written by the author.
- [`scheduler-parameters/`](scheduler-parameters/README.md): three small
  examples of model parameters.
- [`libxml2/`](libxml2/README.md): a case study on a real library. A small
  client is proved against a contract for five libxml2 functions; the real
  bodies of the three element accessors are proved against it, and the
  contracts of `xmlReadMemory` and `xmlFreeDoc` are assumed.

For a small example of one annotation, search the feature suite in
[`../tests/features/`](../tests/features/README.md): about 300 one-feature
cases, listed with their outcomes in `cases.tsv`.

The upstream RefinedC examples themselves are the corpus, in
[`../RefinedCExamples/`](../RefinedCExamples/README.md).

To write your own, start a package with `lake new` and add one requirement
([setup guide](../docs/SETUP.md#your-own-project)).

Nothing under `examples/` is part of the repository's trust check, which
covers the root package only. `scripts/report.sh` runs `project/check.sh` as
a report: it translates the project's sources, builds, and sees the one
expected stop (ownership of the array is missing from the contract). Each example is an ordinary Lake package that
requires this repository by path (`../../frontend`); a package elsewhere
writes the same requirement with its own path or a git URL.
