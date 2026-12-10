# RefinedCExamples: upstream RefinedC's examples with Lean annotations

The C sources of upstream RefinedC's `examples/`, `tutorial/` and `linux/`
directories, annotated for this port: the `rc::` annotations are RefinedC's,
with Coq terms rewritten as Lean terms. Upstream's headers are in the
`include/` directories beside the sources that use them
(`linux/pkvm/include`, `examples/scheduler/include`), and four are beside
their sources (`examples/btree.h`, `tutorial/list.h`, `tutorial/talloc.h`,
`tutorial/talloc_internal.h`); the headers the tool
supplies are in `../RefinedC/include/`. `libxml2/surface/` holds four libxml2 functions and `extra/` two
sources of this port (a deliberate stop and a side-file demonstration);
neither is upstream material.

Material here keeps its original licence. The sources under `linux/` derive
from Linux and are GPL-2.0-only; [NOTICE.md](../NOTICE.md) lists the rest.

## Layout

Each source has its generated Lean in the directory named after it. For
`tutorial/t01_basic.c` the directory `tutorial/t01_basic/` holds
`generated_code.lean`, `generated_spec.lean` and one
`generated_proof_<function>.lean` per function. Do not edit those files: edit
the C source and regenerate.

A proof module is built, and checked by `lake check`, when `../RefinedCExamples.lean` imports it; one that the
root does not import is open, or is the one-line module of a function with no theorem (27: `rc::trust_me`, skipped
or unannotated). `PROOFS.tsv` lists the built and the open ones (below), not those 27.

A side file, hand-written Lean that a source imports with `rc::import`, lives
in the same generated directory, as RefinedC's does. For example
`tutorial/t08_tree/t08_tree_extra.lean` is the side file of
`tutorial/t08_tree.c`. Regenerating leaves side files alone. A source's
`<name>_extra.lean` ports upstream's side file. A new lemma, hint or instance
beyond upstream's goes in `<name>_addition.lean` beside it, so that results
obtained with additions can be told from results obtained as upstream obtains
them. Three places hold additions under other names:
`tutorial/quicksort_solution/list_proofs.lean`, `examples/btree/btree_extra.lean`
and the scheduler's side files. `SchedulerClient.lean` and
`SchedulerLink.lean`, at the top of this directory, are hand-written modules
about the scheduler.

This directory is the library `RefinedCExamples` of the repository's one Lake
package. The module `RefinedCExamples.tutorial.t01_basic.generated_spec` is
the file `tutorial/t01_basic/generated_spec.lean`.

## Working here

- Regenerate after changing a source:
  `scripts/reports/corpus-drift.sh --refresh tutorial/t01_basic.c`.
- Check that every committed module is what the frontend prints:
  `scripts/reports/corpus-drift.sh` (also run by
  `scripts/check-frontend.sh`).
- Build: `lake build`, or name one module
  (`lake build RefinedCExamples.tutorial.t01_basic.generated_spec`).
- `recipe.env` in a directory gives per-function heartbeat budgets for its
  sources, each with its measured reason.
- `EXPECTED-REFUSALS` lists the sources the frontend is expected to refuse.

To add a source, put it beside its upstream neighbours, regenerate, and
import its code and specification modules, and the proof modules that build,
in `../RefinedCExamples.lean`.

## How each proof relates to upstream's

`PROOFS.tsv` has one row for each function theorem of upstream's examples and one for each proof module here that
upstream does not have. `scripts/reports/proof-table.py` computes it from the tree: the root's imports, the open-stops
table, the `recipe.env` budgets and the budget beside a hand-written proof, and a comparison of each source's annotations and side files with upstream's. The
table's header gives the rules. `scripts/report.sh` fails when the committed table differs from the tree.

Of upstream's 296 theorems, 257 are built, 38 are open and 1 (`tutorial/lithium.c`) is not ported. The 257 by route:

| Route | Proofs | Meaning |
|---|---|---|
| `upstream-script` | 205 | upstream's generated script, with upstream's holes and contract |
| `reverified` | 20 | the contract or the loop invariants differ from upstream's |
| `lean-support` | 11 | needs an extension module of `RefinedC.LeanSupport`, or `RefinedC.Lithium.Multiset`, which its source names |
| `addition` | 10 | the source uses a side-file declaration that upstream does not have |
| `lean-hole` | 10 | an `rc::tactics` or `rc::lemmas` item is written with other tactics or lemmas than upstream's |
| `manual` | 1 | `rc::manual_proof`, as upstream's is |

Only the first row is "proved as upstream proves it". The comparison has limits, stated in the header: the Coq and
Lean terms inside `{...}` and `[...]` are not compared, a hole counts as upstream's when it has upstream's words, and
additions are found per source. `PROOFS-ALLOW.tsv` withdraws a class by hand in four entries, each with its reason; three name one function and one names every function of `btree.c`.
`SUPPORT-NEEDED.tsv` lists the proofs measured to stop without the extension module their source names.

The scheduler's 20 proofs (`examples/scheduler/src/fdsched.c`) are re-verifications. Their contracts take a model of
packet arrivals as a parameter where upstream's rest on four axioms, some loop invariants are changed, two proof files
and three other side files have no upstream counterpart, and the side files register simplification instances and
subsumption rules upstream does not have. The frontend refuses the source (`EXPECTED-REFUSALS`), so these proof modules
are stored and cannot be regenerated; they are built and checked like the others, and their status in the table is
`stored`.

The root also imports six proofs of this port's own sources (`extra/`, `libxml2/`): 263 proof modules in all, each
stating one theorem.

## What is checked

A proof is built, and replayed by `lake check`, when the root module
`../RefinedCExamples.lean` imports it. Each imported
`generated_proof_<f>.lean` proves `type_<f>` by the generated script. A proof
module that the root does not import is open, or is the one-line module of a
function with no theorem (27 of them): `PROOFS.tsv` lists the built and the
open ones, and
`scripts/reports/corpus-open-stops.tsv` gives the reason each open proof
stops.

The corpus is translated in the upstream-compatible mode (`compat = true` in `rc-project.toml`): its
sources are translated as upstream RefinedC translates them (one, the
scheduler's, is refused where upstream accepts it), and every
generated specification module begins with `import RefinedC.Compat`, the port
without its extensions, so the extensions a default-mode project has are off. A
source that needs one says so with an explicit line, for instance
`//@rc::import GroundBounds from RefinedC.LeanSupport (for proofs only)`:
that line is the record that the source's proofs are not all proved as
upstream proves them. A proof whose source names an extension
(`RefinedC.LeanSupport.List`, `RefinedC.LeanSupport.GroundBounds`,
`RefinedC.LeanSupport.PointerComparison`, `RefinedC.LeanSupport.BytewiseAlive`,
`RefinedC.LeanSupport.BoolArith`, `RefinedC.LeanSupport.ArithShift` or `RefinedC.Lithium.Multiset`) is proved
with Lean support.

A theorem here is about Caesium, which is the same in both modes and has two
departures from upstream's: the signed-remainder rule (A1) and arithmetic right
shift of negative values (B1), described in the
[root README](../README.md#checks-and-current-limits).

Some proofs take a route other than upstream's script unchanged:

- The scheduler (`examples/scheduler/`). Its twenty proofs are a
  re-verification under changed contracts: the contracts are parameterised by
  a model where upstream assumes four axioms, loop invariants differ, and
  Lean-only simplification and subsumption rules steer the search. The
  frontend refuses `fdsched.c` (`EXPECTED-REFUSALS`), so its stored proof
  modules are checked but cannot be regenerated.
- Quicksort (`tutorial/quicksort_solution.c`). The annotations keep
  upstream's decomposition. `tutorial/quicksort_solution/list_proofs.lean`
  holds upstream's three mathematical lemmas and two small Lean adapters that
  transport bounds through permutations.
- The page-table case study (`linux/casestudies/pgtable.c`). The theorem of
  `kvm_pte_table` keeps its stated assumptions about `BIT`, `FIELD_GET` and
  `kvm_pte_valid`; it does not verify every helper body.
- `extra/t01_stop.c` is a deliberate stop: its proof module does not build,
  and it is not imported.
