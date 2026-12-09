# Iris update assessment

Assessment date: 2026-11-16. RefinedC baseline: `8c5a242`.

This records the initial dependency experiment at `50f83e4`. At that point only
the pins changed: no RefinedC source, generated proof, resource limit or trust
policy changed. The subsequent integration is described in
[the landing report](LANDING-IRIS-UPDATE.md).

## Initial recommendation

Adopt this update as a bounded dependency integration when needed, with warning
fixes in handwritten proofs and the proof generator, followed by the normal trust
gate and independent review. Do not make it a prerequisite for the multiset or
scheduler charters, and do not reopen the parked performance implementation on
its account. The update supplies useful proof infrastructure, but no demonstrated
increase in our upstream example coverage.

[AGENT] 2026-11-16: keep the experimental repin separate from the parity planning
candidate and main. The selected proofs remain valid, but newly activated linters
expose existing redundant tactics; adoption has not passed the full project gate.

## What changed upstream

The existing pin is `9a4ae0df7ea421267d6cbed9496a3845dd14e1e1` (October 19).
The fetched master is `8293092f09bd32ec60640f4267e7b7cd98bfe024` (November 5),
11 commits ahead. Both use Lean 4.35.0 and identical Iris external dependency
manifests. The experiment updates the two direct Iris requirements and all twelve
committed package manifests that record their resolution.

| Change | Relevance here |
| --- | --- |
| Nonexpansiveness lemmas registered as instances; new `ne_of_discrete` | Automatic discharge of structural obligations, including arbitrary functions from discrete OFEs. This follows the existing logical architecture and survives changes to our search engine. |
| `local bi PROP`, `bi%`, `local stepindex`, `@[indexed]` | Lean-native notation/elaboration that reduces explicit logical-model parameters. Useful to evaluate when authoring model support; it does not supply our scheduler model or establish that recursive translated types will elaborate. |
| `precompileLibrary = true` for Iris | Native execution of imported metaprograms is available through Lake. Potential wall-time benefit, not an established performance improvement in this investigation. Also changes which dependency initializers run. |
| HeapLang binary operators made left-associative | Fixes Iris's example language; does not change Caesium's C semantics. |
| Benchmark and CI updates | Upstream maintenance; no new RefinedC solver capability. |

`Iris/Iris/Std` is unchanged. In particular, the multiset carrier and laws needed
by our charter were already available at the old pin. ProofMode changes on master
principally concern annotations and nonexpansiveness support, not a replacement
for Lithium search. The fixpoint induction interfaces drop a redundant properness
premise; no direct use of the affected names was found in our source.

The fetched remote also has unmerged fixpoint experiments. Those are separate
from master, were not validated here, and are not a basis for changing our roadmap.

## Validation and limitations

- Independent worktree dependency check passed. Main's checkout and Iris pin remain
  unchanged.
- The consumer assembly built successfully with the new pin.
- Four existing proof witnesses compiled unchanged: quicksort, `kvm_pte_table`,
  `ptrs2`, and list `member`. Their headline theorems depend only on `propext`,
  `Classical.choice`, and `Quot.sound`. Fresh kernel replay of an audit module
  importing all four and the new nonexpansiveness probe passed.
- The following probe fails instance synthesis at the old pin, succeeds at the
  new pin, and has no axioms at the new pin:

  ```lean
  import Iris.Algebra.OFE
  open Iris OFE
  theorem discreteMap {A B : Type} [OFE A] [Discrete A] [OFE B] (f : A → B) :
      NonExpansive f := inferInstance
  #print axioms discreteMap
  ```

- The unchanged list-client `tutorial/t03_list/test` still exceeds its 200,000
  heartbeat budget, both in plain direct Lean checking and with Lake's native
  plugins initialized. No increased budget, solver change
  or performance patch was used. This is a failed proof, not a new accepted root.
- Builds reported **38 distinct warning locations** across seven files: six in
  `Caesium/int_type`, `CaesiumIris/Atomic`, and `CaesiumLithium/base`; 32 in the four
  generated proof witnesses. These are unnecessary `<;>` and unreachable tactics.
  This is not a warning-clean update.

The warning mechanism is dependency plugin initialization. Lake's generated
`int_type.setup.json` loads Lake, Batteries, Qq and Iris native plugins with the new
precompiled Iris library. Plain `lake env lean` on `int_type.lean` and Lithium's
`base.lean` emits no warnings with either pin. Initializing just the Lake and
Batteries plugins reproduces the `int_type` warning. Batteries' corresponding
linters default to enabled. Enabling Lean's equivalent extra linters at the old
pin also reproduces all four warnings in `int_type` and Lithium `base`. Thus these
warnings do not demonstrate that new Iris instances solved those proofs earlier.

The initial recommendation was to correct generated redundancy in the generator.
Integration review subsequently distinguished structurally redundant steps from
the generic donor template, whose conditional execution needs a documented,
declaration-scoped linter exception; see the landing report. A full corpus refresh, frontend validation and the full
project trust gate were not run for this dependency experiment. The four witnesses
are a compatibility sample, not a corpus-wide regression result.

## Reproduction

Use `scripts/new-worktree.sh` and `docs/SETUP.md` for independent dependencies.
Compare the two Iris revisions above; this branch records the new pin. Commands
below use the repository wrapper, which applies `capped` when available.

```sh
python3 scripts/setup-lean-deps.py --check
scripts/caesium-consumer-lake.sh build +CaesiumConsumer
scripts/caesium-consumer-lake.sh build \
  +refinedc_lean.tutorial.quicksort_solution.generated_proof_quicksort \
  +refinedc_lean.linux.casestudies.pgtable.generated_proof_kvm_pte_table \
  +refinedc_lean.examples.pointers.generated_proof_ptrs2 \
  +refinedc_lean.tutorial.t03_list.generated_proof_member
scripts/caesium-consumer-lake.sh env lean -DautoImplicit=false \
  refinedc_lean/tutorial/t03_list/generated_proof_test.lean
```

The last command is expected to fail. That source is deliberately not a scheduled
Lake module; `lake build +...generated_proof_test` reports an unknown module.

For the axiom check, create a scratch module importing the four witness modules,
include the probe above, and print axioms of their `type_quicksort`,
`type_kvm_pte_table`, `type_ptrs2`, and `type_member` theorems. Compile it with
`lake env lean -R <scratch> -o <scratch>/Audit.olean <scratch>/Audit.lean`, then add
the scratch directory to `LEAN_PATH` inside `lake env` and run
`leanchecker --fresh Audit`. Use the cap wrapper for both operations.

For the warning comparison at the old pin, run the consumer wrapper's `env lean`
with `-DautoImplicit=false -Dlinter.extra.unreachableTactic=true
-Dlinter.extra.unnecessarySeqFocus=true` on `../Caesium/Caesium/int_type.lean` and
`../CaesiumLithium/CaesiumLithium/base.lean`. At the new pin, read the `plugins`
array of `Caesium/.lake/build/ir/Caesium/int_type.setup.json` and pass its paths in
order with `--plugin` to the same direct Lean command; the first two plugins alone
suffice to reproduce the `int_type` warning. This also permits a list-client probe
with the native plugins initialized, without changing its source or scheduling it.
