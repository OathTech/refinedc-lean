# Small-consumer landing candidate

Branch: `feature/small-consumer-parity`, based on `d2693a5` on main.
Reviewed implementation and reporting: `560d4dc`. Status: full trust gate,
default reports, independent consumer and both pre-landing reviews passed.
Landed on local main by fast-forward after owner approval. Publication requires
separate approval. The approved candidate was `8bc7fcb`.

## Scope and architectural fit

The candidate corrects the place-continuation producer, ports list-membership
annotations through existing Lean tactics, and supplies shared reversal support.
`type_place_id` now spells the identity function as the lambda denoted by the
donor's ssreflect notation. The producer unfolds all three mutually recursive
host encoders; no special decoder case remains.

The reversal rule is in `CaesiumConsumer.LeanSupport.List`, imported by the
public consumer assembly after the clone, engine and carriers. It registers
the standard `List.reverse_cons` theorem in the existing rewrite database.
Together with the cloned append rules, it replaces the two source-specific
`reverse_cons_append` additions. This is explicitly Lean-specific library
support, not a new solver, a copied donor registration, or a carrier policy
change. Source annotations and generated imports of the old additions are
removed from both maintained consumers.

The small per-call cache in `liBetaIota` is retained after independent review. It avoids
repeated traversal of shared expressions while preserving reduction rules,
options and metadata. The measured gain and remaining failure are recorded in
[the performance findings](SMALL-CONSUMER-OBSTRUCTIONS.md). Further performance
work is parked on `investigation/list-client-performance` at `715151e`.

Semantics, C bodies, specifications, invariants, assumptions, dependency pins,
logical decomposition and resource limits remain unchanged. The generated-code
changes are source locations. Membership tactics remain source annotations;
there are no replacement handwritten C-function proofs.

## Coverage and limits

The revised result is 32 checked donor-source functions out of 33, with no
per-function additions, plus the separately counted owned alignment example.
The two newly accepted functions are `ptr_id_test` and `member`; the two
reversals were already checked and now use shared support. `sl_init` retains
the donor's manual-proof route. These categories do not claim identical donor
automation or a new full-corpus comparison.

The complete list client `test` remains generated and tracked but excluded from
accepted theorem roots. It still exceeds its original heartbeat budget. Its
membership annotation is ported, but that does not establish the whole theorem.

## Validation

The full trust gate passed for the implementation at
`a35112649c8881372ee7084e8e711375c33cb145`
(tree `23d2430905f787cb446267bb405c29e7eff5eb9e`): all required packages built,
all eight axiom censuses passed and all six theorem roots and their import
closures passed fresh kernel replay. This covers adequacy, execution soundness,
the accepted corpus (including quicksort, page-table proofs and libxml2), and
the small consumer. The subsequent `560d4dc` correction changes only the
nonblocking outcome report, not Lean code or generated inputs.

The run reproduced the 821 unique warning headers in the pinned generated
Cerberus and LemLib modules, with none outside those modules. The existing
exception in `CLAUDE.md` still applies; no warnings were suppressed. Reproduction:

```sh
CAPPED_MEM_MAX=16G scripts/check.sh
CAPPED_MEM_MAX=16G scripts/report.sh
```

All six default reports passed with the corrected outcome checker at `560d4dc`:
dependency boundaries, registration shapes, carrier failure boundaries, the
deliberate consumer refusal, generated-input drift and example-project outcomes.
The six example sources regenerate without tracked-file drift and match
`EXPECTED`: 32 donor-source proofs without per-function additions, the single
parked `test` timeout, and the separately counted owned alignment proof. Their
aggregate root also built, passed its census and freshly replayed. The nested
timeout cause is checked explicitly by the existing report.

Optional donor inventories, statement comparisons, differentials and frozen
automation diagnostics were not selected. No fresh full-corpus donor comparison
is claimed.

The independent consumer passed the original, renamed, source-edit and two
negative cases in [the tree-model recipe](../../../examples/tree-model/README.md).
It is pinned through a local Git transport to
`a35112649c8881372ee7084e8e711375c33cb145`. Each positive case checked three
theorems with standard axioms and fresh kernel replay. Both negative cases
exited 1 with zero checked theorems at their intended `Leftmost` obligations.
The edited source regenerated successfully, preserving the side proof and its
generated copy byte-for-byte. `leftmost_iff` has no axiom dependencies.

The consumer's dependency revisions and paths were checked: its Git clone,
transitive dependencies and copied build caches are private. Its dependencies
were acquired from explicit local transports, with caches primed from main and
the candidate's own frontend/CLI. This is an incremental local-Git integration
check, not a cold or remote-fetch setup test. No new gate is added.

## Independent review and disposition

Two independent reviewers examined `a351126` against `d2693a5`, then re-reviewed
the report correction at `560d4dc`. Both report no remaining actionable findings.
Their review covered architectural fit, reusable design, documentation and
contribution to the release, with unrestricted scope.

- A1 and B1 identified the same low-severity reporting error: the expected
  timeout matched only a generic nested-simplifier-error heading. The existing
  outcome report now carries the first nested cause from stderr and matches
  heartbeat exhaustion. Both reviewers independently confirmed that a timeout
  matches while an unrelated error or missing cause does not. No gate was added.
- Both reviewers independently compared cached and uncached reduction on shared
  expressions and binder/configuration variants. Results matched structurally;
  shared-redex probes showed substantially reduced work. These are focused
  diagnostics, not a whole-client performance claim. They support retaining
  the per-call cache without extending the parked performance effort.

Review probes also covered the new place/support tests, the existing
Reduction/Structural suites, standard-axiom dependencies and generated
code/specification preservation. One reviewer checked all four complete C
witnesses (`ptr_id_test`, `member`, `reverse`, `rev_append`). The reviewers did
not independently rerun the frontend, full trust gate, external consumer or
donor execution; integration results above are separate from their review.
