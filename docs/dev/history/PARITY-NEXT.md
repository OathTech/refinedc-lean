# Approved upstream-parity arithmetic scope

Scope after the multiset landing on local main `d308e47`, whose code candidate
is `afe5765`. The original planning branch changes documentation only.

[USER] 2026-11-17: implement this bounded arithmetic increment on a feature
branch, including the two complete generated proofs and the four separately
validated promotions. The scoped native normalization adaptation is authorized;
broader machinery, changed contracts/import policy or larger budgets still
require discussion. Landing and publication require separate approval.

[AGENT] 2026-11-17: recommend a bounded Lean-specific ground-bound normalization
increment, completing `examples/tagged_ptr/tag_of` and
`linux/casestudies/pgtable/BIT`, before the scheduler family port. Fresh failures
and definitionally equal literal controls isolate a concrete representation
gap. The existing native arithmetic boundary and kernel reduction offer a
bounded implementation candidate; the scheduler still has an unestablished
parameter-flow boundary and substantial side-library work.

Implementation and current validation are recorded in [GROUND-BOUNDS](GROUND-BOUNDS.md).
The evidence below is the pre-implementation baseline on `d308e47`.

## Planning baseline

The accepted Consumer root contains 217 identities from the 296 intended
upstream body theorems. Four further proofs passed the November 14 refresh but
are still outside accepted roots. That older 220/296 successful-elaboration
measurement is not a fresh result for the landed instance boundary.

Read-only checks on landed main give these results:

| Check | Result |
| --- | --- |
| Unchanged complete `tag_of` proof | FAIL: `refined_solver: No matching clauses for match`. |
| Unchanged complete `BIT` proof | FAIL: `i ≤ max_int u64`, with `0 ≤ i < 64`, signed-input bounds and the shift-range implication present. |
| Existing full-context diagnostic module | PASS: the original arithmetic goals remain unsolved; definitionally equal literal targets close. Independent-exponent, signed-bound and false-goal controls retain their expected behavior. Printed headline axioms are standard only. |

Reproduce without modifying generated files:

```bash
CAPPED_MEM_MAX=8G scripts/caesium-consumer-lake.sh env lean -DautoImplicit=false \
  refinedc_lean/examples/tagged_ptr/generated_proof_tag_of.lean
CAPPED_MEM_MAX=8G scripts/caesium-consumer-lake.sh env lean -DautoImplicit=false \
  refinedc_lean/linux/casestudies/pgtable/generated_proof_BIT.lean
CAPPED_MEM_MAX=8G scripts/caesium-consumer-lake.sh env lean -DautoImplicit=false \
  ../scripts/probes/automation-frontier.lean
```

The first two commands fail on that baseline. The third checked diagnostic
controls; it proves neither complete function and received no new fresh-replay
claim in this planning pass. No full corpus sweep was rerun. The probe has since
been updated to check direct arithmetic success; use the baseline revision to
reproduce its original failure guards and literal controls.

## Scope and architectural boundary

The donor `theories/lithium/solvers.v:222` itself selects natural multiplication
and shifts in `reduce_closed_Z`; the Lean port matches it. Its omission of
powers is **not a defect in that cloned routine**. The proposed work is a
separately identified Lean adaptation for the integer-exponent `Caesium.Z.pow`
representation before native arithmetic reasoning. Preserve its negative-exponent
semantics as well as ordinary powers and signed bounds.

1. Review placement at the existing native arithmetic boundary. `liaCarrier`
   already prepares representations before `lia`, then `omega`; assess that
   boundary before choosing the adaptation's placement.
   Reuse kernel reduction or proved equalities for closed expressions. Leave
   powers with non-closed operands unevaluated, while allowing closed power
   subterms inside symbolic bounds to normalize. Preserve solver order and the
   donor selector. No global hook
   override, per-function literal substitution or new arithmetic backend.
2. Close both entire regenerated body proofs under unchanged source contracts
   and budgets. Add focused signed-bound, independent-exponent, negative-exponent,
   open-term and false-goal controls. Keep the adaptation in the Lean-specific
   implementation and document its correspondence boundary.
3. Run the existing build, axiom and fresh-replay gate, plus source/regeneration
   reports and unrestricted independent review. A solved diagnostic or a moved
   first failure does not meet acceptance. Inspect the other four historically
   grouped arithmetic failures only afterward; any further closures must be
   observed, not inferred from the category count.

The owner approval above authorizes this native adaptation; the standing
narrow-fix exception alone would not. The independent design review assesses
placement at the native arithmetic boundary before implementation. Stop for
discussion if it needs broader machinery, changed contracts, import-policy
changes or larger resource budgets, or if completing the pair reveals unrelated
obstructions. This normalization boundary and its proof-producing contract
remain useful if the search engine changes.

The four previously discovered successes can accompany the next approved
candidate after regeneration and trust checks: `examples/reverse/test`,
`examples/tests/test1`, `examples/tests/test_bits`, and
`tutorial/VerifyThis/t04_loops/reverse_2`. Count these as acceptance promotions,
separately from newly solved functions.

## Following targets and independent review

The [parameter-flow checkpoint](../../../examples/scheduler-parameters/README.md)
checked how classifiers and bounds cross calls. The [scheduler port](../SCHEDULER-CHARTER.md)
now covers all twenty annotated bodies. The consumer links initialization,
dequeue and outer polling to their internal callees. Eighteen body proofs use
the standard budget. The charter records the two measured limits and the
external contracts the clients retain. The next independent family is the tree
and tree-set tutorials, starting with `tutorial/t08_tree/member_rec`.

The arithmetic increment is recorded above. Engine redesign,
performance implementation and whole-libxml2 work remain separate; consumer
result reliability and frontend implementation consistency remain release
requirements, not completed work.

An unrestricted independent roadmap reviewer recommended this sequencing after
source inspection, then accepted the fresh evidence and the distinction between
the cloned selector and the proposed native adaptation. The review supports a
bounded proposal; it does not establish that both complete functions already
close or supply owner approval for implementation. The draft review accepted
the scope with two wording findings, both corrected: placement language no
longer suggests editing the cloned selector, and the open-term restriction
explicitly permits closed power subterms inside symbolic bounds. No review
finding remains outstanding.
