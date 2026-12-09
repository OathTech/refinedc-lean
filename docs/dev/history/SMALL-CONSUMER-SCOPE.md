# Small-consumer coverage and parity: proposed scope

Status: owner-approved scope, amended to finish the remaining non-performance
work while parking completion of the full list client. The landing target is
32 of 33 donor-source functions plus the separate owned alignment example;
`test` remains an explicit expected timeout. Implement shared reversal support
and retire both per-function additions. Retain useful, demonstrated local
performance gains subject to review, with no broader performance implementation.
The [performance findings](SMALL-CONSUMER-OBSTRUCTIONS.md) and local
`investigation/list-client-performance` branch preserve the investigation.
The original proposal below records the initial acceptance target; this
amendment supersedes its requirement to close `test`. Base:
`d2693a5` on main. This is a bounded increment of
[R2](AUTOMATION-DESIGN.md#r2--deliver-the-selected-architecture-and-migrate-accepted-proofs),
not completion of R2 or a release claim.

## Outcome and sequencing

Close the three remaining stopped proofs in the small consumer through a
representation correction and a port of the donor's annotation strategy. Then
establish the exact remaining work needed to remove the two reversal additions.
The first two changes should give 33 checked donor-source functions plus the
separate owned alignment example. Checked functions and donor automation parity
remain different claims.

This comes next because it completes an existing, bounded source suite and
exercises the public generated-proof path. The work preserves the reasoning
spine already tested by quicksort, nested bitfields and `ptrs2`. The reifier's
representation contract and ordinary list facts remain useful if engine
implementation changes later. It does not depend on the separately proposed
registration/import-isolation migration. That migration remains the next
architectural scope; this increment does not expand into a general solver.

The recorded, fully validated baseline is in
[the previous landing](LANDING-REASONING-SPINE.md). Its small consumer has:

| Category | Current result | Proposed result |
|---|---|---|
| Donor-source functions | 28 ordinary closures, 2 with additions, 3 stopped | All 33 checked, with proof provenance reported separately |
| Remaining stops | `ptr_id_test`, `member`, `test` | Complete generated proofs, at existing budgets |
| Reversals | Both check using `reverse_cons_append` | Diagnose the missing shared support; no promised retirement in this scope |
| Owned alignment example | 1 checked | Preserved, outside the donor count |

`sl_init` remains the port of the donor's manual proof. Successful annotation
ports do not imply every function is automatically proved without annotations.
The older 206/296 corpus figure is historical; no fresh full-corpus comparison
is part of this proposal. The baseline above has not been rerun for this
documentation-only proposal.

## 1. Correct the expression-wrapper round trip

Witness: unchanged generated `ptr_id_test`. The existing call reifier in
`CaesiumIris/CaesiumIris/tactics.lean` sends argument lists to `W.of_expr_list`,
which accepts syntactic nil/cons but rejects the `W.to_expr_list` produced by
the wrapper encoder. This is a representation boundary between existing
components, not a missing pointer rule or arithmetic capability.

First reproduce the complete failure and inspect the conversion boundary.
Correct only handling of this existing encoded list form, using the current
wrapper equations (`to_expr_list_eq_map` where useful) and existing expression
equality/conversion machinery. The implementation may use a local decoding or
normalization step; its correctness must follow from the wrapper equations,
not from recognizing the test program. Do not prescribe a new normalizer before
examining the caller's proof requirements.

Preserve argument order, evaluation structure, all expression payloads and
existing handling of opaque expressions. Unrecognized list structure must still
fail explicitly. Do not broaden reduction arbitrarily, guess unresolved inputs,
or change the expression datatype, semantics, substitution strategy or solver.

Acceptance: the complete generated theorem checks without edits to its C body,
specification, annotations or proof script. Add a focused regression for the
mixed address/arithmetic wrapper list, an ordinary literal-list control and an
unsupported-list refusal. Check the round trip by kernel-accepted expression
equality, including order, not just successful reifier execution. Exercise other
existing list-bearing constructors affected by the same helper with small
controls; avoid a large enumerative matrix. Retain complete `ptr_id`, `ptrs2`
and existing substitution/reification controls.

Likely production surface: `CaesiumIris/CaesiumIris/tactics.lean`, its
correspondence entry, and focused fixtures in the existing test structure. A
different shared primitive defect discovered downstream is reported separately
before enlarging this scope.

## 2. Port the list-membership annotations

Witnesses: complete generated `member` and `test` from `t03_list.c`. Both stop at
the unimplemented `set_unfold` tactic in an existing annotation hole. This is
missing ported support; a stopped proof is not by itself a solver bug.

Replace those holes with Lean compositions that preserve the donor's strategy:
expose list-membership equations, use the invariant relating the original list
to the current suffix, and discharge the resulting logical/arithmetic facts
through existing facilities. Existing `simpl_in_nil`, `simpl_in_cons` and
Lean's list lemmas already provide the mathematical facts. Reuse them before
adding anything. The known branches include matching head, unequal head and
empty suffix; `test` also exercises calls and membership after reversal.

Keep the strategy in source annotations. Only add ordinary reusable lemmas or
small tactic compositions if actual residual obligations require them; explain
their donor correspondence and distinguish any additional Lean support. Do not
implement a generic `set_unfold`/setoid runtime, populate the parked set-solver
hook, add a solver profile, or write replacement per-function Lean proofs.
No C body, specification, invariant or assumption weakening is permitted.

Edit both maintained annotated sources:
`AilToCaesium/examples-lean/tutorial/t03_list.c` and
`examples-consumer/src/t03_list.c`. Regenerate both consumers rather than editing
generated files. Porting a tactic hole is expected to change proof text;
generated theorem statements and logical obligations must retain their meaning.

Acceptance: both complete functions check with their current limits, along with
the remaining ten list functions. A focused false membership claim remains
unproved; the check must distinguish ordinary inability from an unrelated error
or timeout. Record new lemmas/imports as author obligations if they exceed a
translation of the donor's existing annotation, rather than silently counting
them as parity.

## 3. Diagnose reversal support; keep extension approval separate

`reverse` and `rev_append` already check. Their extra source annotation applies
`reverse_cons_append`, proved from `List.reverse_cons` and associativity. The
recorded donor comparison says its normalizer closes that identity directly;
the port's simplification leaves reverse of a cons folded. Moving the same lemma
to another file does not establish automation parity.

After steps 1 and 2, reproduce each complete proof with its own extra lemma
annotation removed in scratch inputs. Identify where the existing donor-shaped
simplification path loses the required equation, and inspect existing rewrite
registration before proposing support. Distinguish an omitted/correctable
counterpart from a new normalization policy. Preserve both current checked
proofs while investigating.

Deliver a short diagnosis with the failing obligation, relevant donor/Lean
boundary, proposed shared location and controls. This proposal authorizes
diagnosis only for this step: it does not authorize changing frozen carrier
behavior, adding a normalization policy, or retiring the additions on an
unreviewed rationale. Bring the concrete repair or extension scope back to the
owner. That decision can then finish the parity milestone without concealing
remaining author burden in this coverage increment.

## Integration and validation

Implement steps 1 and 2 as separately reviewable commits, followed by the
reversal diagnosis and one integration review. If a complete theorem exposes a
dependency outside this scope, report the exact obstruction and proposed change;
do not accumulate speculative workarounds or increase proof resource limits.
Engine/carrier design remains frozen. Semantics, A1/B1 policies, dependency pins,
logical rules, search scheduling and registration defaults remain unchanged.

Before proof work, build current dependencies in this worktree; privately primed
caches are not evidence of current sources. Provision this worktree's own
frontend/opam switch using [SETUP](../../SETUP.md) before regeneration. Reuse local
source acquisition where available; do not share mutable state or change global
configuration. Planning/review needs neither provisioning nor a heavy build.

Add all newly accepted proof modules to both consumer theorem roots and the
corpus build list: `examples-consumer/Theorems.lean`,
`CaesiumConsumer/CaesiumConsumer/Theorems.lean` and
`CaesiumConsumer/lakefile.toml`. Update `examples-consumer/EXPECTED`, its README,
and relevant correspondence/provenance notes only after actual full-proof
acceptance. Remove stale source comments about unavailable annotations.

Review source/spec/invariant/assumption changes against the base and pinned
donor source where available; distinguish source comparison from donor
execution. Regenerate the corpus with:

```sh
scripts/check-consumer-input.sh --refresh tutorial/t03_list.c examples/pointers.c
```

Regenerate/check the small consumer through `scripts/refinedc-lean check` from
its project, followed by `examples-consumer/check.sh`. Confirm any generated
code differences are source-location metadata rather than changed C semantics.

Use targeted builds and complete witnesses during development. At the proposed
landing, run the existing `scripts/check.sh` trust gate (build, axiom census and
fresh kernel replay) and `scripts/report.sh` reports with a deliberate memory
cap. Reports stay nonblocking speedbumps; introduce no new gate. Preserve
quicksort/append/partition, both accepted page-table proofs, `ptrs2`, and the
existing accepted corpus, including libxml2. Run the documented independent
tree consumer against the candidate, including renaming, source regeneration
and both negative controls, using private dependencies and
[its existing recipe](../../../examples/tree-model/README.md).

The landing review should assess architecture, reusable design, documentation
and contribution to the release, with unrestricted scope. Report full-proof
counts, added author obligations, trust results, failures and unrun comparisons
separately. Full small-consumer coverage is success for steps 1 and 2; unchanged
reversal additions mean automation parity is still incomplete. Main landing and
publication each still need explicit owner approval.

## Scope review

Two independent reviewers examined scope commit `a92d41f` against the code,
plans and existing validation evidence. Both reported no findings requiring
revision and recommended submitting this scope for owner approval. One also
compared the relevant pinned donor source; neither ran builds or proof probes.

Both judged the representation correction and annotation port consistent with
the retained architecture, the sequencing independent of registration migration,
and the reversal boundary and coverage/provenance claims appropriately scoped.
The remaining feasibility question is complete closure: either first repair
could expose further obligations. The complete-theorem acceptance and explicit
rescoping requirements above govern that outcome; review is not proof of it.

The owner approved executing this scope and requested pre-landing review followed
by a separate landing decision. Work outside the scope requires discussion.
