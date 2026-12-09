# Pointer proof: let-value conversion cost

Status: corrected, independently reviewed and landed on local main with candidate
`529eb36`.
Initial base: `c142e2f`; initial implementation: `8c39805`;
dependent-let correction: `8134eaf`.
The landing candidate includes the dependent-let correction below; its combined
gate, reports and review disposition are tracked in
[the landing record](LANDING-REASONING-SPINE.md).

## Cause

The complete generated `examples/pointers/ptrs2` proof elaborates at its existing
limit, then fails its final kernel check. Profiling the baseline separates about
two seconds of elaboration from a kernel timeout after about nine seconds.
These times are observations on one machine, not acceptance thresholds.

The substitution/code-map preprocessing proof checks in about 10 ms in isolation.
Naming computed substitution equalities did not repair the whole theorem, and
that trial was removed. The expensive operation lies in the existing shared
`liUnfoldInLet` primitive, reached when the interpreter unfolds a let-bound
continuation. A conversion removing `LET_ID` from one value causes the kernel to
unfold the surrounding nested continuation. Checking that conversion alone
exhausts the same kernel budget; nearby conversions check in roughly a millisecond.

The problematic shape is:

```lean
let continuation := LET_ID body
P continuation
```

converted to the same expression with `body` as the let value. The body of the
let can contain applications of several earlier let-bound continuations.

## Correction and scope

In `CaesiumLithium/proof_state.lean`, `liUnfoldInLet` retains the existing
non-assigning `liIsConvertible` check on the original and new goal. It gives
the small value equality an explicit type, then uses Lean's existing `let_val_congr`
theorem and `replaceTargetEq` to transport the unchanged goal body. The kernel
checks the value conversion while the congruence theorem keeps the body as a
parameter. This certificate is used only after checking value conversion at
full transparency, as explicit unfolding may open an irreducible definition.
Incoming metavariables are held rigid during this optional check: temporary
unifier assignments do not establish a conversion valid for the caller's later choices.
The congruence certificate also requires that the body remain well-typed when
the binding becomes an arbitrary parameter. Lean's existing `letToHave`
classification establishes that premise, with incoming metavariables held rigid.
If later local declarations or the goal require the binding's definition for
typing, the original whole-goal conversion proof remains in use.
When an equation-based unfolding does not convert the values but the whole
goals convert, the original whole-goal conversion proof remains in use.
No new normalizer, search rule, auxiliary-declaration generator or
opacity policy is introduced. `LET_ID` remains a plain definition.

The primitive still reverts and reintroduces the same dependent declarations,
returns the new binding, and leaves an absent unfolding unchanged. The ordinary
interpreter still generates the function proof. C, annotations, specifications,
generated proof scripts, dependency pins and Lean limits are unchanged.

The complete corpus `ptrs2` theorem passes with this correction; its final kernel
check in the final profiling run took about 51 ms. The corpus and small-consumer theorem
roots now include it. Focused carrier fixtures cover a universe-polymorphic let
value, rebuilding a dependent hypothesis, a function-valued let and repeated
absent unfolding. Another fixture preserves valid explicit unfolding of an opaque
definition with an unresolved witness in an unused binding: checking only the
values would incorrectly refuse this case. A well-founded equation fixture also
checks that convertible goals do not require definitionally equal let values;
its function-hole variant preserves the caller's later assignment to identity.
These cases were found and reproduced during independent review. Existing
interpreter tests exercise let creation and clearing.

## Landing review correction

The combined landing review found a compatibility regression in `8c39805` that
the earlier reviews missed. For `let T := LET_ID Nat; let y : T := (0 : Nat)`,
abstracting `T` into an arbitrary type makes the value of `y` ill-typed. The goal
itself can have the same dependency without a later let declaration. Both
counterexamples passed the baseline primitive and failed kernel checking with
the initial correction. This was rejected proof construction, not kernel unsoundness.

The nondependent-let check above restores both cases. Permanent Structural
fixtures cover them. The corrected complete `ptrs2` proof still passes at its
unchanged limit; a landing-candidate profiling run measured about 59 ms in the
kernel. No custom dependency analysis or catch-all exception fallback was added.

## Initial increment validation and limits

Implementation `8c39805` was checked with Lean 4.35.0 at its existing resource
limits. Both initial reviewers finished with no remaining findings after
the compatibility corrections above and their permanent regression fixtures.

- Lithium, Engine, Carriers (including Typing), Adequacy, Derivations and the
  complete accepted Consumer build passed without compiler warnings. The
  Consumer build includes quicksort, nested bitfields and the accepted libxml2
  proofs. The small consumer's 31 accepted proof modules also built.
- The existing logic/Iris, engine/carrier, adequacy, derivations, Consumer and
  small-consumer axiom censuses passed. Explicit `#print axioms` on the new
  `type_ptrs2` headline theorem reports only `propext`, `Classical.choice` and
  `Quot.sound`.
- Fresh `leanchecker` replay passed for the Structural fixtures, Adequacy,
  Derivations, `CaesiumConsumer.Theorems` and the small consumer's `Theorems`.
- The three remaining small-consumer failures reproduce their existing
  diagnostics: `member` and `test` stop at untranslated tactics;
  `ptr_id_test` stops at the `W.to_expr_list` reification boundary.

An independent consumer uses exact Git revision
`8c3980576cc1e0e00959df01394f60d76d27d50d` from a local Git transport, with
dependency revisions verified and all package paths inside its private clones.
The original, renamed and source-edited tree examples each check all three
theorems with standard axioms and fresh replay. Both negative controls exit 1
with zero checked theorems at the intended `Leftmost` side conditions.
Regeneration preserves the source side proof byte-for-byte and copies it unchanged
to the generated module tree.

This consumer used private copies of existing library build artifacts and the
unchanged frontend/CLI from the provisioned primary checkout at `e8f6221`.
It is an incremental external-consumer regression, not a cold setup or a new
remote-fetch test. The feature worktree's frontend is not provisioned, so the
full `scripts/check.sh` gate was not rerun; the affected Lean builds, censuses
and replays above are the validation scope. No donor execution or fresh corpus
yield comparison is claimed. C, annotations, specifications and generated proof
scripts compare unchanged against `c142e2f`.

## Reproduction

After documented private dependency setup, from the repository root:

```sh
scripts/caesium-lithium-carriers-lake.sh build
scripts/caesium-consumer-lake.sh env lean -DautoImplicit=false -Dtrace.profiler=true \
  refinedc_lean/examples/pointers/generated_proof_ptrs2.lean
scripts/caesium-consumer-lake.sh build
scripts/caesium-consumer-lake.sh env lean ../scripts/check-consumer-axioms.lean
scripts/caesium-consumer-lake.sh env leanchecker --fresh CaesiumConsumer.Theorems
```

The profiling command at `c142e2f` reproduces the baseline kernel timeout. On the
corrected branch it checks the same theorem. Use the normal example-project
commands for `examples-consumer/Theorems.lean`; `EXPECTED` records `ptrs2` as
checked and retains the other unresolved examples. Full repository trust and
claim-point report commands remain `scripts/check.sh` and `scripts/report.sh`.
No new gate or timing threshold is added.

The additional package checks use the existing `scripts/caesium-*-lake.sh`
wrappers: build Lithium, Engine, Carriers, Adequacy and Derivations; run
`scripts/check-w5-axioms.lean` through Typing, and the corresponding
`check-engine-axioms.lean`, `check-adequacy-axioms.lean` and
`check-derivations-axioms.lean` through their packages. Replay
`CaesiumLithiumCarriers.Tests.Structural`, `CaesiumAdequacy` and
`CaesiumDerivations` with `env leanchecker --fresh`. In `examples-consumer`,
run `lake build Theorems`, `lake env lean check-census.lean` and
`lake env leanchecker --fresh Theorems`. Reproduce each remaining failure with
`lake env lean -DautoImplicit=false proofs/src/<source>/generated_proof_<function>.lean`.
Use the [external model recipe](../../../examples/tree-model/README.md) with the exact
implementation revision above for its original, renamed, negative and
source-regeneration checks. Apply the documented cap wrapper where available.
