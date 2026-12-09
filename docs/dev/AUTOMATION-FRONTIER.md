# Historical automation frontier (S2)

This is the baseline diagnosis at the revision below. Its failure table and
former S4 recommendation are not current status or authorization. See the
[release roadmap](AUTOMATION-ROADMAP.md) for current sequencing and
[the pointer repair](history/PTRS2-REPAIR.md) for the subsequent `ptrs2` correction.
The later [ground-bound increment](history/GROUND-BOUNDS.md) closes both complete
`tag_of` and `BIT` proofs. Its updated probe checks direct arithmetic success;
the failure guards and literal controls described here belong to this baseline.

Measured on 2026-11-13 at `b6ce9de608e741cd9b8c5c116a5b93200d677554`,
Lean 4.35.0. This is a bounded diagnosis of the accepted S2 witnesses, not a
corpus score or an upstream comparison. No engine, counterpart, generated proof,
registration, dependency or resource-limit setting changed.

At this baseline the proposed S4 prerequisite was met: `tagged_ptr/tag_of` and independent
`pgtable/BIT` both reach ground-power bound failures. Their isolated obligations
close with the existing `liLia` after a definitionally equal literal target is
supplied. **No complete failing generated function was repaired.** Arithmetic
preprocessing was the proposed next experiment. That sequencing was superseded
by the release roadmap; this diagnosis does not authorize new solver machinery.

## Unchanged generated proofs

All paths below are relative to `corpus`; a function name
means `generated_proof_<function>.lean`. Each direct Lean process used the
checked-in generated source and private dependencies, existing proof budgets,
and a 6 GiB process cap, sequentially. Times are single observations including
startup, not benchmark claims. No cap was hit.

| Source / function | Baseline result | Wall time | Passing neighbor, wall time |
|---|---|---:|---|
| `tutorial/t03_list/member` | **Fail:** unknown tactic `set_unfold` at line 43; three membership side conditions remain. | 11.81 s | `length`: pass, 6.51 s |
| `examples/pointers/ptr_id_test` | **Fail:** `of_expr` rejects `W.to_expr_list [...]` as a nonliteral expression list at line 25. | 1.40 s | `ptr_id`: pass, 1.67 s |
| `examples/pointers/ptrs2` | **Fail:** kernel deterministic timeout on `type_ptrs2`, line 16. | 12.88 s | Same `ptr_id` control |
| `examples/tagged_ptr/tag_of` | **Fail:** `refined_solver: No matching clauses for match`, line 19. Existing tactic trace reaches the ground bound below after the proof's `Z_land_add_l` rewrite. | Not timed in baseline run | `is_aligned`: pass, 6.06 s |
| `linux/casestudies/pgtable/BIT` | **Fail:** printed side condition `i ≤ max_int u64`, line 19. | 2.79 s | `kvm_pte_valid`: pass, 5.62 s |
| `tutorial/t08_tree/member` | **Fail:** constructor-model side condition at source `t08_tree.c:250`, line 19 of the proof. | 11.17 s | `node`: pass, 6.11 s |

The controls' pass means the unchanged complete Lean file elaborated and its
new declarations were kernel checked. Fresh replay and a new corpus axiom census
were not run for this diagnostic item; these are not renewed trust-gate claims.

## Mechanisms and next assignments

**Ground bounds — S4 is worth a bounded experiment.** The last traced `tag_of`
arithmetic state has `0 ≤ r`, `r < (↑8 : Int)` and target
`r ≤ Z.pow 2 ((↑1 : Int) * 8) - 1`, together with its original location,
alignment, layout and integer/bitwise bounds. The faithful context
still fails with `solve_goal`; its target is definitionally `r ≤ 255`.
`BIT` independently fails with `0 ≤ i`, `i < 64`, signed input bounds and the
shift-range implication, on `i ≤ max_int u64`; its literal control is
`i ≤ 18446744073709551615`. Both contexts are retained through the failure guard
and the literal-target control.

`RefinedC.Caesium.Z.pow` is an integer-exponent wrapper: negative exponents give zero,
otherwise it uses native power with `Int.toNat`. The current `reduce_closed_Z`
selects natural multiplication and shifts, not this power wrapper.
`liaTactic` already folds `P → False` to `¬ P`, adds division equations, and
runs native Lean `lia` followed by `omega`. The diagnostic isolates an input
normalization gap; it does not support replacing the arithmetic solver.

The probes also reproduce the gap for exponent 16 in a renamed namespace and
for signed `min_int i32`. Native `(2 : Int)^8`, both negation spellings, quotient
and remainder controls pass. A false inequality stays unproved by both
`solve_goal` and `liLia`; a separate direct false-target run exited 1. Historical
claims that the current counterpart lacks negation folding are stale and should not
be implementation tasks. The proposed next experiment is the already specified
proof-producing normalization of selected ground powers/bounds at the existing
seam, with current solver order and budgets. Downstream stops and full-function
yield remain unmeasured until that separately authorized experiment.

**List membership — narrow the missing surface first.** The actual first error
is the generated reference to an unavailable `set_unfold` tactic, not a timeout.
The parked `li_set_unfold_ref` and unsupported `set_unfold_trigger` are not a
working implementation of that surface. The faithful first side condition is
`true = true ↔ x ∈ l` with `H : x ∈ l ↔ x ∈ x :: tail`; `solve_goal` still fails,
while explicit `List.mem_cons_self` and `H.mpr` close it. Two further printed
states concern the unequal head and empty list. This supports a separately scoped
proposal for a small membership-equation contract; S5 in the accepted plan is
reserved for pointer normalization. This does not establish full `member` closure
or a need to implement all of stdpp's set solver.

**Pointer call conversion — a distinct structural boundary.**
`RefinedC/Iris/tactics.lean`'s `W.of_expr` sends call arguments directly to the
private `of_expr_list`, which recognizes only syntactic `List.nil`/`List.cons`.
The unchanged failing call instead presents `W.to_expr_list` applied to two
wrapped arguments (address-of local storage and integer addition). This is an
actionable reification/normalization boundary, independent of arithmetic.
Investigate the round trip between wrapped expressions and argument lists with
this witness before choosing a local repair; no repair or upstream parity is
established here.

**`ptrs2` — the finished term is the measured cost center.** With only
`trace.profiler=true` added, elaboration of `type_ptrs2` completes in 2.46 s;
the kernel declaration check then spends 9.74 s and times out. Total is 13.18 s.
The trace labels the successful phase `Elab.async` / `Elab.definition.value`
and the failing phase `Kernel` / `typechecking declarations`. This distinguishes
successful proof production from failed term checking; there is no accepted
new declaration to replay. An assignable follow-up is inspecting the produced
term's repeated conversions/decomposition opportunities. The exact expensive
subterm is unresolved; no budget ladder or increased-budget success was used.

**Tree constructor model — use S3's existing extension experiment.** The first
state asks `true = true ↔ tree_member k t = true` under
`tree_member k t = true ↔ tree_member k (node left k right) = true`, with the
original location, case and signed-bound hypotheses. It fails unchanged in the
focused probe; explicitly exposing `tree_member`'s constructor equation closes
that isolated state. The tactic's counterpart namespace list excludes these
user modules; a global namespace-table expansion is not the demonstrated need.
The pending S3 example tests the supported user-extension route. This probe
neither repairs all tree functions nor measures that route's ergonomics.

Actual upstream tactics were not run in this pass. Historical paired
probes remain useful provenance, but exact upstream parity and whether an addition
can be retired are **unmeasured** here.

## Reproduction

After this checkout's documented Lean dependency setup and builds, from its
root run one selected module at a time (the wrapper sources `scripts/env.sh`):

```sh
CAPPED_MEM_MAX=6G lake env lean -DautoImplicit=false \
  linux/casestudies/pgtable/generated_proof_BIT.lean
CAPPED_MEM_MAX=6G lake env lean -DautoImplicit=false \
  -Dtrace.profiler=true -Dtrace.profiler.threshold=100 \
  examples/pointers/generated_proof_ptrs2.lean
```

Substitute the table's paths for the other unchanged witnesses. These direct
runs avoid rebuilding all known-failing corpus roots. The focused probe exits
zero only if its expected failures remain failures and its explicit controls
close. It introduces no new gate, solver registration or default import.
The four full-context diagnostic theorems report only standard axioms
(`propext`, `Classical.choice`, `Quot.sound`, or a subset).

For full tree/BIT contexts, use an ephemeral copy of the original proof with
`trace_state` immediately before `print_sidecondition_goal`. For the opaque
`tag_of` stop, use the existing `li_tactic_trace_ref`: set it to `some #[]`
before the unchanged theorem, then print its `TACTIC-IN lia` rows afterward.
These diagnostics do not change proof transparency or resource budgets. Raw
traces and timing logs are ephemeral and are not committed.
