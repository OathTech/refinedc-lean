# RefinedC.Tactics: the record behind the status table

This is the development record of the tactic counterparts: every limit with
the measurement, witness and review that found it. The current summary is
[RefinedC/Tactics/STATUS.md](../../../RefinedC/Tactics/STATUS.md). The record
keeps the vocabulary of the time it was written. Numbered clauses (`3.x`,
`O4.x`, `S1` and the like), dated notes under `docs/`, `scripts/probes/`,
`CaesiumReadout/`, `CaesiumComposite` and the trace differentials belong to
the [original development](../EXTRACTION.md) and are not in this repository.
Tests cited as `Tests/<Module>.lean` are `RefinedCTest/Tactics/<Module>.lean`;
their line numbers are those of the time. Libxml2 sources named as archived
were removed on 2026-11-24 and are not part of this repository.

## What the package realises

The realisations of Coq's primitive tactics that the ported Ltac (`RefinedC/Lithium/`, the transcribed control flow)
calls — `simpl`, `done`/`fast_done`/`trivial`, `reflexivity`, `assumption`, `contradiction`, the constructor and case
families, `rewrite`/`autorewrite`, `lia`, `eauto`/`naive_solver` within a stated domain, … — registered from this side
into the port's 39 extension points (`RefinedC/Lithium/tactics.lean`'s `li_*_ref`, the trace ref
`li_tactic_trace_ref` beside them the differential's; `Register.lean` sets all 39); the
port's default for an unregistered ref fails closed (class 2). Modules: `Reduction` (`simpl`, `cbv`, `unfold`,
`reduce_closed`, the map literal), `NatNormal` (the `Nat` normal-form pass under upstream's `Arguments` behaviours),
`Closing` (`done`, `fast_done`, `trivial`, `reflexivity`, `symmetry`, `assumption`, `discriminate`, `contradiction`),
`Structural` (`split`, `constructor`, `eexists`, the intro family, `injection`, `subst`, `specialize`, `clear`,
`f_equal`), `CaseSplits` (`case`, `case_eq`, `destruct`, `destruct … eqn:`, `destruct t`, `destruct_decide`,
`case_match`'s occurrence search), `Rewriting` (`change pat with repl`, `rewrite`, `autorewrite`), `Solvers` (`lia`),
`NaiveSolver` (`eauto`, `naive_solver`), `SetSolver` (`set_solver`, a tactic of its own with no extension point; `set_unfold`), `HostPrims` (the host primitives' ordinary-failure table). Each counterpart's
observable contract is its docstring; each departure from upstream is a `3.x` row named in the code where it applies.

## The freeze

Frozen as known-deficient (`[USER 2026-10-27]` P1 as a freeze; the review's F2). Allowed: a bug fix for a generated
proof that fails on the consumer path; a registration a port feature needs. Not allowed: a new emulation of a
Coq primitive or of a reduction strategy, a widening of a solver's fragment, a change made to reduce a trace
difference on a proof that already closes. A limit the frozen code hits is recorded here with its witness, not fixed by
growing the counterpart.

`[USER 2026-11-26]` The freeze now covers the proof-search engine only (`AGENTS.md`). A counterpart of a tactic that
upstream's proofs or annotations call may be added or extended when it is measured against
`scripts/reports/corpus-open-stops.tsv`: which proofs it closes, and that none stops building. Added on those terms:
`set_solver` and `set_unfold` (`SetSolver.lean`), `multiset_solver` (in the opt-in `RefinedC/Lithium/Multiset.lean`)
and the `simpl` counterpart's fixpoint rule on the definitions of the project being checked. The paragraph above
describes how the other counterparts were left.

## Supported, with the known limits (witness: file:line)

| Primitive | Counterpart; tests | Known limit |
|---|---|---|
| `simpl` (goal, `in H`, `in *`, `cbn`) | `Reduction.lean` (`simplTactic`: the six rules, the `simpl never` table); `Tests/Reduction.lean:19`, `:102`, `:165`, `:258`, `:335` | δ by the counterpart-namespace criterion (3.18), and for the fixpoint rule also a definition of the project being checked (`liCarriedFixpoint` over `liProjectModules`: a module outside the library that imports it, `[USER 2026-11-26]`; `Tests/Reduction.lean`'s last section; the scrutinee δ and the projection rule keep the namespace criterion); the list fixpoints an enumerated seven (3.20); structure η the host's (3.4); a match on a structure variable left folded; the `Nat` pass's rewrites kept only where the host converts them (`natNormalChecked`: `1 + n` to `S n` is not a conversion, 3.1); `Z` operations `simpl never` as stdpp's (3.51, `Tests/Reduction.lean:306`). The breadth survey's batch 1 (`[AGENT 2026-10-29]`, `docs/2026-10-29_breadth-survey-batch-1.md`; `docs/OBLIGATIONS.md` O4.14) met two of these, recorded, not fixed under the freeze: (i) the `autorewrite` counterpart's rewrite (`Rewriting.lean:258`, `MVarId.rewrite`, matching at `instances` transparency) cannot see `ly_set_size ?ly ?n` in `(byte_layout a).ly_size` (`examples/talk_demo_alloc.c`'s inlined `def byte_layout : Nat → layout := mk_array_layout (it_layout u8)`, upstream's `Coercion`), where upstream's `normalize_goal` `autorewrite with lithium_rewrite` rewrites it to `ly_size (it_layout u8) * a` — Coq's `rewrite ly_size_ly_set_size` unifying through `byte_layout`, `mk_array_layout`, `ly_mult` and the record literals by conversion (Coq's `simpl` does not open the coercion: the batch's review F2, the Coq probe `scripts/probes/breadth_batch1_alloc.v` under `Set Printing Coercions`); the Lean side has the entry (`hint_rewrite RefinedC.Caesium.ly_size_ly_set_size … : lithium_rewrite`, `RefinedC/Typing/Automation.lean:109`) and the counterpart leaves the term: witnesses `examples/talk_demo_alloc.c`'s `alloc` (`Cannot solve side condition … a - n ≤ (byte_layout a).ly_size`) and `examples/talk_demo_alloc_full.c`'s `alloc_1`, `alloc_2_alt` (the `Uninit` return's `li.exist` over `(byte_layout x_2).ly_size = (byte_layout x.1ₗ).ly_size + …`); (ii) 3.20's `reverse` on a variable tail — `(x :: l).reverse` left folded where Coq's `simpl` gives `rev l ++ [x]`, so `l1.reverse ++ x :: l2 = (x :: l1).reverse ++ l2` stays, which upstream's `normalize_and_simpl_goal` closes outright (the batch record's probe): witness `tutorial/VerifyThis/t04_loops.c`'s `reverse_2` (the original measurement used a side-file addition for `reverse` and `rev_append`. The current [example project](../../../examples/project/README.md) closes both through the `List.reverse_cons` registration in `RefinedC.LeanSupport.List`, an opt-in addition its source imports) (a third item, (iii), filed the switch map's spelling here at the batch; its review's F1 located the respelling in the port's own `liRIntroduceTypedStmt`, fixed there — withdrawn); the breadth survey's batch 2 (`[AGENT 2026-10-30]`, `docs/2026-10-30_breadth-survey-batch-2.md`): (iv) 3.20's enumerated fixpoints — a side file's own `Fixpoint` (`tutorial/t08_tree.c`'s `tree_member`, `tree_insert`) applied to a constructor is left folded where Coq's `simpl` unfolds it (the probe `scripts/probes/breadth_batch2_t08.v`: `simpl` gives `True ↔ (if bool_decide (k = k) then true else …)`, `solve_goal` closes it): witnesses `member_rec`, `member` (`Cannot solve side condition … true = true ↔ tree_member val_1 (val.node val_1 val_2) = true`), `insert_rec`, `insert`, `remove` (the type system at the return's `li.exist` over `⌜tree_insert val_1 (val.node val_1 val_2) = x.….node …⌝`, `remove`'s over `tree_remove` past the default budget); (v) `examples/mpool.c`'s `mpool_add_chunk`, filed here at the batch as item (i)'s mechanism again, is withdrawn at the review (F2): its residue `n = n + (Z.quot (0 * ↑entry_size) ↑entry_size).toNat` is the dictionary's `Z.mul` difference (core's `Int.mul` recursing on its second argument where Coq's `Z.mul 0 _` reduces on its first; O4.22, `RefinedC/Caesium/COUNTERPART-DICTIONARY.md`), which no transparency of the autorewrite counterpart closes; the breadth survey's batch 3 (`[AGENT 2026-10-30]`): (vi) a side file's definition under a record projection is left folded — `linux/casestudies/pgtable.c`'s `(mk_pte_addr (addr_of pa)).pte_type` (the side file's `mk_pte_addr a = { empty_pte with pte_addr := … }`), where Coq's `simpl` reduces the projection and `solve_goal` closes the bitfield equation (the probe `scripts/probes/breadth_batch3_pgtable.v` p3–p5; the port's `liSimpl` leaves it, `normalize_and_simpl_goal` and `solve_goal` fail): witnesses `kvm_phys_to_pte`, `kvm_set_table_pte` (O4.24; past it the dictionary's `Z.lor 0 l`, O4.22's family) |
| the `Nat` normal-form pass | `NatNormal.lean`; `Tests/NatNormal.lean` (the mirror table, 7.10–7.13's pairs) | `Nat` only; the deciders decided as Coq's recurse; a closed term the pass descends in unary is stopped by the step bound (2^22 rounds and fold levels), class 2 naming the term (`NatNormal.lean:422`; `Tests/NatNormal.lean:216` b1, `Tests/Reduction.lean:323` b3) — the R2–R4 candidate's plain bound, no heartbeat charged |
| `cbv [cs]`, `unfold cs [in H | in *]`, `rewrite /c`, the `W` iteration | `Reduction.lean` (`cbvTactic`, `unfoldTactic`); `Tests/Reduction.lean:409` | a non-constructor-headed argument under a fixpoint, no fixpoint after 10000 rounds, a listed constant that cannot unfold or keeps appearing: class 2 (`Reduction.lean:722`, `:880`, `:920`, `:946`, `:948`); β-redexes the unfolding exposes are reduced (3.28) |
| `reduce_closed`, `is_closed_term`, the map literal | `Reduction.lean`; `Tests/Solvers.lean:436`, `:456` | closedness is syntactic (3.12); `betaiota` on a numeral recursor of a type other than `Nat`: class 2 (`Reduction.lean:793`) |
| `done`, `fast_done`, `solve [trivial]`, `splitting_fast_done`, `assert_is_trivial` | `Closing.lean`; `Tests/Closing.lean:16`, `:31`, `:58`, `:106`, `:125` | `trivial`'s `core` hints are the registered table (the 15 `Hint Resolve` entries and the cost-0 externs; `Tests/HostPrims.lean:13`, `:37`) |
| `reflexivity`, `symmetry` | `Closing.lean`; `Tests/Closing.lean:142`, `:192` | `Reflexive` instances are Lean `@[refl]` lemmas (3.19); `⊆` on lists refused, class 2 (`Closing.lean:177`); the host's `symm` on `∧` where Coq's fails (3.25); a decided `Int` comparison converts by the Z-order rule, not by `Int.NonNeg`'s structure (3.26, `Tests/Closing.lean:421`) |
| `assumption`, `eassumption` | `Closing.lean`; `Tests/Closing.lean:219`, `:357` | the solver's δ on a spec-level definition (3.35, `Tests/Solvers.lean:507`); the engine's holes assigned by the unification pass only (candidate 12's interaction fix) |
| `discriminate`, `contradiction` | `Closing.lean`; `Tests/Closing.lean:263`, `:301`, `:390` | the three arms as Coq's, the host's extra arms refused (3.9); `Nat` positions through the pass's heads under the step bound |
| `split`, `constructor`, `left`/`right`, `eexists` | `Structural.lean`; `Tests/Structural.lean:13`, `:51`, `:76`, `:103` | the constructor-count check as Coq's (3.24); `eexists`'s goal list as Coq's `clenv_dependent` (3.14; carriers-sweep-7) — read after instantiation, so on `∃ x : unit, P` with `x` not occurring in `P` the witness is listed as a goal where Coq shelves it, and `exists t` on it finds no witness (class 1); met by `naive_simpl_go`'s `exists tt` arm (R5's second feature, `[AGENT 2026-10-28]`), whose `first` then shelves the existential upstream closes — witness `CaesiumReadout/CaesiumReadout/AutomationTests.lean`, section `naive_simpl_port` |
| `intro`, `intros`, `move => _` | `Structural.lean`; `Tests/Structural.lean:174` | `liIntros` finds a binder after reducible unfolding (3.17) |
| `injection`, `subst`, `specialize`, `clear`, `clear H` | `Structural.lean`; `Tests/Structural.lean:212`, `:648` | `subst` refuses a let-bound variable (3.10); `specialize` re-creates `H` at the end (3.13); `clear` of a hypothesis a delayed-assigned hole carries is refused, class 2 (`Structural.lean:400`) |
| `f_equal` | `Structural.lean`; `Tests/Structural.lean:614` | different heads or arities refused, class 2 (`Structural.lean:492`) |
| `case`, `case_eq`, `destruct x`, `destruct … eqn:H`, `destruct t`, `destruct_decide`, `case_match`'s search | `CaseSplits.lean`; `Tests/Structural.lean:194`, `:212`, `:435`, `:542`, `:585`; `Tests/Solvers.lean:347` | the breadth survey's batch 2 (`[AGENT 2026-10-30]`, a bug fix under the freeze's clause): `caseGoalTactic`'s post-`cases` normalisation (`liBetaIotaGoalOn`) dropped the host's metadata, which iris-lean's proof mode uses to annotate the hypotheses, so `prepare_parameters` over a pair-typed parameter under a persistent premise degraded the environment to a bare `iprop(…)`, `let_bind_envs` found no `Envs` and `liWand`'s intro arms failed at level 0 (`examples/tagged_ptr.c`'s `tag`, `untag`, `untag2`: `r : loc × Int` with a function-pointer premise); the goal's normalisation keeps the metadata since (`keepMData := true` on the goal; the re-created hypotheses normalised as before — the host's `cases` annotates their binders, which upstream's `case_eq` never shows, `Tests/Structural.lean`'s `n = 0`), the witness `CaesiumReadout/AutomationTests.lean` §`case_goal_keeps_proof_mode` — the hypotheses' placements as Coq's through `liPlaceAt` (3.31); a function-typed binder (`CaseSplits.lean:127`), a constructor-headed `eqn:` scrutinee (`:207`, 3.11) and a decided occurrence the host's `rewrite` cannot reach (`:347`) refused, class 2; a bound variable handed to `eqn:` is class 3 (`:201`); `case_match` binds pattern variables to closed terms only, as Ltac's `context` does (3.52, carriers-sweep-7) |
| `change pat with repl` | `Rewriting.lean`; `Tests/Rewriting.lean:209` | the match is reducible unification where Coq's is syntactic (3.21) |
| `rewrite` (the four forms, any proof term), `autorewrite` | `Rewriting.lean`; `Tests/Rewriting.lean:17`, `:103`, `:287` | the host's `rewrite` matches at reducible transparency (3.46); `autorewrite` is upstream's control flow over `Meta.simp`'s rewriting, not Coq's (3.15), its `using` discharger in the proof's own `Term.State` (3.48, `Tests/Rewriting.lean:51`) |
| `lia` | `Solvers.lean` (`liaTactic` with `liZEuclid`); `Tests/Solvers.lean:456` | the host's `omega`, not micromega: `∣` by literals, `natAbs`/`toNat`, no `zify` (3.16); the breadth survey's batch 2 (`[AGENT 2026-10-30]`, restated at its review F3): the preprocessing does not see through the dictionary's `Z.pow` (`if b < 0 then 0 else a ^ b.toNat`, `RefinedC/Caesium/base.lean`) on a ground exponent, where micromega evaluates the ground power — `solve_goal` leaves `r ≤ max_int u8` under `0 ≤ r`, `r < ↑8` and still fails with `max_int`, `int_modulus`, `bits_per_int`, `bytes_per_int`, `bits_per_byte` unfolded (`Z.pow 2 (…) - 1`), while it closes `r ≤ 255` and `r ≤ (2:Int) ^ 8 - 1` (upstream's `reduce_closed_Z` leaves the bound too; its `solve_goal` closes through `unfold_common_defs` and `lia`); witnesses `examples/tagged_ptr.c`'s `tag_of` (`r_1 ≤ max_int u8` after its `Z_land_add_l` rewrite) and `tag` (`0 ≤ r.snd ∧ r.snd < 1 ≪ bits_per_int u64` under the alloc bounds, `max_alloc_end`'s own `Z.pow` the obstacle; the port computes `1 ≪ 64`); O4.20; the breadth survey's batch 3 (`[AGENT 2026-10-30]`): the same limit on the cast and ticket bounds `linux/pkvm/spinlock.c`'s manual proofs shelve and unshelve at the tail (`min_int i32 ≤ owner`, `owner + 1 ≤ max_int u16`, … under `0 ≤ owner`, `owner ≤ max_int u16`; the probe `scripts/probes/breadth_batch3_pkvm.v`: upstream's `solve_goal` closes them), covered by the additions file `spinlock_addition.lean` (`type_hyp_spin_unlock` kind 2, the addition the witness); the batch's landing (`[AGENT 2026-10-31]`): the preprocessing does not read a hypothesis `P → False` — the form `refined_solver`'s `unfold iff, not in *` (solvers.v:9, the port's `liUnfoldInAllCore #[Not, Ne]`) leaves every `¬` and `≠` of the context in — as `¬ P`, where micromega does (the probe: `v = 48 → False`, `48 ≤ v`, `v ≤ 48 ⊢ False` fails with `No usable constraints found`, `¬ (v = 48 ∨ v = 49)` in its place passes); so a side condition upstream's `lia` closes from the context's disequalities after the unfolding the counterpart does not, and the unclosed goal reaches `refined_solver`'s backtracking clause (solvers.v:55–60) with one arrow per disequality — factorial on a `switch`'s default branch (`scripts/probes/breadth_batch3_ne_scope.v`); witness `completion_scan.c`'s (an example since removed) `scan_classify`, kind 2 through `completion_scan_addition.lean` (a `solve_goal_prepare_hook` folding each group of `a ≠ c` facts into its range complement, a disjunction without `¬`, before the solver); an over-strength (the review of 2026-11-02, F5, `docs/2026-11-02_review-carriers-specialize.md`; its probe `scripts/probes/review-carriers-specialize-20261102/ArmProbe.lean` "A3-lia-alone"): the counterpart closes `Q` from `H : ∀ x : Int, x = 0 → Q` with `x0 : Int` in the context — core's `lia` (a `grind` wrapper) instantiates the quantified hypothesis — which micromega cannot; a departure the other way, so a goal `naive_solver`'s loop hands to `tac` can close here where upstream's goes to the backtracking tail |
| `eauto`, `naive_solver` | `NaiveSolver.lean`; `Tests/Solvers.lean` (3.42's pairs) | within the domain the generated tagged-union goals exercise: the four `core` heads, the arms those goals meet; every other head or arm refused, class 2 (`NaiveSolver.lean:227`, `:233`); the mutable-map side file's `can_solve_hook := naive_solve` is unregistered (docs/OBLIGATIONS.md O4.4; the plan's R5); the breadth survey's batch 3 (`[AGENT 2026-10-30]`, O4.26): `examples/quick_sort.c`'s side-file `Ltac`s over `eauto` meet the refusal — `solve_perm_by_trans` (`repeat (eapply Permutation_trans; eauto)`) on `x'_3.Perm es` (`qsort`: `unsupported capability: eauto: a core hint on x'_3.Perm es is one Coq's eauto would apply; not realised`), and `eauto` on an `∀`-hypothesis `H : ∀ i x, i ∈ ei j hi → ys[i]? = some x → …` in the `range_forall_extend` hole (`partition`, past its other holes); the probe `scripts/probes/breadth_batch3_quick_sort.v` p3 passes in Coq. The same batch's review (F3, `[AGENT 2026-10-31]`): `naive_solver`'s transcription of stdpp `tactics.v:880`'s `unfold iff, not in *` is `liUnfoldInAllCore #[``Not]` alone (`NaiveSolver.lean:220`), so the dictionary's `≠` (Lean's `Ne`, the row in `RefinedC/Caesium/COUNTERPART-DICTIONARY.md`) stays closed to it — the gap `refined_solver`'s fix closed in the port; the witness shape `es ≠ []` under `hi < es.length`, `lo < hi`, `lo ≥ 0` (`examples/quick_sort.c`'s `qsort` at the solver); recorded, not fixed under the freeze; `[USER 2026-11-02]` the `H : ?P → ?Q, H2 : ?P |- _ => specialize (H H2)` arm (`NaiveSolver.lean`, the `repeat match goal` of `go`) realised under the freeze as a blocker-driven fix scoped to the arm, the freeze otherwise unchanged (the eleven libxml2 targets of the row below stopped at its refusal): its contract upstream's `match goal` as the pair `scripts/probes/naive_solver_specialize.v` observes it under the switch — `H` the most recent non-dependent product (a dependent `∀ x, …` is no `?P → ?Q`, P4), `H2` the most recent other hypothesis whose type converts to `?P` — Ltac1 checks a metavariable one hypothesis pattern bound against the next by `is_conv` at `TransparentState.full`, through `Global Opaque` (P3; the review of 2026-11-02's R1, `docs/2026-11-02_review-carriers-specialize.md` F3): here `isDefEq` at `.all`, through `@[irreducible]` (the port's spelling of `Global Opaque`: `[irreducible] bufStorage`, O5.6i), with no hole assignable, and the `specialize` counterpart's call under the same transparency so that its premise pre-check is the same conversion (Coq's `specialize` types `H H2` through the opaque constant, R1); matched, the witness `Tests/Solvers.lean`'s `opaqueProp` example; the converse direction — `isDefEq` succeeding where `is_conv` would not (proof irrelevance, structure eta) — unexamined — `specialize (H H2)` the `specialize` counterpart — `H : Q` under its name, re-created at the end of the context (3.13) where Coq's replacing cut keeps its place (P1): observable as hypothesis order — the arms read the context most recent first, as upstream's `match goal` does — and no outcome on the realised domain has been seen to depend on it (the `repeat` runs every applicable arm to exhaustion; `lia` is order-blind; the review of 2026-11-02, F4) — its replacing cut's failure on an `H` another hypothesis uses at level 0, the match moving on, as Coq's (P6); the witnesses `Tests/Solvers.lean`'s `naive_solver` section (the libxml2 shape, the conversion match); `[USER 2026-11-02]` the `H : False \|- _ => destruct H` arm realised likewise, scoped to it (the arm the specialise arm exposed on the eleven: `H16 : False` after the specialisation): the bare `destruct` counterpart — Coq's `destruct H` on `H : False` closes the goal by elimination, the port's `False.elim`, no subgoal (the pair's P8/P9; `Tests/Solvers.lean`'s `naive_solver` section, the eleven's shape and the arm alone), the hypotheses most recent first; no residual departure of its own |
| `set_unfold` (stdpp `sets.v`; `li_set_unfold_ref`, which `set_unfold_trigger` calls) | `SetSolver.lean` (`setUnfoldTactic`); `Tests/SetSolver.lean`'s second section | `[USER 2026-11-26]`. `simp only` with the membership lemmas at the goal and every hypothesis (`∪`, `∩`, `\\`, `{k}`, `∅`, `insert` and set equality on `gset`; `::`, `++`, `[]` on lists); never fails for want of something to unfold. The host closes a goal it rewrites to `True` where Coq leaves `x = x`, so a script sequences it with `<;>`. No `⊆`, `##`, `dom` or `filter` reading. It closes no open proof by itself (measured 2026-11-26): the tactics that follow it in upstream's holes stop — bare `refined_solver` is unported and `refined_solver eauto` meets `eauto`'s domain on `tutorial/t03_list.c`'s `member` (`eapply` of an implication hypothesis); `naive_solver`'s implication arm on `tutorial/t11_tree_set.c`'s `insert_rec`; `trigger_foralls`, which reads no `set_Forall`, on its `tree_max` |
| `set_solver` (stdpp `sets.v`); `multiset_solver` (stdpp `gmultiset.v`) | `SetSolver.lean`, `Tests/SetSolver.lean`; `RefinedC/Lithium/Multiset.lean` (opt-in, Mathlib), `Tests/MultisetSolver.lean` | `[USER 2026-11-26]`. Not stdpp's algorithms: one pass of `repeat intro`, `simp_all` with the membership lemmas (`∪`, `∩`, `\\`, `{k}`, `∅`, `insert` and set equality on `gset`; the host's list lemmas; for multisets every added singleton moved to the front as `::ₘ`), then `omega` or `grind` on each goal left. Closes the goal or fails with the ordinary failure (class 1); never leaves a goal. No `⊆`, `##`, `dom` or `filter` reading; |
| the host primitives' ordinary failures | `HostPrims.lean` (`TacticHostPrim.heads`); `Tests/HostPrims.lean` | a message outside the table is class 3 by construction; `destruct H`'s sort failure ordinary (3.53, carriers-sweep-7) |

## Unsupported — fails closed (class 2 unless stated)

- the `W` iteration leaves `W.to_expr_list [...]` unreduced in a call's argument list holding an address-of and an
  arithmetic expression (`ptr_id(&x, 1 + 1)`), and the port's `of_expr` (`RefinedC/Iris/tactics.lean:232`)
  then raises its raw error `of_expr: the expression list W.to_expr_list [...] is not a list literal` — an
  implementation error, not a class-2 message; witness `examples/project/src/pointers.c`'s `ptr_id_test` (R7,
  2026-10-28; the corpus copy `RefinedCExamples/examples/pointers.c`'s the same, the breadth survey's batch 1,
  `[AGENT 2026-10-29]`). Recorded, not fixed under the freeze.
- the refusals above by site: `Closing.lean:177`; `CaseSplits.lean:127`, `:207`, `:347`; `Structural.lean:400`, `:492`;
  `Reduction.lean:722`, `:793`, `:880`, `:920`, `:946`, `:948`; `NaiveSolver.lean:227`, `:233`; `NatNormal.lean:422`.
- a hypothesis-reading site that meets a shape the counterpart does not spell (a `divmod` residue, a `fst (divmod …)`)
  leaves the term as it came — 3.1's recorded class, visible in the trace, not a wrong proof.

## Libxml2 consumer witnesses (bounded integration)

These are stops of the printed application proofs, not extensions of the
supported primitive domain. The application sources that produced them, except
`xmlBufShrink` and the hash functions, were removed on 2026-11-24 with the
record of their per-target messages, goals and boundary assumptions; that
material is not part of this repository. Where a row names a
probe pair under `scripts/probes/`, that pair remains on main and reproduces
the boundary without those sources. The bare-destruct row has no probe pair:
its witnesses (`dict_limit`, `dict_limit_addition.lean`) are on the archive
branch only, as are `buffer_core_addition.lean` and the upstream-only control the
rows mention.

| Primitive boundary | Witness / obligation | Closure condition |
|---|---|---|
| Bare `destruct H`, `CaseSplits.lean:173–175` | `dict_limit/generated_proof_xmlDictSetLimit.lean:31:23`: `dc_pure` calls `liDestruct s .none` for `s : dcState`, following the public front's bare-destruct contract (`tactics.lean:156–160`); the counterpart unconditionally applies `False.elim`, causing a type mismatch. S1 / O5.6a (fresh rework review F1). | The bare-destruct counterpart supports upstream's record case. Until then unsupported. `dict_limit_addition.lean` separately proves the eight field equations (`dcSetLimit_{refs,seed,table,entries,pools,sub,size}_preserved`, `dcSetLimit_limit_updated`); the explicitly called `dc_limit_fields_addition` rewrites with them through the existing front. These additions witness the gap without replacing a primitive or assuming an equation. |
| `naive_solver`'s backtracking-tail arm `H : _ → _ \|- _ => is_non_dependent H; no_new_unsolved_evars ltac:(first [eapply H \| opose proof* H]; clear H; go n')` (`NaiveSolver.lean`, `goTail`) and `eauto`'s `∨` core hint (`eautoAlternatives`; 3.42) — after the specialise and `False` arms' realisation | `[USER 2026-11-02]` the specialise arm and the `False` arm are realised as blocker-driven fixes under the freeze, each scoped to its arm (the row above; the pair `scripts/probes/naive_solver_specialize.v`). Measured on the unchanged printed proofs (the public path, all six groups): of the eleven targets stopped at the specialise arm's refusal, eight close — `xmlBufAvail`, `xmlBufContent`, `xmlBufFree`, `xmlBufMemoryError`, `xmlBufOverflowError`, `xmlBufShrink`, `xmlBufUse`, `xmlBufferShrink` (kind 1; the upstream-only control on `buffer_core.c` closes them without the additions import) — and three stop at the same printed positions one arm on: `xmlBufEnd` (`:28:71`) and `xmlBufIsEmpty` (`:28:79`) at the backtracking tail's arm (`unsupported capability: naive_solver: the arm \`H : _ → _ \|- _ => …\` is matched but not realised`), reached under upstream's `try` — `bc_pure_impl`'s last line (`buffer_ops_tactics.lean:131`, `liTry (naive_solver liLia)` on every `case_bool_decide` branch), upstream's `bc_pure` ending `try naive_solver lia` (`api_extra.v:510–522` at c6abac5d). The upstream run on the actual stop shapes (the review of 2026-11-02, F2, `docs/2026-11-02_review-carriers-specialize.md`; its probes `scripts/probes/review-carriers-specialize-20261102/{isempty_shape,end_shape}.v` under the switch): upstream's `naive_solver lia` **fails** on both at level 0 — IsEmpty (case `hP.isTrue.isFalse.isTrue.isFalse`): goal `1 = 0` under `H_19 : s.bc_bytes = []`, `H_20 : ¬↑s.bc_bytes.length = 0`, the products `H, H_1 : Z.land x_3 4 ≠ 0`, `H_18 : ¬Z.land x_3 3 ≠ 0`, the fact `H_14 : Z.land x_3 3 = 0` (258 visits of `tac` through the tail arm's `go n'`); End (case `hP.isTrue.isFalse`): the loc-offset associativity `val_of_loc (x offset{it_layout u8}ₗ x_2 offset{it_layout u8}ₗ ↑s.bc_bytes.length) = val_of_loc (x offset{it_layout u8}ₗ (x_2 + ↑s.bc_bytes.length))` under the products `H, H_1 : Z.land x_3 4 ≠ 0`, `H_15 : ¬Z.land x_3 3 ≠ 0` (78 visits) — `try` absorbs the failure and upstream closes each by the next step of its side-file tail (IsEmpty `unfold bcUsed in *; destruct (bc_bytes s); simpl in *; naive_solver lia`, End `rewrite offset_loc_offset_loc; reflexivity`, both ported: `bc_empty_tail`'s destruct, `bc_end_tail`'s rewrite). So the port's limit is an unrealised arm upstream runs and fails: the refusal (class 2) is uncatchable by `liTry` where upstream's level-0 failure lets `try` move on. `xmlBufCreate` (`:27:115`) at `eauto`'s core-hint refusal on the creation tail's allocation-failure disjunction (`unsupported capability: eauto: a \`core\` hint on … ∨ … is one Coq's \`eauto\` would apply`; O5.6c's goal, now the printed function's own stop; O5.6c's pair `scripts/probes/libxml2-create-tail-stop.{lean,v}` the upstream run for that shape). The shape of the eight (the captures of `xmlBufAvail`/`xmlBufUse`): the branch's `H_16 : ¬Z.land x_3 3 ≠ 0` specialised by `H_14 : Z.land x_3 3 ≠ 0` to `H_16 : False`, the contradictory `case_bool_decide` branch closed by its elimination. Surface README S5/S14–S16 / O5.6j. | End, IsEmpty: the tail arm realised so that on these shapes it fails at level 0 as upstream's does (`first [eapply H | opose proof* H]; clear H; go n'` under `no_new_unsolved_evars`, over the products most recent first — the product sets differ: `≠` a product in the upstream after `unfold not in *`, a folded `Ne` in the port, the batch-3 review's F3 on the row above, in front of a faithful failing realisation), after which `liTry` moves on and the ported tails close; whether to realise an arm upstream does not need for closure is a question for the user (`docs/OBLIGATIONS.md` F.9), not realised here. BufCreate: `eauto`'s `or` hints. Unchanged proofs advance, without a consumer substitute. |
| `lia` fragment, `Solvers.lean` | `xmlBufferLength`: `min_int i32 ≤ lcUsed s` under its unsigned lower bound. After unfold/simpl, `-Z.pow 2 (↑(2*(2*1))*8-1) ≤ x`, `0 ≤ x`; upstream lia closes, liLia fails. Pair `scripts/probes/libxml2-length-boundary.{lean,v}`, S12 / O5.6q. | The frozen primitive supports the upstream arithmetic on this literal power. `buffer_core_addition.lean` separately proves `lcUsed_signed_min` from the list length: an addition witnessing this gap, with no extra application assumption. |
| `simpl`, `Reduction.lean:692–699`, through `liSimplFix:673–687` | `xmlBufferCreate`'s pure-exhale existential over `byteCells (freshBytes (256 - 1))`. Direct liSimplTac leaves those transparent definitions folded, upstream simpl expands them. Pair `scripts/probes/libxml2-createsimpl-boundary.{lean,v}`, S13 / O5.6r. Diagnostic unfolding passes the old boundary with the unchanged typing loop; not installed in the Consumer. | The frozen simpl reduction matches upstream on the pair, then the unchanged generated proof advances. |
| Restricted `cbn [names]`, mapped through R3 `liSimplAll` | Pair `scripts/probes/libxml2-cbn-boundary.{lean,v}`: upstream `cbn [field]` keeps unrelated `extra 0` folded; the mapped reduction also evaluates it. This is an observable over-reduction boundary, not a new target stop and not evidence that a target depends on it. The application audit found the boundary in the existing buffer tails. | A restricted reduction front matches the upstream pair; no frozen implementation change in this run. |
| `lia` congruence, `Solvers.lean` | Pair `scripts/probes/libxml2-lia-congruence-boundary.{lean,v}`: with `r = x mod 7`, the port's `liLia` proves `f (x mod 7) = f r`, while upstream `lia` fails (explicit rewriting then proves it). The side-file audit localized this to the existing primitive, not the narrowed hash modulo match. No current target stop or additions closure is attributed to this pair. | The primitive matches upstream's behavior on the pair. No implementation change in this frozen run. |

The port's `liWithHintDbUnify` now reduces the nondependent let in
`xmlDictHashName`. The first repaired proof reached its heartbeat limit in block `#4`.
The CP68 exit invariant subsequently closed the [hash proof](../../../RefinedCExamples/libxml2/surface/README.md). See the [Lithium correspondence](../../../RefinedC/Lithium/CORRESPONDENCE.md#libxml2-application-witnesses-in-port-owned-tactics).

## W4 caller normalization assistance

Ordinary kind-(2) application assistance, outside the upstream-baseline figures:
the two unchanged callers in
`scripts/probes/compositional-buffer-cursor-store-client.c` exhaust the stock
200k/400k source budgets. A 200k diagnostic isolates the opening timeout to
`liUnfoldLetGoal`'s unfolding/normalization of a `LET_ID` binding around
`introduce_typed_stmt`, before any C step. The separate
`compositional-buffer-cursor-store-addition.lean` substitutes that bookkeeping
let and unfolds only its markers, then resumes ordinary source typing.
The resulting proofs use measured declaration-scoped 400k allowances
(281,580/288,375 heartbeats in the diagnostic runs). No counterpart or engine
implementation changes. Upstream tactic comparison was **not run**: this records
a Lean-side cost observation and additions witness, not an established upstream
divergence. Reproduction (source-only: generation, both ordinary wrappers, the
four-root axiom census, a fresh empty-kernel replay; 59 s when recorded):
`lake -d CaesiumComposite env python3 scripts/probes/compositional-buffer-cursor-store-source.py --out .tmp/buffer-cursor-store-source --check-source`
under `cap`, from the repository root after `source scripts/env.sh`; without
`--check-source` it stages the input of the public command, whose call form is
the `cursor-call` row of `docs/2026-11-10_W4-application-pause-results.csv`. No
public target success is claimed by the source-only run. (The note that carried
this was removed from the tree at the pause landing, R8:
`git show c8313ef6d:docs/2026-11-09_W4-buffer-cursor-store-source-proofs.md`.)
The separate `compositional-buffer-cursor-recovery-client.c` follow-up reuses the
same kind-(2) assistance for an inline write followed by a native call. Its
two-branch proof measured 384,069 heartbeats and checks with a declaration-scoped
400k allowance; the original pair is unchanged. This is a source-side result:
checked ordinary proofs, not a complete public invocation (the inline
cursor-update form is open, `docs/OBLIGATIONS.md` O5.26). Source-only
reproduction, after the command above:
`lake -d CaesiumComposite env python3 scripts/probes/native-owner-recovery.py --ordinary-dir .tmp/buffer-cursor-store-source/ordinary --out .tmp/native-owner-recovery`
under `cap` (its test module `CaesiumComposite.NativeOrdinaryOwnerFoldingTests`).
(The note that carried this: `git show c8313ef6d:docs/2026-11-09_W4-native-owner-recovery.md`.)

## `clear`'s occurrence search skips closed subterms — kept at the landing of 2026-11-10, the explicit ruling pending (`docs/OBLIGATIONS.md` F.11)

An implementation change made to this frozen package during the W4 application
campaign, on the worker's own reading of the freeze's exception and without a
ruling (the independent review of the pause checkpoint, F3,
`docs/2026-11-10_review-W4-application-pause-independent.md`). Whether it is
within the exception (a bug fix for a failing generated proof) or is reverted
with the stall recorded here as a limit is **the user's ruling, pending**; this
section records the facts and decides nothing. The "No counterpart or engine
implementation changes" of the section above is about that section's matter
only.

- **The change** (4c00a12f6, `[AGENT]` 2026-11-08): `liMVarOccurrences`
  (`Structural.lean`, the evar-occurrence reader of `clear`'s restriction,
  `liClearInMVars`) returns at once on a subterm with `hasMVar = false`. The
  term is instantiated first and a metavariable-free subterm contributes no
  occurrence, so the returned list — order, multiplicity, argument instances —
  is unchanged by reading; what changes is cost: the traversal visits a term as
  a tree, so a large shared closed subterm (concrete code syntax in a goal) was
  walked once per path to it. No new primitive, no change of a contract clause.
- **Its test** (`Tests/Structural.lean`, "closed shared syntax contributes no
  occurrences"): checks the order and multiplicity of the result on a term with
  a 20-fold doubled closed part. It passes with the guard and without it (built
  both ways, 5 s): it does not discriminate the cost.
- **What depends on it** (measured on the landing candidate of 2026-11-10 with
  the hunk reverted in a scratch copy; every module depending on
  `Structural.lean` re-elaborated or, for the consumer assembly, last built
  before the change):
  - no committed proof: the counterparts and their tests, the readout, the
    adequacy, the derivations, the composite (its 911 dependent modules) and
    the example project's check (`examples/project/check.sh` GREEN, the same
    outcomes) build without it; the consumer assembly's printed proofs were
    last built on 2026-11-07, before it (and rebuilt in full with it on the
    landing candidate: 844 jobs green, `RefinedCExamples.Theorems` replayed
    fresh);
  - of the 78 rows of the pause table
    (`docs/2026-11-10_W4-application-pause-results.csv`), run through the public
    command's ordinary-proof stage (`scripts/probes/certificate-pipeline-input.sh`),
    74 check without it and **4 do not**, each a heartbeat timeout in an
    ordinary source proof, each passing with it on the same driver:
    `mixed4-retry` (the campaign's four-bit mixed scaling probe, a hand-written
    `rc::manual_proof`: `ordinary_proof.lean:101`, `whnf` at its 1,000,000
    allowance after about 1,400 s (two runs: 1,397 s, 1,441 s); 108 s with the guard — the stall the change was
    made for); `cursor-call` (a hand-written `rc::manual_proof`,
    `buffer_cursor_store_proof.lean:47`, at its 400,000 allowance; 445 s with);
    and two **printed generated proofs** of campaign-written fixtures at the
    default 200,000 — `generated_proof_advance_mixed_separate_forest`
    (`interior-forest-mixed-frame`) and `generated_proof_advance_separate_cursors`
    (`interior-forest-native-frame`), each in its proof script at lines 26–29
    (70 s and 73 s with).
    None of the four is a source of upstream's corpus or of the libxml2 port;
    all four are among the pause table's 64 passes.
- **Not compared with the upstream**: the change is about the host traversal's
  cost; no Coq/Lean probe pair exists for it.
- **How the tree is built**: a change to this module's code does not by itself
  re-run the proofs that call `clear`. After the revert Lake rebuilt the direct
  importers and what changed downstream of them and left the rest as built
  (nine of the counterparts' own test modules and 304 modules of the consumer
  assembly among them, `Structural.olean` differing); the measurement above
  therefore deleted the dependents' build products to force them.

## Commands

- Build (the port first; the tests library is a default target): `lake build`.
- The logic and the type system import neither this layer nor the search: `RefinedCTest/Layering.lean` fails
  the build otherwise.
- `lake check` at the repository root replays this layer with the rest of the package and rejects any added axiom.
- Optional diagnostic, not in `check.sh`'s routine run (`[USER 2026-10-27]` R3): the tactic differential
  `scripts/upstream/tactic-differential.sh <path>/<source> [function…]` (upstream's generated proofs under Rocq's Ltac
  debugger with the eight primitives bracketed, against the port's `TACTIC-*` records from the replay; needs the
  switch's `coqc` and the built theories) and its comparator's self-test `python3 -I scripts/probes/w7-tactic-diff.py --selftest`.

## Alignment policy A1: additional quotient bound

`examples/mutable_map.c` / `fsm_slot_for_key` stops without an addition on
`Z.quot key ↑(n' + 1) ≤ max_int size_t`. The premise was introduced by A1;
it is an alignment-side-condition stop, reported separately from upstream stops.
The frozen counterpart does not derive this variable-divisor bound. The separate
`mutable_map_addition.lean` proves it using `Int.tdiv_le_self`; the C annotation
uses that lemma and the regenerated proof closes as kind 2. No counterpart change
is made. The upstream-route figure is 206/296, with 5 additions reported separately
and this one upstream-route A1 stop identified beside them.
