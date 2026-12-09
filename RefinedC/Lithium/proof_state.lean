import RefinedC.Lithium.definitions
import RefinedC.Lithium.syntax
import RefinedC.Lithium.hooks
import RefinedC.Lithium.tactics
import Lean
import Qq

/-!
# `lithium/proof_state.v` — proof-state management, and the Ltac dictionary

One Lean metaprogram per `Ltac` definition of the upstream (`theories/lithium/proof_state.v`), of the same
name and role, in the file's order under upstream's headings, with the file's two definitions and its `[instance …]`
notations. This module's head is the Ltac dictionary's home: the counterparts of Coq's tactic language in Lean,
probed with the switch's `coqc`. The counterparts are defined in the first section below; they are not upstream
items.

## The Ltac dictionary

**Items.** An `Ltac` definition ↦ `def name : TacticM Unit`, with a tactic front `elab "name" … : tactic` (named
`name_tactic`) where upstream's definition is script-callable: its arguments `constr`s, a `tactic` (passed as tactic
syntax) or none; an Ltac closure argument (`tactic3(tac)` applied as a function) has no front, Lean's tactic syntax
passing no closures. An Ltac returning a `constr` ↦ `MetaM Expr`. A `Tactic Notation` ↦ the same, its syntax the front.
An `ltac:(…)` notation ↦ a term elaborator running the tactic on a goal whose type is the term's.

**Arguments.** `constr` ↦ `Expr`; `open_constr` ↦ `Expr` whose holes are fresh natural metavariables (the front
elaborates the term so); `uconstr` by use site: a `Term` where it is elaborated by the `refine` that consumes it
(`liExtensible_to_i2p`'s `cont`), an `Expr` where it only embeds `constr`s (`bind`'s closure); a hypothesis ↦ `FVarId`;
a `constr` flag `true`/`false` ↦ `Bool`; a tactic that succeeds or fails as a flag (`generate_i2p_instance`'s `print`)
↦ `Bool`.

**Failure levels** (probed: `first`, `match`, `solve`, `repeat`, `try` and `||` catch level 0 and pass level `n > 0` on
as `n − 1`; `lazymatch`, `;` and `; [ … ]` pass every level unchanged; `tryif c then a else b` catches level 0 in `c`
and passes `n` on as `n − 1`, like `first`). No error recovery anywhere (Ltac has none): every entry (`elab` command), hint run (`liRunHint`), hook override, `liStep`/`liRStep` and catching combinator (`liFirst`, `liMatch`, `liTryIf`, `liProgress`, `liRepeat`, `liAllGoals`, `liUnshelve`) runs under `withoutRecover`, so that an error raised inside term elaboration — an unknown name, a constructor-shape error, a pattern error — fails the tactic rather than closing its goal by `sorryAx` as the host's `recover` would. `fail n msg` ↦ `liFail n msg`, an internal exception carrying the level (`n ≥ 1`; `fail` is `liNoMatch`, level 0; a transcribed script spells Coq's `fail`/`fail n msg` as the front `liFail n "msg"`, `liFail 0` the level-0 failure the combinators catch — the host's own `fail` tactic is no counterpart of Coq's `fail`: an untranslated host error, outside class 1, which no transcription spells (tested) — the
only level-0 failures are the port's own `liNoMatch` and the host failures `liHost` translates, the failure classes below). `first [t₁ | … | tₙ]` ↦ `liFirst #[t₁, …, tₙ]`: the alternatives in order on the restored state, a level-0 failure
taking the next, a level-`n` failure escaping as `n − 1`, all failing Coq's `No applicable tactic.` (probed under the
switch's `coqc`: the alternatives' own failures, a last `fail "msg"` included, are not reported); `match goal with`
arms and `match c with` arms ↦ `liMatch` over the arms (an arm given already selected by its pattern; an arm whose
pattern does not match is absent or fails at level 0), the last arm's failure reported, no arm `No matching clauses for
match.` (probed); a `lazymatch` ↦ the one arm its pattern selects, its failure passed on; `solve [t]` ↦ `liSolve t`
(`No applicable tactic.`, probed); `try t` ↦ `liTry t` (the front `liTry t` for a printed script, with `liRepeat t` and `liAllGoals t`); `repeat t` ↦ `liRepeat t` (Coq's `tclREPEAT0 (tclPROGRESS t)`:
`t` under `progress` on each goal it produces, until a level-0 failure — a step that changes nothing is one; on the main goal, where Coq's `tclREPEAT0` is `tclINDEPENDENT`, every focused goal — unobservable in the generated proofs); `t₁ || t₂` ↦ `liOrElse t₁ t₂` (Coq's `first [progress t₁ | t₂]`, `t₂`'s failure reported); `tryif c then a else b` ↦ `liTryIf c a b`;
`progress t` ↦ `liProgress t` (Coq's `tclPROGRESS` compares each goal's hypotheses and conclusion before and after, `Progress.goal_equal`; here each goal's statement — its conclusion and its hypotheses, `liGoalStatement` — not its identity, which every refinement renews); `once t` ↦ `t` (Lean's tactics are
single-success); `solve [a | b]` (which upstream never writes) ↦ `liFirst #[liSolve a, liSolve b]`, not `liSolve (liFirst
…)`; `t₁; t₂` ↦ `t₁` then `liAllGoals t₂` (Coq's `;` runs `t₂` on every goal `t₁` produced; every body runs focused — a `def` with a front is `focus <| …`, so a body sees its own goal alone, as an Ltac invocation does, and a refinement returns the goals it made (`liRefineCore`), which the body reads instead of the ambient list; Lean's
sequencing runs it once on the goal list); `t; [t₁ | … | tₙ]` ↦ `t₁` … `tₙ` on the goals in order; `idtac` ↦ `pure
()`, `idtac "…"` ↦ `logInfo`.

**Refining.** `notypeclasses refine (c _ … _)` ↦ `liNotypeclassesRefine c`: the binders of `c`'s type as fresh
metavariables (`forallMetaTelescope`: the syntactic binders), the conclusion unified with the goal under
`withAssignableSyntheticOpaque` (Coq's `refine` assigns a goal's evar: `refine (eq_refl 1)` on `?n = 1` closes `?n`), no instance synthesis, the holes unification left: each a goal in binder order, except a hole
occurring in the type of another, which is shelved (left as the telescope made it: natural, or `synthetic` for an
instance-implicit binder, both assignable by unification); where the lemma's conclusion is itself an implication
(`tac_normalize_goal_impl _ _ _ _ _`, `simpl_impl_unsafe_impl changed _ P _ Q _`) the holes written bound the
telescope (`holes`, `forallMetaBoundedTelescope`), the conclusion's own arrow never opened; `notypeclasses refine (c
(lemma _ … _) _)` with a lemma written out inside ↦ `liLemmaApp lemma given` (every binder a fresh metavariable, the
explicit arguments given in order) and the refine's `inner`: the lemma's unassigned non-dependent holes goals before
`c`'s own, in Coq's order (the automation's `tac_li_apply (type_goto _ _ _ _ _ _ _) _`); a term
with holes bound by `open_constr` and matched in a `lazymatch` pattern (`liRStepUntil id`) ↦ the holes natural
metavariables, the match a reducible `isDefEq` under `withoutModifyingState` (Ltac's evars in a bound term match
anything and are not instantiated by the match); `simple notypeclasses refine` ↦
`liSimpleNotypeclassesRefine` (every hole a goal); `refine` ↦ `liRefine` (dependent holes shelved; every hole whose type
is a class resolved through the search hook, `liSynthInstance`, as Coq's `refine` resolves every class-typed hole);
`simple refine` ↦ `liSimpleRefine`; `refine (λ a, _)` on a goal ↦ `intro` (when the goal's type is still a
metavariable, it is first made `∀ a : A, ?T`); `intro`/`intros`/`move => _`/`case`/`split`/`exfalso` ↦
`liIntro`/`liIntros`/`liIntroDrop`/`liCaseGoal`/`liSplit`/`liExfalso` (`split` exactly one constructor, found after
reduction, as Coq's); stdpp's `done` and `fast_done` ↦ the counterparts of `solvers.lean` (their arms: `eassumption` ↦
`assumption`, `symmetry` ↦ `symm`, `apply not_symmetry` ↦ `apply Ne.symm`, `reflexivity` ↦ `liReflexivity` (`rfl`, then `Std.Refl.refl` for a relation with a `Std.Refl` instance — Coq's resolution of `Reflexive R`), `trivial` ↦
`liTrivial` — Coq's `trivial`: `assumption`, `intro; trivial`, the local hints, then the `core` database's cost-0 hints for
the goal's head, each complete, the database carried hint by hint as `@[li_hint_extern 0 (pattern) : core]` (the ledger's
`core` table) —, `eexists` ↦ `liEexists`, `exists t` ↦ `liExistsTerm t` (the counterpart's `eexists`, then the witness it left unified with `t`; the tactic fronts `liEexists`/`liExists t`), `destruct t` on a term that is not a variable ↦ `liDestructTerm t pat` (`tactics.lean`, the front over `li_destruct_term_ref`: the term generalised in the goal and in every hypothesis mentioning it, the variable destructed, the fields placed before the first mentioning hypothesis), `discriminate` ↦ `liDiscriminate`, `contradiction` ↦ `contradiction`, the ledger's `primitive` rows);
`injection H` ↦ `Meta.injection` with the derived equalities reverted into the goal; `subst` ↦ `subst_vars`;
`assert_succeeds t`/`assert_fails t` ↦ `t` on a saved state restored either way (`assert_is_trivial`); `case` on a goal `∀ p : A × B, G p` leaves
`∀ a b, G (a, b)` (Coq's `case` introduces nothing), so `liCaseGoal` reverts the fields Lean's `cases` introduced;
`unify a b` (no database) ↦ `isDefEq` at the default transparency, any metavariable assignable; `class_apply c` ↦ `liClassApply c` (the conclusion unified at `typeclass_instances`' opacity, the premises goals, a dependent hole shelved: Coq's `autoapply … with typeclass_instances`, probed).
`exact e` ↦ `liExact e`; `exact: eq_refl` ↦ `liExactEqRefl` (the goal unified with `?a = ?a`); `change e` ↦ `liChange
e` (checked); `change_no_check e` ↦ `liChangeNoCheck e` — as upstream's, no conversion check at the step (`MVarId.replaceTargetDefEq`), the kernel checking the declaration's term as Coq's kernel checks at `Qed` (checked as `change`, `compute_map_lookup`'s walk over `min_array`'s ten-block code map — each `<[x:=s]> Q !! y` to `Q !! y` a conversion computing the host's tree-map insert — exhausts `whnf` (`Std.DTreeMap.Internal.Impl.rec` 97,669 unfoldings at 100,000 heartbeats; still running at 4,000,000 after 419 s), where upstream's kernel computes the same conversions once at `Qed`; an unconvertible `change_no_check` is refused at the declaration, noisily, as upstream's at `Qed` — `proof_state_tests`'s `change_no_check` section): every other change of a goal or a hypothesis in the port is a conversion the elaborator verifies (`isDefEq`, as Coq's `change` requires convertibility) or carries its proof (`rewrite`/`simp only`/`autorewrite` ↦ `MVarId.rewrite`/`Meta.simp` applied by their equality: `replaceTargetEq`, `replaceLocalDecl`, `applySimpResultToTarget`); never a `replaceTargetDefEq` on a propositional rewrite's result, which the elaborator accepts and the kernel refuses (doing so in `liRIntroduceTypedStmt` with `fmap_insert`'s result gives `(kernel) application type mismatch`); `change pat with repl` (pattern variables instantiated per occurrence) ↦ `liChangePatternTerm` on the term then `liChangeTarget` (every subterm sharing the pattern's head and arity and unifying with a fresh copy at reducible transparency replaced, a partial application a subterm as Coq's `bi_sep ?a`; no occurrence no change, as Coq's — hence upstream's `progress change`; `liToSyntax`'s chain); `t in *` over the hypotheses ↦ `liEachHyp`/`liChangeHypsWhere` (`base.lean`): one hypothesis at a time with the goal's context re-read after each change — a change re-creates the hypothesis and its dependents under new free variables (`changeLocalDecl`, `replaceLocalDecl`), so a fold over the context captured beforehand hands a later change a stale one — and the comparison on the instantiated type, a type carrying an assigned metavariable being no change; `constructor` ↦ `liConstructor`, `split` ↦ `liSplit`, `eexists` ↦ `liEexists`, `left`/`right` ↦ `liConstructorNth` (the goal reduced to its quantified inductive as Coq's `reduce_to_quantified_ind` — `whnf` at the head and under the products, which are introduced before the constructor is applied); `t₁ || t₂` ↦ `liOrElse t₁ t₂` (`tclORELSE`: `t₂`'s failure reported); `simpl` ↦ `liSimplTac` (`dsimp` with no lemmas and the default
simprocs: β, η, ι, ζ, projections and literal arithmetic — less the simprocs upstream's `simpl never` set silences,
`simpl_never_simproc`: stdpp's `Z.of_nat`, `Z.add`, `Z.sub`, `Z.mul` and Lithium's `mult`, `N.shiftl`, `N.shiftr`
through the dictionary, so `(1 + 1 : Int)`, `((1 : Nat) : Int)`, `(2 * 3 : Nat)` stay where nat `1 + 1` computes, as
upstream's `simpl` leaves `(1 + 1)%Z` and `Z.of_nat 1` and computes nat `1 + 1`;
probed under the switch's `coqc`) and Coq's δι on a projection of a transparent constant
(`liReduceInstanceProj`: `(SG.simplify_goal_proof T).i2p_P` must reduce to the
registered lemma's statement), the two passes to one fixpoint as Coq's `simpl` is one normalisation. The diagnosis,
probed at 4.32.2: `dsimp` with no lemmas never δ-unfolds a constant, and `dsimp only [inst]` makes no progress because
the instance sits in an instance-implicit argument of the projection, which Simp's congruence traversal never visits,
while `Simp.reduceProjFn?` reduces a class projection only when its instance argument is syntactically a constructor
application or when the projection itself is named in the simp set (then it unfolds through the instance at
`.instances` transparency; `dsimp only [SimplifyGoal.simplify_goal_proof, IPropToProp.i2p_P]` does reduce it) — an
enumeration of every projection, which Coq's `simpl` does not need. The rule therefore is Coq's: at every projection
application whose major argument `whnf` at default transparency (every constant but an `@[irreducible]` one;
instances are `implicitReducible`, below `whnfR`) brings to a constructor, the field; with the criterion that only a
projection of a class or record that is the counterpart of an upstream class or record reduces — declared under a
namespace of the port or of iris-lean — Lean core's and Std's classes (`OfNat`, `HAdd`, `Ord`, `BEq`, `Inhabited`,
`Decidable`, …) being the host's spelling of Coq's definitions and constructors, which `simpl` leaves applied
(`(1 : Int)`, `x + 1`, `compare a b`, `default`, `a == b` stay); except the projections
registered `simpl never` (`simpl_never c`, `base.lean`: Iris's `Arguments bi_sep … : simpl never` on the connectives
through the dictionary, `Opaque li_modal`, RefinedC's on `ty_own`, `ty_own_val`, `ly_size`, stdpp's `simpl nomatch` on
`lookup`/`insert` as iris-lean's `PartialMap.get?`/`insert`) and the parent projections of Lean's structure encoding;
probed in `proof_state_tests`. Coq's `simpl` also unfolds a `Fixpoint` applied to a constructor in its principal
argument, and leaves it applied when the match would be stuck: the host's smart unfolding of a recursive definition
(`liReduceFixpoint`: `unfoldDefinition?`, `none` on a stuck match; a reducible abbreviation over one, `bigSepL` over
`bigOpL`, unfolded to reach it), under the counterpart criterion and the `simpl never` set — and the host's spellings
of the stdlib's list fixpoints (`List.foldr`, `List.foldl`, `List.map`, `List.append` behind `++`, `List.zipWith`,
`List.zip`, `List.length`: `liCoreListFixpoints`, recursing on the list as upstream's do, so unfolded on a constructor
list and left on a variable one as Coq's `simpl`), where core's other
recursive definitions (`Nat.add`, recursing on the other argument than Coq's) stay, the simprocs computing the literal
cases upstream computes; a non-recursive definition whose body is a `match` on an
argument given as a constructor unfolded to the branch (`liReduceMatch`: `unfoldDefinition?` then `reduceMatcher?`, left
folded where the matcher is stuck — Coq's `simpl` unfolds a constant when its body admits an ι-reduction, `Tacred`'s
`red_elim_const`); a constant under upstream's `Arguments c a₁ … aₙ /`
directive unfolded once applied to the n arguments before the slash, whatever its body (`liReduceSlash` over the
`simpl_arguments` table of `base.lean` — upstream's four directives as registrations, `fn_ret_prop` and `sizeof`
registered, `fixpoint_test_rec`'s lost at its section's end and `set`'s without a counterpart, their rows); and ι on `if b then … else …` with `b` a constructor: the
host's `cond` (`bif`) reduced on a constructor scrutinee (`liReduceCond`; `ite`/`dite` have the builtin
`dreduceIte`/`dreduceDIte`); a `match` on a variable of a structure
type left folded as Coq's `simpl` leaves it — the passes and `dsimp` run with the host's structure η off (`etaStruct
:= .none`; `reduceMatcher?` otherwise η-expands the variable to its constructor: `match p with | (a, b) => P (a, b)`
to `P (p.1, p.2)`) — the field-less pattern `fun (() : Unit) => e`,
however, reaching the counterpart with no `match` at all, the host's elaborator having dropped it (`isMatchUnit?`,
Lean/Elab/Match.lean:1067), so the spec notation's `∃ () : unit, …` meets `liExist` as `∃ x : Unit, e` with `x`
unused where upstream's meets `simpl_exist_unit` (recorded on the `simpl` row); a lookup in a literal map computed
(`liReduceMapLookup`: `list_to_map [(k₁, v₁), …] !! k` with the keys and `k` closed, the host's `whnf` of the lookup
on the port's map counterpart, kept when it is `some vᵢ` or `none`); `cbv [ids]` ↦ the `cbv` counterpart (`liCbv`,
`li_cbv_ref`: `unfoldTactic` over the listed constants, the side flags' normal form — behind
`liFromSyntaxTerm` and `red_li_prod`: an `mdata` node — a hypothesis annotation — kept, the context's let-bindings never unfolded, as `cbv` reduces nothing of the context); `cbv beta`/`lazy beta zeta` ↦ `Core.betaReduce` with
`zetaReduce`; `unfold c` ↦ `Meta.unfold`; `unfold H`/`unfold H in *`/`cbv [H]` for a let-bound `H` ↦ `liZetaDeltaTarget` (the identity when `H` does not occur, as Coq's); `clear H` ↦
`liClear` (the `clear` counterpart, Coq's evar restriction, at every `clear H` site; the host's
`MVarId.clear` refuses a target holding an unassigned metavariable whose context carries `H`); `pose (H
:= v)` ↦ `MVarId.define` then `intro1P`; `fresh "x"` ↦ the local context's unused name.

**The goal and the proof mode.** `envs_entails Δ P` ↦ iris-lean's `Entails' Δ P`, `Δ` its hypotheses term (`emp`,
`∗`, `□?p` over name-annotated hypotheses), parsed by `parseIrisGoal?`. The `tac_*` lemmas are stated on `Entails'`
itself, the literal counterpart of `envs_entails` (a plain `def … := Entails`, which iris-lean's tactics and the dispatch's
matchers read as the proof-mode goal), so a refinement's holes, an `intro` or a `case` expose `Entails'` goals as they
are, with no retyping. Every body, every front and `liStep`
run in the main goal's local context (`withMainContext` at each body's head — one discipline):
the goal mentions the let-bound `IPM_JANNO` and the ambient `TacticM` context does not
hold it, as upstream's tactics run in the goal's context by construction; the hooks are called under it too, and
their docstrings state the contract (the goal expression is scoped to the main goal's context).
`liTactic` wraps through `LiEntails.li_entails` where the upstream `change`s to `LiEntails`. `case_eq x` ↦ `liCaseEq` (the
occurrences generalised with the equation, `cases`, the fields and the equation reverted: Coq's `∀ args, x = C args →
G`); a bare `clear` ↦ `liClearAll` (every hypothesis the goal does not mention); `have : T; [tac | ]` as a probe whose
first branch ends in `fail` ↦ a fresh goal of `T` in the goal's context, the state restored whatever the outcome; the
goal selector `[ idtac ]` after `;` ↦ the count of unsolved goals, one or the selector's level-0 failure. **The three
failure classes**: ordinary no-match or exhaustion — the level-0 failure and the levels above, which the combinators treat
as Ltac's; unsupported capability — a stub (`liNotPorted`), an unported arm, a parked counterpart or a refused shape
(`liUnsupported`, `liRefuse`), the missing engine — uncatchable by every exported combinator (`liFirst`, `liMatch`,
`liSolve`, `liTry`, `liTryIf`, `liRepeat`, `liOrElse`, the probes), so no alternative is ever chosen from it: a pattern may
reject an inapplicable arm before a missing body is invoked (the arms of a `match goal` are selected by their patterns
first), but once the body is required its absence never means "try the next arm" — the bare `refined_solver` under
`tryif` raises rather than taking the else branch; implementation error — a cycle bound, the
kernel's check throwing, the runtime errors and by default every host
exception the port has not translated — uncatchable likewise (`liUncatchable`; `base.lean`'s `FailureClasses`). Class 1
has two sources only: the port's own raise (`liNoMatch`, `liFail n`) and a host primitive's ordinary failure
translated at its call site (`liHost` with the table `LiHostPrim.heads`: `apply`, `constructor`, `exact`, `rfl`,
`assumption`, `contradiction`, `symm`, `omega`, `lia`, `intro`, `cases`, `injection`, `rewrite`, `clear`,
`synthInstance`, iris-lean's `istart`/`iintro`/`isplit`/`ipureintro`/`iempintro`/`iassumption` — each site naming the
primitive it calls for upstream's tactic of that role); a `throwError` left untranslated in the port is an
implementation error by construction. Iris's `envs` computations (`envs_lookup`, `envs_delete`, `envs_app`, `Esnoc`, `env_lookup`,
the anonymous-name counter, `pm_eval`) ↦ iris-lean's `Hyps` operations in `MetaM` (`Hyps.find?`, `Hyps.remove`,
`Hyps.add`, `mkFreshIVarId`; upstream's `IAnon n` ↦ a fresh inaccessible name, `liAnonHypName` (iris-lean's own idiom
for an anonymous local, a shim), with a fresh `IVarId` — not `Name.anonymous`,
which iris-lean's `iHaveCore` resolves any non-identifier term to),
with two disciplines: a hypotheses term handed to a
`tac_*` lemma or a new goal is a `Hyps` record's `.tm` (`Hyps.add`'s and `Hyps.remove`'s `hyps'.tm` carry the name
annotations iris-lean parses; `Hyps.splitIntuitionisticSpatial`'s `eI`/`eS` do not, so `tac_persistent`'s and
`tac_do_accu`'s `Δᵢ`/`Δₛ` are instantiated from `Hyps.split`'s parts — every spatial hypothesis sent to the right, the
left part the intuitionistic nodes with their annotations — with the split's equivalence, the `Δᵢ ⊢ □ Δᵢ` proof from
`splitIntuitionisticSpatial` of that part, defeq to the annotated statement); and the known parts of a Lean-forced lemma's premise (`Δ'`, `p` from the `RemoveHyp` record,
`Δ'` from `Hyps.add`'s, `Δᵢ`/`Δₛ`) are passed to the lemma explicitly, only the entailment holes left as goals — the
analogue of upstream's `li_pm_reflexivity` computing them (a `simple` refine would make them synthetic-opaque goals
that `□?p Q` cannot unify). The context channel is upstream's own (a binding re-created around each synthesis does not reach every search site, because class goals under `focus` and after `setGoals` do not see a binding re-created around the
main goal, whereas upstream's class goals inherit `IPM_JANNO` by construction): `let_bind_envs` binds the hypotheses
term persistently on the goal as upstream does (reusing a binding `Δ` is or unifies with, else a fresh one replacing
the old, else a fresh `IPM_JANNO`), `liEnsureInvariant` re-establishes it before each step as upstream does, every
goal derived from the proof-mode goal — a search's class goal included — shares the context that holds it, and the
engine's tactic hints read it as `check_own_in_context`'s does. One named shim, `liUnfoldEnvsBinding`, closes what Lean
forces — iris-lean's `parseIrisGoal?` does not see through a let-bound hypotheses term — by unfolding the binding in the
goal (`zetaDelta`, as upstream's `li_pm_reduce` begins with `cbv [H]`) at a point where a `Hyps` operation or an
iris-lean counterpart reads the hypotheses term; upstream's own `H := Envs _ _ _` arms (`liFindHyp`, `check_own_in_context`,
`li_pm_reduce`, `li_unfold_lets_in_context`) read the binding without it. The goal-subterm `LET_ID` bindings are `let`
fvars.

**Patterns** (`lazymatch goal with | |- pat`, syntactic on the goal's `Expr` after `instantiateMVars` and
`consumeMData`, never up to reduction; `instantiateMVars` β-reduces an instantiated head where Coq keeps the redex, so
patterns are matched after it; a term handed to a body — `liFindHyp`'s key, `liExtensible_to_i2p`'s judgement, a
search's class goal — is instantiated at the body's head before any match on it, as upstream's `lazymatch` sees the
assignment: `liFindHyp`'s key can arrive as an assigned metavariable): a constant-headed pattern `c _ … ?x …` ↦ `match_expr`/`isAppOfArity` with
`getAppArgs`; an applied pattern variable `?P _ … _` (`n` arguments) ↦ `getAppFn`/`getAppArgs` split at `n` from the
end, `P` the head applied to the leading arguments, which must contain no pattern-bound variable (`hasLooseBVars`); a
bare pattern variable under binders may contain the named binders but not an anonymous one (`?G` in `∀ a1 a2 _, _ ⊢
?G` requires the last binder absent from `G`); a second-order `@?P x` ↦ the binder's body as a function; `∀ _ : ?A, _`
↦ `.forallE`; the non-dependent `?P -> ?Q` ↦ `.forallE` whose body has no loose bound variable 0 (upstream's
"unification variables cannot contain dependent variables" test); `(λ _, c …)` ↦ `.lam` with body `c …`; `context
[H]` ↦ `Expr.containsFVar`; `match ?x with _ => _ end` ↦ a matcher application (`Meta.isMatcherApp`); a notation-abbrev at a bound position (a
upstream `Notation` carried as an `abbrev` — the thirteen `notation-abbrev` rows of the typing's and the Iris instance's
ledgers, `liNotationAbbrevs`: `uninit`, `zeroed`, `malloced`, `malloced_early`, `tylocked`, `tylocked_token`,
`constrained`, `boolean`, `builtin_boolean`, `wand`, `wand_val`, `type_alive_own`, `TypeMono`) ↦ its expansion before
the head is read (`liNotationExpansion`: the head's δβ-unfolding while it is one of the thirteen — Coq's `match goal`
sees the expansion, a notation being parsing; a counterpart abbrev of an upstream definition, `sum_list`, `take`, `Forall`,
is upstream's own name and stays a head; `f_equiv'`'s `?f`; probed in `AutomationTests`);
`is_var H` ↦ `Expr.isFVar`; `get_head e` ↦ `Expr.getAppFn`; `H := Envs _ _ _ |- _` ↦ a let-bound hypothesis whose value
parses as iris-lean hypotheses.

**Shelving.** The shelf (`Evd.shelf`: the shelved goals in shelving order, `Evd.shelve` appending each; a stack of
frames, `push_shelf`/`pop_shelf`, the innermost first in `Evd.shelf`'s flattening) ↦ `liShelfExt`, an environment
extension holding, per proof root (`liProofRoot`: the host's pending synthetic declaration of the running tactic block,
the innermost enclosing the tactic's position), that proof's frames — Lean-forced: the host's tactic state has no
shelf, and the environment is what the host restores on backtracking together with the metavariable context
(`Tactic.SavedState.restore`), as Coq's proofview carries its shelf; `.local`, never exported; the state is the
elaboration branch's and persists on the main branch (a `def`'s proof, every declaration's under `Elab.async=false`)
for the rest of the file, so each proof owns its entries by its root, as Coq's one proof per vernacular gives by
construction, a finished proof's entry dropped when another proof clears. `shelve` ↦ `liShelve`: the main goal dropped
from the goal list, its metavariable made natural (assignable by unification, as Coq's shelved evar), onto the shelf;
the refine counterparts' dependent holes onto the shelf in the holes' order (Coq's `shelve_unifiable` after `refine`),
each keeping the kind the telescope gave it, natural or `synthetic`, assignable either way; its being unsolved at the
end is reported, as Coq reports a shelved goal at `Qed`. `class_apply`'s dependent hole is on no shelf (Coq's
`autoapply` poses it through `Clenv.res_pf` outside any `Refine` closure: a future goal of the enclosing command, which
`Proof.run_tactic`'s `with_shelf` shelves at the command's end ahead of that command's explicit shelves — probed under
the switch's `coqc`: `class_apply c_lemma; shelve. Unshelve.` lists the
evar `nat` before `?k = 0`, and after an earlier command's `shelve`); here it is one of the holes no site shelved,
below. `unshelve tac` ↦ `liUnshelve` (`internals.ml:271`, `with_shelf`): a frame opened for `tac`, which runs on the
whole goal list; then the frame's goals still unassigned — a goal assigned to another goal by `clear` or a context
restriction followed to it, Coq's `advance` (`liAdvance`); an aliased goal's last occurrence kept, Coq's `undefined`
being a fold from the right with a seen set — in shelving order, preceded by the metavariables `tac` left unassigned in
the listed goals' proof terms that no site shelved (Coq's future goals, oldest first), put at the front of the goal list
as synthetic-opaque goals; the frame's balance rests on a failing `tac`'s catcher restoring the state, as every
exported combinator does and Coq's backtracking does (a raw non-restoring catch leaves an empty frame, harmless).
`Unshelve` (the vernacular, `extratactics.mlg:550`, `Proof.unshelve`) ↦ `Unshelve`: every goal of the proof's shelf
still unassigned, advanced, in shelving order, removed from the shelf and put at the end of the goal list
(`proofview.ml`'s `unshelve`: `comb @ l`), as synthetic-opaque goals; the shelved goals being the unassigned
metavariables of the root's proof term off the goal list; those no site shelved (a host tactic's own holes,
`class_apply`'s dependent hole) follow the shelf in creation order, where Coq shelves each command's future goals at
that command's end ahead of its explicit shelves (`Proof.run_tactic`) — unobservable on the ten tutorial functions
(none unassigned at any `Unshelve`); a metavariable outside the
proof term is nobody's goal here where Coq's `Qed` refuses an undefined evar (a failure mode, not a result).
`shelve_sidecond` keeps upstream's `SHELVED_SIDECOND` marker.

**Instance search.** The realisation of `typeclasses eauto` on Lithium classes is not ported here
(Rocq's resolution as Lithium relies on it is re-implemented in the experimental package `RefinedC.Search`). The port
declares the engine's extension points in `hooks.lean`, at upstream's two call shapes and in the hook style,
failing closed and noisily when nothing is registered (`liNoEngine`, an exception every combinator propagates as it
propagates a runtime error: an unregistered engine is a configuration error, not an exhausted search): `li_search_first db goal` — `typeclasses eauto with db` on a class goal, `constr:(_ : C)`, `exact inhabitant`, a `refine`'s class-typed hole:
the first solution, or `none` when the search is exhausted — and `li_search_enum db goal k` — `once (…; [… | typeclasses
eauto | k])`: the solutions in the search's order, each tried with `k` until one succeeds. The registration tables are
the port's, in `base.lean`: the databases, the modes, the externs, and the upstream positions of the
typing's registrations (`upstream_registration`, the generated `RefinedC/Typing/UpstreamOrder.lean`) — the counterpart of Coq's
registration counter, which keys equal-cost candidates by upstream's order wherever the port's split modules placed
their declarations. The counterparts over them:
`typeclasses eauto [with db]` and `constr:(_ : C)` ↦ `liSynthInstance ty db` (the class goal's context holding the binding above); `solve
[typeclasses eauto with db]` ↦ `liTypeclassesEauto db`; `typeclasses eauto with li_entails` ↦ the same with
`` `li_entails ``; `liFindInContext`'s multi-success ↦ upstream's loop over `li_search_enum` with its continuation. The
tables the engine reads are the port's, upstream's registration commands as counterparts in `base.lean`: `Create
HintDb db [discriminated]` ↦ `create_hint_db db [discriminated]`; `Hint Constants/Variables/Projections Opaque : db` ↦
`hint_constants_opaque db` and its siblings; `Hint Transparent c : db` ↦ `hint_transparent c : db`; `Hint Opaque c : db`
and `Typeclasses Opaque c` ↦ `hint_opaque c : db` (`typeclass_instances` is Coq's own database, created in
`definitions.lean`; its opaque set is upstream's: every class by rule, as Coq's `Class` command registers each, and the
upstream's `Typeclasses Opaque` definitions — RefinedC's own and the dependencies' through this dictionary — in the
generated modules `opacity.lean` and `RefinedC/Typing/Opacity.lean`, which `scripts/reports/opaque-set.py` regenerates from
the oracle's `Print HintDb` and checks for drift); `Hint Mode C (+|!|-)*` ↦ (the modes' meaning `LiHintMode.allows`: `+` ground, `!` a known head, `-` anything) `attribute [li_hint_mode …] C`, one mode per argument (the `-` modes also
`outParam`s, for Lean's elaboration), cumulative as Coq's: a second `attribute [li_hint_mode …] C` adds a vector, a goal passing under any (`liHintModesAllow`), a dependency's class registered at its counterpart's argument layout (`base.lean`'s dependency section); `Hint Extern cost (pattern) => tac : db` ↦ `@[li_hint_extern cost (pattern) : db]
def tac : TacticM Unit` — a named hole in the pattern carries its type (`(?f : A → Prop) _`): an untyped hole's applications reopen as bare holes and the pattern widens past Coq's, so a pattern whose elaboration leaves a postponed hole is refused at registration (`liRefusePostponedHoles`) —, the tactic run on the class goal and the goals it leaves the search's (`db` also `core`, the
database Coq's `trivial` consults — `liTrivial` runs its cost-0 hints by the goal's head, `liCoreHints`; a `Hint Resolve c :
core` ↦ `@[li_hint_resolve 0 (pattern) : core] theorem c' : … := …`, the registration carrying the term `c'`, the counterpart of `c`, applied by `trivial`'s counterpart through its conclusion's unification with the goal) (the registration tagged `li_extern_single_success` where the upstream tactic has at most one success — `notypeclasses refine`, `class_apply`, `solve`, `exact`, not an `eassumption` — read by the engine); an instance at `| cost`
↦ `instance (priority := 1001 − cost)` (Lean's instance table, with upstream's `ipm_backtrack` question gone: the
engine backtracks by default). `unify a b with db` ↦ `liUnify a b db`: `isDefEq` under `Meta.withCanUnfoldPred` with
the database's transparency state composed with Lean's reducibility (`liWithHintDbUnify`: an `@[irreducible]` constant —
Lean's seal, Coq's `Opaque` and `Qed`, `locked` among them — never unfolds, then the database's rule), any metavariable assignable; Coq's flags (`tactics.ml:3456–3470`, `unification.ml:629/756/980`):
`modulo_delta = state` and `modulo_conv_on_closed_terms = Some state` for the terms, `modulo_delta_types = full` for
the types of a metavariable and its instance — in Lean the comparison `checkTypesAndAssign` makes under
`withInferTypeConfig`, told apart from the terms' run by the `zetaDelta` setting the host resets there. During term comparison local definitions unfold according to the database
through Lean's `zetaDeltaSet`; both kinds of expression let undergo zeta reduction, including inside
an unfolded definition. Two recorded
differences, laxer: the host's postponed implicit arguments are compared under the same reset, full delta where
Coq's `modulo_delta` governs every argument; and `isDefEqProj`'s class-projection bump resets the mark on the struct
arguments, so a class's `.proj` on two instances unfolds them under an all-opaque database where Coq's `unify` fails
(both pinned by `proof_state_tests`). the host's own type inference runs under the same reset — `getLevel`'s `whnfD` inside `inferTypeImp`'s `withInferTypeConfig`, so a binder marker such as `outParam` unfolds there by Lean's rule. `liWithHintDb`, the search engine's reading, is unchanged. The four fallback externs wait for the
user's ruling.
-/

namespace RefinedC.Lithium
open Lean Elab Meta Tactic Qq
open _root_.Iris Iris.BI Iris.ProofMode

universe u

/-! ## The Ltac dictionary's counterparts (not items: the counterparts of Coq's tactic language, see the head) -/
section LtacTactics

/-- The dictionary's notation-abbrev rows: the thirteen bare-name `Notation`s the typing theories declare, each carried
as an `abbrev` (the `notation-abbrev` rows of `RefinedC/Typing/CORRESPONDENCE.md` and `RefinedC/Iris/`'s `uninit`;
`TypeMono` a class) — exactly these, so that a counterpart abbrev of an upstream *definition* (`RefinedC.Caesium.sum_list`, `take`,
`Forall`, …), which Coq's `match goal` sees by name, stays a head. -/
def liNotationAbbrevs : Array Name :=
  #[`RefinedC.Iris.uninit, `RefinedC.Typing.zeroed, `RefinedC.Typing.malloced, `RefinedC.Typing.malloced_early,
    `RefinedC.Typing.tylocked, `RefinedC.Typing.tylocked_token, `RefinedC.Typing.constrained, `RefinedC.Typing.boolean,
    `RefinedC.Typing.builtin_boolean, `RefinedC.Typing.wand, `RefinedC.Typing.wand_val, `RefinedC.Typing.type_alive_own,
    `RefinedC.Typing.TypeMono]

/-- A term as Coq's `match goal` reads it where the port spells an upstream `Notation` as an `abbrev` (the dictionary's
notation-abbrevs, `liNotationAbbrevs`: `constrained ty P` for `own_constrained (persistent_own_constraint P) ty`,
`wand`, `zeroed`, `tylocked`, …): the head's δβ-unfolding, repeated while the head is one of the thirteen — a notation
is parsing, so upstream's pattern never meets one; any other head, a counterpart abbrev of an upstream definition included,
is upstream's own name and stays. The rounds are bounded by the term's size (each unfolds a constant at the head);
exhaustion is an implementation error. -/
def liNotationExpansion (e : Expr) : MetaM Expr := do
  let mut e := e
  for _ in [0:e.approxDepth.toNat + 1] do
    let some c := e.getAppFn.constName? | return e
    unless liNotationAbbrevs.contains c do return e
    let some e' ← withReducible (unfoldDefinition? e) | return e
    e := e'.headBeta
  liImplError m!"liNotationExpansion: the head's unfolding did not end within the term's depth: {e}"

/-- Ltac's `fail n msg`: level `n ≥ 1` as an internal exception carrying the level (`liFailExceptionId`, `base.lean`);
level 0 is the port's ordinary failure `liNoMatch` (class 1). -/
def liFail {m : Type → Type} [Monad m] [MonadExcept Exception m] [AddMessageContext m] {α : Type} (n : Nat) (msg : String) : m α :=
  if n == 0 then liNoMatch msg
  else throw (Exception.internal liFailExceptionId
    (({} : KVMap).insert `level (.ofNat n) |>.insert `msg (.ofString msg)))

/-- The failure level of an exception (0 for every ordinary error). -/
def liFailLevel : Exception → Nat
  | .internal id extra => if id == liFailExceptionId then extra.getNat `level else 0
  | _ => 0

/-- The exception as it escapes a `first`/`match`/`solve`/`repeat`/`try`: level `n` becomes `n − 1`, level 1 an
ordinary error. -/
def liFailDecr (e : Exception) : Exception :=
  match e with
  | .internal id extra =>
    if id == liFailExceptionId then
      let n := extra.getNat `level
      if n ≤ 1 then Exception.error .missing (.tagged liNoMatchTag (extra.getString `msg))
      else Exception.internal id (extra.insert `level (.ofNat (n - 1)))
    else e
  | e => e

/-- A counterpart's refusal at a recorded stop condition (the joint class holes in
`liRefineCore`): unsupported capability (class 2), naming what the counterpart does not do — the standing fail-closed
rule's noisy stop. -/
def liRefuse {α : Type} (what : MessageData) : TacticM α := liUnsupported m!"refused: {what}"

/-- An exception no exported combinator catches: the host's interrupts and runtime errors, the failure classes 2
and 3 — unsupported capability (`liIsUnsupported`, the no-engine failure with it) and implementation error
(`liIsImplError`) — and everything that is not class 1: only the
port's own ordinary failure (`liNoMatch`, `liFail` at its level) and a host primitive's ordinary failure translated
at its call site (`liHost`) are what the combinators handle (`base.lean`'s `FailureClasses`). -/
def liUncatchable (e : Exception) : Bool :=
  e.isInterrupt || e.isRuntime || liIsNoEngine e || liIsUnsupported e || liIsImplError e || !liIsNoMatch e

/-! The combinators below run their applications under the command's heartbeat budget, as the host's own tactics do.
There is no per-application unit (`withCurrHeartbeats` at every arm, goal, operand and
iteration, so that no total spans more than one application): the limit is not raised at every point; a function whose legitimate proof
needs more than the default gets a declaration-scoped `set_option maxHeartbeats … in` with its reason, which the
printer emits from the source's recipe (`frontend/LEAN-PRINTER.md` L-heartbeats); no other budget machinery. A
step that spends the command's budget stops with the host's own message, a genuine stop. -/
/-- Ltac's `first [t₁ | … | tₙ]`: the alternatives in order, each on the restored state; a level-0 failure tries the
next, a level-`n` failure escapes as `n − 1`; when all fail, Coq's `No applicable tactic.` (probed under the switch's
`coqc`: the alternatives' own failures are not reported). -/
def liFirst {α : Type} (ts : Array (TacticM α)) : TacticM α := do
  for t in ts do
    -- no error recovery inside an arm (Ltac has none; Lean's `first` turns it off the same way): an elaboration error
    -- in an arm's term is a failure of the arm, never a `sorryAx` closing its goal
    match ← tryCatch (do return .ok (← withoutRecover t)) (fun e => return (.error e : Except Exception α)) with
    | .ok a => return a
    | .error e =>
      if liUncatchable e then throw e
      unless liFailLevel e == 0 do throw (liFailDecr e)
  liNoMatch m!"No applicable tactic."

/-- Ltac's `match goal with | pat₁ => t₁ | … end` (and `match c with …`) over its arms, each arm given already
selected by its pattern: the arms in order, each on the restored state; a level-0 failure of an arm's body tries the
next arm, a level-`n` failure escapes as `n − 1`; when every arm fails, the last arm's failure (probed), and with no arm
Coq's `No matching clauses for match.` -/
def liMatch {α : Type} (arms : Array (TacticM α)) (what : String := "match") : TacticM α := do
  let mut last : Option Exception := none
  for t in arms do
    match ← tryCatch (do return .ok (← withoutRecover t)) (fun e => return (.error e : Except Exception α)) with
    | .ok a => return a
    | .error e =>
      if liUncatchable e then throw e
      if liFailLevel e == 0 then last := some e else throw (liFailDecr e)
  match last with
  | some e => throw e
  | none => liNoMatch m!"{what}: No matching clauses for match."

/-- Ltac's `try t`. -/
def liTry (t : TacticM Unit) : TacticM Unit := liFirst #[t, pure ()]

/-- Ltac's `t₁; t₂` (Coq's sequencing: `t₂` on every goal `t₁` produced): `liAllGoals t₂` after `t₁`. -/
def liAllGoals (t : TacticM Unit) : TacticM Unit := do
  let mut acc := #[]
  for g in ← getUnsolvedGoals do
    unless ← g.isAssigned do
      setGoals [g]
      withoutRecover t
      acc := acc ++ (← getUnsolvedGoals)
  setGoals acc.toList

/-- Ltac's `solve [t]`: `t` on the goal, which it must close; its failure Coq's `No applicable tactic.` (probed). -/
def liSolve (t : TacticM Unit) : TacticM Unit :=
  liFirst #[focus do t; unless (← getUnsolvedGoals).isEmpty do liNoMatch m!"solve: goals remain"]

/-- Ltac's `tryif c then a else b`: a level-0 failure of `c` takes `b`, a level-`n` failure escapes as `n − 1` (as
`first`; probed). -/
def liTryIf (c a b : TacticM Unit) : TacticM Unit := do
  match ← tryCatch (do withoutRecover c; return (none : Option Exception)) (fun e => return some e) with
  | none => withoutRecover a
  | some e =>
    if liUncatchable e then throw e
    if liFailLevel e == 0 then withoutRecover b else throw (liFailDecr e)

/-- A goal's statement as Coq's `Progress.goal_equal` compares it: its conclusion and its hypotheses (name, type,
value), instantiated. -/
def liGoalStatement (g : MVarId) : MetaM (Expr × Array (Name × Expr × Option Expr)) := g.withContext do
  let hyps ← (← getLCtx).foldlM (init := #[]) fun acc d => do
    if d.isImplementationDetail then return acc
    return acc.push (d.userName, ← instantiateMVars d.type, ← d.value?.mapM instantiateMVars)
  return (← instantiateMVars (← g.getType), hyps)

/-- Ltac's `progress t`: Coq's `tclPROGRESS` compares the goals before and after (`Progress.goal_equal`: the hypotheses
and the conclusion of each); here the goals' statements (`liGoalStatement`: the conclusion and the hypotheses, in
order), not their identities, which every refinement renews. The hypotheses are compared
too: a change confined to the local context counts as progress in Coq, and `reduce_closed_Z`'s hypothesis arms
observe it. -/
def liProgress (t : TacticM Unit) : TacticM Unit := do
  let snap : TacticM (List (Expr × Array (Name × Expr × Option Expr))) := do
    (← getUnsolvedGoals).mapM fun g => liGoalStatement g
  let before ← snap
  withoutRecover t
  if (← snap) == before then liNoMatch m!"progress: no progress"

/-- Ltac's `t₁ || t₂` (`tclORELSE`): `t₁`, and on its level-0 failure `t₂` on the restored state — `t₂`'s own failure
reported where `first [t₁ | t₂]` reports `No applicable tactic.`; a level-`n` failure of `t₁` escapes as `n − 1`, as
`first`'s do (`start_function`'s `by [repeat constructor] || fail "in"
fnname "argument types don't match layout of arguments"`, whose message `liFirst` would replace). -/
def liOrElse (t₁ t₂ : TacticM Unit) : TacticM Unit := do
  -- Coq's `t₁ || t₂` is `first [progress t₁ | t₂]` (the Ltac manual): `t₁` under `progress`
  match ← tryCatch (do return .ok (← withoutRecover (liProgress t₁))) (fun e => return (.error e : Except Exception Unit)) with
  | .ok a => return a
  | .error e =>
    if liUncatchable e then throw e
    unless liFailLevel e == 0 do throw (liFailDecr e)
    withoutRecover t₂

/-- Ltac's `repeat t`: Coq's `tclREPEAT0 (tclPROGRESS t)` — `t` under `progress` on the goal and then on each goal it
produced, until a level-0 failure, a step that changes nothing being one (the progress check belongs here and not in
`liRStep`: upstream's `liRStep` succeeds on a step that changes nothing, and its `repeat` stops).
The iterations share the command's heartbeat budget (the note above): the printed script's `liRepeat liRStep` is one command, where the
upstream's `repeat liRStep` runs under no budget at all, so a loop whose steps' sum exceeds the default stops with the
host's message, and the function's recipe then names the declaration-scoped figure a legitimate proof needs. -/
partial def liRepeat (t : TacticM Unit) : TacticM Unit := do
  if (← getUnsolvedGoals).isEmpty then return
  focus do
    match ← tryCatch (do withoutRecover (liProgress t); return (none : Option Exception)) (fun e => return some e) with
    | some e =>
      if liUncatchable e then throw e
      if liFailLevel e == 0 then pure () else throw (liFailDecr e)
    | none => liAllGoals (liRepeat t)

/-! The fronts of the three combinators a printed script writes where Lean's `repeat`/`try`/`all_goals` stood
(the printer prints them at its sites): `liRepeat t`, `liTry
t`, `liAllGoals t` — each `withoutRecover` over its counterpart, as every front is, so that the three failure classes
reach the script as the counterparts' rows say — ordinary no-match or exhaustion (class 1) handled as Ltac's `repeat`/`try`
handle it and as Coq's `all: t` propagates it, unsupported capability (class 2) and implementation error (class 3)
through uncatchably — where the host's `repeat`, `try` and `all_goals` catch every exception (on `t06_struct`'s setters
the host `repeat` turned the engine's class-2 refusal into "Type system got stuck"). `t` is one tactic, a `<;>` chain
or a parenthesised one included. -/
scoped elab (name := liRepeat_tactic) "liRepeat " t:tactic : tactic => withoutRecover (liRepeat (evalTactic t))
scoped elab (name := liTry_tactic) "liTry " t:tactic : tactic => withoutRecover (liTry (evalTactic t))
scoped elab (name := liAllGoals_tactic) "liAllGoals " t:tactic : tactic => withoutRecover (liAllGoals (evalTactic t))

/-- Coq's `fail n msg` for a transcribed script: `liFail 0 "msg"` the level-0 failure (`liNoMatch`), `liFail n "msg"`
the level `n ≥ 1` the combinators pass on as `n − 1` (the dictionary's "Failure levels": the host's `fail` is no counterpart of Coq's). -/
scoped elab (name := liFail_tactic) "liFail " n:num msg:str : tactic => withoutRecover do
  if n.getNat == 0 then liNoMatch m!"{msg.getString}" else liFail n.getNat msg.getString

/-- Coq's `split` as a tactic a printed proof names: the front of
`liSplit` (`tactics.lean`, the `split` extension point — the counterparts' `constructor 1` after
`reduce_to_quantified_ind; intros`, so on a tagged union's `SimplBoth P Q`, the `∀ b, SimplAndImpl b true true P Q`,
the bound variable is introduced as Coq's `intros` names it, `b`). Spelled `liSplit`: Lean's own `split` (the
`if`/`match` case split) holds the token in the port's proofs, and a printed script reaches Coq's `split` by
this spelling (`CORRESPONDENCE.md`, the dictionary's `split` row). -/
scoped elab (name := liSplit_tactic) "liSplit" : tactic => withoutRecover liSplit

/-- Coq's `unfold H` / `unfold H in *` / `cbv [H]` on a let-bound `H` in the goal (the host's `zetaDeltaFVars`, then the
`unfold` counterpart's side flags), the identity when `H`
does not occur — Coq's succeed then (probed under the switch's `coqc`: `pose (H := 1). unfold H in *. cbv [H].` with no
occurrence), where the host's `zetaDeltaTarget` fails to unfold (a failure that, swallowed at level 0,
would leave `li_unfold_lets_in_context`'s orphaned binding in the context). -/
def liZetaDeltaTarget (g : MVarId) (h : FVarId) : MetaM MVarId := g.withContext do
  let t ← instantiateMVars (← g.getType)
  unless t.containsFVar h do return g
  -- the body substituted (the variable's δ, the host's `zetaDeltaFVars`), then `unfold`'s side flags — the `unfold`
  -- counterpart with no constant to unfold (Coq's `unfold H`
  -- is `clos_norm_flags` with βιζ, so the redexes the substitution exposes are reduced)
  g.replaceTargetDefEq (← liUnfoldExpr #[] (← zetaDeltaFVars t #[h]))

/-! The intro family's realisations — `introTactic` (Coq's `intro [H]`), `introsTactic` (Coq's `intros`) — are
`RefinedC/Tactics/Structural.lean`'s, registered into `li_intro_ref` and
`li_intros_ref`; `liIntro`, `liIntroFresh`, `liIntroDrop` and `liIntros` (`tactics.lean`) read them under the counterpart
wrapper. -/

/-! The case family's and the bare `clear`'s realisations — `caseGoalTactic`, `caseEqTactic`, `clearAllTactic` — are
`RefinedC/Tactics/CaseSplits.lean`'s and `Structural.lean`'s, registered into
`li_case_goal_ref`, `li_case_eq_ref` and `li_clear_all_ref`; `liCaseGoal`, `liCaseEq`, `liClearAll` (`tactics.lean`) read
them under the counterpart wrapper. -/

/-! The constructor family's realisations — `liApplyNoEvars`, `liDecidedIntComparison`, `liStrictIntEq?`,
`liReduceToQuantifiedInd`, `constructorTactic`, `splitTactic`, `eexistsTactic` — are
`RefinedC/Tactics/Structural.lean`'s, registered into `li_split_ref`,
`li_constructor_ref` and `li_eexists_ref`; `liSplit`, `liConstructor`, `liConstructorNth` and `liEexists`
(`tactics.lean`) read the refs under the counterpart wrapper. -/

/-- Coq's `exfalso`. -/
def liExfalso : TacticM Unit := do
  replaceMainGoal [← (← getMainGoal).exfalso]

/-- The counterpart of `typeclasses eauto with db` / `solve [typeclasses eauto]` / `constr:(_ : C)` / `exact inhabitant` on
a class goal `ty`: the search engine's first-solution hook (`li_search_first`, `hooks.lean`); `none` when the search is
exhausted. The class goal's context holds the binding `let_bind_envs` posed on the proof-mode goal it derives from, as
upstream's does by construction; with no engine
registered the hook raises the no-engine failure. -/
def liSynthInstance (ty : Expr) (db : Name := `typeclass_instances) : TacticM (Option Expr) :=
  withMainContext do li_search_first db (← instantiateMVars ty)

/-- The shim for the let-bound hypotheses term, one function: iris-lean's `parseIrisGoal?` does not see
through a let-bound hypotheses term, so at a point where a `Hyps` operation or an iris-lean counterpart reads the
hypotheses term, the binding is unfolded in the goal (`zetaDelta`, as upstream's `li_pm_reduce` begins with `cbv
[H]`); `let_bind_envs`, through `liEnsureInvariant`, re-establishes it at the next step as upstream does. On a goal
whose hypotheses term is not a let-bound variable, nothing. -/
def liUnfoldEnvsBinding : TacticM Unit := do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData
  unless t.isAppOfArity ``Entails' 4 do return
  let .fvar h := (t.getArg! 2).consumeMData | return
  unless ← withMainContext (do return (← h.getDecl).isLet) do return
  replaceMainGoal [← liZetaDeltaTarget (← getMainGoal) h]

/-! ## The shelf (`Evd.shelf`; the dictionary's "Shelving" entry) -/

/-- The proof's root: the goal the running tactic block was opened on — Lean-forced: `TacticM` exposes the goal list
and not the root, which the host names only in the `Term.State`'s pending synthetic declaration of kind `.tactic`
(resolved after the block runs: `Term.runTactic`, `synthesizeSyntheticMVarsStep`); the innermost block enclosing
the current syntax's position, for a nested `by`. An implementation error when no block encloses it, or (at
`Unshelve`) when the root found is unassigned and not a goal (the host runs a block on a fresh metavariable when it
leaves an exporting context, where the root found holds no proof term). -/
def liProofRoot : TacticM MVarId := do
  let ref ← getRef
  let some pos := ref.getPos? | liImplError m!"shelf: the tactic has no source position, so the proof's root cannot be found"
  let mut best : Option (MVarId × Nat) := none  -- the block and its start (a byte position)
  for (m, d) in (← getThe Term.State).syntheticMVars do
    let .tactic code .. := d.kind | continue
    let (some s, some e) := (code.getPos?, code.getTailPos?) | continue
    if s.byteIdx ≤ pos.byteIdx && pos.byteIdx ≤ e.byteIdx && best.all (·.2 < s.byteIdx) then best := some (m, s.byteIdx)
  let some (root, _) := best | liImplError m!"shelf: no running tactic block encloses the tactic"
  return root

/-- Coq's shelf, per proof: for each proof root (`liProofRoot`) its frames (`push_shelf`/`pop_shelf`), each the goals
shelved in it in shelving order (`Evd.shelve`: `(hd @ l) :: tl`); the innermost frame last. An environment extension
(Lean-forced, the dictionary): restored on backtracking with the metavariable context; `.local`, never exported. The
state is the elaboration branch's: on the main branch — a `def`'s proof, every declaration's under `Elab.async=false` —
it persists for the rest of the file, so each proof owns its entries by its root, as Coq's one proof per vernacular
gives by construction, and a finished proof's entry (its root absent from the current metavariable context) is dropped
when another proof clears (`liShelfClearOf`). Read and written directly on the core state, not through `modifyEnv`,
which would flush the `Meta` caches at every shelving for a change no cache depends on. -/
initialize liShelfExt : EnvExtension (Array (MVarId × Array (Array MVarId))) ←
  registerEnvExtension (pure #[]) (asyncMode := .local)

/-- The frames of the proof `root` (one empty frame when it has none yet). -/
def liShelfFramesOf (root : MVarId) : CoreM (Array (Array MVarId)) :=
  return (((liShelfExt.getState (← getEnv)).find? (·.1 == root)).map (·.2)).getD #[#[]]

/-- The frames of the proof `root` changed by `f`, on the core state's environment (the docstring above). -/
def liShelfModifyOf (root : MVarId) (f : Array (Array MVarId) → Array (Array MVarId)) : CoreM Unit :=
  modifyThe Core.State fun s => { s with env := liShelfExt.modifyState s.env (fun es =>
    match es.findIdx? (·.1 == root) with
    | some i => es.modify i (fun e => (e.1, f e.2))
    | none => es.push (root, f #[#[]])) }

/-- `Evd.shelve`: the goals onto the running proof's top frame, in order. -/
def liShelfAdd (gs : Array MVarId) : TacticM Unit := do
  if gs.isEmpty then return
  liShelfModifyOf (← liProofRoot) fun fs => if fs.isEmpty then #[gs] else fs.modify (fs.size - 1) (· ++ gs)

/-- `push_shelf`: a fresh frame on the running proof's stack (`with_shelf`'s opening). -/
def liShelfPush : TacticM Unit := do liShelfModifyOf (← liProofRoot) (·.push #[])

/-- `pop_shelf`: the running proof's top frame, removed (`with_shelf`'s closing); an empty stack is an implementation
error (Coq's anomaly). -/
def liShelfPop : TacticM (Array MVarId) := do
  let root ← liProofRoot
  let fs ← liShelfFramesOf root
  let some top := fs.back? | liImplError m!"shelf: the frame stack is empty"
  liShelfModifyOf root (·.pop)
  return top

/-- `Evd.shelf` of the proof `root`: every frame's goals, the innermost frame first (`shelf evd = List.flatten
evd.shelf`, `push_shelf` consing the new frame at the head). -/
def liShelfAllOf (root : MVarId) : CoreM (Array MVarId) :=
  return (← liShelfFramesOf root).foldr (fun f acc => acc ++ f) #[]

/-- The running proof's shelf (`liShelfAllOf` at `liProofRoot`). -/
def liShelfAll : TacticM (Array MVarId) := do liShelfAllOf (← liProofRoot)

/-- `Evd.unshelve` of the proof's whole shelf (`Proof.unshelve`): the frames of `root` emptied; the entries of finished
proofs (a root without a declaration in the current metavariable context) dropped. -/
def liShelfClearOf (root : MVarId) : MetaM Unit := do
  let mctx ← getMCtx
  modifyThe Core.State fun s => { s with env := liShelfExt.modifyState s.env (fun es =>
    (es.filter fun e => e.1 == root || (mctx.findDecl? e.1).isSome).map fun e =>
      if e.1 == root then (e.1, e.2.map fun _ => #[]) else e) }

/-- The running proof's shelf emptied (`liShelfClearOf` at `liProofRoot`). -/
def liShelfClear : TacticM Unit := do liShelfClearOf (← liProofRoot)

/-- Coq's `advance` (`Evarutil.advance`, `proofview.ml`'s `undefined`): a shelved goal still undefined is itself; one
defined as another goal (`clear`, a context restriction: here an assignment to a bare metavariable) is that goal; one
defined by a term is solved and dropped. -/
def liAdvance (m : MVarId) : MetaM (Option MVarId) := do
  match (← instantiateMVars (mkMVar m)).consumeMData with
  | .mvar m' => return some m'
  | _ => return none

/-- The unassigned metavariables of the proof terms `terms` off the goal list `gs`, ordered as the shelf has them — the
shelf's entries first (advanced, unassigned, in shelving order, an aliased goal's last occurrence kept: Coq's
`undefined` is a fold from the right with a seen set; the caller passes the frames it reads), then the ones no site
shelved in creation order (the metavariable declaration's index) — and marked synthetic-opaque, as goals of the list
are. -/
def liShelvedGoals (terms : Array Expr) (gs : List MVarId) (shelf : Array MVarId) : MetaM (Array MVarId × Array MVarId) := do
  let mut left : Array MVarId := #[]
  for t in terms do
    for m in ← getMVarsNoDelayed t do
      unless gs.contains m || left.contains m do left := left.push m
  let mut backRev : Array MVarId := #[]
  for i in [0:shelf.size] do
    if let some m' ← liAdvance shelf[shelf.size - 1 - i]! then
      if left.contains m' && !backRev.contains m' then backRev := backRev.push m'
  let back := backRev.reverse
  let mut indexed : Array (Nat × MVarId) := #[]
  for m in left do
    unless back.contains m do indexed := indexed.push ((← m.getDecl).index, m)
  let rest := (indexed.qsort (·.1 < ·.1)).map (·.2)
  for m in back ++ rest do m.setKind .syntheticOpaque
  return (back, rest)

/-- The `refine` family of `c _ … _`: `c`'s binders as fresh metavariables, the conclusion unified with the goal
(under `withAssignableSyntheticOpaque`: Coq's `refine` assigns a goal's evar, as `refine (eq_refl 1)` on `?n = 1`
does), when `typeclasses` every unassigned hole whose type is a class resolved through the search engine's hook
(`liSynthInstance`, Coq's `refine` resolving every class-typed hole), the holes left: every one a goal in binder order
when `simple`, else those occurring in another hole's type shelved (left as created, natural or `synthetic`). The
binders are the syntactic ones (`forallMetaTelescope`, not the reducing form, which would open the `∀` inside
`IProp`'s `⊢`). The lemmas are stated on `Entails'`, so every goal a refinement exposes is one. -/
def liRefineCore (c : Expr) (simple typeclasses : Bool) (holes : Option Nat := none) (inner : Array Expr := #[]) :
    TacticM (List MVarId) := do
  let g ← getMainGoal
  let ms ← g.withContext do
    let (ms, _, concl) ← match holes with
      | some n => forallMetaBoundedTelescope (← inferType c) n
      | none => forallMetaTelescope (← inferType c)
    let target ← g.getType
    unless ← withAssignableSyntheticOpaque (isDefEq concl target) do
      liNoMatch m!"refine: the conclusion{indentExpr concl}\ndoes not unify with the goal{indentExpr target}"
    return ms
  if typeclasses then
    -- Coq's `refine` resolves its class holes jointly, with
    -- backtracking across them (`refine (twoHoles _ _ _)` with `C n`, `D n`: `C 2` fails on `D 2`, `C 1` then `D 1`);
    -- the counterpart resolves them one at a time, committing each first solution — the same only when no unresolved
    -- metavariable is shared by two class holes' types. Two such holes are refused before any is resolved, with the
    -- pair named; no joint resolution is built here.
    let classHoles ← ms.filterM fun m => do
      if ← m.mvarId!.isAssigned then return false
      return (← isClass? (← instantiateMVars (← inferType m))).isSome
    for m in classHoles do
      for m' in classHoles do
        if m != m' then
          let ty ← instantiateMVars (← inferType m)
          let ty' ← instantiateMVars (← inferType m')
          let shared? := ty.findMVar? fun x =>
            x != m.mvarId! && x != m'.mvarId! && (ty'.findMVar? (· == x)).isSome
          if let some x := shared? then
            liRefuse m!"refine: the class holes {ty} and {ty'} share the unresolved metavariable {mkMVar x}; Coq resolves them jointly with backtracking, the counterpart resolves them one at a time"
    for m in ms do
      unless ← m.mvarId!.isAssigned do
        let ty ← instantiateMVars (← inferType m)
        if (← isClass? ty).isSome then
          if let some inst ← liSynthInstance ty then
            unless ← isDefEq m inst do liNoMatch m!"refine: the instance {inst} does not fit the hole {m}"
  -- the goal (the binding of a synthesis may have renewed it, with the same statement and context)
  let g ← getMainGoal
  g.assign (mkAppN c ms)
  let holes ← (inner ++ ms).filterM fun m => return !(← m.mvarId!.isAssigned)
  let mut goals := #[]
  let mut shelved := #[]
  for m in holes do
    let dependent ← holes.anyM fun m' => do
      if m' == m then return false
      return ((← instantiateMVars (← inferType m')).findMVar? (· == m.mvarId!)).isSome
    if simple || !dependent then
      m.mvarId!.setKind .syntheticOpaque
      goals := goals.push m.mvarId!
    else shelved := shelved.push m.mvarId!
  -- `refine`'s `shelve_unifiable`: the dependent holes onto the shelf, in the holes' order
  liShelfAdd shelved
  replaceMainGoal goals.toList
  return goals.toList

/-- Coq's `refine (c _ … _)`: dependent holes shelved, class-typed holes resolved through the hook. `inner`: the
holes of a lemma written inside the refined term (`refine (tac_li_apply (lemma _ … _) _)`), goals before `c`'s own
holes, in Coq's order. The goals a refinement makes are returned (the focus rule of the dictionary): a body reads them from the refinement, never from the ambient goal list; a host tactic run through
`evalTactic` (`simp`, `rfl`, iris-lean's) returns no goals and leaves its own in the list the body focuses, which the
body then reads under its `focus` — the rule's refinement clause does not apply (`compute_map_lookup`). A recorded difference: a class-typed `inner` hole is not resolved through the hook as `c`'s own class holes are — unobservable
today (`tac_simpl_subst`, the one `refine` with inner holes, has none). -/
def liRefine (c : Expr) (holes : Option Nat := none) (inner : Array Expr := #[]) : TacticM (List MVarId) :=
  liRefineCore c false true holes inner
/-- Coq's `simple refine (c _ … _)`: no hole shelved. -/
def liSimpleRefine (c : Expr) : TacticM (List MVarId) := liRefineCore c true true
/-- Coq's `notypeclasses refine (c _ … _)`: no instance synthesis, dependent holes shelved. `holes` is the number of
holes written where the lemma's conclusion is itself an implication (`tac_normalize_goal_impl _ _ _ _ _`,
`simpl_impl_unsafe_impl changed _ P _ Q _`): the telescope opens that many binders, and no more, where the unbounded
telescope would open the conclusion's own arrow. -/
def liNotypeclassesRefine (c : Expr) (holes : Option Nat := none) (inner : Array Expr := #[]) : TacticM (List MVarId) :=
  liRefineCore c false false holes inner
/-- Coq's `simple notypeclasses refine (c _ … _)`: no instance synthesis, no hole shelved. -/
def liSimpleNotypeclassesRefine (c : Expr) : TacticM (List MVarId) := liRefineCore c true false

/-- Iris's `tac_eval` (proofmode/rocq_tactics.v:33), the lemma `iEval` refines with: `Q''` let-bound, "so that tactics
like `reflexivity` as called by `rewrite //` do not eagerly unify it with `Q`" — a shim for an Iris item iris-lean does
not state. -/
theorem tac_eval {PROP : Type} [Iris.BI PROP] (Δ Q Q' : PROP) (h : let Q'' := Q'; Q'' ⊢ Q)
    (h' : Iris.ProofMode.Entails' Δ Q') : Iris.ProofMode.Entails' Δ Q :=
  Iris.BI.BIBase.Entails.trans h' h

/-- Iris's `iEval (t)` (proofmode/ltac_tactics.v:234–238): `iStartProof; notypeclasses refine (tac_eval _ _ _ _ _); [let x
:= fresh in intros x; t; unfold x; reflexivity |]` — `t` runs on the entailment goal `x ⊢ Q` whose left side is the
let-bound evar, `unfold x` exposes the evar and `reflexivity` reads the rewritten `Q` into it; the main goal continues
with `Q'` so assigned. The port's pieces: `liNotypeclassesRefine`, `liIntroFresh`, `liZetaDeltaTarget` under the
`unfold` record, `liReflexivity` (rather than the typing's `iEval (rewrite /introduce_typed_stmt
!fmap_insert fmap_empty; simpl_subst)` as one `Meta.simp` with the host's simproc set over the proposition, put in
place by `congrArg` — a device nothing in upstream has). -/
def liIEval (t : TacticM Unit) : TacticM Unit := focus <| withMainContext do
  -- upstream's five holes (`Δ Q Q' h h'`), plus the two the port's statement makes explicit binders of the telescope
  -- (`PROP`, its `BI` instance), which the unification with the goal assigns
  let [gh, grest] ← liNotypeclassesRefine (← mkConstWithFreshMVarLevels ``tac_eval) (holes := some 7)
    | liImplError m!"iEval: two goals expected from `tac_eval`"
  setGoals [gh]
  let x ← liIntroFresh `x
  t
  liTacticCall `unfold do replaceMainGoal [← liZetaDeltaTarget (← getMainGoal) x]
  liReflexivity
  setGoals ((← getUnsolvedGoals) ++ [grest])

/-- Coq's `shelve` (`proofview.ml`'s `shelve`): the main goal dropped from the goal list, its metavariable natural
again, onto the shelf. -/
def liShelve : TacticM Unit := do
  let g ← getMainGoal
  g.setKind .natural
  liShelfAdd #[g]
  replaceMainGoal []

/-- Coq's `unshelve t` (`internals.ml:271`: `with_shelf t`, then the goals at the front of the list): a frame opened
for `t`, which runs on the whole goal list; the frame's goals still unassigned (advanced), in shelving order, preceded
by the metavariables `t` left unassigned in the listed goals' proof terms that no site shelved (the future goals,
oldest first: `with_shelf`'s `rev_append`), at the front of the goal list as synthetic-opaque goals. The frame's
balance rests on a failing `t`'s catcher restoring the state (every exported combinator does, through the restoring
`tryCatch`), as Coq's rests on backtracking; a raw non-restoring catch leaves an empty frame behind (harmless). -/
def liUnshelve (t : TacticM Unit) : TacticM Unit := do
  let terms := (← getUnsolvedGoals).toArray.map mkMVar
  let mut old : Array MVarId := #[]
  for e in terms do old := old ++ (← getMVarsNoDelayed e)
  liShelfPush
  withoutRecover t
  let frame ← liShelfPop
  let gs ← getUnsolvedGoals
  let (shelved, rest) ← liShelvedGoals terms gs frame
  -- the future goals are the terms' new metavariables: one there before `t` and never shelved by it stays where it was
  let rest := rest.filter fun m => !old.contains m
  setGoals ((rest ++ shelved).toList ++ gs)

/-- Coq's `Unshelve` (the vernacular, `extratactics.mlg:550`: `Proof.unshelve`, `proofview.ml`'s `unshelve`): every
goal of the proof's shelf still unassigned (advanced), removed from the shelf and put at the end of the goal list, in
shelving order; the proof's shelf then empty. The shelved goals are the unassigned metavariables of the root's proof
term off the goal list — those no site shelved after the shelf, in creation order (the dictionary's "Shelving" entry
records the departure: Coq shelves each command's future goals at the command's end) — as synthetic-opaque goals. -/
def Unshelve : TacticM Unit := do
  let root ← liProofRoot
  let gs ← getUnsolvedGoals
  if !(← root.isAssigned) && !gs.contains root then
    liImplError m!"Unshelve: the proof's root is unassigned and not a goal"
  let (shelved, rest) ← liShelvedGoals #[mkMVar root] gs (← liShelfAllOf root)
  liShelfClearOf root
  setGoals (gs ++ (shelved ++ rest).toList)

scoped elab (name := Unshelve_tactic) "Unshelve" : tactic => withoutRecover Unshelve

open Lean Elab Meta Tactic in
/-! The realisation of Coq's `change pat with repl` on a term, `liChangePatternTerm`, is `RefinedC/Tactics/Rewriting.lean`'s
`changePatternTactic`, registered into `li_change_pattern_ref`; the front
`liChangePatternTerm` (`tactics.lean`) reads it under the counterpart wrapper. -/

/-- Coq's `change_no_check e`: the goal replaced by `e` with no conversion check at the step — the kernel checks the
declaration's term, as Coq's checks at `Qed` (`MVarId.replaceTargetDefEq`; the dictionary's "Counterparts" entry:
checked as `change`, `compute_map_lookup`'s walk over a ten-block code map
exhausts `whnf` on the host's tree-map inserts). -/
def liChangeNoCheck (e : Expr) : TacticM Unit := do
  replaceMainGoal [← (← getMainGoal).replaceTargetDefEq e]

/-- Coq's `change e` (convertibility checked). -/
def liChange (e : Expr) : TacticM Unit := do
  replaceMainGoal [← liChangeTarget (← getMainGoal) e]

/-- Coq's `exact e`. -/
def liExact (e : Expr) : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let ty ← inferType e
    unless ← isDefEq ty (← g.getType) do
      liNoMatch m!"exact: the type{indentExpr ty}\ndoes not unify with the goal{indentExpr (← g.getType)}"
    g.assign e
  replaceMainGoal []

/-- ssreflect's `apply: c` and Coq's `apply c` for a printed script (the tail's `try apply: inhabitant`, the
`rc::lemmas` sugar's `try by apply: L; solve_goal`; the printer's two sites print it):
the host's `apply` as its tactic runs it — `elabTermForApply`, then `MVarId.apply` — under `liHost .apply`, so a
term that does not unify is the ordinary failure (class 1, the host's "Tactic `apply` failed"; Coq's level 0); an instance-implicit argument of the applied constant the host cannot
synthesize is left as a goal (`allowSynthFailures`), as ssreflect's `apply:` leaves the instance evar a goal —
`apply: inhabitant` on a `Prop` goal `G` turns it into `Inhabited G` (upstream's tail then prints that goal as
the remaining shelved one), where Coq's plain `apply inhabitant` fails at level 0 — the printed scripts'
`apply:` being ssreflect's; the dependent arguments evars, not goals (`newGoals := .nonDependentOnly`: ssreflect's
`apply:` leaves the premises alone as goals, six for `index_of_min_list_Z_take_last` — probed under the switch);
the term's elaboration through `liHost .elab` and the pending instance problems of an
elaborated compound term through `liHost .synth` (class 1, "failed to synthesize", both); an elaboration failure of
the term (an unknown identifier among them, which Coq's `try` absorbs) is class 3 through the `.elab` row,
the message naming the elaboration (`the host's `elaboration` failed outside its ordinary failure …: Unknown
identifier …`): a printed name the port lacks
is an unsupported surface, loud by the fail-closed rule (a departure, unobservable at the
two printed sites' upstream text, whose terms are identifiers the port has — observable as this message where it has
not). The new goals in the
host's order (`nonDependentFirst`), unobservable at the two sites (one goal each). -/
def liApplyTerm (stx : Term) : TacticM Unit := withMainContext do
  -- the elaboration under the `.elab` row: a compound term's instance problem that fails at elaboration (its type
  -- holding no hole, the elaborator does not postpone it) is the ordinary failure; any other elaboration error class 3,
  -- the message naming the elaboration
  let mut val ← liHost .elab (instantiateMVars =<< Tactic.elabTermForApply stx)
  if val.isMVar then
    liHost .synth Term.synthesizeSyntheticMVarsNoPostponing
    val ← instantiateMVars val
  -- the lemma's dependent arguments (those another premise's type mentions) are evars the premises determine, never
  -- goals: ssreflect's `apply:` leaves six goals for `index_of_min_list_Z_take_last` (`numgoals`, probed under the
  -- switch), where the host's `nonDependentFirst` appends `m xm xi` as three goals of type `Nat`/`Int` on
  -- which the sugar's `solve_goal` fails; one left unassigned returns at `Unshelve` (the
  -- dictionary's "Shelving" entry: a hole no site shelved, in creation order)
  let gs ← liHost .apply ((← getMainGoal).apply val (cfg := { newGoals := .nonDependentOnly, allowSynthFailures := true }))
  liHost .synth Term.synthesizeSyntheticMVarsNoPostponing
  replaceMainGoal gs

scoped elab (name := liApply_tactic) "liApply " t:(colGt term) : tactic => withoutRecover (liApplyTerm t)

/-! ## The fronts over the host's primitives a printed script's hand-written hole calls: the Lean-annotated corpus's `rc::tactics` holes are
the project's own translation of upstream's, and the host's `try` around a host primitive absorbs the port's
uncatchable classes, while `liTry` over the bare primitive would turn its level-0 failure — an untranslated host
exception, class 3 by the inverted default — into a goal-hiding stop. Each front runs the host's tactic as the hole
spells it, under the `liHost` row naming its ordinary failure (class 1, Coq's level 0 of the upstream counterpart) and
everything else class 3, as `liApply`'s does: `liRw` (the host's `rw`; Coq's `rewrite`: no occurrence, the motive —
"Tactic `rewrite` failed"), `liSimp` (`simp`; Coq's `simpl`, which never fails: a `simp` with no progress is class 1
here where `simpl` goes on — a hole's `simp …; solve_goal` under `liTry` stops at the `simp` where upstream's
`simpl; solve_goal` continues, the hole author's to spell), `liOmega` (`omega`; Coq's `lia`, whose port is `liLia`
— the hole's own choice of the host's procedure), `liExact` (`exact`; Coq's `exact`: "Type mismatch", the host's
abort on a placeholder), `liRefine` (`refine`; Coq's `refine`: a mismatch level 0; the host's abort on a placeholder it cannot
synthesize class 1 here where Coq's `refine (c _)` goes on with the hole as a goal — recorded, the hole author's
`?_` the Lean spelling), `liUnfold` (`unfold`; Coq's `unfold`,
which does nothing on an absent constant where the host's fails — class 1 here, recorded), `liConstructor`
(`constructor`; Coq's `constructor`: no applicable constructor), `liCongr` (`congr`; Coq's `f_equal`, which never fails: the
host's `congr` has no ordinary failure either, every failure class 3), and `liFirst` (Coq's `first`: the port's combinator,
each alternative a tactic sequence). The host's syntax is kept for each (its own node rebuilt under the host's
kind, so every argument form the host accepts is accepted here), a `have … by omega` hole spelling its `by` with
`liOmega`. The counterparts of Coq's `rewrite`, `simpl`, `unfold`, `constructor` (`liRewrite`, `liSimpl`, `liUnfoldExpr`,
the `liConstructor` function) are the port's transcription counterparts, untouched: a hole's `rw`/`simp`/`unfold` is the
host's tactic by the hole author's choice, and these fronts carry it as such. -/

/-- The host's tactic node of kind `k` with this front's arguments: the front's syntax mirrors the host's, so the
node is the host's with its leading atom replaced. -/
def liHostNode (k : Name) (atom : String) (stx : Syntax) : Syntax :=
  Syntax.node stx.getHeadInfo k (stx.getArgs.set! 0 (mkAtom atom))

scoped syntax (name := liRw_tactic) "liRw" Lean.Parser.Tactic.optConfig Lean.Parser.Tactic.rwRuleSeq (Lean.Parser.Tactic.location)? : tactic
@[tactic liRw_tactic] def evalLiRw : Tactic := fun stx => withoutRecover do
  liHost .rewrite (evalTactic (liHostNode ``Lean.Parser.Tactic.rwSeq "rw" stx))

scoped syntax (name := liSimp_tactic) "liSimp" Lean.Parser.Tactic.optConfig (Lean.Parser.Tactic.discharger)? (&" only")?
  (" [" withoutPosition((Lean.Parser.Tactic.simpStar <|> Lean.Parser.Tactic.simpErase <|> Lean.Parser.Tactic.simpLemma),*,?) "]")?
  (Lean.Parser.Tactic.location)? : tactic
@[tactic liSimp_tactic] def evalLiSimp : Tactic := fun stx => withoutRecover do
  liHost .simp (evalTactic (liHostNode ``Lean.Parser.Tactic.simp "simp" stx))

scoped syntax (name := liOmega_tactic) "liOmega" Lean.Parser.Tactic.optConfig : tactic
@[tactic liOmega_tactic] def evalLiOmega : Tactic := fun stx => withoutRecover do
  liHost .omega (evalTactic (liHostNode ``Lean.Parser.Tactic.omega "omega" stx))

scoped elab (name := liExact_tactic) "liExact " t:term : tactic => withoutRecover do
  liHost .exact (evalTactic (← `(tactic| exact $t)))

scoped elab (name := liRefine_tactic) "liRefine " t:term : tactic => withoutRecover do
  liHost .refine (evalTactic (← `(tactic| refine $t)))

/-- Coq's `exists t` (`constructor 1 with t`: `Tactics.constructor_tac` with the binding on the one dependent hole,
`tactics.ml:2338–2388`): the port's `eexists` counterpart applies the goal's one constructor, then the witness it left —
the metavariable the application created and left off the goal list, read from the metavariable context (not from the
goal's statement, which need not mention it: `∃ n, True`) — is unified with `t`, elaborated against
the witness's type with the host's coercions (`Term.elabTermEnsuringType`: a `Nat` witness for an `Int` existential
takes `↑` as Coq's `exists k` takes stdpp's `Z.of_nat` coercion). An existential takes the witness,
its body the goal; a non-existential goal fails at level 0 as the counterpart's `eexists` does; a constructor that leaves
no witness (`n = n`, closed by `eq_refl`; a conjunction) and a witness that does not fit fail at level 0 as Coq's
`exists t` does; the witness's elaboration under the `witness` row
(a type mismatch class 1, a placeholder left in the witness class 1 as Coq's `Cannot infer this placeholder`; an
unknown identifier class 3, as `liApply`'s `.elab` row reads one — a recorded fail-closed
departure, Coq's `try exists nonexistent` absorbing). One `exists` record per call: the counterpart's extension point under
this name, as `left`/`right` run `constructor`'s under theirs. -/
def liExistsTerm (t : Term) : TacticM Unit := liTacticCall `exists <| withMainContext do
  let c0 := (← getMCtx).mvarCounter
  (← li_eexists_ref.get)
  let goals ← getUnsolvedGoals
  let fresh ← (← getMCtx).decls.foldlM (init := #[]) fun acc m d => do
    if d.index < c0 || goals.contains m || (← m.isAssigned) || (← m.isDelayedAssigned) then return acc
    return acc.push m
  let #[w] := fresh
    | if fresh.isEmpty then liNoMatch m!"exists: the constructor took no witness"
      else throwError "exists: the constructor left {fresh.size} witnesses, not one"
  w.withContext do
    let wty ← inferType (mkMVar w)
    let v ← liHost .witness <| Term.withoutErrToSorry do
      let v ← Term.elabTermEnsuringType t wty
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars v
    -- a placeholder the witness leaves (`exists _`: a natural metavariable `synthesizeSyntheticMVars` does not report)
    -- is Coq's `Cannot infer this placeholder`, the ordinary failure
    if v.hasExprMVar then liNoMatch m!"exists: Cannot infer this placeholder in the witness {v}"
    unless ← isDefEq (mkMVar w) v do liNoMatch m!"exists: the witness {v} does not fit {wty}"

/-- Coq's `eexists`: the port's counterpart behind a tactic front (the fronts' row). -/
scoped elab (name := liEexists_tactic) "liEexists" : tactic => withoutRecover liEexists

/-- Coq's `exists t`: `liExistsTerm` behind a tactic front. -/
scoped elab (name := liExists_tactic) "liExists " t:term : tactic => withoutRecover (liExistsTerm t)

scoped syntax (name := liUnfold_tactic) "liUnfold" (ppSpace colGt ident)+ (Lean.Parser.Tactic.location)? : tactic
@[tactic liUnfold_tactic] def evalLiUnfold : Tactic := fun stx => withoutRecover do
  liHost .unfold (evalTactic (liHostNode ``Lean.Parser.Tactic.unfold "unfold" stx))

scoped elab (name := liConstructor_tactic) "liConstructor" : tactic => withoutRecover do
  liHost .constructor (evalTactic (← `(tactic| constructor)))

scoped syntax (name := liCongr_tactic) "liCongr" (ppSpace num)? : tactic
@[tactic liCongr_tactic] def evalLiCongr : Tactic := fun stx => withoutRecover do
  liHost .congr (evalTactic (liHostNode ``Lean.Parser.Tactic.congr "congr" stx))

/-- Coq's `first [t₁ | … | tₙ]` for a printed script: the port's combinator (`liFirst`: the first alternative not
failing at level 0, a level `n` passed on as `n − 1`, class 2 and 3 uncatchable) over the host's `first` syntax. -/
scoped syntax (name := liFirst_tactic) "liFirst " withPosition((ppDedent(ppLine) colGe "| " tacticSeq)+) : tactic
@[tactic liFirst_tactic] def evalLiFirst : Tactic := fun stx => withoutRecover do
  -- the node's one argument holds the alternatives: `"| " tacticSeq` pairs
  let alts := stx[1].getArgs
  liFirst (alts.map fun alt => evalTactic alt[1])

/-- Coq's `exact eq_refl` / `exact: eq_refl`: the goal unified with `?a = ?a`. -/
def liExactEqRefl : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let a ← mkFreshExprMVar (← mkFreshTypeMVar)
    -- RefinedC's evars remain assignable here, including the synthetic-opaque
    -- witnesses created by nested search, as in liRefineCore and liUnifyCore.
    unless ← withAssignableSyntheticOpaque (isDefEq (← mkEq a a) (← g.getType)) do
      liNoMatch m!"exact eq_refl: the goal{indentExpr (← g.getType)}\nis not a reflexive equation"
    g.assign (← mkEqRefl (← instantiateMVars a))
  replaceMainGoal []

/-! Iris's `Arguments … : simpl never` on the connectives (`bi/interface.v:310–324`: `bi_car`, `bi_dist`, `bi_equiv`,
`bi_entails`, `bi_emp`, `bi_pure`, `bi_and`, `bi_or`, `bi_impl`, `bi_forall`, `bi_exist`, `bi_sep`, `bi_wand`,
`bi_persistently`, `bi_later`; `plainly.v:11`, `updates.v:71,78`, `embedding.v:49`, `sbi.v:195–196`,
`si_logic/siprop.v:13`) through the counterpart dictionary, for the `simpl` counterpart's projection rule below: the
projections of iris-lean's `BIBase`, `Plainly`, `BUpd`, `FUpd`, `Embed`, `SiPure`, `SiEmpValid`, `OFE.Dist` and
`SiProp.holds` (`bi_car` is the carrier type and `bi_equiv` Lean's `Eq`, neither a projection; `internal_eq`,
`internal_cmra_valid`, `internal_included` (`internal_eq.v:7`, `cmra.v:7,17`) have no counterpart in iris-lean).
Lithium's `Opaque li_modal` (definitions.v:17) for its `simpl` effect. RefinedC's `Arguments ty_own ty_own_val … :
simpl never` (typing/type.v:298,300) and `Arguments ly_size : simpl never` (caesium/layout.v:86; `ly_align` of line 88
is a `def` here, never a projection) are registered in `RefinedC/Typing/TypeBase.lean`, where their counterparts are
visible. The others of the upstream decorate `def`s: five recursive ones the fixpoint rule would unfold — caesium/tactics.v's `Arguments subst, subst_l, subst_stmt, W.to_expr, W.to_stmt : simpl never` (699–703), registered in `RefinedC/Typing/Automation.lean` where they are visible (`subst_l [("a", v)] (Var "a")` stays, as Coq's `simpl` leaves it) — and the rest, which the rule never unfolds in head position. -/
simpl_never Iris.BI.BIBase.Entails
simpl_never Iris.BI.BIBase.emp
simpl_never Iris.BI.BIBase.pure
simpl_never Iris.BI.BIBase.and
simpl_never Iris.BI.BIBase.or
simpl_never Iris.BI.BIBase.imp
simpl_never Iris.BI.BIBase.sForall
simpl_never Iris.BI.BIBase.sExists
simpl_never Iris.BI.BIBase.sep
simpl_never Iris.BI.BIBase.wand
simpl_never Iris.BI.BIBase.persistently
simpl_never Iris.BI.BIBase.later
simpl_never Iris.BI.BIBase.Plainly.plainly
simpl_never Iris.BUpd.bupd
simpl_never Iris.FUpd.fupd
simpl_never Iris.BI.Embed.embed
simpl_never Iris.SiPure.siPure
simpl_never Iris.SiEmpValid.siEmpValid
simpl_never Iris.OFE.Dist
simpl_never Iris.SiProp.holds
simpl_never RefinedC.Lithium.LiModal.li_modal

/-! stdpp's `Arguments … : simpl never` on the integer operations (`numbers.v:514–518`: `Z.of_nat`, `Z.mul`, `Z.add`,
`Z.sub`) and Lithium's `base.v:31–39` (`mult`, `Z.testbit`, the shifts of `Z`, `N` and `Pos`) through the dictionary
(Coq's `simpl` leaves `(1 + 1)%Z` and `Z.of_nat 1` where it computes nat `1 + 1`). Lean
computes closed arithmetic through `dsimp`'s builtin simprocs, so such a registration names the simproc that computes
the counterpart and the `simpl` counterpart runs without it: `Z.add`/`Z.sub`/`Z.mul` ↦ `Int`'s `+`/`-`/`*`,
`Int.reduceAdd`/`reduceSub`/`reduceMul`; `Z.of_nat` ↦ `Nat.cast` into `Int` and `Int.ofNat`, `Int.reduceNatCast`,
`Int.reduceNatCast'`, `Int.reduceOfNat`; `mult` ↦ `Nat`'s `*`, `Nat.reduceMul` (nat `+` has no registration, as the
upstream's); `N.shiftl`/`N.shiftr` ↦ `Nat.shiftLeft`/`shiftRight`, `Nat.reduceShiftLeft`/`reduceShiftRight`; `Z.testbit`,
`Z.shiftl`, `Z.shiftr` ↦ `RefinedC.Caesium.Z.testbit`/`shiftl`/`shiftr`, definitions no simproc computes and the projection
rule never unfolds (registered for the record, in effect already); `Pos.shiftl`/`Pos.shiftr` have no counterpart (no
positive type); `apply_dfun` (`base.v:290`) is not mirrored. stdpp's `Arguments lookup/insert … !_ !_ / : simpl
nomatch` (`base.v:1316, 1343`), unfolded only on a constructor map, which no goal of the theories holds: iris-lean's
`PartialMap.get?`/`insert` registered as never. -/
/-! The nine `simpl_never_simproc` registrations (`Int.reduceAdd`, `Int.reduceSub`, `Int.reduceMul`,
`Int.reduceNatCast`, `Int.reduceNatCast'`, `Int.reduceOfNat`, `Nat.reduceMul`, `Nat.reduceShiftLeft`,
`Nat.reduceShiftRight`) are with the `simpl` counterpart in `RefinedC/Tactics/Reduction.lean`
(the table names Lean simprocs, not upstream facts); the `simpl never` registrations
below are upstream's facts. -/
simpl_never RefinedC.Caesium.Z.testbit
simpl_never RefinedC.Caesium.Z.shiftl
simpl_never RefinedC.Caesium.Z.shiftr
/-! stdpp `list_numbers.v:12`'s `Arguments seqZ : simpl never`, at the dictionary's counterpart (`RefinedC/Caesium/base.lean`'s `seqZ`, stated by
`linux/pkvm/spinlock.c`'s side file alone). -/
simpl_never RefinedC.Caesium.seqZ
/-! stdpp `numbers.v:512–536`'s `Arguments Z.… : simpl never` in full, at the dictionary's spellings (without them
`fsm_realloc_if_necessary`'s block `#0` ran without end at the `DivOp` instance's premise for `SIZE_MAX / 2`, where
`liSimpl` computed ``max_int size_t `quot` 2`` through `RefinedC.Caesium.Z.quot`'s body (rule (c) through `Int.tdiv`'s matcher,
the scrutinee `max_int size_t` brought to `Int.ofNat (2 ^ 64 - 1)` by rule (d)) and the counterpart's `Nat` pass descended
the closed `2 ^ 64` in unary, consulting no heartbeat; Coq's `simpl` leaves ``max_int size_t `quot` 2`` folded by
`numbers.v:523`). Each directive at the constants the dictionary names for it — the named counterpart and the host function
beneath it both, a goal spelling either: `Z.pred` (512) `RefinedC.Caesium.Z.pred`; `Z.succ` (513) `RefinedC.Caesium.Z.succ`; `Z.of_nat`
(514) `RefinedC.Caesium.Z.of_nat` (the coercion's simprocs the counterparts' silencing table, above); `Z.to_nat` (515)
`RefinedC.Caesium.Z.to_nat`, `Int.toNat`; `Z.pow` (520) `RefinedC.Caesium.Z.pow`, `Int.pow` (`2 ^ k` with a nat `k`, the dictionary's
second spelling); `Z.div` (521) `RefinedC.Caesium.Z.div`, `Int.fdiv`; `Z.modulo` (522) `RefinedC.Caesium.Z.modulo`, `Int.fmod`; `Z.quot`
(523) `RefinedC.Caesium.Z.quot`, `Int.tdiv`; `Z.rem` (524) `RefinedC.Caesium.Z.rem`, `Int.tmod`; `Z.shiftl`, `Z.shiftr` (525–526) above,
with Lithium's; `Z.lor` (531) `RefinedC.Caesium.Z.lor`, `FromMathlib.Int.lor`; `Z.land` (532) `RefinedC.Caesium.Z.land`,
`FromMathlib.Int.land`; `Z.lxor` (533) `RefinedC.Caesium.Z.lxor`, `FromMathlib.Int.xor`; `Z.lnot` (534) `RefinedC.Caesium.Z.lnot`,
`Int.not`. `Z.mul`, `Z.add`, `Z.sub` (516–518) and `Z.opp` (519) are the host's operators, whose simprocs the counterparts'
silencing table holds (`Int.reduceNeg` and the division, power and `toNat` simprocs there); `Z.min`, `Z.max` (529–530) are core's `min`/`max` over `Int` in the port
(`lithium/simpl_instances.v:144–151`'s `simpl_min_glb`/`simpl_max_glb` at `simpl_instances.lean:201–210`; the
dictionary's row), class projections the counterpart's projection rule never reduces and no simproc computes, so the two
directives hold with nothing to register; `Z.gcd`, `Z.lcm` (527–528), `Z.square`, `Z.abs` (535–536) have no
dictionary row — no ported theory uses them — so no registration. Tested in `proof_state_tests` (`z_simpl_never`). -/
simpl_never RefinedC.Caesium.Z.pred
simpl_never RefinedC.Caesium.Z.succ
simpl_never RefinedC.Caesium.Z.of_nat
simpl_never RefinedC.Caesium.Z.to_nat
simpl_never Int.toNat
simpl_never RefinedC.Caesium.Z.pow
simpl_never Int.pow
simpl_never RefinedC.Caesium.Z.div
simpl_never Int.fdiv
simpl_never RefinedC.Caesium.Z.modulo
simpl_never Int.fmod
simpl_never RefinedC.Caesium.Z.quot
simpl_never Int.tdiv
simpl_never RefinedC.Caesium.Z.rem
simpl_never Int.tmod
simpl_never RefinedC.Caesium.Z.lor
simpl_never FromMathlib.Int.lor
simpl_never RefinedC.Caesium.Z.land
simpl_never FromMathlib.Int.land
simpl_never RefinedC.Caesium.Z.lxor
simpl_never FromMathlib.Int.xor
simpl_never RefinedC.Caesium.Z.lnot
simpl_never Int.not
simpl_never Iris.Std.PartialMap.get?
simpl_never Iris.Std.PartialMap.insert
/-! Lithium `base.v:700`: `Arguments is_power_of_two : simpl never` (the faithful rule (c) of the
`simpl` counterpart, unfolding through transparent heads as Rocq's `compute_constant_elimination` does, unfolded
`val_of_loc` — `val.v:119` — where Coq keeps it; Caesium's and the typing's directives are `RefinedC.Typing`'s
registrations, which see the semantics' modules; `SHELVED_SIDECOND`, `LET_ID`, `li_tactic`, `li_vm_compute`, `accu`
follow their definitions). -/
simpl_never RefinedC.Caesium.is_power_of_two

/-- Upstream's `IAnon n`, an identifier no string names: a fresh inaccessible name (iris-lean's own idiom for an
anonymous local, `Tactics/Inv.lean`: a shim) — not `Name.anonymous`, which
iris-lean's `iHaveCore` resolves any non-identifier term to (`Hyps.findWithInfo` on the term's `getId`; the tray's
row), so that `split_blocks`' `iApply (typed_block_rec Hfull)` would apply the anonymous hypothesis instead. -/
def liAnonHypName : CoreM Name := mkFreshUserName .anonymous

/-- Coq's `simpl` on a term: `li_simpl_ref` (`RefinedC/Tactics/Reduction.lean`'s `simplTactic` — the projection, `Arguments … /`, fixpoint, literal-map, `match` and `bif` rules with
`dsimp`'s simprocs less the silenced ones, the two passes to a fixpoint, this module's head
keeping their account; the class-2 default with nothing registered). The goal (`liSimplTac`) and each hypothesis
(`liSimplAll`, `split_blocks`' `cbn … in *|-`) go through it. -/
def liSimplExpr (e : Expr) : MetaM Expr := do (← li_simpl_ref.get) e

def liSimplTac : TacticM Unit := liTacticCall `simpl do
  let g ← getMainGoal
  g.withContext do
    let e ← liSimplExpr (← g.getType)
    replaceMainGoal [← liChangeTarget g e]

/-- The hypotheses of an environment as upstream's `Esnoc` chain is walked: most recent first (`Hyps.find?`'s order,
the right operand of a `sep` before the left), each with its proof-mode variable, its `□?p` flag and its type. -/
partial def liHypsOf {u : Level} {prop : Q(Type u)} {bi : Q(BI $prop)} :
    ∀ {e : Q($prop)}, Hyps bi e → List (Name × IVarId × Q(Bool) × Q($prop))
  | _, .emp _ => []
  | _, .hyp _ name ivar p ty _ => [(name, ivar, p, ty)]
  | _, .sep _ _ _ _ lhs rhs => liHypsOf rhs ++ liHypsOf lhs

/-- A let-bound hypothesis whose value parses as iris-lean hypotheses: the counterpart of upstream's `H := Envs Δi Δs _`
pattern over the context. -/
structure LiEnvsBinding where
  fvar : FVarId
  u : Level
  prop : Q(Type u)
  bi : Q(BI $prop)
  e : Q($prop)
  hyps : Hyps bi e

/-- The let-bound environments of the local context, oldest first (a `match goal` takes the last first). -/
def liEnvsBindings : MetaM (List LiEnvsBinding) := do
  let decls := (← getLCtx).foldl (fun acc d => if d.isLet && !d.isImplementationDetail then acc.push d else acc) #[]
  let mut out := #[]
  for d in decls do
    let some v := d.value? | continue
    let prop ← inferType v
    let .succ u ← getLevel prop | continue
    have prop : Q(Type u) := prop
    let .some (bi, _) ← ProofMode.trySynthInstance q(BI $prop) | continue
    have bi : Q(BI $prop) := bi
    let some ⟨e, hyps⟩ := parseHyps? bi v | continue
    out := out.push { fvar := d.fvarId, u, prop, bi, e, hyps }
  return out.toList

/-- Coq's `lemma a _ b _ … _` with every hole written out: the constant applied to fresh metavariables for all its
binders, the explicit ones given in order (`tac_typed_single_block_rec P _ _ _ _ _ _ _`), the metavariables returned
for a refinement to make goals of (`liRefineCore`'s `inner`). -/
def liLemmaApp (n : Name) (givenArgs : Array Expr := #[]) : MetaM (Expr × Array Expr) := do
  let c ← mkConstWithFreshMVarLevels n
  let (ms, bis, _) ← forallMetaTelescope (← inferType c)
  let mut i := 0
  for m in ms, bi in bis do
    if i ≥ givenArgs.size then break
    if bi.isExplicit then
      unless ← isDefEq m givenArgs[i]! do throwError "{n}: the argument {givenArgs[i]!} does not fit"
      i := i + 1
  unless i == givenArgs.size do throwError "{n}: too many arguments"
  return (mkAppN c ms, ms)

/-- Coq's `c a₁ … aₖ` as a `refine` argument (`tac_li_inst P _ _ _ _`): the constant applied to fresh metavariables for
its implicit binders and to the given explicit arguments in order, the rest left for the refine's telescope (`mkAppM`
would refuse an implicit the arguments do not determine, such as `GF`, which the goal determines). With no explicit
argument the result is the bare constant, its implicit binders not instantiated — a constant that takes nothing
explicit (`lm_id`) is built with `mkAppOptM` and its implicit instead (`liWand`). -/
def liConstApp (n : Name) (args : Array Expr) : MetaM Expr := do
  let c ← mkConstWithFreshMVarLevels n
  let (ms, bis, _) ← forallMetaTelescope (← inferType c)
  let mut i := 0
  let mut k := 0
  for m in ms, bi in bis, j in [:ms.size] do
    if i ≥ args.size then break
    if bi.isExplicit then
      unless ← isDefEq m args[i]! do throwError "{n}: the argument {args[i]!} does not fit binder {j}"
      i := i + 1
    k := j + 1
  unless i == args.size do throwError "{n}: too many arguments"
  return mkAppN c (ms.extract 0 k)

/-- Coq's `unfold c in H` for a let-bound `H`: `H`'s value with `c` unfolded, the binding and the hypotheses after it
reverted around the change and reintroduced (a let reverts to a `let` in the target); the binding's new `FVarId` is
returned (a reintroduced hypothesis is a new variable), the goal unchanged otherwise. -/
def liUnfoldInLet (h : FVarId) (c : Name) : TacticM FVarId := liTacticCall `unfold do
  let g ← getMainGoal
  let (h', g) ← g.withContext do
    let decl ← h.getDecl
    let some v := decl.value? | throwError "unfold {c} in {Expr.fvar h}: not a let-binding"
    let v' ← liUnfoldExpr #[c] v
    if v' == v then return (h, g)
    let after := (← getLCtx).foldl (fun acc d => if d.index > decl.index then acc.push d.fvarId else acc) #[]
    let (fvs, g) ← g.revert (#[h] ++ after) (preserveOrder := true)
    let target ← instantiateMVars (← g.getType)
    let .letE n ty v b nd := target
      | throwError "unfold … in: the binding did not revert to a let"
    let target' := Expr.letE n ty v' b nd
    unless ← liIsConvertible target target' do
      liNoMatch m!"change: the goal{indentExpr target}\nis not definitionally equal to{indentExpr target'}"
    -- When unfolding is a value conversion, certify it before transporting the
    -- body: whole-let conversion can expand nested continuations (ptrs2).
    -- Explicit unfolding also opens irreducible definitions. Equation-based
    -- unfolding need not be a value conversion, even when the goals convert
    -- because they ignore the value; retain the original proof in that case.
    -- A temporary assignment to an incoming hole is not a conversion certificate.
    let valueConverts ← withNewMCtxDepth (withTransparency .all (liIsConvertible v v'))
    -- Congruence also requires the body to typecheck for an arbitrary value.
    -- A dependent let may use its definition to type later locals or the goal.
    -- Lean's existing classification checks that premise without guessing holes.
    let bodyAbstracts ← if valueConverts then
        withNewMCtxDepth do return (← letToHave target).letNondep!
      else pure false
    let g ← if bodyAbstracts then do
      let valueEq ← mkExpectedTypeHint (← mkEqRefl v) (← mkEq v v')
      let body := Expr.lam n ty b .default
      let goalEq ← mkAppM ``let_val_congr #[body, valueEq]
      g.replaceTargetEq target' goalEq
    else
      g.replaceTargetDefEq target'
    let (fvs', g) ← g.introNP fvs.size
    pure (fvs'[0]!, g)
  replaceMainGoal [g]
  return h'

/-- Term conversion uses the hint database. Lean's `withInferTypeConfig` and
`withImplicitConfig` enable `zetaDelta` when comparing types, where upstream uses full delta.
Keep that flag off for terms and express the variable policy through Lean's local-definition
unfolding set instead. Expression lets (including `have`) then reduce normally even when
exposed by unfolding a constant. See the two host differences in the dictionary above. -/
def liWithHintDbUnify {α : Type} (db : Name) (k : MetaM α) : MetaM α := do
  let d ← getLiHintDb (m := MetaM) db
  let ctx ← read
  let locals :=
    if d.variablesOpaque then {}
    else if ctx.config.zetaDelta then
      ctx.lctx.foldl (init := ctx.zetaDeltaSet) fun ids decl =>
        if decl.isLet then ids.insert decl.fvarId else ids
    else ctx.zetaDeltaSet
  let run := withCanUnfoldPred (fun cfg ci => do
    if cfg.zetaDelta then canUnfoldDefault cfg ci
    else if ← isIrreducible ci.name then return false
    else d.canUnfold ci) <|
    withConfig (fun cfg => { cfg with zetaDelta := false, zeta := true, zetaHave := true }) k
  -- withZetaDeltaSet {} keeps the ambient set; an opaque database must clear it.
  if locals.isEmpty && ctx.zetaDeltaSet.isEmpty then run
  else withFreshCache <| withReader (fun ctx => { ctx with zetaDeltaSet := locals }) run

/-- Coq's `unify a b with db` as a test. Both `liUnify` and `check_own_in_context`
use the same term/type transparency policy and may assign a goal's metavariable. -/
def liUnifyCore (a b : Expr) (db : Name) : MetaM Bool :=
  liWithHintDbUnify db (withAssignableSyntheticOpaque (isDefEq a b))

/-- Coq's `unify a b with db` as a tactic. -/
def liUnify (a b : Expr) (db : Name) : TacticM Unit := withMainContext do
  unless ← liUnifyCore a b db do liNoMatch m!"unify: {a} and {b} do not unify"

/-- Coq's `solve [typeclasses eauto with db]` on the main goal, a class goal: `liSynthInstance` and the instance
taken. -/
def liTypeclassesEauto (db : Name := `typeclass_instances) : TacticM Unit := withMainContext do
  let ty ← getMainTarget
  let some inst ← liSynthInstance ty db | liNoMatch m!"typeclasses eauto: no instance of {ty}"
  -- Search already checked rule admissibility under its matching policy. Check
  -- the returned term with ordinary Lean transparency: an enclosing upstream
  -- predicate must not reject a native witness through a reducible type alias.
  withConfig (fun cfg => { cfg with transparency := .default, canUnfoldPredicateConfig := .default }) <|
    mapMetaM (fun action => withReader (fun ctx => { ctx with customCanUnfoldPredicate? := none }) action)
      (liExact inst)

/-- Coq's `class_apply c` (`Init/Tactics.v`: `autoapply c with typeclass_instances`): `c`'s binders as fresh
metavariables, the conclusion unified with the goal at the database's opacity (`liWithHintDb`), no instance
resolution — the premises are goals in binder order and an unassigned dependent hole is shelved (probed under the
switch's `coqc`: `class_apply normalize_fmap_length` leaves `Normalize ?p (length l) r` with `?p` shelved); the search
engine's apply of `c` behind a `Hint Extern … => class_apply c`. -/
def liClassApply (c : Name) (db : Name := `typeclass_instances) : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let e ← mkConstWithFreshMVarLevels c
    let (ms, _, concl) ← forallMetaTelescope (← inferType e)
    unless ← liWithHintDb db (withAssignableSyntheticOpaque (isDefEq concl (← g.getType))) do
      liNoMatch m!"class_apply: unable to unify{indentExpr concl}\nwith{indentExpr (← g.getType)}"
    g.assign (mkAppN e ms)
    let holes ← ms.filterM fun m => return !(← m.mvarId!.isAssigned)
    let mut goals := #[]
    for m in holes do
      let dependent ← holes.anyM fun m' => do
        if m' == m then return false
        return ((← instantiateMVars (← inferType m')).findMVar? (· == m.mvarId!)).isSome
      unless dependent do
        m.mvarId!.setKind .syntheticOpaque
        goals := goals.push m.mvarId!
    -- the dependent hole is left as `res_pf` poses it (an evar outside any `Refine` closure: Coq's future goal of the
    -- enclosing command, not `shelve_unifiable`'s), so it goes on no shelf here either — the dictionary's "Shelving"
    -- entry records where the two then differ
    replaceMainGoal goals.toList

/-- Coq's `cbv beta` on the goal. -/
def liCbvBeta : TacticM Unit := do
  liChangeNoCheck (← Core.betaReduce (← getMainTarget))

end LtacTactics

/-! ## Management of shelved sideconditions (proof_state.v:8–24) -/

/-- proof_state.v:9: `SHELVED_SIDECOND`; `Arguments … : simpl never` (line 10) and `Strategy expand` (line 11) are
notes on its row (a plain `def` here: unfolded by unification, never by `dsimp`). -/
def SHELVED_SIDECOND (P : Prop) : Prop := P

/-! proof_state.v:10: `Arguments SHELVED_SIDECOND : simpl never`. -/
simpl_never SHELVED_SIDECOND

/-- proof_state.v:13: `shelve_sidecond`: the goal `G` is changed (`change_no_check`) to `SHELVED_SIDECOND G` and
shelved. -/
def shelve_sidecond : TacticM Unit := focus <| withMainContext do
  let G ← getMainTarget
  liChangeNoCheck (← mkAppM ``SHELVED_SIDECOND #[G])
  liShelve

scoped elab (name := shelve_sidecond_tactic) "shelve_sidecond" : tactic => withoutRecover shelve_sidecond

/-- proof_state.v:19: `unshelve_sidecond`: a goal `SHELVED_SIDECOND G` is changed back to `G`; any other goal is
shelved. -/
def unshelve_sidecond : TacticM Unit := focus <| withMainContext do
  let t ← getMainTarget
  match_expr t with
  | SHELVED_SIDECOND G => liChangeNoCheck G
  | _ => liShelve

scoped elab (name := unshelve_sidecond_tactic) "unshelve_sidecond" : tactic => withoutRecover unshelve_sidecond

/-! ## Generating typeclass instances (proof_state.v:26–138) -/

/-- The leading `∀` binders of a type and the body under them (the shape upstream's `∀ _ …, _ ⊢ _` patterns test). -/
private def liForallCount : Expr → Nat × Expr
  | .forallE _ _ b _ => let (n, e) := liForallCount b; (n + 1, e)
  | e => (0, e)

/-- The arguments of an entailment `P ⊢ G` (`BIBase.Entails`, four arguments), under binders or not. -/
private def liEntailsArgs? (e : Expr) : Option (Array Expr) :=
  let e := e.consumeMData
  if e.isAppOfArity ``BIBase.Entails 4 then some e.getAppArgs else none

/-- `eval lazy beta zeta in e`. -/
private def liBetaZeta (e : Expr) : MetaM Expr := do zetaReduce (← Core.betaReduce e)

/-- proof_state.v:35: `generate_i2p_instance print to_tc arg c`: the instance of an `iProp_to_Prop`-based class from the
lemma `c` ("the parameters not part of the arguments of the typeclass must come last in the same order as expected by
the typeclass"). `print` is the debug-printing flag (upstream's `ltac:(idtac)`/`ltac:(fail)`); `do_to_tc c` is the
hook `to_tc arg c` first, then the built-in cases `subsume`, `find_in_context`, `simplify_hyp`, `simplify_goal`
(lines 37–45, a `match` with fall-through). Its steps, on the goal whose type is the instance's (a metavariable until
the class is found): the class from the lemma's remaining binders (lines 51–65: with `n` leading binders and the
conclusion `_ ⊢ Q a₁ … aₙ`, `Q` the head applied to all but the last `n` arguments and free of the binders, `do_to_tc
Q`, then `notypeclasses refine (_ : tc)` — here the goal's type is unified with `tc` and, the Lithium classes being
structures where upstream's are definitions, the constructor is applied so that the goal is the class's one field, the
upstream's conversion of `tc` to its `∀`); the trailing hypothesis moved to the front when it is absent from the
conclusion (lines 69–81: `∀ a₁ … aₖ₋₁ _, _ ⊢ ?G` for `k` from 6 down to 2, `?G` free of the last binder, `c` becoming
`λ b a₁ … aₖ₋₁, c a₁ … aₖ₋₁ b`); then by the lemma's type (lines 86–118): a `Prop` binder `T` solved by `eq_refl` when
`eq_refl : T` typechecks (the goal unchanged, the recursion on `c eq_refl`), else the binder introduced (`refine (λ a,
_)`) and the recursion on `c a`; an entailment `P ⊢ G` finished by `i2p (P := G) (i2p_P := liFromSyntaxEval P) c` (the definition-time evaluator:
the notation runs at definition time, so the `cbv` ref is not read here). -/
partial def generate_i2p_instance (print : Bool) (to_tc : Expr → Expr → MetaM Expr) (arg c : Expr) :
    TacticM Unit := do
  let do_print (t : TacticM Unit) : TacticM Unit := if print then t else pure ()
  let do_to_tc (c : Expr) : TacticM Expr := liFirst #[
    to_tc arg c,
    do match_expr c with
      | subsume _ _ x1 x2 x3 => mkAppM ``Subsume #[x1, x2, x3]
      | _ => liNoMatch m!"do_to_tc: not a subsume",
    do match_expr c with
      | find_in_context _ x1 => mkAppM ``FindInContext #[x1, arg]
      | _ => liNoMatch m!"do_to_tc: not a find_in_context",
    do match_expr c with
      | simplify_hyp _ x1 x2 => mkAppM ``SimplifyHyp #[x1, x2, ← mkAppM ``Option.some #[arg]]
      | _ => liNoMatch m!"do_to_tc: not a simplify_hyp",
    do match_expr c with
      | simplify_goal _ x1 x2 => mkAppM ``SimplifyGoal #[x1, x2, ← mkAppM ``Option.some #[arg]]
      | _ => liNoMatch m!"do_to_tc: not a simplify_goal"]
  let g ← getMainGoal
  g.withContext do
  let type_c ← zetaReduce (← instantiateMVars (← inferType c))
  do_print (logInfo m!"current: {c}")
  do_print (logInfo m!"type: {type_c}")
  -- Try to find the typeclass (lines 51–65)
  liTry do
    let (n, body) := liForallCount type_c
    unless 1 ≤ n && n ≤ 10 do liNoMatch m!"generate_i2p_instance: {n} binders, no class arm"
    let some args := liEntailsArgs? body | liNoMatch m!"generate_i2p_instance: not an entailment under the binders"
    let G := args[3]!
    let gargs := G.getAppArgs
    unless n ≤ gargs.size do liNoMatch m!"generate_i2p_instance: the conclusion has fewer than {n} arguments"
    let Q := mkAppN G.getAppFn (gargs.extract 0 (gargs.size - n))
    if Q.hasLooseBVars then liNoMatch m!"generate_i2p_instance: the class head mentions a binder"
    let tc ← do_to_tc Q
    do_print (logInfo m!"found typeclass: {tc}")
    -- `notypeclasses refine (_ : tc)`
    let gty ← instantiateMVars (← g.getType)
    unless ← isDefEq gty tc do liNoMatch m!"generate_i2p_instance: the goal's type {gty} is not {tc}"
    -- Lean-forced: the class is a structure; its constructor applied, the one field the goal
    let [g'] ← g.constructor | throwError "generate_i2p_instance: {tc} is not a one-field class"
    replaceMainGoal [g']
  -- Try to reorder hypotheses that don't occur in the goal to the front (lines 69–81)
  let c ← do
    let (k, body) := liForallCount type_c
    if 2 ≤ k && k ≤ 6 then
      if let some args := liEntailsArgs? body then
        if !args[3]!.hasLooseBVar 0 then
          let c' ← forallBoundedTelescope type_c (some k) fun xs _ => do
            let last := xs.back!
            let init := xs.pop
            if ← init.anyM fun a => return (← inferType last).containsFVar a.fvarId! then return c
            mkLambdaFVars (#[last] ++ init) (← liBetaZeta (mkAppN c xs))
          pure c'
        else pure c
      else pure c
    else pure c
  let type_c ← zetaReduce (← instantiateMVars (← inferType c))
  do_print (logInfo m!"current after reorder: {c}")
  do_print (logInfo m!"type after reorder: {type_c}")
  match type_c with
  | .forallE n T _ bi =>
    -- Check if there is a sidecondition after the continuation, that we can solve with eq_refl.
    let solved? ← do
      if !(← isProp T) then pure none else
      let a ← mkFreshExprMVar (← mkFreshTypeMVar)
      if ← isDefEq (← mkEq a a) T then pure (some (← mkEqRefl (← instantiateMVars a))) else pure none
    match solved? with
    | some x =>
      do_print (logInfo m!"solve with eq_refl: {T}")
      generate_i2p_instance print to_tc arg (← liBetaZeta (mkApp c x))
    | none =>
      let g ← getMainGoal
      let gty ← instantiateMVars (← g.getType)
      if gty.getAppFn.isMVar then
        let newTy ← withLocalDecl n bi T fun a => do mkForallFVars #[a] (← mkFreshTypeMVar)
        unless ← isDefEq gty newTy do throwError "generate_i2p_instance: cannot refine the goal's type by a binder"
      let (a, g') ← g.intro n
      replaceMainGoal [g']
      generate_i2p_instance print to_tc arg (← g'.withContext (liBetaZeta (mkApp c (mkFVar a))))
  | _ =>
    let some args := liEntailsArgs? type_c
      | liNoMatch m!"generate_i2p_instance: {type_c} is neither a ∀ nor an entailment"
    let P := args[2]!
    let G := args[3]!
    -- at definition time (the `[instance …]` notation states the port's instances by this Ltac): the port's
    -- evaluator `liFromSyntaxEval`, never the `cbv` ref — a port definition cannot depend on the extensions
    let Q ← liFromSyntaxEval P
    do_print (logInfo m!"rule: {Q} ⊢ {G} term: {c}")
    discard <| liNotypeclassesRefine (← mkAppOptM ``IPropToProp.i2p #[none, some G, some Q, some c])

/-- The term elaborator behind the `[instance …]` notations (proof_state.v:121–138): `generate_i2p_instance` run on a
goal whose type is the term's (its expected type, else a metavariable the generator assigns), the goal's value the
term. An identifier naming a global constant is that constant with fresh universe levels; any other identifier (a
section variable, as upstream's own test fixtures) or term is elaborated. -/
def elabInstanceNotation (print : Bool) (to_tc : Expr → Expr → MetaM Expr) (arg : Expr) (x : Term)
    (expectedType? : Option Expr) : TermElabM Expr := do
  let elabTerm (x : Term) : TermElabM Expr := do
    let e ← Term.elabTerm x none
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  let c ← match x with
    | `($id:ident) => do
      -- a global constant with fresh levels; a section variable or any other identifier as a term
      if (← resolveGlobalName id.getId).any (·.2.isEmpty) then
        mkConstWithFreshMVarLevels (← realizeGlobalConstNoOverloadWithInfo id)
      else elabTerm x
    | _ => elabTerm x
  let ty ← match expectedType? with
    | some t => pure t
    | none => mkFreshTypeMVar
  let g ← mkFreshExprMVar ty (kind := .syntheticOpaque)
  -- the run without `Tactic.run`'s catch of the host's abort (which returns the goals as "N goals remain", losing the
  -- cause): the abort is class 3 carrying its logged message; the
  -- context, goal list and pending-metavariable discipline are `Tactic.run`'s
  let aux : TacticM (List MVarId) := do generate_i2p_instance print to_tc arg c; getUnsolvedGoals
  let pendingMVarsSaved := (← get).pendingMVars
  modify fun s => { s with pendingMVars := [] }
  let gs ← try
      g.mvarId!.withContext <| liAbortToImplError "[instance]'s generate_i2p_instance"
        ((aux { elaborator := .anonymous }).run' { goals := [g.mvarId!] })
    finally modify fun s => { s with pendingMVars := pendingMVarsSaved }
  unless gs.isEmpty do throwError "[instance]: {gs.length} goals remain"
  instantiateMVars g

/-- proof_state.v:121–136: the six `[instance …]` notations in upstream's spelling: `[` and the keyword `instance`
are separate tokens, so `attribute [instance …]` and `@[instance]` keep their syntax; `instance?` lexes as an identifier, hence `&"instance?"`; the elaborators are
positional, the quotation pattern of the `?` forms being ambiguous with a list literal. -/
scoped syntax (name := instance_notation) "[" "instance" term "]" : term
/-- proof_state.v:124: `[instance? x]`. -/
scoped syntax (name := instance_print_notation) "[" &"instance?" term "]" : term
/-- proof_state.v:127: `[instance x with y]`. -/
scoped syntax (name := instance_with_notation) "[" "instance" term " with " term "]" : term
/-- proof_state.v:130: `[instance? x with y]`. -/
scoped syntax (name := instance_print_with_notation) "[" &"instance?" term " with " term "]" : term
/-- proof_state.v:133: `[instance x as y]` (`to_tc := fun _ _ => y`). -/
scoped syntax (name := instance_as_notation) "[" "instance" term " as " term "]" : term
/-- proof_state.v:136: `[instance? x as y]`. -/
scoped syntax (name := instance_print_as_notation) "[" &"instance?" term " as " term "]" : term

/-- The `with y` argument elaborated. -/
private def elabInstanceArg (y : Term) : TermElabM Expr := do
  let arg ← Term.elabTerm y none
  Term.synthesizeSyntheticMVarsNoPostponing
  instantiateMVars arg

@[term_elab instance_notation] def elabInstanceNotation' : Term.TermElab := fun stx ty? =>
  elabInstanceNotation false generate_i2p_instance_to_tc_hook (mkConst ``Unit.unit) ⟨stx[2]⟩ ty?
@[term_elab instance_print_notation] def elabInstancePrintNotation : Term.TermElab := fun stx ty? =>
  elabInstanceNotation true generate_i2p_instance_to_tc_hook (mkConst ``Unit.unit) ⟨stx[2]⟩ ty?
@[term_elab instance_with_notation] def elabInstanceWithNotation : Term.TermElab := fun stx ty? => do
  elabInstanceNotation false generate_i2p_instance_to_tc_hook (← elabInstanceArg ⟨stx[4]⟩) ⟨stx[2]⟩ ty?
@[term_elab instance_print_with_notation] def elabInstancePrintWithNotation : Term.TermElab := fun stx ty? => do
  elabInstanceNotation true generate_i2p_instance_to_tc_hook (← elabInstanceArg ⟨stx[4]⟩) ⟨stx[2]⟩ ty?
@[term_elab instance_as_notation] def elabInstanceAsNotation : Term.TermElab := fun stx ty? => do
  let tc ← elabInstanceArg ⟨stx[4]⟩
  elabInstanceNotation false (fun _ _ => pure tc) (mkConst ``Unit.unit) ⟨stx[2]⟩ ty?
@[term_elab instance_print_as_notation] def elabInstancePrintAsNotation : Term.TermElab := fun stx ty? => do
  let tc ← elabInstanceArg ⟨stx[4]⟩
  elabInstanceNotation true (fun _ _ => pure tc) (mkConst ``Unit.unit) ⟨stx[2]⟩ ty?

/-! ## Optimization: let-bindings for the environment (proof_state.v:140–187) -/

/-- proof_state.v:143: `li_pm_reduce_val v`: `v` through `li_pm_reduce_hook`, then `reduction.pm_eval`. Under the
`envs ↦ Hyps` ruling (the dictionary) no `envs` computation occurs in a goal, so `pm_eval` has nothing to reduce: the
hook alone (Lean-forced). -/
def li_pm_reduce_val (v : Expr) : MetaM Expr := li_pm_reduce_hook v

/-- proof_state.v:146: `li_pm_reduce` (a `match goal`): with a let-bound environment `H` in the context, the goal with
`H` unfolded (`cbv [H]`) and `li_pm_reduce_val`'d, `change`d in (lines 148–151); else the goal `li_pm_reduce_val`'d
and `change`d (lines 152–154). -/
def li_pm_reduce : TacticM Unit := focus <| withMainContext do
  let envs ← withMainContext liEnvsBindings
  liMatch (envs.reverse.toArray.map (fun b => do
      liTacticCall `cbv do
        let g ← getMainGoal
        let g ← liZetaDeltaTarget g b.fvar
        replaceMainGoal [g]
      let u ← getMainTarget
      liChange (← withMainContext (li_pm_reduce_val u)))
    ++ #[do
      let u ← getMainTarget
      liChange (← withMainContext (li_pm_reduce_val u))]) "li_pm_reduce"

scoped elab (name := li_pm_reduce_tactic) "li_pm_reduce" : tactic => withoutRecover li_pm_reduce

/-- proof_state.v:156: `li_pm_reflexivity := li_pm_reduce; exact eq_refl`. -/
def li_pm_reflexivity : TacticM Unit := focus <| withMainContext do
  li_pm_reduce
  liExactEqRefl

scoped elab (name := li_pm_reflexivity_tactic) "li_pm_reflexivity" : tactic => withoutRecover li_pm_reflexivity

/-- proof_state.v:158: `let_bind_envs`: on a goal `envs_entails Δ P`, a `match goal` (`with_H`) with three arms, then
`change_no_check (envs_entails H P)` — over each let-bound environment `H` (the most recent first): the binding reused
when `Δ` is `H` or unifies with it (line 165); over each `H` again: `Δ` an environment term → a fresh binding posed,
`H` cleared and the new one renamed to `H` (lines 166–175); otherwise: `Δ` an environment term → a fresh `IPM_JANNO`
posed and `hnf`'d in its value (lines 176–184). Upstream's mechanism: the binding is persistent in the context every derived goal shares, so the class goals
the search engine sees hold it. Lean-forced details: `pose` is `define`/`intro1P`; the new binding takes the name
`IPM_JANNO` directly (the old one cleared, no `rename`); `hnf in (value of H)` is omitted — the value is a syntactic
hypotheses term under the `envs ↦ Hyps` ruling, which a head normalisation would open — and the environment term is
recognised by iris-lean's parser. -/
def let_bind_envs : TacticM Unit := focus <| withMainContext do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData
  unless t.isAppOfArity ``Entails' 4 do liNoMatch m!"let_bind_envs: the goal is not a proof-mode entailment"
  let Δ := t.getArg! 2  -- the annotated hypotheses term as it is (its top annotation included)
  let isEnvs := (parseIrisGoal? t).isSome
  let envs ← withMainContext liEnvsBindings
  let tac (h : FVarId) : TacticM Unit := do
    let t := (← instantiateMVars (← getMainTarget)).consumeMData
    liChangeNoCheck (mkAppN t.getAppFn (t.getAppArgs.set! 2 (mkFVar h)))
  let pose : TacticM FVarId := do
    let g ← getMainGoal
    let g ← g.withContext do g.define `IPM_JANNO (← inferType Δ) Δ
    let (h, g) ← g.intro1P
    replaceMainGoal [g]
    return h
  liMatch (
    envs.reverse.toArray.map (fun b => do
      unless Δ == mkFVar b.fvar do
        unless ← withMainContext (withAssignableSyntheticOpaque (isDefEq Δ (mkFVar b.fvar))) do
          liNoMatch m!"let_bind_envs: the environment does not unify with the binding"
      tac b.fvar)
    ++ envs.reverse.toArray.map (fun b => do
      unless isEnvs do liNoMatch m!"let_bind_envs: No matching clauses for match."
      let h ← pose
      liClear b.fvar  -- upstream's `clear H` through the clear counterpart (`liClear`, Coq's evar restriction)
      tac h)
    ++ #[do
      unless isEnvs do liNoMatch m!"let_bind_envs: No matching clauses for match."
      tac (← pose)]) "let_bind_envs"

scoped elab (name := let_bind_envs_tactic) "let_bind_envs" : tactic => withoutRecover let_bind_envs

/-! ## Checking if the context contains ownership of an assertion (proof_state.v:189–202) -/

/-- proof_state.v:192: `check_own_in_context P`: a `match goal` over the let-bound environments `H := Envs Δi Δs _` (the
most recent first; "this implementation requires that `let_bind_envs` has been called previously"), each `first [go Δs
| go Δi]`, `go` over the hypotheses (the most recent first) as `first [unify Q P with typeclass_instances | go Hs2]`
(`liUnifyCore`, the database's opacity). The failures are Coq's: `No applicable tactic.` when no hypothesis unifies,
`No matching clauses for match.` with no environment bound. -/
def check_own_in_context (P : Expr) : TacticM Unit := focus <| withMainContext do
  let P ← instantiateMVars P
  let envs ← liEnvsBindings
  liMatch (envs.reverse.toArray.map fun b => do
    let go (spatial : Bool) : TacticM Unit :=
      liFirst ((liHypsOf b.hyps).filter (fun (_, _, p, _) => ProofMode.isTrue p != spatial) |>.toArray.map
        fun (_, _, _, Q) => do
          unless ← liUnifyCore Q P `typeclass_instances do liNoMatch m!"check_own_in_context: {Q} is not {P}")
    liFirst #[go true, go false]) "check_own_in_context"

scoped elab (name := check_own_in_context_tactic) "check_own_in_context " P:(colGt term) : tactic => withoutRecover do
  check_own_in_context (← withMainContext (Tactic.elabTerm P none))  -- the `constr` in the goal's context (Ltac 40)

/-- proof_state.v:202: `Hint Extern 1 (CheckOwnInContext ?P) => (check_own_in_context P; constructor; exact: I) :
typeclass_instances`: the registration (`li_hint_extern`, `base.lean`: cost 1, the database, the pattern) and the
tactic on the class goal, `check_own_in_context P; constructor; exact: I`, reading the binding `let_bind_envs` posed. -/
@[li_hint_extern 1 (CheckOwnInContext _) : typeclass_instances]
def check_own_in_context_hint : TacticM Unit := do
  let ty ← instantiateMVars (← getMainTarget)
  let some P := (match_expr ty with | CheckOwnInContext _ P => some P | _ => none)
    | liNoMatch m!"check_own_in_context_hint: {ty} is not a `CheckOwnInContext` goal"
  check_own_in_context P
  replaceMainGoal (← liHost .constructor ((← getMainGoal).constructor))
  liExact (mkConst ``True.intro)

/-! ## Optimization: let-bindings for subterms of the goal (proof_state.v:204–231) -/

/-- proof_state.v:205: `LET_ID`; `Arguments … : simpl never` (line 206) and `Strategy expand` (line 208) are notes on
its row. -/
def LET_ID {A : Sort u} (x : A) : A := x

/-! proof_state.v:206: `Arguments LET_ID : simpl never`. -/
simpl_never LET_ID

/-- proof_state.v:212: `li_let_bind T tac` (a `Tactic Notation` with `constr(T) tactic3(tac)`): unless `T` is a
variable, `LET_GOAL := LET_ID T` is posed and the goal changed (`change_no_check`) to `tac LET_GOAL`; inside `try`.
`tac` is upstream's Ltac closure from the binding to the new goal, a Lean function here; no syntax front. -/
def li_let_bind (T : Expr) (tac : Expr → TacticM Expr) : TacticM Unit := liTry <| withMainContext do
  if T.isFVar then liNoMatch m!"li_let_bind: {T} is a variable"
  let g ← getMainGoal
  let g ← g.withContext do
    g.define ((← getLCtx).getUnusedName `LET_GOAL) (← inferType T) (← mkAppM ``LET_ID #[T])
  let (h, g) ← g.intro1P
  replaceMainGoal [g]
  let G ← g.withContext (tac (mkFVar h))
  liChangeNoCheck G

/-- `unfold LET_ID in Hx; unfold Hx in *; clear Hx` for a let-bound `Hx`: the hypotheses after `Hx` reverted, `Hx`
replaced in the target by its value with `LET_ID` unfolded, `Hx` cleared, the hypotheses reintroduced. -/
private def liUnfoldLetEverywhere (h : FVarId) : TacticM Unit := do
  let g ← getMainGoal
  let v' ← liTacticCall `unfold <| g.withContext do
    let decl ← h.getDecl
    let some v := decl.value? | throwError "li_unfold_lets: {Expr.fvar h} is not a let-binding"
    liUnfoldExpr #[``LET_ID] v
  let n ← liTacticCall `unfold <| g.withContext do
    let decl ← h.getDecl
    let after := (← getLCtx).foldl (fun acc d => if d.index > decl.index then acc.push d.fvarId else acc) #[]
    let (fvs, g) ← g.revert after (preserveOrder := true)
    let g ← liChangeTarget g ((← instantiateMVars (← g.getType)).replaceFVar (mkFVar h) v')
    replaceMainGoal [g]
    pure fvs.size
  liClear h  -- `clear Hx` (line 224): upstream's `clear H` through the clear counterpart (`liClear`, Coq's evar restriction)
  let (_, g) ← (← getMainGoal).introNP n
  replaceMainGoal [g]

/-- proof_state.v:219: `li_unfold_lets_containing H`: `repeat`, over the let-bindings whose value mentions `H` (the
most recent first), `unfold LET_ID in Hx; unfold Hx in *; clear Hx`. -/
def li_unfold_lets_containing (H : FVarId) : TacticM Unit := focus <| liRepeat <| withMainContext do
  let cands ← withMainContext do
    pure <| (← getLCtx).foldl (init := #[]) fun acc d =>
      if d.isLet && d.fvarId != H && (d.value?.map (·.containsFVar H)).getD false then acc.push d.fvarId else acc
  liMatch (cands.reverse.map liUnfoldLetEverywhere) "li_unfold_lets_containing"

scoped elab (name := li_unfold_lets_containing_tactic) "li_unfold_lets_containing " h:(colGt ident) : tactic => withoutRecover do
  li_unfold_lets_containing (← getFVarId h)

/-- proof_state.v:227: `li_unfold_lets_in_context`: `repeat`, a `match goal` with two arms over the let-bindings (the
most recent first): `H := LET_ID _` has `LET_ID` unfolded, is unfolded in the goal and cleared (line 229);
`H := Envs _ _ _` (a let-bound environment) is unfolded in the goal and cleared (line 230). -/
def li_unfold_lets_in_context : TacticM Unit := focus <| liRepeat <| withMainContext do
  let (lets, envs) ← withMainContext do
    let lets := (← getLCtx).foldl (init := #[]) fun acc d =>
      if d.isLet && (d.value?.map (·.isAppOfArity ``LET_ID 2)).getD false then acc.push d.fvarId else acc
    pure (lets, (← liEnvsBindings).map (·.fvar))
  liMatch (
    lets.reverse.map (fun h => do
      let g ← getMainGoal
      let v' ← liTacticCall `unfold <| g.withContext do
        let some v := (← h.getDecl).value? | throwError "not a let-binding"
        liUnfoldExpr #[``LET_ID] v
      liTacticCall `unfold do
        let g ← getMainGoal
        replaceMainGoal [← g.withContext do liChangeTarget g ((← instantiateMVars (← g.getType)).replaceFVar (mkFVar h) v')]
      liClear h)  -- `clear H` (line 229): upstream's `clear H` through the clear counterpart (`liClear`, Coq's evar restriction)
    ++ envs.reverse.toArray.map (fun h => do
      liTacticCall `unfold do replaceMainGoal [← liZetaDeltaTarget (← getMainGoal) h]
      liClear h)) "li_unfold_lets_in_context"  -- `clear H` (line 230): the same

scoped elab (name := li_unfold_lets_in_context_tactic) "li_unfold_lets_in_context" : tactic => withoutRecover li_unfold_lets_in_context

end RefinedC.Lithium
