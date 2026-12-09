# RefinedC.Search: what is supported and what is not

The tables describe the operations the search supports, its known limits and
its known differences from Rocq. The [README](README.md) says what the layer
is and how rules are registered. Tests are cited by file and namespace:
`Probes.lean` (`P01`) is the namespace `P01` in
`RefinedCTest/Search/Probes.lean`.

## What the layer does

It implements Rocq's `typeclasses eauto` as Lithium relies on it (the hint
lookup, the cost-ordered depth-first search, the mode check, the default
backtracking, the extern calls, the shelving) in `MetaM`. The Lithium port
never imports it. The search registers itself into Lithium's two hooks
(`RefinedC.Lithium.li_search_first`, `li_search_enum`;
`RefinedC/Lithium/hooks.lean`), which fail closed when nothing is registered,
and reads Lithium's registration tables (`RefinedC/Lithium/base.lean`: the
databases with their opacity, the hint modes, the externs; Lean's instance
table with upstream's costs). The unifier is Lean's `isDefEq`; Rocq's is not
re-implemented.

Modules: `Hint` (the tables, kinds, costs, the registration order), `Net`
(Coq's bounded discrimination net, depth 8), `Mode`, `Apply` (the application
and its holes: dependent, posed, shelved), `Search` (the loop, backtracking,
the enumeration), `Extern`, `Trace`, `Register`.

## What may change

The design of the engine is frozen pending its redesign. Explicit
`[li_instance]` rules use upstream's matching and relative order; ordinary
Lean instances keep Lean's indexing, transparency and relative order.

Allowed changes: a bug fix for a generated proof that fails, and a
registration that a feature of the Lithium port needs (a new hint kind or
table). Not allowed: a new emulation of a Coq internal, a change that chases a
trace difference affecting no supported proof, or a widening of the matcher,
the unifier or the net beyond a named failing proof. A trace or state
difference is diagnostic evidence, not an obligation.
[AGENTS.md](../../AGENTS.md) holds the rule.

## Supported, with the known limits

| Item | Where | Known limit |
|---|---|---|
| Hint entries: instances, externs, class holes of `refine` | `Search.lean` (`ctxOf`); `Probes.lean` (`P01`) | Class holes are resolved one by one. Two class holes sharing an evar would need Coq's batch resolution, which is not built; none of upstream's `refine`s on the examples has one. |
| Candidate order: cost, then the net's selection, then registration recency | `Net.lean`, `Hint.lean` (`dbNet`, `netCandidates`, `registrationOrder`); `Probes.lean` (`P01`), `RefinedCTest/Search/UpstreamOrder.lean` | The order across instances and externs of one module is the declaration order, which holds only when every registration is at its declaration (`scripts/reports/registration-shapes.py` checks this). Equal-cost candidates that the record cannot order are refused. |
| The net: Coq's bounded discrimination net under the port's opacity | `Net.lean`; `Probes.lean` (`Net`) | The departures N1 to N9 listed in `Net.lean`'s header: a `match`/`casesOn` has no `Case` label (N1), `Int` numerals partition differently (N2), abbreviations in argument positions (N3), `Hint Projections Opaque` reached through primitive projections only (N4), label identity (N5), eta (N6), the dictionary's spellings read at `instances` transparency (N9: a stricter partition on `SimplAndImpl`). Each can change how many candidates fail to match; none gives a wrong proof. |
| Kinds, costs, the unstated cost of a closure | `Hint.lean` (`classifyBinders`, `kindOfType`, `costOfPriority`, `hintTypeR`); `Probes.lean` (`P01`) | Costs are Lean's priorities. The one priority forced by Lean is that of `into_wand_li_modal_args`. A hint registered away from its declaration is refused. |
| Local hypotheses as hints | `Search.lean`; `Probes.lean` (`P08`) | None known. |
| Application, the dependent-hole rule, products, the intro; posed holes shelved | `Apply.lean`; `Probes.lean` (`Q04`, `Q07`, `Q07b`) | The engine's holes are `.syntheticOpaque` (Coq's evars, assigned by unification alone). The abstraction over an introduced variable is a delayed assignment; `clear` in `RefinedC/Tactics/Structural.lean` refuses to remove a variable that such an assignment carries. |
| The depth-first search, the backtracking flag by sort and metavariables, the sealed subtree | `Search.lean`; `Probes.lean` (`P03`, `R01`) | None known. |
| Transparency per database, modes per database | `Apply.lean`, `Mode.lean`; `Probes.lean` (`P09`, `P02`) | The modes and costs of stdpp's and Iris's classes are those the port registers (`TCExists`, `TCForall2`, `Decidable`, `Inhabited`, `TCEq`, `Persistent`). Other searched classes are not modelled. |
| Externs: the syntactic matcher, holes under binders as Miller patterns, the first-order application pattern | `Extern.lean`; `Probes.lean` (`P05`, `S3Fo`, `S3Fb`) | An untyped named hole in a pattern (`?f _ ∧ ?f _`) reopens as two bare holes and matches more than Coq's `matches`; no proof here meets it. An extern's own further success is not modelled: where Coq would ask for it the engine refuses (`Probes.lean`, `D08`). |
| The shelf and the re-entry line | `Search.lean` (`finish`), `Extern.lean`; `Probes.lean` (`P06`) | None known. |
| The depth limit | `Search.lean` (`Ctx.limit`); `Probes.lean` (`P07`) | None known. |
| Multiple successes for Lithium's two consumers (`li_search_enum`); exhaustion is the port's ordinary no-match | `Search.lean` (`searchEnum`); `Probes.lean` (`P10`, `F2Hook`) | The k-th solution across any other Ltac boundary would need Coq's `Proofview` stream, which is not built. |
| The trace and the profile, under options only | `Trace.lean` (`RefinedC.Search.trace`, `.profile`); `Probes.lean` (`TraceGate`) | None known. |
| The hooks' contract at the exported boundary | `Register.lean`; `RefinedCTest/Search/UpstreamReplays.lean` | None known. |

## Unsupported: fails closed

Each of these is refused with an error that no tactic combinator catches.

- `Typeclasses Unique Instances` set (`Search.lean`; `Probes.lean`, `Flags`).
- A database created without `discriminated` (`Hint.lean`).
- A hint of a kind the tables do not record, or one registered away from its
  declaration (`Hint.lean`).
- A term hint to a database that a hook serves, refused at registration
  (`Hint.lean`).
- Equal-cost candidates of one module whose order across kinds is not
  recorded, or a registration from another module than its declaration's
  (`Hint.lean`, `Search.lean`).
- An extern's success followed by a failure, where Coq would ask the extern
  for a further success (`Search.lean`).
- No engine registered: the hooks' default (`RefinedC/Lithium/hooks.lean`).

The modules of a project built on `RefinedC` are placed after every module of
the library in the registration order, as upstream's load order places a
project's generated files after every theory (`Hint.lean`, `moduleRegion?`;
`RefinedCTest/Search/UpstreamOrder.lean`). A `rc::typedef` struct's derived
instances are registered by the project's specification module and are
ordered this way.

## Known departures and open defects

- A class-search goal headed directly by the `SimplAnd` abbreviation finds no
  candidates, while the expanded `SimplAndImpl` goal works: `Search.solve`
  indexes the unreduced target head, where hint and local-hypothesis
  processing already expand these abbreviations.
- Lean's `isDefEq` unifies up to eta, where Coq's `auto_unif_flags` has
  `modulo_eta = false`; it also uses structure eta (`toCtorWhenStructure`,
  `isDefEqEtaStruct`), where Coq's `w_unify` has none. A candidate could be
  chosen or refused differently in principle. None has been observed on a
  supported proof.
- `Int` literals under Lean's unifier behave differently from Coq's `Z`
  numerals in one class of cases seen in comparison with upstream's traces;
  the cause is not explained.
- Cost: the interpreter dominates the wall time of long generated proofs.
  Lean's profiler on `fsm_insert` (55 s) puts 37.4 s in the interpretation of
  the search's and the tactics' metaprograms, 11.8 s in tactic execution and
  under 1 s in typeclass resolution, `simp` and the kernel. Upstream's `coqc`
  is 5 to 7 times faster uniformly. Precompiling the search and the tactics
  (`precompileModules`) would cut this; it is left for the redesign.

## Commands

- Build: `lake build` at the repository root. `lake test` builds the tests.
- `lake check` at the repository root replays this layer with the rest of the
  package and rejects any added axiom.
- Registration shapes: `python3 -I scripts/reports/registration-shapes.py`
  (`--upstream-order-drift` compares the generated order table with its
  generator and needs upstream's sources).
