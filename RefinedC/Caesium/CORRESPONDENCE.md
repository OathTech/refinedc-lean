# RefinedC.Caesium: correspondence with upstream RefinedC

The inventory compares declarations with upstream RefinedC at `2e89846b`.
For the census prerequisites, see [upstream reports](../../docs/UPSTREAM-REPORTS.md).
Scripts parse the tables, so their rows are kept as written and keep the
vocabulary of the development that produced them. Run, checkpoint and review
numbers, dated notes under `docs/`, the obligations register, probe and gate
scripts and modules named `CaesiumReadout.*` belong to the
[original development](../../docs/dev/EXTRACTION.md) and are not in this
repository. Tests cited as `Tests/<Module>.lean` are under `RefinedCTest/`.

Policy A1 (signed remainder), ratified on 2026-11-01, strengthens remainder
with quotient representability. The affected rows below record the change
(status `upstream-bug-fixed`: upstream's own source marks the missing side
condition as a TODO, `lang.v:313–316`; nothing has been reported to RefinedC); [the policy](CORRESPONDENCE.md#alignment-policy-a1-signed-remainder)
and [the record of the departure](../../docs/dev/upstream-tray/04-refinedc-signed-remainder-definedness.md)
name the witness and source-proof cost.

[Source: RefinedC `theories/caesium` at 2e89846b (BSD). The census
`scripts/upstream/census-caesium.py` extracts every named item of the Coq files and checks (1) that it has a row here with one of
the five statuses below, and (2) unless the status is a recorded split (`Lean-forced (split): …`, the Iris or Lithium
side of an item), that the Lean environment of `RefinedC/Caesium/` has it under the dictionary's name
(`RefinedC.Caesium.<name>`; `RefinedC.Caesium.<parent>.<name>` for a constructor or field; `Build_R` ↦ `R.mk`).]

How to read a status (the rule that upstream's design is kept; the audit charter): exactly one of
- `identical` — the same name, statement or type and role, and the same design (decomposition, case analysis, recursion,
  order of operations; instances, priorities, notations as far as Lean allows), modulo the counterpart dictionary
  (`RefinedC/Caesium/COUNTERPART-DICTIONARY.md`: `Z ↦ Int`, `nat ↦ Nat`, `bool_decide ↦ decide`, `m !! k ↦ m[k]?`, …). Proofs and
  elaboration artefacts (Program obligations, generated names, lets and binders, equation lemmas, universes, section
  layering) are not mirrored, and an unobservable difference (one no theorem, computation or check can see) is not a
  discrepancy; a parenthesised note names such a difference where one exists.
- `Lean-forced: <reason>` — Lean cannot express upstream's way; the one-line reason. `Lean-forced (split): …` is the
  recorded layering: the item's Lean counterpart lives in `RefinedC/Iris/` (the Iris language instance, the `leibnizO`
  wrappers) or in the Lithium package (bitfield.v's Lithium section), the port being free of Iris logic.
- `upstream-bug-fixed: <policy, witness, tray row>` — a RefinedC bug fixed here on the user's ratification (A1 below).
- `driver-aligned: <policy, witness>` — the port aligned to the pinned driver's choice where RefinedC made another and
  neither is a bug against C (an implementation-defined or unspecified behaviour), on the user's ratification (`[USER
  2026-11-01]`, the alignment campaign's ruling D1); the C clause beside it the explanation, the driver the criterion.
- `open: <reason>` — a discrepancy not yet resolved, with the reason (what it would take, or why it is deferred).
A Coq single-field `Class C := f : T` is definitionally `T` while Lean's `class C where f : T` is a one-field structure
(`MacroWfSubst`, `CaesiumConfigEnforceAlignment`, `LayoutWf`, `LayoutEq`, `NormalizeBitfield`): the projections'
statements are identical (`NormalizeBitfield`'s apart from the `semiOutParam` annotation its row records). Notations, coercions, hints and `Example`s are not named items: those without a counterpart
are listed under P-4/P-5/P-8. Decision numbers (`D-n`) refer to a progress note of the original development, which is not in this repository.

## Policies (the note §3, recorded once)
- P-1 One Coq file ↦ one Lean module of the same name (`RefinedC/Caesium/<stem>.lean`, `RefinedC/Caesium/config/<stem>.lean`); every item in
  the namespace `Caesium` with Coq's exact name; constructors and projections `export`ed (D-1). `notation.v` is the twelfth
  module (D-12).
- P-2 `Instance`/`Global Instance` ↦ `instance` of the same name (the class is the dictionary's: `Decidable`, `DecidableEq`,
  `Inhabited`, `Membership`, `SqSubsetEq`, `PreOrder` (`Std.IsPreorder`), `Inj`, `Inj2`, `Countable` (`Pos.Countable`)); `solve_decision` ↦
  `deriving` + `abbrev` (D-6: the derived instance is the same instance; the derivation is proof).
- P-3 `Canonical Structure` (the Iris language instance, the `leibnizO` wrappers) ↦ split to `RefinedC/Iris/`.
- P-4 `Hint Extern` ↦ an instance where the hint is an instance (`LayoutEq`, whose reflexive instance resolves only up
  to instance transparency where Coq's `exact: eq_refl` hint resolves up to conversion — `LayoutEq (ly_mult ⟨1,0⟩ 1) ⟨1,0⟩`
  is not synthesised though `⟨rfl⟩` proves it; recorded, the typing port decides whether it needs more (the exit
  review's finding 4, dispatch bbc07a6); `CaesiumConfigEnforceAlignment`, whose
  instance is registered under the condition under which Coq's `exact caesium_config.enforce_alignment_value` applies —
  `selected_config.enforce_alignment` unifying with `true` — so that `no_align_config` builds with no instance, as the
  hint then fails to apply; the backlog of 2026-10-21; the guarded declaration is the port's one metaprogram among its
  items, the tactic macros `omega_loc` (loc.lean), `bitfield_rewrite` (bitfield.lean) and lang.lean's local `rt_simp`,
  `subst_conj` being proof tooling, P-9); a hint that
  runs tactics (`Hint Extern 0 (LayoutWf _) => refine (layout_wf_mod _ _); done` and `=> unfold LayoutWf; done`,
  layout.v:92–93; `Hint Extern 10 (NormalizeBitfield _ _) => normalize_bitfield`, bitfield.v:316, Ltac-bodied) is
  instance-search automation with no Lean counterpart in this Iris-free package — recorded here, not reproduced (the
  bitfield one is the Lithium split's, `RefinedC/Lithium/bitfield.lean`, since R5's third feature, with the `li_entails`
  hint of line 300 and the Ltac `normalize_bitfield` of line 285; `RefinedC/Iris/CORRESPONDENCE.md`'s rows);
  `Create HintDb`/`Hint Rewrite` ↦ a simp set as a tactic macro here (`bitfield_rewrite`, D-14, the Iris-free
  stand-in), the set itself registered with its dischargers in the Lithium split (`RefinedC/Lithium/base.lean`,
  `bitfield.lean`).
- P-5 `Notation x := y` ↦ `abbrev` (D-5); the `expr_scope`/`val_scope` notations of notation.v ↦ `scoped notation`s of
  namespace `Caesium` (D-16; the list below); `Coercion f` ↦ `instance : Coe A B := ⟨f⟩` (not items). The backquote infix
  notations `` l `has_layout_loc` ly ``, `` l `aligned_to` n `` (loc.v), `` v `has_layout_val` ly `` (val.v) are NOT reproduced:
  statements are written applicatively (`has_layout_loc l ly`). Reproduced: `l +ₗ n` (loc.v:58), `l offset{ly}ₗ n`
  (loc.v:64), `void*` (int_type.v:64), `l at{s}ₗ m` and `l at_union{ul}ₗ m` (struct.v:198, 246; scoped), and the dictionary's
  `≪`, `≫`, `!!`, `<[k:=v]>`, `##`, `⊑`, `.*1`/`.*2`.
- P-6 `Eval cbv` bodies ↦ the reduct (D-5); a `let` in a constructor type ↦ inlined (D-8); `Module Type`/`Parameter`/`Axiom`
  ↦ structure and proved field, never a Lean axiom (D-9); `positive` ↦ iris-lean's `Pos`, Coq's `Z.pos` the dictionary's counterpart
  (D-15 as revised at the audit's checkpoint 13; it read `Int` with `0 < p` before). Well-founded definitions
  (a Coq `Fixpoint` whose recursion Lean compiles by well-founded recursion): `to_rtexpr`, `subst`, `subst_stmt`, `mem_cast`
  (nested through `List.map`); their bodies are identical and their equation lemmas are what proofs use.
- P-7 `Arguments … : simpl never` (except `ly_size`'s, registered `simpl_never RefinedC.Caesium.layout.ly_size` in `RefinedC/Typing/TypeBase.lean` for the
  Lithium `simpl` counterpart's projection rule, the Ltac worker's checkpoint 14), `Typeclasses Opaque`, `Global Opaque`, `Implicit Type`, `Set Default Proof Using`,
  `Local Unset Elimination Schemes` ↦ no-ops (not items). `Example … Proof. simpl. reflexivity. Abort.` (notation.v:194–202)
  ↦ `example … := rfl` (reproduced; not items — the two of notation.v are the only check of the precedence table beyond reading).
- P-8 The Ltac implementation of `CheckedMacroE` becomes a Lean reflexivity
  check on the provider application and the source expansion.
  `normalize_bitfield` the tactic belongs to W7.
- P-9 Proof tooling that is not an item is marked `/-- Proof tooling (not an item): … -/` in the modules (Decidable instances
  Coq finds by unfolding, `omega_loc`, private helper lemmas, the mutual inductive's `injEq` registration).

## Alignment policy A1: signed remainder

| Policy | Upstream sites | Aligned rule and witness | Cost and upstream disposition |
|---|---|---|---|
| A1 — signed remainder; `upstream-bug-fixed`, `[USER 2026-11-01]` ratified at `0a290159a` | RefinedC `2e89846b`: `theories/caesium/lang.v:313–317` (the retained TODO and `ArithOpII`), `lifting.v:566` (`int_arithop_sidecond`), `theories/typing/int.v:161` (`type_mod_int_int_inst`) | Require `n2 ≠ 0 ∧ Z.quot n1 n2 ∈ it` for `%`; `Exec.eval_bin_op?` checks the same guard. On `tests/suite/undefined/08-overflow_mod.undef.c`, the pinned driver reports `UB045c_quotient_not_representable`; the base stepper returns 0, and the aligned stepper is stuck at `BinOpS`. The quotient guard follows from source safety in the link. | Every remainder proof acquires the quotient bound. GCD needs a source side lemma; `fsm_slot_for_key` stops without its separate kind-2 addition; the unsigned libxml2 rule derives the redundant bound. [Tray row](../../docs/dev/UPSTREAM-TRAY.md), [draft 04](../../docs/dev/upstream-tray/04-refinedc-signed-remainder-definedness.md): not yet filed; no upstream fix verified. |

Claims under the aligned semantics read: **verified under RefinedC's logic over the aligned
semantics (policies A1: signed remainder; B1: arithmetic signed right shift)**. No exact-upstream-semantics claim remains
for these rules. Zero-divisor rejection, ordinary signed remainder and unsigned
remainder are retained. `RefinedCTest/Caesium/BinOpDepartures.lean` states the arm's whole condition (`mod_iff`) and
the signed boundary cases (`INT_MIN % -1`, an ordinary signed remainder, a zero divisor) about `eval_bin_op`.

## Alignment policy B1: arithmetic signed right shift

| Policy | Upstream and driver sites | Aligned rule and witness | Verification support and disposition |
|---|---|---|---|
| B1 — arithmetic signed right shift; `driver-aligned`; `[USER 2026-11-01]` ratified (recorded on `main` at b04b29a8), landed at 688e83d4 | RefinedC `2e89846b`, `theories/caesium/lang.v:329`; pinned driver `runtime/libcore/impls/gcc_4.9.0_x86_64-apple-darwin10.8.0.impl:38–41`, `SHR_signed_negative` | Drop only the nonnegative-left restriction of `ShrOp`; retain `0 ≤ count < bits_per_int it`. The driver implements arithmetic shift. On `frontend/tests/differential/w18_negative_right_shift.c`, the driver returns 4, the base stepper is stuck at `BinOpS`, and the aligned stepper returns 4. Beyond that even witness, the odd and extreme operands that separate floor division from truncation toward zero agree on both sides: `-7 >> 1 = -4` and `INT_MIN >> 31 = -1` on the driver and on the aligned stepper (truncation would give `-3` and `0`; the review's probe `-(x >> 1) * 10 + ((y >> 31) == -1)` with `x = -7`, `y = INT_MIN` returns 41 on both) — the driver's `SHR_signed_negative` is `decodeTwos(ty, encodeTwos(ty, n) / 2^m + ones_prefix(0, m, width))`, floor division, and the port's `≫` is `Z.shiftr`, floor by `base.lean`'s `shiftr_eq_div_pow`. C17 6.5.7¶5 explains the implementation-defined choice; the driver is the criterion. | Existing lifting/typing statements remain sound special cases. The extension module `RefinedC/LeanSupport/ArithShift.lean` supplies generic range, WP and typing support, used by the ordinary generated proof of `sar` in `examples/project` over arbitrary signed32 inputs. No RefinedC tray row: this is a choice alignment, not an upstream bug. The [executable witness](../../frontend/tests/differential/w18_negative_right_shift.c) exercises the aligned shift. The delivery note `docs/2026-11-01_alignment-b1.md` and its independent review belong to the original repository. |

B1 is unconditional [USER 2026-11-28]: the `ShrOp` arm reads `0 ≤ n2 ∧ n2 < bits_per_int it`, in every build. It
is a behaviour-adding extension: it gives a result where upstream's condition `0 ≤ n1 ∧ 0 ≤ n2 < bits_per_int it` has
none, and the same result wherever upstream has one, so it needs no switch. This replaces the configuration field
`arithmetic_shift_right` of [USER 2026-11-26], which is removed with its class and `compat_config`.
`Exec.eval_bin_op?` has the same condition. The typing rule for a negative left operand is the extension
`RefinedC.LeanSupport.ArithShift` (`wp_shr_aligned`, `type_shr_aligned`), which `import RefinedC` brings in and
`import RefinedC.Compat` does not: a compat project has upstream's typing rule, which asks for `0 ≤ n1`, over the
same semantics. `RefinedCTest/Caesium/BinOpDepartures.lean` states the arm's whole condition (`shr_iff`),
`-7 >> 1 = -4`, `INT_MIN >> 31 = -1` and the count bounds.

`ArithOpII` is one ledger row shared by A1 and B1: its status names both policies, `upstream-bug-fixed` (A1) first —
the leading word the census counts and the statements check prints, so the one fixed upstream bug stays visible in
both summaries — with `driver-aligned` (B1) beside it on the same row (the B1 review's F5, the orchestrator's
agreed `[USER 2026-11-01]`). Source claims read **verified under RefinedC's logic over the aligned
semantics (policies A1: signed remainder; B1: arithmetic signed right shift)**.

## The notations of notation.v (P-5; Coq level ↦ Lean precedence)
`☠` ↦ `MPoison`; `!{ot,o,mc} e`, `!{ot,o} e`, `!{ot} e`, `use{…} e`, `&e` (level 9 ↦ `max`); `−{ot} e` (40 ↦ 70);
`e1 +{..} e2`, `e1 -{..} e2` (50 left ↦ 65); `={..}`, `!={..}`, `≤{..}`, `<{..}`, `≥{..}`, `>{..}`, `×{..}`, `/{..}`, `%{..}`,
`<<{..}`, `>>{..}`, `&{..}`, `|{..}`, `^{..}`, `at_offset{..}`, `at_neg_offset{..}`, `sub_ptr{..}`, `&&{..}`, `||{..}` (70 ↦ 50,
left-associative — `e1:50 … e2:51` — as Coq parses its level 70 here: `e1 ={..} e2 ={..} e3` is `(e1 ={..} e2) ={..} e3`,
`e1 &&{..} e2 ||{..} e3` is `(e1 &&{..} e2) ||{..} e3`, `e1 at_offset{..} e2 at_offset{..} e3` nests the left pair inside,
probed on both sides at the audit's checkpoint 15, where the port had both operands at 51, non-associative — the exit
review's finding 3; upstream's `−{ot} e` (40 ↦ 70) is a syntax error under this Rocq, `[term] expected after [term level
200]`, and parses in the port: the one place the port parses more than upstream);
`,{..}` (30 ↦ 75); `e1 <-{ot,o} e2 ; s`, `e1 <-{ot} e2 ; s`, `expr: e ; s`, `assert{ot}: e ; s`, `annot: a ; s`,
`locinfo: a ; b` (80 ↦ 30; the trailing statement is Coq's `s at level 200`: unannotated in Lean, so that an `if{…}` or
any other statement follows the `;` without parentheses, as in Coq — corrected at the audit's checkpoint 12, where it was
`s:30`); `if{ot,join}: e then s1 else s2` (102 ↦ 8); `e at{s} m`, `e at_union{ul} m` (10 ↦ 100).
`CheckedMacroE` checks the source expansion at elaboration as described in P-8.

## base.v
`base.v` has no named items of its own (`From lithium Require Export base`, `From caesium.config Require Export config`, and
scope settings). Its Lithium re-export is the recorded split; what `RefinedC/Caesium/base.lean` holds instead is the counterparts: the
stdpp / Coq-stdlib / lithium.base surface the statements mention, mapped to Lean core and iris-lean's `Iris.Std` and
recorded row by row in `RefinedC/Caesium/COUNTERPART-DICTIONARY.md` (a local definition only where the counterpart is missing, with the
reason there); the primitive-operator table's boundary tests are `RefinedCTest/Caesium/OperatorTable.lean`. The items of
`lithium/base.v` that live in `base.lean` (`is_power_of_two`, `Pos_factor2` with `factor2'`/`factor2`/`keep_factor2`,
`Z_lunot`, `bool_to_Z`) are a recorded Lean-forced layering (the port is free of Iris logic and does not import Lithium);
their rows belong to the Lithium ledger pointing here.


## byte.v

| Coq item | kind | status |
|---|---|---|
| `bits_per_byte` | definition | identical |
| `byte_modulus` | definition | identical (`Eval cbv in 2 ^ bits_per_byte` stores the normal form `256` as the body; D-5) |
| `byte` | record | identical |
| `Byte` | constructor of `byte` | identical |
| `byte_val` | field of `byte` | identical |
| `byte_constr` | field of `byte` | identical |
| `byte0` | definition | identical (Coq `Program Definition`; the obligation is discharged inline, P-6) |
| `byte_eq_dec` | instance | identical |
| `byte_eq` | lemma | identical |

## layout.v

| Coq item | kind | status |
|---|---|---|
| `layout` | record | identical |
| `Layout` | constructor of `layout` | identical |
| `ly_size` | field of `layout` | identical |
| `ly_align_log` | field of `layout` | identical |
| `sizeof` | definition | identical |
| `ly_align` | definition | identical |
| `layout_dec_eq` | instance | identical (`solve_decision` ↦ `deriving DecidableEq`, the same instance under the Coq name; D-6) |
| `layout_inhabited` | instance | identical |
| `layout_countable` | instance | identical (an instance of iris-lean's `Pos.Countable`, the dictionary's class; the code differs: `inj_countable`'s shape through the `List Nat` instance where Coq's `inj_countable'` goes through `nat * nat`, iris-lean having no product instance; unobservable — the dictionary's `Countable` row names the observer candidates checked) |
| `layout_le` | instance | identical |
| `layout_le_po` | instance | Lean-forced: upstream states `PreOrder layout_le`, well-typed because Coq's `SqSubsetEq` is a single-field definitional class, so `layout_le` is the relation itself; Lean's `SqSubsetEq` instance is a structure, not a relation, so the port states `PreOrder (· ⊑ ·)`, the preorder on the relation the instance carries — the faithful statement, not a textual departure. The statements check reads the two as different (`PreOrder layout_le` against `PreOrder SqSubsetEq.sqsubseteq`) and records the row so; no grammar rule for it (the review of 2026-10-22, finding 4) |
| `ly_offset` | definition | identical |
| `ly_set_size` | definition | identical |
| `ly_mult` | definition | identical |
| `ly_with_align` | definition | identical |
| `max_align_log` | definition | identical |
| `ly_max_align` | definition | identical |
| `layout_wf` | definition | identical |
| `layout_wf_mod` | lemma | identical |
| `LayoutWf` | class | identical |
| `layout_wf_wf` | field of `LayoutWf` | identical |
| `LayoutEq` | class | identical (its `eq_refl` hint is the reflexive instance, which resolves up to instance transparency where the hint resolves up to conversion — P-4) |
| `layout_eq` | field of `LayoutEq` | identical |
| `void_layout` | definition | identical |
| `mk_array_layout` | definition | identical |
| `ly_align_log_ly_align_eq_iff` | lemma | identical |
| `ly_align_log_ly_align_le_iff` | lemma | identical |
| `ly_size_ly_with_align` | lemma | identical |
| `ly_align_ly_with_align` | lemma | identical |
| `ly_align_ly_offset` | lemma | identical |
| `ly_size_ly_set_size` | lemma | identical |
| `ly_align_ly_set_size` | lemma | identical |

## int_type.v

| Coq item | kind | status |
|---|---|---|
| `signed` | definition | identical |
| `int_type` | record | identical |
| `IntType` | constructor of `int_type` | identical |
| `it_byte_size_log` | field of `int_type` | identical |
| `it_signed` | field of `int_type` | identical |
| `int_type_dec` | instance | identical (`solve_decision` ↦ `deriving DecidableEq`, the same instance under the Coq name; D-6) |
| `bytes_per_int` | definition | identical |
| `bits_per_int` | definition | identical |
| `int_modulus` | definition | identical |
| `int_half_modulus` | definition | identical |
| `min_int` | definition | identical |
| `max_int` | definition | identical |
| `int_elem_of_it` | instance | identical |
| `int_elem_of_it_dec` | instance | identical |
| `it_layout` | definition | identical |
| `i8` | definition | identical |
| `u8` | definition | identical |
| `i16` | definition | identical |
| `u16` | definition | identical |
| `i32` | definition | identical |
| `u32` | definition | identical |
| `i64` | definition | identical |
| `u64` | definition | identical |
| `bytes_per_addr_log` | definition | identical |
| `bytes_per_addr` | definition | identical |
| `void_ptr` | definition | identical |
| `size_t` | definition | identical |
| `ssize_t` | definition | identical |
| `intptr_t` | notation-abbrev | identical (`Notation x := y (only parsing)` ↦ `abbrev`, a parsing-level alias; D-5) |
| `ptrdiff_t` | notation-abbrev | identical (`Notation x := y (only parsing)` ↦ `abbrev`, a parsing-level alias; D-5) |
| `uintptr_t` | notation-abbrev | identical (`Notation x := y (only parsing)` ↦ `abbrev`, a parsing-level alias; D-5) |
| `bool_layout` | definition | identical |
| `bytes_per_int_gt_0` | lemma | identical |
| `bits_per_int_gt_0` | lemma | identical |
| `int_modulus_twice_half_modulus` | lemma | identical |
| `it_in_range_mod` | lemma | identical |
| `min_int_le_0` | lemma | identical |
| `max_int_ge_127` | lemma | identical |
| `int_modulus_mod_in_range` | lemma | identical |
| `elem_of_int_type_0_to_127` | lemma | identical |
| `bool_to_Z_elem_of_int_type` | lemma | identical |

## loc.v

| Coq item | kind | status |
|---|---|---|
| `addr` | definition | identical |
| `alloc_id` | definition | identical |
| `dummy_alloc_id` | definition | identical |
| `prov` | inductive | identical |
| `ProvNull` | constructor of `prov` | identical |
| `ProvAlloc` | constructor of `prov` | identical |
| `ProvFnPtr` | constructor of `prov` | identical |
| `prov_inhabited` | instance | identical |
| `prov_eq_dec` | instance | identical (`solve_decision` ↦ `deriving DecidableEq`, the same instance under the Coq name; D-6) |
| `prov_countable` | instance | identical (an instance of iris-lean's `Pos.Countable`; the code differs: `inj_countable`'s shape through the `List Int` instance where Coq's `inj_countable'` goes through `(unit + option alloc_id) + unit`, iris-lean having no sum, option or unit instance; unobservable, as for `layout_countable`) |
| `prov_alloc_id` | definition | identical |
| `loc` | definition | identical |
| `fn_loc` | definition | identical |
| `NULL_loc` | definition | identical |
| `shift_loc` | definition | identical |
| `offset_loc` | definition | identical |
| `aligned_to` | definition | identical |
| `has_layout_loc` | definition | identical |
| `shift_loc_assoc` | lemma | identical |
| `shift_loc_0` | lemma | identical |
| `shift_loc_assoc_nat` | lemma | identical |
| `shift_loc_0_nat` | lemma | identical |
| `shift_loc_S` | lemma | identical |
| `shift_loc_inj1` | lemma | identical |
| `shift_loc_inj2` | instance | Lean-forced: `Inj (=) (=) f` ↦ core's `Function.Injective f`, a definition and not a class, so a theorem |
| `shift_loc_block` | lemma | identical |
| `offset_loc_0` | lemma | identical |
| `offset_loc_S` | lemma | identical |
| `offset_loc_1` | lemma | identical |
| `offset_loc_sz1` | lemma | identical |
| `offset_loc_offset_loc` | lemma | identical |
| `ly_with_align_aligned_to` | lemma | identical |
| `has_layout_loc_trans` | lemma | identical |
| `has_layout_loc_trans'` | lemma | identical |
| `has_layout_loc_1` | lemma | identical |
| `has_layout_ly_offset` | lemma | identical |
| `has_layout_loc_ly_mult_offset` | lemma | identical |
| `has_layout_loc_offset_loc` | lemma | identical |
| `aligned_to_offset` | lemma | identical |
| `aligned_to_add` | lemma | identical |
| `aligned_to_mult_eq` | lemma | identical |
| `aligned_to_dec` | instance | identical |

## struct.v

| Coq item | kind | status |
|---|---|---|
| `var_name` | definition | identical |
| `field_list` | definition | identical |
| `field_members` | definition | identical |
| `field_names` | definition | identical |
| `offset_of_idx` | definition | identical |
| `index_of` | definition | identical |
| `offset_of` | definition | identical |
| `field_idx_of_idx` | definition | identical |
| `field_index_of` | fixpoint | identical |
| `pad_struct` | fixpoint | identical |
| `check_fields_aligned` | fixpoint | identical |
| `struct_layout` | record | identical |
| `Build_struct_layout` | constructor of `struct_layout` | identical (the unnamed record constructor `Build_R` ↦ `R.mk`, D-1) |
| `sl_members` | field of `struct_layout` | identical |
| `sl_nodup` | field of `struct_layout` | identical |
| `sl_size` | field of `struct_layout` | identical |
| `sl_fields_aligned` | field of `struct_layout` | identical |
| `layout_of` | definition | identical |
| `struct_layout_eq` | lemma | identical |
| `field_members_length` | lemma | identical |
| `field_members_idx_lookup` | lemma | identical |
| `field_idx_of_idx_bound` | lemma | identical |
| `index_of_cons` | lemma | identical |
| `field_index_of_leq` | lemma | identical |
| `field_index_of_to_index_of` | lemma | identical |
| `pad_struct_length` | lemma | identical |
| `pad_struct_lookup_Some` | lemma | identical |
| `pad_struct_lookup_field` | lemma | identical |
| `pad_struct_insert_field` | lemma | identical |
| `pad_struct_snoc_Some` | lemma | identical |
| `pad_struct_snoc_None` | lemma | identical |
| `offset_of_cons'` | lemma | identical |
| `offset_of_cons` | lemma | identical |
| `offset_of_from_in` | lemma | identical |
| `offset_of_idx_le_size` | lemma | identical |
| `offset_of_bound` | lemma | identical |
| `check_fields_aligned_alt` | fixpoint | identical |
| `check_fields_aligned_alt_correct` | lemma | identical |
| `GetMemberLoc` | definition | identical |
| `union_layout` | record | identical |
| `Build_union_layout` | constructor of `union_layout` | identical (the unnamed record constructor `Build_R` ↦ `R.mk`, D-1) |
| `ul_members` | field of `union_layout` | identical |
| `ul_nodup` | field of `union_layout` | identical |
| `ul_size` | field of `union_layout` | identical |
| `ul_layout` | definition | identical |
| `index_of_union` | definition | identical |
| `layout_of_union_member` | definition | identical |
| `union_layout_eq` | lemma | identical |
| `layout_of_union_member_in_ul` | lemma | identical |
| `index_of_union_lookup` | lemma | identical |
| `GetMemberUnionLoc` | definition | identical (the unused layout and member arguments are the binders `_ul`, `_m`, as `bf_cons`'s `_k`; the type `loc → union_layout → var_name → loc` and the role are upstream's) |
| `op_type` | inductive | identical |
| `BoolOp` | constructor of `op_type` | identical |
| `IntOp` | constructor of `op_type` | identical |
| `PtrOp` | constructor of `op_type` | identical |
| `StructOp` | constructor of `op_type` | identical |
| `UntypedOp` | constructor of `op_type` | identical |
| `ot_layout` | definition | identical |

## val.v

| Coq item | kind | status |
|---|---|---|
| `mbyte` | inductive | identical |
| `MByte` | constructor of `mbyte` | identical |
| `MPtrFrag` | constructor of `mbyte` | identical |
| `MPoison` | constructor of `mbyte` | identical |
| `mbyte_dec_eq` | instance | identical (`solve_decision` ↦ `deriving DecidableEq`, the same instance under the Coq name; D-6) |
| `mbyte_to_byte` | definition | identical |
| `val` | definition | identical |
| `VOID` | definition | identical |
| `has_layout_val` | definition | identical |
| `val_of_loc_n` | definition | identical (most significant fragment first, as upstream's code does; upstream's comment says the opposite: the note below this table) |
| `val_of_loc` | definition | identical |
| `NULL_bytes_n` | definition | identical |
| `NULL_bytes` | definition | identical |
| `val_to_loc_n` | definition | identical |
| `val_to_loc` | definition | identical |
| `NULL` | definition | identical |
| `val_of_loc_n_length` | lemma | identical |
| `val_to_of_loc_n` | lemma | identical |
| `val_to_of_loc` | lemma | identical |
| `val_of_to_loc_n` | lemma | identical |
| `val_of_to_loc` | lemma | identical |
| `val_to_loc_n_length` | lemma | identical |
| `val_to_loc_length` | lemma | identical |
| `val_of_loc_inj` | instance | Lean-forced: `Inj (=) (=) f` ↦ core's `Function.Injective f`, a definition and not a class, so a theorem |
| `val_to_Z_go` | fixpoint | identical |
| `val_to_Z` | definition | identical |
| `val_to_byte_prov` | definition | identical |
| `provs_in_bytes` | definition | identical |
| `val_to_bytes` | definition | identical |
| `val_of_Z_go` | fixpoint | identical (Coq `Program Fixpoint`; no obligation remains in Lean) |
| `val_of_Z` | definition | identical |
| `i2v` | definition | identical |
| `val_of_Z_go_length` | lemma | identical |
| `val_to_of_Z_go` | lemma | identical |
| `val_of_Z_length` | lemma | identical |
| `i2v_length` | lemma | identical |
| `val_to_Z_length` | lemma | identical |
| `val_of_Z_is_Some` | lemma | identical |
| `val_of_Z_in_range` | lemma | identical |
| `val_to_Z_go_in_range` | lemma | identical |
| `val_to_Z_in_range` | lemma | identical |
| `val_to_of_Z` | lemma | identical |
| `val_of_Z_go_to_prov` | lemma | identical |
| `val_of_Z_to_prov` | lemma | identical |
| `val_to_Z_val_of_loc_n_None` | lemma | identical |
| `val_to_Z_val_of_loc_None` | lemma | identical |
| `val_to_loc_to_Z_overlap` | lemma | identical |
| `val_of_Z_bool_is_Some` | lemma | identical |
| `val_of_Z_bool` | lemma | identical |
| `val_of_bool` | definition | identical |
| `val_to_bool` | definition | identical |
| `val_to_of_bool` | lemma | identical |
| `val_to_bool_length` | lemma | identical |
| `val_to_bool_iff_val_to_Z` | lemma | identical |
| `val_of_bool_iff_val_of_Z` | lemma | identical |
| `i2v_bool_Some` | lemma | identical |
| `val_to_Z_ot` | definition | identical |
| `val_to_Z_ot_length` | lemma | identical |
| `val_to_Z_ot_to_Z` | lemma | identical |
| `val_to_bytes_id` | lemma | identical |
| `val_to_bytes_id_bool` | lemma | identical |

Pointer byte order. `val_of_loc_n n l` is `MPtrFrag l (n-1), …, MPtrFrag l 0`, and fragment `i` stands for byte `i` of
the address counted from the least significant (`mbyte_to_byte`). A stored pointer is therefore most significant byte
first, while `val_of_Z_go` and `val_to_Z_go` store an integer least significant byte first. Upstream's `val.v:40–42`
has the same definition under the comment "rev because we do little endian", which says the opposite of what the code
does. The port keeps the definition and corrects the comment. The finding is in `docs/dev/UPSTREAM-TRAY.md`.

Where the order can be seen:
- Operationally. `DerefS` with memcast at `IntOp it` applies `mem_cast v (IntOp it) = val_to_bytes v`, which turns
  each fragment into its byte in place. `val_to_Z` of the result is the address with its bytes reversed
  (`0x0102030405060708` reads as `0x0807060504030201`). The cast `(uintptr_t)p` does not go this way: `CastOpPI`
  gives `val_of_Z l.2`, the address. `mem_cast` at `PtrOp` on bytes that are not a pointer reads them with `val_to_Z`,
  least significant first, so integer bytes written by a cast read back as the same address, and bytes obtained from
  fragments do not.
- In the program logic below the type system. `wp_deref` (upstream `lifting.v:222`) gives the postcondition
  `mem_cast v ot st` for any bytes `v` of the right length and any `ot`, so a proof written directly against the
  weakest precondition, holding `l ↦ val_of_loc p`, can load at `IntOp u64` and conclude the reversed address.
- Not through the typing rules, in the port or upstream. `val_to_bytes`, `mbyte_to_byte` and `MPtrFrag` occur in no
  statement of `RefinedC/Iris` or `RefinedC/Typing` (upstream: `theories/typing`, `lifting.v`). The read rules
  (`type_read_move`, `type_read_copy`, `type_read_move_copy`, the array and atomic-boolean rules) need the place's type
  to admit `ot` (`ty_has_op_type`), and type the loaded value through `ty_memcast_compat`. The types that admit
  `IntOp it` are `int`, `boolean`, the bitfield types,
  `intptr`, the union tag, `offsetof` and `value (IntOp it) v`. Each owns a value with `val_to_Z v it = some _`
  (`mem_cast_compat_int`, upstream `type.v:348`) or, for `value`, with `mem_cast_id v (IntOp it)`. A value that
  contains a pointer fragment satisfies neither: `val_to_Z_go` is `none` on a fragment
  (`val_to_Z_val_of_loc_n_None`), and an integer memcast changes it. The pointer types admit only `PtrOp` and
  `UntypedOp void_ptr`, and an untyped load is the identity on bytes. So no rule lets a proof conclude an integer
  value for the bytes of a stored pointer: `*(uintptr_t*)&p` is not typeable, and a proof about `(uintptr_t)p`
  concludes the address.
`RefinedCTest/Caesium/PointerBytes.lean` states the order, the reversed read, and the two facts the typing argument
uses (`pointer_bytes_no_integer`, `pointer_bytes_not_int_memcast_id`).

## heap.v

| Coq item | kind | status |
|---|---|---|
| `lock_state` | inductive | identical |
| `WSt` | constructor of `lock_state` | identical |
| `RSt` | constructor of `lock_state` | identical |
| `heap_cell` | record | identical |
| `HeapCell` | constructor of `heap_cell` | identical |
| `hc_alloc_id` | field of `heap_cell` | identical |
| `hc_lock_state` | field of `heap_cell` | identical |
| `hc_value` | field of `heap_cell` | identical |
| `heap` | definition | identical |
| `heap_lookup` | fixpoint | identical |
| `heap_update` | fixpoint | identical |
| `heap_lookup_loc` | definition | identical |
| `heap_alloc` | definition | identical |
| `heap_at` | definition | identical |
| `heap_upd` | definition | identical |
| `heap_range_free` | definition | identical |
| `heap_free` | fixpoint | identical |
| `heap_lookup_inj_val` | lemma | identical |
| `heap_lookup_is_Some` | lemma | identical |
| `heap_update_ext` | lemma | identical |
| `heap_update_lookup_not_in_range` | lemma | identical |
| `heap_update_lookup_in_range` | lemma | identical |
| `heap_free_delete` | lemma | identical |
| `heap_upd_ext` | lemma | identical |
| `heap_at_inj_val` | lemma | identical |
| `heap_lookup_loc_inj_val` | lemma | identical |
| `heap_upd_heap_at_id` | lemma | identical |
| `heap_free_lookup_in_range` | lemma | identical |
| `heap_free_lookup_not_in_range` | lemma | identical |
| `alloc_kind` | inductive | identical |
| `HeapAlloc` | constructor of `alloc_kind` | identical |
| `StackAlloc` | constructor of `alloc_kind` | identical |
| `GlobalAlloc` | constructor of `alloc_kind` | identical |
| `allocation` | record | identical |
| `Allocation` | constructor of `allocation` | identical |
| `al_start` | field of `allocation` | identical |
| `al_len` | field of `allocation` | identical |
| `al_alive` | field of `allocation` | identical |
| `al_kind` | field of `allocation` | identical |
| `al_end` | definition | identical |
| `allocs` | definition | identical |
| `alloc_same_range` | definition | identical |
| `killed` | definition | identical |
| `min_alloc_start` | definition | identical |
| `max_alloc_end` | definition | identical |
| `allocation_in_range` | definition | identical |
| `elem_of_alloc` | instance | identical |
| `heap_state` | record | identical |
| `Build_heap_state` | constructor of `heap_state` | identical (the unnamed record constructor `Build_R` ↦ `R.mk`, D-1) |
| `hs_heap` | field of `heap_state` | identical |
| `hs_allocs` | field of `heap_state` | identical |
| `alloc_id_alive` | definition | identical |
| `block_alive` | definition | identical |
| `heap_state_loc_in_bounds` | definition | identical |
| `heap_state_loc_in_bounds_has_alloc_id` | lemma | identical |
| `valid_ptr` | definition | identical |
| `valid_ptr_in_allocation_range` | lemma | identical |
| `valid_ptr_has_alloc_id` | lemma | identical |
| `addr_in_range_alloc` | definition | identical |
| `alloc_kind_eq_dec` | instance | identical (`solve_decision` ↦ `deriving DecidableEq`, the same instance under the Coq name; D-6) |
| `allocation_eq_dec` | instance | identical (`solve_decision` ↦ `deriving DecidableEq`, the same instance under the Coq name; D-6) |
| `alloc_id_alive_dec` | instance | identical |
| `block_alive_dec` | instance | identical |
| `heap_state_loc_in_bounds_dec` | instance | identical |
| `heap_loc_eq` | definition | identical |
| `heap_loc_eq_symmetric` | lemma | identical |
| `heap_loc_eq_NULL_NULL` | lemma | identical |
| `heap_loc_eq_alloc_NULL` | lemma | identical |
| `heap_loc_eq_fnptr_NULL` | lemma | identical |
| `heap_loc_eq_alloc_alloc` | lemma | identical |
| `cast_to_bool` | definition | identical |
| `mem_cast` | fixpoint | identical (the body; compiled by well-founded recursion through `List.map`, hence `@[irreducible]`: unfold with `rw [mem_cast]`, P-6) |
| `mem_cast_id` | definition | identical |
| `mem_cast_length` | lemma | identical |
| `mem_cast_id_loc` | lemma | identical |
| `mem_cast_id_int` | lemma | identical |
| `mem_cast_id_bool` | lemma | identical |
| `mem_cast_struct_reshape` | lemma | identical |
| `alloc_new_block` | inductive | identical |
| `AllocNewBlock` | constructor of `alloc_new_block` | Lean-forced: a `let` in a constructor's type is not accepted by Lean's inductive declarations; `let alloc := …` is inlined at its uses (D-8) |
| `alloc_new_blocks` | inductive | identical |
| `AllocNewBlock_nil` | constructor of `alloc_new_blocks` | identical |
| `AllocNewBlock_cons` | constructor of `alloc_new_blocks` | identical |
| `free_block` | inductive | identical |
| `FreeBlock` | constructor of `free_block` | Lean-forced: a `let` in a constructor's type is not accepted by Lean's inductive declarations; `let al_alive`/`let al_dead` are inlined at their uses (D-8) |
| `free_blocks` | inductive | identical |
| `FreeBlocks_nil` | constructor of `free_blocks` | identical |
| `FreeBlocks_cons` | constructor of `free_blocks` | identical |
| `free_block_inj` | lemma | identical |
| `free_blocks_inj` | lemma | identical |
| `heap_state_heap_cell_in_range_alloc` | definition | identical |
| `heap_state_heap_cell_alloc_alive` | definition | identical |
| `heap_state_alloc_in_range` | definition | identical |
| `heap_state_alloc_disjoint` | definition | identical |
| `heap_state_alloc_alive_in_heap` | definition | identical |
| `heap_state_invariant` | definition | identical |
| `heap_state_alloc_alive_free_disjoint` | lemma | identical |
| `alloc_new_block_invariant` | lemma | identical |
| `alloc_new_blocks_invariant` | lemma | identical |
| `free_block_invariant` | lemma | identical |
| `free_blocks_invariant` | lemma | identical |
| `heap_update_heap_cell_in_range_alloc` | lemma | identical |
| `heap_update_heap_cell_alloc_alive` | lemma | identical |
| `heap_update_alloc_alive_in_heap` | lemma | identical |
| `heap_update_heap_state_invariant` | lemma | identical |

## lang.v

| Coq item | kind | status |
|---|---|---|
| `label` | definition | identical |
| `bin_op` | inductive | identical |
| `AddOp` | constructor of `bin_op` | identical |
| `SubOp` | constructor of `bin_op` | identical |
| `MulOp` | constructor of `bin_op` | identical |
| `DivOp` | constructor of `bin_op` | identical |
| `ModOp` | constructor of `bin_op` | identical |
| `AndOp` | constructor of `bin_op` | identical |
| `OrOp` | constructor of `bin_op` | identical |
| `XorOp` | constructor of `bin_op` | identical |
| `ShlOp` | constructor of `bin_op` | identical |
| `ShrOp` | constructor of `bin_op` | identical |
| `EqOp` | constructor of `bin_op` | identical |
| `NeOp` | constructor of `bin_op` | identical |
| `LtOp` | constructor of `bin_op` | identical |
| `GtOp` | constructor of `bin_op` | identical |
| `LeOp` | constructor of `bin_op` | identical |
| `GeOp` | constructor of `bin_op` | identical |
| `Comma` | constructor of `bin_op` | identical |
| `PtrOffsetOp` | constructor of `bin_op` | identical |
| `PtrNegOffsetOp` | constructor of `bin_op` | identical |
| `PtrDiffOp` | constructor of `bin_op` | identical |
| `un_op` | inductive | identical |
| `NotBoolOp` | constructor of `un_op` | identical |
| `NotIntOp` | constructor of `un_op` | identical |
| `NegOp` | constructor of `un_op` | identical |
| `CastOp` | constructor of `un_op` | identical |
| `order` | inductive | identical |
| `ScOrd` | constructor of `order` | identical |
| `Na1Ord` | constructor of `order` | identical |
| `Na2Ord` | constructor of `order` | identical |
| `expr` | inductive | identical |
| `Var` | constructor of `expr` | identical |
| `Val` | constructor of `expr` | identical |
| `UnOp` | constructor of `expr` | identical |
| `BinOp` | constructor of `expr` | identical |
| `CopyAllocId` | constructor of `expr` | identical |
| `Deref` | constructor of `expr` | identical |
| `CAS` | constructor of `expr` | identical |
| `Call` | constructor of `expr` | identical |
| `Concat` | constructor of `expr` | identical |
| `IfE` | constructor of `expr` | identical |
| `Alloc` | constructor of `expr` | identical |
| `SkipE` | constructor of `expr` | identical |
| `StuckE` | constructor of `expr` | identical |
| `expr_ind` | lemma | identical |
| `val_inj` | instance | Lean-forced: `Inj (=) (=) f` ↦ core's `Function.Injective f`, a definition and not a class, so a theorem |
| `stmt` | inductive | identical |
| `Goto` | constructor of `stmt` | identical |
| `Return` | constructor of `stmt` | identical |
| `IfS` | constructor of `stmt` | identical |
| `Switch` | constructor of `stmt` | identical |
| `Assign` | constructor of `stmt` | identical |
| `Free` | constructor of `stmt` | identical |
| `SkipS` | constructor of `stmt` | identical |
| `StuckS` | constructor of `stmt` | identical |
| `ExprS` | constructor of `stmt` | identical |
| `function` | record | identical |
| `Build_function` | constructor of `function` | identical (the unnamed record constructor `Build_R` ↦ `R.mk`, D-1) |
| `f_args` | field of `function` | identical |
| `f_local_vars` | field of `function` | identical |
| `f_code` | field of `function` | identical |
| `f_init` | field of `function` | identical |
| `state` | record | identical |
| `Build_state` | constructor of `state` | identical (the unnamed record constructor `Build_R` ↦ `R.mk`, D-1) |
| `st_heap` | field of `state` | identical |
| `st_fntbl` | field of `state` | identical |
| `heap_fmap` | definition | identical |
| `runtime_function` | record | identical |
| `Build_runtime_function` | constructor of `runtime_function` | identical (the unnamed record constructor `Build_R` ↦ `R.mk`, D-1) |
| `rf_fn` | field of `runtime_function` | identical |
| `rf_locs` | field of `runtime_function` | identical |
| `runtime_expr` | inductive | identical |
| `Expr` | constructor of `runtime_expr` | identical |
| `Stmt` | constructor of `runtime_expr` | identical |
| `AllocFailed` | constructor of `runtime_expr` | identical |
| `rtexpr` | inductive | identical |
| `RTVar` | constructor of `rtexpr` | identical |
| `RTVal` | constructor of `rtexpr` | identical |
| `RTUnOp` | constructor of `rtexpr` | identical |
| `RTBinOp` | constructor of `rtexpr` | identical |
| `RTCopyAllocId` | constructor of `rtexpr` | identical |
| `RTDeref` | constructor of `rtexpr` | identical |
| `RTCall` | constructor of `rtexpr` | identical |
| `RTCAS` | constructor of `rtexpr` | identical |
| `RTConcat` | constructor of `rtexpr` | identical |
| `RTAlloc` | constructor of `rtexpr` | identical |
| `RTIfE` | constructor of `rtexpr` | identical |
| `RTSkipE` | constructor of `rtexpr` | identical |
| `RTStuckE` | constructor of `rtexpr` | identical |
| `rtstmt` | inductive | identical |
| `RTGoto` | constructor of `rtstmt` | identical |
| `RTReturn` | constructor of `rtstmt` | identical |
| `RTIfS` | constructor of `rtstmt` | identical |
| `RTSwitch` | constructor of `rtstmt` | identical |
| `RTAssign` | constructor of `rtstmt` | identical |
| `RTFree` | constructor of `rtstmt` | identical |
| `RTSkipS` | constructor of `rtstmt` | identical |
| `RTStuckS` | constructor of `rtstmt` | identical |
| `RTExprS` | constructor of `rtstmt` | identical |
| `to_rtexpr` | fixpoint | identical |
| `coerce_rtexpr` | definition | identical |
| `to_rtstmt` | definition | identical |
| `to_rtexpr_inj` | instance | Lean-forced: `Inj (=) (=) f` ↦ core's `Function.Injective f`, a definition and not a class, so a theorem |
| `to_rtstmt_inj` | instance | identical |
| `subst` | fixpoint | identical |
| `subst_l` | fixpoint | identical |
| `subst_stmt` | fixpoint | identical |
| `subst_function` | definition | identical |
| `eval_bin_op` | inductive | identical |
| `PtrOffsetOpIP` | constructor of `eval_bin_op` | identical |
| `PtrNegOffsetOpIP` | constructor of `eval_bin_op` | identical |
| `PtrDiffOpPP` | constructor of `eval_bin_op` | identical |
| `CmpOpPP` | constructor of `eval_bin_op` | identical |
| `RelOpPP` | constructor of `eval_bin_op` | identical |
| `RelOpII` | constructor of `eval_bin_op` | identical |
| `ArithOpII` | constructor of `eval_bin_op` | upstream-bug-fixed: `RefinedC.Caesium.eval_bin_op.ArithOpII`; different: policy A1 (signed remainder), quotient representability; witness `tests/suite/undefined/08-overflow_mod.undef.c`, tray 2026-11-01 / draft 04; driver-aligned: policy B1 (arithmetic signed right shift), witness `frontend/tests/differential/w18_negative_right_shift.c` (ratified `[USER 2026-11-01]` at b04b29a8, landed at 688e83d4; unconditional `[USER 2026-11-28]`) |
| `CommaOp` | constructor of `eval_bin_op` | identical |
| `eval_un_op` | inductive | identical |
| `CastOpII` | constructor of `eval_un_op` | identical |
| `CastOpPP` | constructor of `eval_un_op` | identical |
| `CastOpPI` | constructor of `eval_un_op` | identical |
| `CastOpPIFn` | constructor of `eval_un_op` | identical |
| `CastOpPINull` | constructor of `eval_un_op` | identical |
| `CastOpIP` | constructor of `eval_un_op` | identical |
| `CastOpB` | constructor of `eval_un_op` | identical |
| `CastOpBI` | constructor of `eval_un_op` | identical |
| `NegOpI` | constructor of `eval_un_op` | identical |
| `NotIntOpI` | constructor of `eval_un_op` | identical |
| `expr_step` | inductive | identical |
| `SkipES` | constructor of `expr_step` | identical |
| `UnOpS` | constructor of `expr_step` | identical |
| `BinOpS` | constructor of `expr_step` | identical |
| `DerefS` | constructor of `expr_step` | Lean-forced: a `let` in a constructor's type is not accepted by Lean's inductive declarations; `let start_st`/`end_st`/`end_expr` are inlined at their single uses (D-8). The statements check still reads the row as different once upstream's `let`s are substituted, for two printer artefacts of the same source text: coqc prints `end_st`'s two-discriminant `match o, st` as three nested matches (on `o`, then on `st` under each constructor, the wildcard arm distributed), Lean as the source's one four-arm matcher on `o, st`; and `start_st`'s `if o is Na2Ord` is a one-discriminant match in coqc's print, while Lean's `if let Na2Ord := o` elaborates to a matcher with `n` generalised as a second discriminant (`match o, n with`). The four arms of `end_st` are upstream's in upstream's order (`Na1Ord, Some (RSt n)`; `Na2Ord, Some (RSt (S n))`; `ScOrd, Some st`; `_, _`; lang.v:408-414, lang.lean:457-463), read by hand on both sides; nested matches are not normalised by the check |
| `CasFailS` | constructor of `expr_step` | identical |
| `CasSucS` | constructor of `expr_step` | identical |
| `CallS` | constructor of `expr_step` | identical |
| `CallFailS` | constructor of `expr_step` | identical |
| `ConcatS` | constructor of `expr_step` | identical |
| `CopyAllocIdS` | constructor of `expr_step` | identical |
| `IfES` | constructor of `expr_step` | identical (the result `if b then e1 else e2` coerced per branch, `if b then ↑e1 else ↑e2`, as Coq inserts `coerce_rtexpr` — corrected at the audit's checkpoint 15 from the whole-`if` coercion, the exit review's finding 2) |
| `AllocS` | constructor of `expr_step` | identical |
| `AllocFailS` | constructor of `expr_step` | identical |
| `stmt_step` | inductive | identical |
| `AssignS` | constructor of `stmt_step` | Lean-forced: a `let` in a constructor's type is not accepted by Lean's inductive declarations; the four `let`s are inlined at their single uses (D-8) |
| `IfSS` | constructor of `stmt_step` | identical |
| `SwitchS` | constructor of `stmt_step` | identical |
| `GotoS` | constructor of `stmt_step` | identical |
| `ReturnS` | constructor of `stmt_step` | identical |
| `FreeS` | constructor of `stmt_step` | identical |
| `SkipSS` | constructor of `stmt_step` | identical |
| `ExprSS` | constructor of `stmt_step` | identical |
| `runtime_step` | inductive | identical |
| `ExprStep` | constructor of `runtime_step` | identical |
| `StmtStep` | constructor of `runtime_step` | identical |
| `AllocFailedStep` | constructor of `runtime_step` | identical |
| `expr_step_preserves_invariant` | lemma | identical |
| `stmt_step_preserves_invariant` | lemma | identical |
| `runtime_step_preserves_invariant` | lemma | identical |
| `expr_ectx` | inductive | identical |
| `UnOpCtx` | constructor of `expr_ectx` | identical |
| `BinOpLCtx` | constructor of `expr_ectx` | identical |
| `BinOpRCtx` | constructor of `expr_ectx` | identical |
| `CopyAllocIdLCtx` | constructor of `expr_ectx` | identical |
| `CopyAllocIdRCtx` | constructor of `expr_ectx` | identical |
| `DerefCtx` | constructor of `expr_ectx` | identical |
| `CallLCtx` | constructor of `expr_ectx` | identical |
| `CallRCtx` | constructor of `expr_ectx` | identical |
| `CASLCtx` | constructor of `expr_ectx` | identical |
| `CASMCtx` | constructor of `expr_ectx` | identical |
| `CASRCtx` | constructor of `expr_ectx` | identical |
| `ConcatCtx` | constructor of `expr_ectx` | identical |
| `IfECtx` | constructor of `expr_ectx` | identical |
| `AllocCtx` | constructor of `expr_ectx` | identical |
| `SkipECtx` | constructor of `expr_ectx` | identical |
| `expr_fill_item` | definition | identical |
| `stmt_ectx` | inductive | identical |
| `AssignRCtx` | constructor of `stmt_ectx` | identical |
| `AssignLCtx` | constructor of `stmt_ectx` | identical |
| `ReturnCtx` | constructor of `stmt_ectx` | identical |
| `FreeCtx` | constructor of `stmt_ectx` | identical |
| `IfSCtx` | constructor of `stmt_ectx` | identical |
| `SwitchCtx` | constructor of `stmt_ectx` | identical |
| `ExprSCtx` | constructor of `stmt_ectx` | identical |
| `stmt_fill_item` | definition | identical |
| `to_val` | definition | identical |
| `of_val` | definition | identical |
| `lang_ectx` | inductive | identical |
| `ExprCtx` | constructor of `lang_ectx` | identical |
| `StmtCtx` | constructor of `lang_ectx` | identical |
| `lang_fill_item` | definition | identical |
| `list_expr_val_eq_inv` | lemma | identical |
| `list_expr_val_eq_false` | lemma | identical |
| `of_to_val` | lemma | identical |
| `val_stuck` | lemma | identical |
| `fill_item_inj` | instance | Lean-forced: `Inj (=) (=) f` ↦ core's `Function.Injective f`, a definition and not a class, so a theorem |
| `fill_item_val` | lemma | identical |
| `fill_item_no_val_inj` | lemma | identical |
| `expr_ctx_step_val` | lemma | identical |
| `c_lang_mixin` | lemma | Lean-forced (split): `EctxiLanguageMixin of_val to_val lang_fill_item runtime_step` goes to `RefinedC/Iris/` (the note §3); its seven fields are the six lemmas `of_to_val`…`expr_ctx_step_val` and `mixin_to_of_val`, stated in lang.lean as `to_of_val` so that nothing Iris-free is left behind |
| `c_ectxi_lang` | canonical | Lean-forced (split): the Iris language instance (`EctxiLanguageMixin`/`Canonical Structure`) goes to `RefinedC/Iris/` (the note §3) |
| `c_ectx_lang` | canonical | Lean-forced (split): the Iris language instance (`EctxiLanguageMixin`/`Canonical Structure`) goes to `RefinedC/Iris/` (the note §3) |
| `c_lang` | canonical | Lean-forced (split): the Iris language instance (`EctxiLanguageMixin`/`Canonical Structure`) goes to `RefinedC/Iris/` (the note §3) |
| `mbyte_inhabited` | instance | identical |
| `val_inhabited` | instance | identical |
| `expr_inhabited` | instance | identical |
| `stmt_inhabited` | instance | identical |
| `function_inhabited` | instance | identical |
| `heap_state_inhabited` | instance | identical |
| `state_inhabited` | instance | identical |
| `mbyteO` | canonical | Lean-forced (split): a `leibnizO` OFE canonical structure, an Iris wrapper, belongs with `RefinedC/Iris/` |
| `functionO` | canonical | Lean-forced (split): a `leibnizO` OFE canonical structure, an Iris wrapper, belongs with `RefinedC/Iris/` |
| `locO` | canonical | Lean-forced (split): a `leibnizO` OFE canonical structure, an Iris wrapper, belongs with `RefinedC/Iris/` |
| `alloc_idO` | canonical | Lean-forced (split): a `leibnizO` OFE canonical structure, an Iris wrapper, belongs with `RefinedC/Iris/` |
| `layoutO` | canonical | Lean-forced (split): a `leibnizO` OFE canonical structure, an Iris wrapper, belongs with `RefinedC/Iris/` |
| `valO` | canonical | Lean-forced (split): a `leibnizO` OFE canonical structure, an Iris wrapper, belongs with `RefinedC/Iris/` |
| `exprO` | canonical | Lean-forced (split): a `leibnizO` OFE canonical structure, an Iris wrapper, belongs with `RefinedC/Iris/` |
| `allocationO` | canonical | Lean-forced (split): a `leibnizO` OFE canonical structure, an Iris wrapper, belongs with `RefinedC/Iris/` |

## notation.v

| Coq item | kind | status |
|---|---|---|
| `string_to_varname` | definition | identical |
| `LogicalAnd` | definition | identical |
| `LogicalOr` | definition | identical |
| `Assert` | definition | identical |
| `Use` | definition | identical |
| `AddrOf` | definition | identical |
| `LValue` | definition | identical |
| `AnnotExpr` | definition | identical |
| `AnnotStmt` | definition | identical |
| `location_info` | inductive | identical |
| `LocationInfo` | constructor of `location_info` | identical |
| `LocInfo` | definition | identical |
| `LocInfoE` | notation-abbrev | identical (`Notation LocInfoE := (LocInfo (B:=expr))` ↦ `abbrev`, a parsing-level alias; D-5) |
| `MacroE` | definition | identical |
| `MacroWfSubst` | class | identical |
| `macro_wf_subst` | field of `MacroWfSubst` | identical |
| `annot_expr_S` | lemma | identical |
| `annot_expr_S_r` | lemma | identical |
| `annot_stmt_S` | lemma | identical |
| `annot_stmt_S_r` | lemma | identical |
| `StructInit` | definition | identical |
| `GetMember` | definition | identical |
| `OffsetOf` | definition | identical |
| `GetMemberUnion` | definition | identical |
| `OffsetOfUnion` | definition | identical |

## builtins_specs.v

| Coq item | kind | status |
|---|---|---|
| `is_least_significant_one` | definition | identical |
| `Z_least_significant_one` | definition | identical |
| `Z_least_significant_one_sound` | lemma | identical |
| `Z_least_significant_one_lower_bound_pos` | lemma | identical |
| `Z_least_significant_one_lower_bound` | lemma | identical |
| `Z_land_neg_pos` | lemma | identical |
| `Z_least_significant_one_xH` | lemma | identical (`Z.pos 1` with Coq's positive numeral `1`, i.e. `xH`, ↦ `Z.pos Pos.xH`; iris-lean's `(1 : Pos)` would be `xO xH`) |
| `Z_least_significant_one_xO` | lemma | identical (over iris-lean's `Pos` and the dictionary's `Z.pos`; was `open` over `p : Int` with `0 < p` until the audit's checkpoint 13) |
| `Z_least_significant_one_xI` | lemma | identical (over iris-lean's `Pos` and the dictionary's `Z.pos`; was `open` over `p : Int` with `0 < p` until the audit's checkpoint 13) |
| `Z_least_significant_one_is_least_significant_one` | lemma | identical |
| `Z_least_significant_one_upper_bound` | lemma | identical |

## bitfield.v

| Coq item | kind | status |
|---|---|---|
| `bf_nil` | definition | identical |
| `bf_cons` | definition | identical (the unused width argument is the binder `_k`, Lean's convention for an intentionally unused variable — the linter warns on `k`; the type `Int → Int → Int → Int → Int` and the role are upstream's) |
| `bf_mask_cons` | definition | identical |
| `bf_slice` | definition | identical |
| `bf_update` | definition | identical |
| `bf_shr_singleton` | lemma | identical |
| `bf_cons_singleton_z_iff` | lemma | identical |
| `bf_cons_singleton_nz_iff` | lemma | identical |
| `bf_cons_bool_singleton_false_iff` | lemma | identical |
| `bf_cons_bool_singleton_true_iff` | lemma | identical |
| `bf_mask_cons_singleton` | lemma | identical |
| `bf_mask_cons_singleton_nonempty` | lemma | identical |
| `bf_land_nil` | lemma | identical |
| `bf_land_mask_cons` | lemma | identical |
| `bf_land_mask_flip` | lemma | identical |
| `bf_lor_nil_l` | lemma | identical |
| `bf_lor_nil_r` | lemma | identical |
| `bf_lor_update` | lemma | identical |
| `bf_lor_update_ne` | lemma | identical |
| `bf_lor_mask_cons_l` | lemma | identical |
| `bf_lor_mask_cons_ne_l` | lemma | identical |
| `bf_lor_mask_cons_r` | lemma | identical |
| `bf_lor_mask_cons` | lemma | identical |
| `bf_lor_mask_cons_ne_r` | lemma | identical |
| `bf_slice_nil` | lemma | identical |
| `bf_range_empty` | definition | identical |
| `bf_range_empty_nil` | lemma | identical |
| `bf_range_empty_cons` | lemma | identical |
| `bf_slice_cons` | lemma | identical |
| `bf_slice_cons_ne` | lemma | identical |
| `bf_update_nil` | lemma | identical |
| `bf_update_cons` | lemma | identical |
| `bf_update_cons_ne` | lemma | identical |
| `normalize_bitfield` | definition | Lean-forced (split): Lithium (`iProp`/`LiEntails`/`SimplAnd`/`SimplBoth`/`CanSolve`/`IsEx`; bitfield.v:285–371; the note §3) — the Lithium package's: `RefinedC.Lithium.normalize_bitfield` (`RefinedC/Lithium/bitfield.lean`, W7 run 5) |
| `li_normalize_bitfield_tac` | lemma | Lean-forced (split): Lithium (`iProp`/`LiEntails`/`SimplAnd`/`SimplBoth`/`CanSolve`/`IsEx`; bitfield.v:285–371; the note §3) — the Lithium package's |
| `normalize_bitfield_eq` | definition | identical |
| `NormalizeBitfield` | class | Lean-forced: the second argument is annotated `semiOutParam Int`, definitionally `Int`, so that an instance premise posing it as a hole passes Lean's static synthesis-order check, which Coq does not have; the alternative was `set_option synthInstance.checkSynthOrder false` on each such instance. Since `8b02246a`; the annotation stays [USER 2026-11-30]. The statements check reads the row as different: it compares the text |
| `normalize_bitfield_proof` | field of `NormalizeBitfield` | Lean-forced: the statement differs only in that it mentions the class, whose second argument is annotated `semiOutParam Int` (the row above); the equation `bv = norm` is upstream's |
| `simpl_and_normalize_bitfield` | instance | Lean-forced (split): Lithium (`iProp`/`LiEntails`/`SimplAnd`/`SimplBoth`/`CanSolve`/`IsEx`; bitfield.v:285–371; the note §3) — the Lithium package's: `RefinedC.Lithium.simpl_and_normalize_bitfield` (`RefinedC/Lithium/bitfield.lean`, W7 run 6) |
| `bf_range_empty_nil_inst` | instance | Lean-forced (split): Lithium (`iProp`/`LiEntails`/`SimplAnd`/`SimplBoth`/`CanSolve`/`IsEx`; bitfield.v:285–371; the note §3) — the Lithium package's: `RefinedC.Lithium.bf_range_empty_nil_inst` (`RefinedC/Lithium/bitfield.lean`, W7 run 6) |
| `bf_range_empty_cons_inst` | instance | Lean-forced (split): Lithium (`iProp`/`LiEntails`/`SimplAnd`/`SimplBoth`/`CanSolve`/`IsEx`; bitfield.v:285–371; the note §3) — the Lithium package's: `RefinedC.Lithium.bf_range_empty_cons_inst` (`RefinedC/Lithium/bitfield.lean`, W7 run 6) |
| `bf_cons_singleton_z` | instance | Lean-forced (split): Lithium (`iProp`/`LiEntails`/`SimplAnd`/`SimplBoth`/`CanSolve`/`IsEx`; bitfield.v:285–371; the note §3) — the Lithium package's: `RefinedC.Lithium.bf_cons_singleton_z` (`RefinedC/Lithium/bitfield.lean`, W7 run 6) |
| `bf_cons_singleton_z_sym` | definition | Lean-forced (split): Lithium (`iProp`/`LiEntails`/`SimplAnd`/`SimplBoth`/`CanSolve`/`IsEx`; bitfield.v:285–371; the note §3) — the Lithium package's: `RefinedC.Lithium.bf_cons_singleton_z_sym` (`RefinedC/Lithium/bitfield.lean`, W7 run 6); registered by `Global Existing Instance bf_cons_singleton_z_sym \| 5` (bitfield.v:349), upstream's one explicit Caesium priority: Coq's 5 is tried after the lower-numbered default of `bf_cons_singleton_z` itself, so the Lithium package mirrors it with a priority below Lean's default (Coq's low number first is Lean's high number first) |
| `bf_cons_singleton_nz_1` | instance | Lean-forced (split): Lithium (`iProp`/`LiEntails`/`SimplAnd`/`SimplBoth`/`CanSolve`/`IsEx`; bitfield.v:285–371; the note §3) — the Lithium package's: `RefinedC.Lithium.bf_cons_singleton_nz_1` (`RefinedC/Lithium/bitfield.lean`, W7 run 6) |
| `bf_cons_singleton_nz_2` | instance | Lean-forced (split): Lithium (`iProp`/`LiEntails`/`SimplAnd`/`SimplBoth`/`CanSolve`/`IsEx`; bitfield.v:285–371; the note §3) — the Lithium package's: `RefinedC.Lithium.bf_cons_singleton_nz_2` (`RefinedC/Lithium/bitfield.lean`, W7 run 6) |
| `bf_cons_eq` | instance | Lean-forced (split): Lithium (`iProp`/`LiEntails`/`SimplAnd`/`SimplBoth`/`CanSolve`/`IsEx`; bitfield.v:285–371; the note §3) — the Lithium package's: `RefinedC.Lithium.bf_cons_eq` (`RefinedC/Lithium/bitfield.lean`, W7 run 6) |
| `Z_shl_bound` | lemma | identical |
| `Z_shiftl_1_range` | lemma | identical |
| `bf_mask_bit` | lemma | identical |
| `bf_mask_high` | lemma | identical |
| `bf_mask_gen` | lemma | identical |
| `Z_least_significant_one_nonempty_mask` | lemma | identical |
| `bf_slice_shl` | lemma | identical |

## config/config.v

| Coq item | kind | status |
|---|---|---|
| `config_sig` | module-type | Lean-forced: Lean has no module types; a structure whose fields are the Parameter and the Axiom (D-9) |
| `enforce_alignment` | parameter of `config_sig` | Lean-forced: no module types; the `Parameter` is the structure's field (D-9) |
| `enforce_alignment_value` | axiom of `config_sig` | Lean-forced: no module types; the `Axiom` is a proved structure field, no Lean axiom (D-9) |
| `caesium_config` | module | Lean-forced: no modules; an `opaque` value of the structure, which reproduces the module-type sealing (nothing unfolds `caesium_config.enforce_alignment`; `enforce_alignment_value` is the only route to its value, as in Coq) (D-9) |
| `CaesiumConfigEnforceAlignment` | class | identical |
| `caesium_config_enforce_alignment` | field of `CaesiumConfigEnforceAlignment` | identical |

## config/selected_config.v

| Coq item | kind | status |
|---|---|---|
| `enforce_alignment` | definition | identical |

## config/default_config.v

| Coq item | kind | status |
|---|---|---|
| `enforce_alignment` | definition | identical |

## config/no_align_config.v

| Coq item | kind | status |
|---|---|---|
| `enforce_alignment` | definition | identical |

## Modules of ours beside the relations (not transcriptions)

The modules the root imports under "Ours, beside the relations": no Coq file maps to them, so the census has no rows for
them; each is recorded here by what it is and why it sits in this package. (The stepper `Exec.lean`/`ExecSound.lean` is recorded by the root's comment; the operator table's boundary tests
are the test module `RefinedCTest/Caesium/OperatorTable.lean`.)

- `RefinedC/Caesium/Context.lean` — **a dependency definition, not a transcription** (placing a file in `Caesium` makes none of its
  declarations upstream transcriptions). What it is: the project's own context-closure notions over upstream's relations of
  `lang.v` — `fill` (Iris's `ectxi_language.fill` over `lang_ectx`, `K.foldl lang_fill_item e`), `CStep` (Iris's `prim_step`
  at the port's language, without observations or forks), `Stuck` and `NotStuck` (Iris's `stuck`/`not_stuck`) — with
  their lemmas (`fill_nil`, `fill_append`, `fill_item_nonvalue`, `CStep.in_context`, `step_not_bad`, `notStuck_iff_not_bad`,
  …), all in `namespace RefinedC.Caesium`, Iris-free. Why here: both sides of the two zones use them — the activation boundary (`RefinedC.Adequacy.Boundary`,
  Iris-free by design) everywhere, and the port in the
  language instance's agreement lemmas (`RefinedC/Iris/Language.lean`: `fill_agrees`, `primStep_iff`, `notStuck_iff`), in
  `wp_runtime_step_fupd`'s proof (`RefinedC/Iris/Lifting.lean`), in the conclusion of `refinedc_adequacy`
  (`RefinedC/Typing/Adequacy.lean`, `¬ Stuck`, recorded `adapted`) and in the simp sets that unfold iris-lean's
  `EvContext.fill` through `RefinedC.Caesium.fill`; the layer below both is this one. `lake check` replays its definitions and theorems with the rest of the library.
  Open, each needing a decision: `refinedc_adequacy`'s conclusion restated as upstream's `not_stuck` (then `Stuck`
  leaves the typing package), `Lifting`'s proof through Iris's `PrimStep` directly, `RefinedC.Caesium.Exec.fill` (`ExecSound.lean`,
  the same `foldl`) unified with `RefinedC.Caesium.fill`.
