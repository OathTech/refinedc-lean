# Cerberus alignment charter

[USER 2026-11-25] Cerberus is this project's source of truth for what C does.
Where Caesium, or the translation into it, disagrees with Cerberus, that is a
defect to be closed. The Cerberus-facing work in the downstream repositories
has stalled, so the alignment is done here and helps them.

## Principle

Close the large, unambiguous gaps first: those where the C standard and every
Cerberus configuration agree and Caesium differs. Leave for later the
questions whose answer depends on the Cerberus version or on a switch, such
as which provenance model applies.

The gap runs in both directions. In its default configuration the pinned
Cerberus driver defines programs that ISO C leaves undefined (pointer
arithmetic out of bounds, reads of uninitialised objects). Caesium is stricter
there, and stays so: this thread does not weaken Caesium to match a permissive
answer. It fixes the places where Caesium accepts or mis-executes a program
that C defines differently, and the places where it refuses ordinary C.

## Two semantics, named

These two names are the charter's intent. Neither exists as a mode.

- **`refinedc-compat`**: Caesium as upstream RefinedC defines it, with the
  correction A1. Upstream's laws and proofs hold as they are.
- **`refinedc-cerb`**: Caesium with the corrections of this charter. Each
  correction is a named member of the mode, recorded in
  `RefinedC/Caesium/CORRESPONDENCE.md` with its Cerberus reference.

What exists [USER 2026-11-28]: one project switch. `compat = true` in a
project's `rc-project.toml` (or `--compat`) selects upstream's translation
in the frontend and the library root `RefinedC.Compat`, this port's
counterparts of upstream's rules with no extension; the default is this
port's translation, which refuses the programs it detects where the model
differs from C, and the root `RefinedC`, which adds the extensions. There is one
Caesium in both modes: A1 and B1 are unconditional and are members of no
mode. The configuration field for the arithmetic right shift
[USER 2026-11-26] no longer exists: B1 adds behaviour where upstream is
stuck, so it needs no switch. A change that alters or removes what upstream
deliberately defines is a new model and does not go into Caesium
(`history/RELEASE-REMEDIATION.md`, "The model, the modes and the extensions").

What does not exist: a `refinedc-cerb` mode or any of its members; a mode
named in a theorem's statement or in a report.

Still to settle in the first stage: how a correction that alters what
upstream defines is stated as a new model and related to Caesium by theorems
(it is not a configuration field: the one tried for B1 was removed), and
how a verified theorem states which model it is about. A result must
never be reported without its mode.

## What each correction consists of

1. **Semantics**: the changed or added rule in Caesium, the executable
   stepper's case, and its soundness case.
2. **The existing law as a special case**: the current program-logic lemma
   re-proved from the corrected rule under the condition in which the two
   modes agree, so upstream's typing rules keep their statements.
3. **The new law**: the lemma and typing rule for the case Caesium could not
   handle, in a separately imported module.
4. **Evidence**: the execution differential's count for that class moves to
   agreement, and a C example that was refused or wrongly accepted is now
   verified or correctly rejected. A false result closed this way gets a
   control that would fail if it reopened.

## Stages

| Stage | Content | Exit criterion |
| --- | --- | --- |
| 0. Baseline | Rerun the execution differential on the current pin; record why each input that is not run through both sides is excluded; record the reason for each refused body of libxml2's `tree.c`. Settle the mode mechanism. | The excluded inputs are classified by cause; per-feature baselines exist; the mode design is approved. |
| 1. Integer conversions | Out-of-range integer conversion and unsigned negation behave as C defines them. | The filed conversion and negation classes (66 programs) agree; the `unsigned_narrow` and `signed_conversion` cases prove at their C-correct contracts; the current cast law follows as the in-range case. |
| 2. Block-scope lifetime | Locals of a nested block end with the block, including on jumps. | The two filed lifetime programs agree; the open false-result item in the punch list closes with a control; adequacy is restated. |
| 3. Read-only objects and literals | String and character literals, local array and aggregate initialisers, stores to `const` objects. | The const-store class agrees; a measured share of the refused `tree.c` bodies translate; one string-handling function is verified. |
| 4. Effects inside expressions | Assignment and increment inside expressions; evaluation order. | The refused `expressions.*` feature cases translate and prove; a program whose result depends on evaluation order is refused or proved for every order. |

Stage 4 is the main uncertainty: it may be done by hoisting in the frontend
with a check that no two effects conflict, or it may need nondeterministic
evaluation in Caesium, which touches every sequencing rule. It starts with a
design note comparing the two on the libxml2 bodies.

Later, and dependent on configuration: pointer and integer round trips under
an explicit provenance model, variadic calls, unspecified values for
uninitialised and padding bytes.

Not goals: a general equivalence theorem with Cerberus Core; a program logic
over Core; floats, bit-fields, `setjmp`, relaxed atomics; matching Cerberus
where it defines what ISO C leaves undefined.

## What stays trusted

Caesium remains the definition of program meaning for a proof, and the
translator remains trusted. The differential is evidence, not proof, that the
two agree on the programs it runs. Each correction adds to the trusted reading
of C; say so in its correspondence row.

## Constraints

- Changing Caesium is a semantic change of the kind A1 and B1 were: each
  stage's mode member is approved by the owner before it lands.
- Results over Caesium must not change. The corpus, a compat project, and
  the trust gate run over the one Caesium (A1 and B1 unconditional) until the
  owner decides otherwise.
- The freeze on the proof engine is unaffected. New typing rules are theorems
  registered from their own module.
- `cerberus-caesium`, a downstream repository that is not published,
  consumes this repository's Caesium: note every change that it will see.

## Direction recorded 2026-11-28

[USER 2026-11-28] The default mode aims at reasoning that is faithful to C; only the upstream-compatible mode is bound to upstream RefinedC's behaviour. Where the Caesium model differs from C (evaluation order fixed left to right, a block's variable living until the function returns, `const` and `_Noreturn` not modelled), the default mode refuses the programs its frontend analyses detect, and the intended remedy is a Cerberus-like treatment of those situations in the model, not more refusals. The first concrete instance of the two modes is the project switch `compat`, which selects the frontend's `--compat` translation and the library root `RefinedC.Compat` together. (The Caesium configuration field for the arithmetic right shift, first named here as a second instance, was removed the same day: Caesium is the same in both modes.)

[USER 2026-11-28] Caesium is upstream's Caesium with two changed rules (A1, a side condition that upstream's own source marks as a TODO, and B1, which adds a defined behaviour): corrections that upstream's Caesium plainly intends and behaviour-adding extensions only, agreeing with upstream on everything upstream deliberately defines. A change that alters or removes such a behaviour is a new model, stated explicitly as one and related to Caesium by theorems; it is not a flag on Caesium. (Reworded on 2026-12-10; the decision is unchanged.)

