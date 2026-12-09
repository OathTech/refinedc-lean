# W4: the pointer-return lowering gap in RefinedC's frontend — excluded from the milestone, the correction deferred (2026-10-27)

Relayed by the user from the simulation worker (`w4-shared-heap-simulation` at 61a2f223, tree ab3c1969, on current
`main`): the generic NULL-return and caller-assignment composition checks; the package builds, the censuses and the
fresh replays pass; the 12-function certificate reconstructs at default limits. The milestone stays incomplete on two
items: **F4** — `return 0;` from a pointer-returning function yields incompatible Caesium and Core values, with a
checked lemma for the value-level obstruction; **F5** — the literal-NULL call-argument reconstruction still to
implement. The worker asked for ratification of a pointer-return lowering correction in the port
(`docs/2026-10-27_W4-null-return-obstruction.md` on its branch), citing the like-for-like rule's fix-by-fix ratification.

**`[USER 2026-10-27]`** The case is excluded from the current milestone: the worker completes the work without it and
puts the full bug diagnosis in its final report. The correction is **not ratified now** — deferred, no standing
permission implied; it is put to the user again, fix by fix, with the diagnosis.

## The orchestrator's check (`[AGENT 2026-10-27]`)

- **The upstream**: `deps/refinedc/frontend/ail_to_coq.ml:1086–1095` — the `AilSreturn` arm selects a goal type for the
  returned expression only when the function's return op-type is `OpInt` or `OpBool`; otherwise none, so the common
  expression translator inserts no conversion. C requires the returned value converted as if by assignment to the
  return type (C11 6.8.6.4); a null pointer constant spelled as the integer `0` therefore reaches Caesium as
  `Return (i2v 0 i32)`, four bytes where the caller expects a pointer. The worker ran upstream's own built frontend
  on its reproducer and got the same line, so this is upstream's behaviour, not the port's.
- **The port**: `frontend/RefinedCFrontend/AilToCoq.lean:1164–1167` mirrors the arm (`opInt`/`opBool` only), as the
  like-for-like rule requires; the oracle validation is byte for byte, so the port must keep it until a ratified
  policy departs from it.
- **Exposure in the port's census**: the oracle's 57 sources carry 19 `Return (… (i2v 0 …))` lines (the tutorial's
  `main`s, `lithium_test`, the examples' `safe_exit`, the scheduler's `nop_callback`/`fds_add_channel`/
  `receive_one_message`, the Linux case studies' `hyp_pool_init`/`hyp_map_set_prot_attr`), every one in an
  `int`-returning function: none is a pointer return, so the census and the oracle comparison are unaffected either
  way. The libxml2 units (the upstream route in Coq; `NULL` from the system headers is `((void*)0)`, which the frontend
  lowers to the pointer null) are not measured for an integer-zero pointer return.
- **On upstream's own side** the gap fails closed: RefinedC's typing has no rule from `0 @ int i32` to a pointer
  type, so a spec with a pointer return cannot be proved for such a function. For the link it is a value-level
  obstruction, as the worker's lemmas state: Core's return is a null pointer, Caesium's an integer, and no value
  relation can equate them.
- **If ratified later**, the correction is the `OpPtr` goal type in the port's arm (the note's diff), realised as a
  recorded policy in `frontend/NORMALISATION.md` with the reproducer as its witness, the tray row's "Here" column
  updated, the port's tests and the oracle comparison re-run (no source of the 57 hits the arm, so the comparison is
  expected unchanged — to be shown, not assumed), and on W4's side the steps the note lists (regenerated artefacts,
  the ordinary source proof over the corrected result, the simulation and trust checks, the unchanged-upstream census
  reported separately). A general pointer/integer cast change is not part of it.

The tray row is added with this dispatch (`docs/dev/UPSTREAM-TRAY.md`); the user relays the report upstream.

## Is the repair localised? (`[AGENT 2026-10-27]`, the user's question)

**As proposed — no.** Upstream's `op_type` for a pointer carries the pointee layout (`OpPtr (layout_of c_ty)`,
`ail_to_coq.ml:283`), the end-of-expression conversion compares goal and result op-types structurally (`:724–729`),
and the printer prints every `OpPtr _` as `PtrOp` (`coq_pp.ml:106`). The initialiser arm already passes the full
op-type as the goal (`:1421`), and that is where upstream's 73 pointer-to-pointer casts in 30 of the 57 sources come
from (`T *p = xmalloc(…)`: `UnOp (CastOp $ PtrOp) (PtrOp) (Call xmalloc …)`). A full `OpPtr` goal at the return arm
would do the same at returns: `return NULL;` — `((void*)0)`, typed `void*`, so `OpPtr LVoid` against the function's
`OpPtr (layout T)` — would be wrapped in a pointer cast in every `T*`-returning function (35 NULL returns in 20
sources today), and so would every `return q` whose pointee layout differs from the return type's. Up to twenty
sources' generated code would move: the oracle comparison breaks for them, their printed modules and typing
derivations change (the cast is typeable — `type_cast_null`, `own.v:581` — but every affected trace, derivation
and claim moves), and the differentials' baselines with them.

**Restricted to the integer case — yes.** The C conversion upstream omits is only observable when the returned
expression is integer-typed, which in valid C at a pointer return is a null pointer constant (`0`, `#define NULL 0`).
With the pointer goal supplied only when the expression's op-type is `OpInt _`, the translator emits
`UnOp (CastOp PtrOp) (IntOp it) (Val 0)`: Caesium's `CastOpIP` (`lang.v:365–376`, "address 0 is never alive") makes it
`NULL_loc`, RefinedC's own typing rule `type_cast_zero_ptr` (`own.v:567–575`; ported at
`RefinedC/Typing/NullPointer.lean:208`) types it as `null`, and Core's conversion of the constant gives the null pointer
the link expects — no new semantics, no new typing rule, on either side. No source of the 57 has an integer-typed
return at a pointer function (the 19 literal-zero returns are all in `int` functions), so the oracle comparison,
the printed modules, the derivations, the consumer, the censuses and the differentials are untouched; the libxml2 Coq
line uses upstream's frontend and is untouched by construction. The one piece of reasoning it reaches is W4's:
a simulation rule for that cast step on the constant, which is the point of the fix.

**The same gap at three sibling sites.** The assignment arm (`:1126–1131`), the compound-assignment arm
(`:1168–1173`) and both call-argument arms (`:757–758`, `:881–882`) restrict the goal to `OpInt`/`OpBool` the same
way, so `p = 0;` with `p` a pointer and `f(0)` with a pointer parameter lower a four-byte integer into a pointer slot
(Caesium then stops at the assignment's or the call's size check). Not witnessed in the corpus; the same restricted
repair applies to each; each is its own fix-by-fix ratification, or the user rules once for the class "a null
pointer constant spelled as an integer is converted to the pointer type as C requires, at return, assignment and
argument" and the policy names the four arms. Recommended: the return arm now, restricted; the siblings on the
same policy when the user prefers, else when witnessed.

## Ratified (`[USER 2026-10-27]`): the complete fix, restricted form — policy D2; the tray keeps filing drafts

The user ratified option 2: the port converts a null pointer constant spelled as an integer to the pointer type at
every slot where upstream omits it — the return arm, the assignment arm and both call-argument arms — restricted to
an integer-typed expression in a pointer slot, as one policy (D2 in `frontend/NORMALISATION.md`) with a witness
per arm; the finding is an unambiguous bug, recorded in the tray for the user to report upstream (not reported as of 2026-12-09). `[USER 2026-10-27]` The tray also keeps
the filing itself: one numbered draft per finding under `docs/dev/upstream-tray/` (as lem-lean's `doc/upstream-tray`),
the table in `docs/dev/UPSTREAM-TRAY.md` its index; the user files them. The first draft is this bug's.

### W2's unit (the brief)

Branch `w2-lean-nullconst` from `main` (67eb3259); a worktree of its own with the four links. One commit:

1. **D2 in `NORMALISATION.md`**, after D1: "a null pointer constant spelled as an integer in a pointer slot". The
   upstream supplies the returned, assigned or passed expression's goal type only for `OpInt`/`OpBool`
   (`ail_to_coq.ml:1088–1091` return, `:1126–1131` assignment, `:757–758` and `:881–882` the call arguments), so the
   conversion C11 6.8.6.4, 6.5.16.1 and 6.5.2.2¶7 mandate is not inserted and `return 0;`, `p = 0;`, `f(0)` with a
   pointer slot lower a four-byte integer where a pointer is expected (the initialiser arm, `:1421`, and the
   conditional arm, `:575–576`, convert already). The port supplies the slot's `OpPtr` goal at those four arms when
   the expression's op-type is `OpInt _`, so the end-of-expression conversion (`:724–729`, the port's
   `translateExpr` at its `match goalTy, resTy`) emits `UnOp (CastOp PtrOp) (IntOp it) e` — upstream's own spelling
   of an explicit `(T*)0` (18 such casts in the corpus) — which Caesium's `CastOpIP` (`lang.v:365–376`) evaluates to
   `NULL_loc` and `type_cast_zero_ptr` (`own.v:567–575`; ported, `RefinedC/Typing/NullPointer.lean:208`) types as
   `null`. Not in D2: pointer-to-pointer conversions at these arms (the identity in Caesium, `CastOpPP`; left as
   upstream), the compound-assignment arm (pointer arithmetic, no null constant), the initialiser and conditional
   arms. The policy names the four arms, the C clauses, upstream's lines, the tray row and the draft.
2. **The witnesses** under `tests/acceptance/`, one per arm: the return — the simulation worker's reproducer
   (`scripts/probes/shared-null-zero-return.c` on `w4-shared-heap-simulation` 61a2f223, copied with its provenance
   in the header), the assignment (`p = 0;`), a direct call `f(0)` with a pointer parameter, a call through a
   function pointer with `0`. D1's verdict `accept-policy` is defined as "the port writes, RefinedC's frontend dies";
   here upstream writes **different** code, so the EXPECTED verdict must name upstream's differing lines (the
   port's output against upstream's, line by line) rather than exempt the comparison — a broadened
   `accept-policy` with the difference pinned, or a new verdict, W2's call, fail-closed on anything else.
3. **The checks**: the 57-source comparison unchanged (shown, the run named); the Lean back-end printing the cast
   as it prints the corpus's explicit ones; the port's tests; the differential of record — any test-corpus program
   with the shape now evaluates as C does, so every record that moves is named with its before/after; the printed
   corpus (`RefinedCExamples/`) unchanged by construction (no source hits the arms) — the drift check shown.
4. **The tray row** (amended now to the class; W2 updates its "Here" column at the landing to "fixed under D2").

Report: the tip and tree, the four witnesses both sides, the comparison, the differential, the drift. The landing
is candidate 13's or 14's; the simulation worker consumes it after the landing (relayed by the user).
