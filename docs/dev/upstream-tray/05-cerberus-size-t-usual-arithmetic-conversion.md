# Cerberus: the Core translation's usual arithmetic conversions narrow `size_t` against `int`

Filing draft, not submitted, and no longer needed: upstream Cerberus removed the duplicated conversion in
`e29a8ec9f` (2026-11-16, "(frontend) fix integer promotions and usual arithmetic conversions for aliased types");
checked on 2026-12-09. The text below is kept as the record of the finding. Checked against cerberus-lean `704c4e697` (the pin of
`scripts/semantics-pin.env`), whose Lem model under `frontend/model/` is shared with
upstream Cerberus (`rems-project/cerberus`); not re-checked against upstream's current
master from here. Found on 2026-11-04 at the libxml2 `xmlBufShrink` refinement and
confirmed by reading the pinned model; recorded in this repository as a declared
difference, with no change to Caesium.

## Reproducer and observed difference

```c
#include <stddef.h>
int main(void) { size_t x = (size_t)1 << 32; return x == 0; }
```

`cerberus-lean --batch` at the pin reports `Defined {value: "Specified(1)"}`: the
comparison is true. Under C17 §6.3.1.8¶1 the operands of `==` undergo the usual
arithmetic conversions; `size_t` is an unsigned integer type (§7.19¶2) — `unsigned long`
in Cerberus's implementation (`lean_frontend/CerberusImpl.lean:184`, the width-alias
table the OCaml `ocaml_implementation.ml` normalisation also has) — whose rank is not
below `int`'s, so the third bullet converts the `int` operand to `size_t` and the
comparison is at 64 bits: `2^32 == 0` is 0. The Ail type checker's own common type for
the pair is `size_t` (below), and RefinedC's frontend, which takes that type, compares at
`size_t`; the Caesium stepper here returns 0.

The swapped, negated form `return 0 != x;` reports `Specified(0)` (the comparison false;
the stepper 1). Every binary operator that goes through the conversion is affected at the
same `x`: `x > 0`, `x * 1 == x` and `x + 0 == x` are all 0 under the driver (probed
through the same driver on 2026-11-04; not in the corpus).

## Where the two sides disagree

Two functions in the pinned model implement §6.3.1.8 for integer operands, and they
disagree on Cerberus's distinct `Size_t` and `Intptr_t` constructors (kept apart from
`Unsigned Long` and the like: "we don't treat size_t as an aliased type",
`frontend/model/ail/ailTypesAux.lem:595–597`):

- **The Ail type checker's**, `AilTypesAux.usual_arithmetic_integer`
  (`ailTypesAux.lem:726–731`, selecting `usual_arithmetic_integer_default` `:675–724`
  outside CHERI and `usual_arithmetic_integer_CHERI` `:625–673` under it): explicit
  NON-STD cases ahead of the bullets — `(Size_t, _)` and `(_, Size_t)` give `Size_t`
  (`:681–684`), the `Intptr_t` pairs likewise (`:685–696`) — then the bullets by rank and
  range (`:698–724`). It is the function the gen-type interpretation applies to `Usual`
  (`frontend/model/ail/genTypesAux.lem:292–295`), the memory model's
  `try_usual_arithmetic` (`frontend/model/mem_common.lem:641–644`), and RefinedC's
  frontend for a comparison's operand type (RefinedC `frontend/ail_to_coq.ml:515–525`,
  through `GenTypesAux.usual_arithmetic` and `gen_type_to_c_type`).
- **The Core translation's**, `usual_arithmetic_conversion_aux`
  (`frontend/model/translation.lem:1415–1481`; the generated drivers
  `lean_frontend/generated/Translation.lean:2034–2103` and
  `ocaml_frontend/generated/translation.ml:1432–1497`): the bullets only, on the
  promoted types (`:1432–1433`; the promotion of `Size_t` is `Size_t`,
  `ailTypesAux.lem:595–597`, `:616–621`): the same type (`:1435–1436`); both signed or
  both unsigned, by rank (`:1440–1445`); the unsigned operand of rank not below the
  other's (`:1449–1452`); the signed operand representing all values of the unsigned one,
  else its corresponding unsigned type, decided at run time by Core's
  `all_values_representable_in` (`:1456–1475`; `runtime/libcore/std.core:13–14`). No
  `Size_t` or `Intptr_t` case. For `size_t` against `int`: `is_unsigned_integer_type
  size_t` holds (`CerberusImpl.is_signed_ity .Size_t = false`, `CerberusImpl.lean:118`;
  `ailTypesAux.lem:28–33`, `:1162–1168`), but `ge_integer_rank Size_t (Signed Int_)` is
  false — `lt_integer_rank`'s ISO table (`ailTypesAux.lem:462–543`) has no arm for the
  bare constructor and falls through to `| _ -> (* TODO: this is probably wrong for
  macro types *) false` (`:528–530`), and `eq_integer_rank` (`:435–459`) does not equate
  them — so the third bullet does not fire, the fourth needs a signed first operand, and
  the pair reaches the last `else` (`:1467–1475`):
  `if all_values_representable_in(size_t, int) then conv_int(int, e) else conv_int(unsigned int, e)`
  for each operand. `all_values_representable_in(size_t, int)` is false (`std.core:13–14`:
  `size_t`'s maximum exceeds `int`'s), so both operands are `conv_int(unsigned int, ·)`
  (`std.core:25–55`: a wrap, `:47–49`) and `2^32` becomes 0. With the `int` first
  (`0 != x`) the fourth bullet (`:1456–1466`) emits the same conditional and narrows
  the same way.

The equality translation applies the conversion to the operands' Ail types
(`translate_equality_operator`, `translation.lem:513–580`, at `:571–573`); the type
checker annotates `==` with `int` and leaves the operands' types to the translation
(`frontend/model/ail/genTyping.lem:1489–1502`), so nothing in the pipeline reconciles the
two functions. The multiplicative (`:283–285`), division and remainder (`:360–361`),
additive (`:2036–2038`, the `_TMP_new` instance), relational (`:468–470`) and bitwise
(`:636–638`) translations use the same conversion.

## Proposed correction

Give `usual_arithmetic_conversion_aux` the type checker's answer. The smallest change
mirrors `usual_arithmetic_integer_default`'s cases ahead of the bullets (and the CHERI
variant's under `Global.is_CHERI ()`): when either promoted type is `Size_t`, or one is an
`Intptr_t`, convert both operands with `mk_conv_int` to the type
`AilTypesAux.usual_arithmetic_integer (Implementation.integerImpl ()) ity1' ity2'` gives,
and take the bullets otherwise. A fuller change replaces the bullets with that call: the
only dynamic test, `all_values_representable_in`, decides the fourth bullet from the
implementation's ranges, which `le_integer_range impl` (`ailTypesAux.lem:292–293`)
decides statically with the same implementation — but `le_integer_range` fails closed on
`Size_t` (`:328–329`), so the cases must precede it either way. Untested from here (the
pinned workspace is read-only in this repository); the regression is the two programs
above, expected to return 0 and 1 respectively.

## Impact in this repository

Caesium (RefinedC's semantics in Lean) and the port of RefinedC's frontend
compare at `size_t`, as RefinedC does (the port's `frontend/RefinedCFrontend/AilToCoq.lean:738–748`
and `:156–158`; the printed guard `={IntOp size_t, IntOp size_t, i32}`); the pinned
driver compares at 32 bits. The difference is declared
(`docs/2026-11-01_charter-alignment-campaign.md` §2.3, B9), not aligned: aligning
Caesium to the narrowing would make its comparison rule unsound against RefinedC's typing
of `size_t`. The libxml2 `xmlBufShrink` refinement is blocked by it — its guard
`len == 0` is true at `len = 2^32` in the driver's Core and false in Caesium
(`scripts/probes/PointerApiBufferPromotionObstruction.lean` on the
`w4-pointer-api-phase2` branch: `range_false`, `promoted_zero`, `actual_comparison_true`
against `source_comparison_false` and `actual_source_guard`) — until a re-pin carries the
fix, the user's decision.

## Reproduction in this repository

Use a provisioned checkout and its documented environment, in Bash:

```sh
source scripts/env.sh
(cd RefinedCFrontend && cap lake build)
(cd CaesiumHarness && cap lake build)
python3 -I scripts/upstream/differential.py list export classify port driver stepper compare --corpus witness \
  --filter w24_size_t_int_equality --filter w25_size_t_int_inequality --out .tmp/size-t --jobs 2 --fresh
```

The records under `.tmp/size-t/records/witness/<witness>/`: `driver.json` carries the
driver's `--batch` capture (`Specified(1)` for w24, `Specified(0)` for w25),
`stepper.json` the harness's row (`RETURN 0 (u32)`, `RETURN 1 (u32)`), `compare.json`
the class `DISAGREE/value` with the detail `driver 1, stepper RETURN 0 (u32)` (w24) and
`driver 0, stepper RETURN 1 (u32)` (w25). `scripts/upstream/check-differential.sh`'s phase (2)
runs the witness corpus fresh against `frontend/tests/differential/EXPECTED`, where
both rows are filed `DISAGREE/value`; the `report` phase there is for the whole corpus.
