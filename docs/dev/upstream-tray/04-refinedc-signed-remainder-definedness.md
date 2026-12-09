# RefinedC: signed remainder is defined when its quotient is not representable

Filing draft, not submitted. Checked against RefinedC `2e89846b`; no newer
upstream revision or fix has been established. Local policy A1 was ratified on
2026-11-01 at `0a290159a`.

## Reproducer and observed difference

The pinned Cerberus test `tests/suite/undefined/08-overflow_mod.undef.c` computes
`INT_MIN % -1`. With cerberus-lean `704c4e697`, the driver reports
`UB045c_quotient_not_representable`. The Caesium stepper at base `ce6ec5389`
returns zero; with policy A1 it is stuck at `BinOpS`.

C17 6.5.5 paragraph 6 makes representability of the quotient a condition for
both division and remainder. The remainder being zero does not make this case
defined. The pinned driver's `frontend/model/translation.lem:355–422`
(`translate_div_mod_operator`) checks the quotient for both operators.

## Affected upstream rules

- `theories/caesium/lang.v:313–317`, `ArithOpII`: the existing TODO explicitly
  identifies the exceptional minimum-value remainder. `ModOp` tests only a
  nonzero divisor, and the final result-range check accepts the zero remainder.
- `theories/caesium/lifting.v:566`, `int_arithop_sidecond`: the remainder branch
  tests nonzero divisor and remainder range, but omits quotient range.
- `theories/typing/int.v:161`, `type_mod_int_int_inst`: inherits that side
  condition through the arithmetic typing rule.

## Proposed correction

Require the quotient `Z.quot n1 n2` to fit the operand integer type in the
remainder operational rule and its lifting side condition, and update the
executable counterpart. The typing registration then inherits the stronger
premise. Division already checks quotient range as its result range.

The Lean implementation re-proves executable soundness and the lifting,
typing and adequacy chain over that rule. In the original repository,
`ScalarRemainderBoundary` also checked the exceptional and ordinary cases,
and `ScalarDivision.Syntax.eval_of_source_safe` connected source safety to
the Core evaluator. Those downstream results have separate
[extraction scope](../EXTRACTION.md).

The correction adds source-proof work: `fsm_slot_for_key` needs a quotient
upper-bound lemma under the current port's automation, the GCD proofs need a
similar lemma, and the general unsigned wrapping rule explicitly discharges the
redundant quotient bound. These costs are not presented as an upstream
proof-automation result.

## Reproduction in this repository

Provision the [optional differential inputs](../../UPSTREAM-REPORTS.md), including
the pinned driver and its tests. From the checkout root in Bash:

```sh
source scripts/env.sh
(cd RefinedCFrontend && cap lake build refinedc-frontend)
(cd CaesiumHarness && cap lake build)
python3 -I scripts/upstream/differential.py list export classify port driver stepper compare --corpus suite \
  --filter 08-overflow_mod.undef.c --out .tmp/a1-remainder --jobs 1 --fresh
```

This runs the existing W3 phases on the pinned overflow-remainder witness with
the actual driver and newly built harness; the generated `compare.json` class is
`AGREE/stuck:ub:UB045c_quotient_not_representable`. The base class was
`DISAGREE/stepper-returns:ub:UB045c_quotient_not_representable`.
The `report` phase is for the full corpus: a one-file subset cannot meet its
filed agreement floor. For the retained rule, proof cost and upstream references see the
[alignment policy](../../../RefinedC/Caesium/CORRESPONDENCE.md#alignment-policy-a1-signed-remainder).
