# RefinedC: signed remainder is defined when its quotient is not representable

A draft report, not submitted. Checked against RefinedC `2e89846b`. Upstream's source already marks the
case: the comment at `theories/caesium/lang.v:313–316` is a TODO for it, with thanks to William Mansky.
This port's Caesium requires the representable quotient (its departure A1).

## Reproducer and observed difference

The pinned Cerberus test `tests/suite/undefined/08-overflow_mod.undef.c` computes
`INT_MIN % -1`. With cerberus-lean `704c4e697`, the driver reports
`UB045c_quotient_not_representable`. Under upstream's rule Caesium returns zero;
under this port's rule the step is stuck at `BinOpS`.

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

The Lean port re-proves the lifting, typing and adequacy chain over the
stronger rule.

The correction adds source-proof work: `fsm_slot_for_key` needs a quotient
upper-bound lemma under the current port's automation, the GCD proofs need a
similar lemma, and the general unsigned wrapping rule explicitly discharges the
redundant quotient bound. These costs are not presented as an upstream
proof-automation result.

## Where to see it

- Upstream: `theories/caesium/lang.v:313–317` (`ArithOpII`, `ModOp`) and
  `theories/caesium/lifting.v:566` (`int_arithop_sidecond`) at `2e89846b`.
- This port: the rule in `RefinedC/Caesium/lang.lean` (`eval_bin_op`, `ModOp`),
  the test that pins it, `RefinedCTest/Caesium/BinOpDepartures.lean`, and the
  record of the departure in
  [the Caesium ledger](../../../RefinedC/Caesium/CORRESPONDENCE.md#alignment-policy-a1-signed-remainder).
- Cerberus: `tests/suite/undefined/08-overflow_mod.undef.c`.
