# RefinedC.LeanSupport

The extensions: proof support that has no counterpart in upstream RefinedC.
`import RefinedC` brings in every module here, so they are on in a project's
default mode and in a hand-written Lean file that imports the root.
`import RefinedC.Compat`, which a project with `compat = true` imports, brings
in none. A C source of a compat project asks for a module by name, and its
generated proof modules then import it:

```c
//@rc::import GroundBounds from RefinedC.LeanSupport (for proofs only)
```

- [List.lean](List.lean) registers `List.reverse_cons` in the
  `lithium_rewrite` database, which closes the list reversals of the
  tutorial.
- [GroundBounds.lean](GroundBounds.lean) adds a step before the `lia`
  counterpart: closed integer powers and integer-type bounds (`max_int i32`)
  become numerals. Without it `lia` reads them as opaque terms, and a side
  condition such as `n + 1 ≤ max_int i32` from `n < 2147483647` stays open;
  the failure message says so.
- [PointerComparison.lean](PointerComparison.lean) adds typing rules for
  `==` and `!=` on two `array_ptr` views of a common base.
- [BytewiseAlive.lean](BytewiseAlive.lean) adds the instance
  `alloc_alive_bytewise`: owning a nonempty `bytewise` representation
  witnesses that its allocation is alive, in either ownership mode. A rule
  that asks for `alloc_alive_loc`, such as a pointer difference or the
  comparison above, finds its witness in owned bytes.
- [BoolArith.lean](BoolArith.lean) adds typing rules for unary `-` and `~`
  on an integer typed as a boolean, which is what the frontend's default
  mode produces for `-b` and `~b` on a `_Bool b` (the operand is promoted to
  `int`). The operand is read as the integer `bool_to_Z b`, as upstream reads
  a boolean operand of a binary operator. For a boolean that is not a literal
  the remaining side conditions need a case split, for example
  `[[rc::tactics("liAllGoals (liTry (cases b <;> decide))")]]`.

- [ArithShift.lean](ArithShift.lean) adds the typing rule for `>>` on a
  possibly negative left operand. Caesium gives that shift a result, the
  arithmetic shift, where upstream's Caesium has none; the rule asks only for
  the count bounds, where upstream's also asks for `0 ≤ x`.

A module takes effect in every module that imports it, directly or through
another import: its registrations are made when it is loaded. A proof
elaborated with one loaded is proved with Lean support, not as upstream
proves it. `RefinedCTest.Regressions.CompatExtensionsOff` checks that the
list rewrite, the ground bounds, the boolean rules and the shift rule are off
under `import RefinedC.Compat` and that no module of this directory is
loaded, and `DefaultExtensionsOn` that they are on under `import RefinedC`
and that every module here is loaded.

The multiset library lives with Lithium and is in neither root, because it
brings in Mathlib. A source names it in both modes:
`//@rc::import Multiset from RefinedC.Lithium`.
