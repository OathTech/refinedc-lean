# RefinedCTest.Regressions

Regression proofs for the automation. `../Regressions.lean` imports them all:

- `AutomationTests.lean`, `ExternTests.lean`, `FindDirectTests.lean`,
  `PlaceContextTests.lean`, `UpstreamOrderTests.lean`:
  tests of the proof search, storage lookup, place contexts and registration
  order, over the fixture in `AutomationFixture.lean`.
- `CompatExtensionsOff.lean` and `DefaultExtensionsOn.lean`: the extensions
  of `RefinedC.LeanSupport` (the list rewrite, the ground-bound preparation,
  the unary rules for booleans, the shift rule) are off under
  `import RefinedC.Compat` and on under `import RefinedC`.
- `LeanSupportTests.lean`: the rewrite of `RefinedC.LeanSupport.List` works
  when the module is imported over `RefinedC.Compat`, as a compat source
  names it.
- `BoolArithTests.lean`: the rules of `RefinedC.LeanSupport.BoolArith` for
  unary `-` and `~` on a boolean, and that the search finds them for those
  two operators only.

The modules import the library and the example modules they are about. They do
not import `RefinedC.Adequacy` or the frontend.

`lake test` at the repository root builds these with the rest of
`RefinedCTest`. The test library is a default target of the package, so
`lake check` replays them through the kernel with the library and the
examples.
