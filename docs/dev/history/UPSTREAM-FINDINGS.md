# Inherited frontend warnings

The clean standalone frontend build at the [extraction baseline](../EXTRACTION.md) completed with 817 Lean warnings in 50
Cerberus modules and four in three LemLib modules. The port's own AilToCaesium
modules emitted zero. The warnings predominantly concern unused variables and
unused termination clauses in generated source. Native generation also emits
Menhir shift/reduce and reduce/reduce conflict warnings from the pinned grammars.
These are findings, not a warning-free build result.

Reproduce with the setup in SETUP.md, then build AilToCaesium from clean
checkout-local build state. Lake records module diagnostics in `.trace` files;
count warning-level entries in each module's `log` array once, rather than
counting repeated cached warnings printed by later builds. Those traces and
setup logs are reconstructible artifacts and are not committed.

The extraction kept the original dependency pins and checks the generated model
against them. Editing the local dependencies to silence warnings would invalidate
that baseline. Fix variable/termination emission in lem-lean or the relevant
handwritten library; analyze parser conflicts in cerberus-lean; then review and
repin the resulting upstream revisions. No blanket warning suppression was added
by extraction. These fixes remain open upstream work.

Dune's previous parent-directory discovery warning is separately fixed by giving
its commands an explicit project root. The sandbox denied that unnecessary parent
read; no expanded home-directory capability is required for the project build.
