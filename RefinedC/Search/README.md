# RefinedC.Search

The proof search that Lithium calls to find a rule for a goal. It implements
the parts of Rocq's `typeclasses eauto` that Lithium uses: hint lookup,
cost-ordered search, backtracking, extern hints and shelving. Importing it
registers implementations of `li_search_first` and `li_search_enum` in
Lithium's [search hooks](../Lithium/hooks.lean). `import RefinedC` imports
it.

A rule is a Lean instance. One marked `[li_instance]` is matched as upstream
matches it and is tried at upstream's cost:

```lean
@[li_instance] instance (priority := 1001 - 0) my_rule : MyClass ... := ...
```

`li_instance` selects the matching policy, not availability or priority. An
ordinary Lean instance without the mark keeps Lean's own indexing,
transparency and relative order. `attribute [local li_instance]` and
`@[scoped li_instance] scoped instance` follow Lean's scoping.

[STATUS.md](STATUS.md) lists the supported hint forms, the failure modes and
the recorded departures from Rocq's search. The design of the engine is
frozen pending its redesign; [AGENTS.md](../../AGENTS.md) says which changes
are allowed.

The tests are in `../../RefinedCTest/Search/`: replays of upstream searches,
registration order, and isolation between ordinary Lean instances and
upstream registrations. `lake test` at the repository root builds them, and
`lake check` replays this layer with the rest of the package.
