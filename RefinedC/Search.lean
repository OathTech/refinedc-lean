import RefinedC.Search.Trace
import RefinedC.Search.Hint
import RefinedC.Search.Mode
import RefinedC.Search.Net
import RefinedC.Search.Apply
import RefinedC.Search.Extern
import RefinedC.Search.Search
import RefinedC.Search.Register

/-!
# RefinedC.Search: the proof search behind Lithium

The search that finds a rule for a Lithium goal: the parts of Rocq's `typeclasses eauto` that Lithium uses (hint
lookup in a discrimination net, cost order, backtracking, extern hints, hint modes, shelving). It has no upstream
source file: upstream calls Rocq's own search. Importing `RefinedC.Search.Register` installs it in Lithium's two
search extension points, which `import RefinedC` does.

A rule is a Lean instance. One that also carries `li_instance` is matched as upstream matches it and tried at
upstream's cost; one without it is looked up through Lean's own instance index and transparency instead, and a rule
stated like the library's typing rules does not fire that way (`docs/WRITING-LEAN.md` shows the case and its
message). A typing rule carries both, as the library's do: `attribute [instance 1001 - cost, li_instance]
my_rule_inst`.

Opening the namespace brings in the engine's own definitions, which a proof does not need: nothing here is syntax.
Start at `README.md`, then `Search.lean`; `STATUS.md` lists what is supported and the recorded departures from Rocq.
-/
