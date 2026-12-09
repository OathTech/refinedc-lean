import RefinedC

/-!
# `import RefinedC` installs no syntax

The library's notations and tactic words are `scoped` in the namespace of their layer (`RefinedC.Caesium`,
`RefinedC.Iris`, `RefinedC.Lithium`, `RefinedC.Typing`). A file that imports the library and opens none of them reads
Lean's own syntax: `done` is core's, which closes no goal, and the words of Lithium's syntax are ordinary identifiers.
-/

-- Core's `done` fails while a goal remains.
example : 1 = 1 := by
  fail_if_success done
  rfl

-- `accu`, `inhale` and `exhale` are keywords of Lithium's syntax only where `RefinedC.Lithium` is open.
example (accu inhale exhale : Nat) : accu + inhale + exhale = accu + inhale + exhale := rfl

section
open RefinedC.Lithium

-- Upstream's `done` closes the goal.
example : 1 = 1 := by done

end
