import RefinedC.Compat
import RefinedC.LeanSupport.List
import RefinedC.LeanSupport.GroundBounds
import RefinedC.LeanSupport.PointerComparison
import RefinedC.LeanSupport.BytewiseAlive
import RefinedC.LeanSupport.BoolArith
import RefinedC.LeanSupport.ArithShift

/-!
# RefinedC for Lean

An independent Lean port of RefinedC (https://gitlab.mpi-sws.org/iris/refinedc), not written, reviewed or endorsed by
the RefinedC authors. `import RefinedC` is the port of upstream RefinedC (`RefinedC.Compat`, whose module documentation describes the
layers, the scoped syntax and the registrations) together with the extensions of `RefinedC.LeanSupport`, which have
no upstream counterpart: the `List.reverse_cons` rewrite, the ground-bound preparation of `lia`, the liveness
instance for owned bytes, and the typing rules for comparing array pointers, for unary `-` and `~` on a boolean
and for the right shift of a negative operand. It is what a generated specification module imports first in the default mode and what a hand-written
Lean file imports; a project with `compat = true` imports `RefinedC.Compat` instead. The multiset library
(`RefinedC.Lithium.Multiset`) is not imported by either root, because it brings in Mathlib: a source that needs it
names it, in both modes.
-/
