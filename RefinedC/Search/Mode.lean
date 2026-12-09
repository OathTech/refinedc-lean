import RefinedC.Search.Trace

/-!
# Hint modes

Per database, as `class_tactics.ml` keeps them (307–318: a database whose modes the goal fails is dropped, a goal every
consulted database drops is stuck; 1092–1093 and 429: the local database's modes are the union of the consulted
databases'): the vector of a class in `typeclass_instances` is the port's `li_hint_mode` entry; every other
database has none — the attribute has no database column, and the pin declares no `Hint Mode` outside
`typeclass_instances`. The check on the arguments of the instantiated goal's product-stripped conclusion is the
port's `liHintModesAllow` over the class's vectors (cumulative; `LiHintMode.allows`: `+` no
metavariable in the argument, `!` the argument's head not a metavariable, `-` anything; the arity must match).
-/

namespace RefinedC.Search
open Lean Meta RefinedC.Lithium

/-- The class `k`'s mode vectors in `db`: `typeclass_instances`' are the port's table, cumulative as Coq's
`Hint Mode` (a second command adds a vector); every other database has none. -/
def modeVectors (db k : Name) : MetaM (Array (Array LiHintMode)) := do
  if db == `typeclass_instances then return ((liHintModeExt.getState (← getEnv)).find? k).getD #[]
  return #[]

/-- Whether a database holding the vectors `vecs` for the goal's class admits `concl` — the port's check
(`liHintModesAllow`: no vector, or some vector allowing every argument by `LiHintMode.allows`; Coq's `ModeMatch`,
otherwise `ModeMismatch` and the database is dropped). -/
def admits (vecs : Array (Array LiHintMode)) (concl : Expr) : MetaM Bool :=
  liHintModesAllow vecs concl.getAppArgs

end RefinedC.Search
