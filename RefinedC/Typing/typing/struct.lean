/- The forwarding module for upstream's `theories/typing/struct.v`: its split topic modules in the order of the first upstream
line each cites. No
declaration: the root imports upstream's files in `typing.v`'s order through these, so the module order the engine's tie
key observes is upstream's file order; the within-file interleaving of a split file is a recorded residue. -/
import RefinedC.Typing.Struct
import RefinedC.Typing.StructFocus
import RefinedC.Typing.AggregatePlaces
import RefinedC.Typing.StructInit
import RefinedC.Typing.StructUninit
