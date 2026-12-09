/- The forwarding module for upstream's `theories/typing/array.v`: its split topic modules in the order of the first upstream
line each cites. No
declaration: the root imports upstream's files in `typing.v`'s order through these, so the module order the engine's tie
key observes is upstream's file order; the within-file interleaving of a split file is a recorded residue. -/
import RefinedC.Typing.Array
import RefinedC.Typing.ArrayExtras
import RefinedC.Typing.ArrayManagement
import RefinedC.Typing.ArrayStorage
import RefinedC.Typing.ArrayOperations
import RefinedC.Typing.ArrayAccess
import RefinedC.Typing.ArraySlices
