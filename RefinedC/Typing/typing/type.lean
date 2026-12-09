/- The forwarding module for upstream's `theories/typing/type.v`: its split topic modules in the order of the first upstream
line each cites. No
declaration: the root imports upstream's files in `typing.v`'s order through these, so the module order the engine's tie
key observes is upstream's file order; the within-file interleaving of a split file is a recorded residue. -/
import RefinedC.Iris.Type
import RefinedC.Iris.TypeShare
import RefinedC.Typing.TypeBase
import RefinedC.Typing.TypeOwnership
import RefinedC.Typing.Memcast
import RefinedC.Typing.TypeClasses
import RefinedC.Typing.TypeRelations
import RefinedC.Typing.TypeTactics
