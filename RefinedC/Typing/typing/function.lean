/- The forwarding module for upstream's `theories/typing/function.v`: its split topic modules in the order of the first upstream
line each cites. No
declaration: the root imports upstream's files in `typing.v`'s order through these, so the module order the engine's tie
key observes is upstream's file order; the within-file interleaving of a split file is a recorded residue. -/
import RefinedC.Typing.FunctionTyping
import RefinedC.Typing.FunctionCall
import RefinedC.Typing.InstalledFunction
import RefinedC.Typing.FunctionExtras
import RefinedC.Typing.CallWP
