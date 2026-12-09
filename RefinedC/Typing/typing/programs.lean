/- The forwarding module for upstream's `theories/typing/programs.v`: its split topic modules in the order of the first upstream
line each cites. No
declaration: the root imports upstream's files in `typing.v`'s order through these, so the module order the engine's tie
key observes is upstream's file order; the within-file interleaving of a split file is a recorded residue. -/
import RefinedC.Typing.ProgramJudgements
import RefinedC.Iris.Typing
import RefinedC.Typing.Places
import RefinedC.Typing.ProgramSubsumption
import RefinedC.Typing.ProgramModal
import RefinedC.Typing.ProgramContext
import RefinedC.Typing.ProgramSimplify
import RefinedC.Typing.ProgramControl
import RefinedC.Typing.ProgramRules
import RefinedC.Iris.IntTyping
import RefinedC.Typing.ControlTyping
import RefinedC.Typing.CallSyntax
import RefinedC.Typing.HeapTyping
import RefinedC.Typing.DirectAccess
