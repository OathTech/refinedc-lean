import RefinedC.Typing.Automation

/-!
# The script of a generated proof, as one tactic with a list of hints

Upstream's `refinedc` prints the same script into every `generated_proof_<f>.v` (`frontend/coq_pp.ml`, `pp_proof`): after
`start_function` and `split_blocks`, one bullet per block, the side-condition stage, the function's `rc::tactics`
items, and the two closing stages. Here that script is the tactic `generated_proof_script`, and a generated module
gives it what is the function's own: its name, its blocks' labels, and its hints.

The hints are the function's `rc::tactics` and `rc::lemmas` items, in the source's order. They are handed to the tactic
as a list, as lemmas are handed to `simp`, and the tactic runs each on the goals that are left when its turn comes. A
hint that leaves their statements as they were in a proof that goes through is reported (`linter.refinedc.unusedHint`), as `simp`
reports an unused argument (`linter.unusedSimpArgs`).
-/

namespace RefinedC.Typing
open Lean Elab Tactic Meta RefinedC.Lithium

/-- Warn about a hint of `generated_proof_script` that left the statements of the remaining goals as they were: an `rc::tactics` or `rc::lemmas` item the
proof does not need. The warning is on the hint in the generated module; the remedy is to remove the item from the
function's annotations in the C source. No warning is given when the proof fails. -/
register_option linter.refinedc.unusedHint : Bool := {
  defValue := true
  descr := "warn when a hint of `generated_proof_script` (an `rc::tactics` or `rc::lemmas` item) changes no goal"
}

/-- A hint of `generated_proof_script`. -/
declare_syntax_cat generated_hint
/-- An `rc::lemmas("l")` item: upstream's sugar for `rc::tactics("all: try by apply: l; solve_goal.")`. -/
syntax (name := generatedHintLemma) ident : generated_hint
/-- An `rc::tactics` item that names its goals itself (upstream's `all: …`): the tactic, on the goals that are left. -/
syntax (name := generatedHintGoals) "(" tacticSeq ")" : generated_hint
/-- Any other `rc::tactics` item (upstream prints it as a bullet): the tactic on the next goal, which it must close. -/
syntax (name := generatedHintNext) "· " "(" tacticSeq ")" : generated_hint

/-- An `rc::lemmas("l")` item (`frontend/rc_annot.ml`: `all: try by apply: l; solve_goal.`) in the port's
combinators: on every goal, `l` applied and its premises solved, or the goal left as it was. -/
scoped syntax (name := generatedLemmasItem) "generated_lemmas_item " ident : tactic

macro_rules
  | `(tactic| generated_lemmas_item $l:ident) => `(tactic| liAllGoals (liTry (liApply $l; solve_goal; liAllGoals done)))

/-- The script of a generated proof after `start_function` and `split_blocks`:
`generated_proof_script "f" ["#0", …] [hint, …]` with the function's name, its blocks' labels (the entry block
`"#0"`, then each loop's) and, when the function has `rc::tactics` or `rc::lemmas` items, the list of them. It is
upstream's

```
- repeat liRStep; liShow. all: print_typesystem_goal "f" "#0".        (one bullet per block)
Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
<the rc::tactics items>
all: print_sidecondition_goal "f".
Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "f".
```

in the port's combinators (`liRepeat`, `liTry`, `liAllGoals`; Coq's `;` is `<;>`).

- Each block: the automation (`liRepeat liRStep`). A goal it leaves is the failure "Type system got stuck in function
  f in block b", reported at the block's label.
- The side conditions the rules shelved: brought back (`Unshelve`, `unshelve_sidecond`), cleaned
  (`prepare_sideconditions`, `normalize_and_simpl_goal`) and given to the solver (`solve_goal`). `sidecond_hook`
  is called on each before that and `unsolved_sidecond_hook` on each the solver leaves: upstream's two extension
  points, which do nothing unless a development redefines them (upstream by `Ltac … ::=`, here by a `macro_rules`
  or `elab_rules` for the tactic in a side file).
- The hints, in order, on what the solver left.
- A side condition still open is the failure "Cannot solve side condition in function f".
- What else is shelved (an evar no rule instantiated): closed by `done` or as an inhabited type, or the failure
  "Shelved goal remaining in f". -/
scoped syntax (name := generatedProofScript)
  "generated_proof_script " str " [" str,* "]" (" [" generated_hint,*,? "]")? : tactic

/-- What a hint is compared on: the statements of the goals that are left, in order — each goal's conclusion and
hypotheses with their metavariables instantiated (`liGoalStatement`, as `liProgress` compares them) — and not the
goals' identities, so that a hint which only re-creates a goal with the same statement counts as having done nothing.
A hint has an effect when this list differs after it: a goal closed, added, restated or moved. A hint that changes
nothing here but assigns a metavariable occurring in no goal that is left would be reported; none is known. -/
private def goalsLeft : TacticM (List (Expr × Array (Name × Expr × Option Expr))) := do
  (← getUnsolvedGoals).mapM fun g => liGoalStatement g

/-- One hint; `true` when the statements of the goals that are left differ after it (`goalsLeft`). -/
private def runHint (hint : TSyntax `generated_hint) : TacticM Bool := withRef hint do
  let before ← goalsLeft
  match hint with
  | `(generated_hint| $l:ident) => evalTactic (← `(tactic| generated_lemmas_item $l))
  | `(generated_hint| ($item:tacticSeq)) => evalTactic item
  | `(generated_hint| · ($item:tacticSeq)) => evalTactic (← `(tactic| · $item))
  | _ => throwUnsupportedSyntax
  return (← goalsLeft) != before

/-- `generated_proof_script`. The arguments are read by position, so that a call whose hints did not parse to the end
(a hint with no Lean syntax: the parser leaves the call's node with what it read) still runs: the stages up to the
hints and the hints before the one that did not parse, and then nothing — the goals are left as they are, and Lean
reports them at the parse error, as it does for any tactic block that ends in one. -/
@[tactic generatedProofScript] def evalGeneratedProofScript : Tactic := fun stx => do
  -- "generated_proof_script" f "[" blocks "]" ("[" hints "]")?
  if stx[1].hasMissing || stx[3].hasMissing || stx[4].isMissing then throwUnsupportedSyntax
  let f : TSyntax `str := ⟨stx[1]⟩
  let complete := !stx.hasMissing
  let hints : Array (TSyntax `generated_hint) :=
    (stx[5][1].getSepArgs.takeWhile (!·.hasMissing)).map (⟨·⟩)
  for b in stx[3].getSepArgs do
    let b : TSyntax `str := ⟨b⟩
    withRef b do
      evalTactic (← `(tactic| · (liRepeat liRStep) <;> liShow
                                liAllGoals print_typesystem_goal $f $b))
  evalTactic (← `(tactic| Unshelve))
  -- `sidecond_hook` and `unsolved_sidecond_hook` are called as tactics, by their syntax, so that a redefinition is run
  evalTactic (← `(tactic| liAllGoals unshelve_sidecond <;> sidecond_hook <;> prepare_sideconditions <;>
    normalize_and_simpl_goal <;> (liTry solve_goal) <;> unsolved_sidecond_hook))
  let mut unused : Array (TSyntax `generated_hint) := #[]
  for hint in hints do
    unless ← runHint hint do unused := unused.push hint
  unless complete do return
  evalTactic (← `(tactic| liAllGoals print_sidecondition_goal $f))
  evalTactic (← `(tactic| Unshelve))
  evalTactic (← `(tactic| liAllGoals (liTry done) <;> (liTry liApply default) <;> print_remaining_shelved_goal $f))
  -- the proof went through: a hint that changed nothing was not needed (no warning beside an error, as a block
  -- that stopped leaves the hints fewer goals than they were written for)
  unless (← MonadLog.hasErrors) do
    for hint in unused do
      -- `logLint`'s message (Lean 4.35, `Lean/Linter/Init.lean`) without its closing note ("can be disabled with
      -- `set_option`"), which the author of a C annotation cannot place: the originating syntax and the two tags
      -- are `logLint`'s (the option's name and `linterMessageTag`, so `MessageData.isLinterMessage` holds)
      if Linter.getLinterValue linter.refinedc.unusedHint (← Linter.getLinterOptions) then
        logWarningAt hint <| .ofOriginatingSyntax hint <| .tagged linter.refinedc.unusedHint.name <|
          .tagged Linter.linterMessageTag
          m!"This hint is unused: it changed no goal of {f.getString}'s proof.{indentD hint}\n\
            Remove the item from the function's `rc::tactics` or `rc::lemmas` annotations."

end RefinedC.Typing
