import RefinedC.Lithium
import RefinedCTest.Lithium.proof_state_tests

/-!
# The counterparts' boundary (`tactics.lean`): the extension points' class-2 defaults under every exported combinator

Tests, never proofs: a failing `example` fails the build. This module imports the port alone, so nothing is
registered and every ref holds its default: a call through each exported combinator raises unsupported capability
(class 2) naming the primitive, and no alternative is taken — not `first`'s next arm, not `tryif`'s else branch, not
`try`'s no-op. The calls below pass inert arguments (a ref's default raises before reading them); `refCalls` is
the table of those calls.
-/

namespace RefinedC.Lithium.Tests
open Lean Elab Meta Tactic RefinedC.Lithium

/-- Every extension point, by the primitive's name as its default names it, called on inert arguments. -/
def refCalls : Array (String × TacticM Unit) :=
  let e := mkConst ``True
  let x : FVarId := ⟨`x⟩
  #[("simpl", do discard <| (← li_simpl_ref.get) e),
    ("cbv", do discard <| (← li_cbv_ref.get) (fun _ => false) e),
    ("unfold", do discard <| (← li_unfold_ref.get) #[] e),
    ("reduce_closed", do discard <| (← li_reduce_closed_ref.get) e),
    ("is_closed_term", do discard <| (← li_is_closed_term_ref.get) e),
    ("map_literal", do discard <| (← li_map_literal_ref.get) e),
    ("fast_done", do (← li_fast_done_ref.get)),
    ("done", do (← li_done_ref.get)),
    ("trivial", do (← li_trivial_ref.get)),
    ("reflexivity", do (← li_reflexivity_ref.get)),
    ("symmetry", do (← li_symmetry_ref.get)),
    ("assumption", do (← li_assumption_ref.get) true),
    ("discriminate", do (← li_discriminate_ref.get)),
    ("contradiction", do (← li_contradiction_ref.get)),
    ("split", do (← li_split_ref.get)),
    ("constructor", do (← li_constructor_ref.get) none none),
    ("eexists", do (← li_eexists_ref.get)),
    ("intro", do discard <| (← li_intro_ref.get) none true),
    ("intros", do discard <| (← li_intros_ref.get)),
    ("case", do discard <| (← li_case_goal_ref.get)),
    ("case_eq", do discard <| (← li_case_eq_ref.get) e),
    ("destruct", do discard <| (← li_destruct_ref.get) x .pair),
    ("destruct_eqn", do discard <| (← li_destruct_eqn_ref.get) e),
    ("destruct_decide", do discard <| (← li_destruct_decide_ref.get) e),
    ("injection", do discard <| (← li_injection_ref.get) x),
    ("subst", do (← li_subst_ref.get)),
    ("specialize", do discard <| (← li_specialize_ref.get) x e),
    ("clear", do (← li_clear_all_ref.get)),
    ("clear H", do (← li_clear_ref.get) x),
    ("rewrite", do (← li_rewrite_ref.get) (.leibnizInAll e)),
    ("autorewrite", do (← li_autorewrite_ref.get) `lithium_rewrite),
    ("lia", do (← li_lia_ref.get)),
    ("f_equal", do (← li_f_equal_ref.get)),
    ("eauto", do (← li_eauto_ref.get)),
    ("naive_solver", do (← li_naive_solver_ref.get) (pure ())),
    ("set_unfold", do (← li_set_unfold_ref.get)),
    ("case_split_find", do discard <| (← li_case_split_find_ref.get) .boolDecide),
    ("change_pattern", do discard <| (← li_change_pattern_ref.get) e (pure (e, e)))]

/-- The default's shape: class 2, the message naming the primitive and saying no counterpart is registered. -/
def isDefault (name : String) (e : Exception) : Bool :=
  liIsUnsupported e && liUncatchable e && !liIsNoMatch e &&
    (liMessageText e.toMessageData).startsWith s!"unsupported capability: {name} (" &&
    (liMessageText e.toMessageData).endsWith "no tactic registered"

/-- With nothing registered, each ref's call raises class 2 under every exported combinator and through the
wrapper, and the alternative is never taken. -/
example : True := by
  run_tac do
    -- the 35 original refs, `naive_solver`'s, `f_equal`'s (`loc_eq.v`'s port)
    -- and `clear H`'s
    unless refCalls.size == 38 do throwError "the table lists {refCalls.size} refs, not the 35 of 1.3, `naive_solver`'s, S20's and `clear H`'s"
    for (name, t) in refCalls do
      let p := isDefault name
      raises s!"{name}: the bare call" p t
      raises s!"{name} under liTacticCall" p (liTacticCall (.mkSimple name) t)
      raises s!"{name} under try" p (liTry t)
      raises s!"{name} under first" p (liFirst #[t, pure ()])
      raises s!"{name} under match" p (liMatch #[t, pure ()])
      raises s!"{name} under tryif" p (liTryIf t (throwError "the then branch") (throwError "the else branch"))
      raises s!"{name} under solve" p (liSolve t)
      raises s!"{name} under repeat" p (liRepeat t)
      raises s!"{name} under ||" p (liOrElse t (pure ()))
      raises s!"{name} under progress" p (liProgress t)
      raises s!"{name} under ;" p (liAllGoals t)
      raises s!"{name} under unshelve" p (liUnshelve t)
  trivial

/-- The two declared-but-unrealised points (`eauto`, `set_unfold`) are defaults like the others: nothing
distinguishes them before a registration, and no registration is planned. -/
example : True := by
  run_tac do
    raises "eauto" (isDefault "eauto") (do (← li_eauto_ref.get))
    raises "set_unfold" (isDefault "set_unfold") (do (← li_set_unfold_ref.get))
  trivial

/-! ## The abort translation: the host's tactic
abort — a term with a placeholder the elaborator cannot synthesize, its error logged — is message-less and
uncatchable; through `liAbortToImplError` it is class 3 with the site named and the logged message carried. -/
example : True := by
  run_tac do
    let aborting : TacticM Unit := evalTactic (← `(tactic| exact (id _)))
    raises "the abort, translated" (fun e => liIsImplError e &&
        (liMessageText e.toMessageData).startsWith "implementation error: the host aborted the tactic at a probe")
      (liAbortToImplError "a probe" aborting)
    -- the raw abort is an internal exception (uncatchable, no message)
    raises "the abort, raw" (fun e => match e with | .internal id _ => id == Elab.abortTacticExceptionId | _ => false) aborting
    -- every other exception passes through untouched
    raises "no match passes" liIsNoMatch (liAbortToImplError "a probe" (liNoMatch m!"no"))
    raises "class 2 passes" liIsUnsupported (liAbortToImplError "a probe" (liUnsupported "parked"))
  trivial

/-! The discharger probe of `normalize_autorewrite` (it reaches `li_autorewrite_ref`) is tested in `RefinedCTest/Tactics/Rewriting.lean`. -/

end RefinedC.Lithium.Tests
