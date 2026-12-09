import RefinedC.Typing.AutomationProofState
import RefinedC.Typing.AutomationSimplification
import RefinedC.Typing.AutomationSolvers
import RefinedC.Typing.FunctionTyping
import RefinedC.Typing.ProgramControl
import RefinedC.Typing.HeapTyping
import RefinedC.Typing.OwnExtras
import RefinedC.Typing.IntExtras
import RefinedC.Typing.StructInit
import RefinedC.Iris.tactics

/-!
# `typing/automation.v`: the automation's Ltac

FOLLOWED: RefinedC 2e89846b, typing/automation.v: the function-start section (lines 299–368 —
`tac_split_big_sepM`, `start_function`, `prepare_parameters`, `liRSplitBlocksIntro`, `split_blocks`) with the lemma
`tac_simpl_subst` (line 113) and `liRIntroduceTypedStmt` (line 191) that `split_blocks` needs; the
`liRStep` section (lines 118–298); the hook overrides, `liShow`'s `liToSyntax` and the `Unshelve` tail. What is not ported fails closed (`liNotPorted`). The Ltac dictionary is `RefinedC/Lithium/proof_state.lean`'s; the ledger section is
`RefinedC/Typing/CORRESPONDENCE.md`'s `automation.v`.
-/
namespace RefinedC.Typing
open Lean Elab Meta Tactic RefinedC.Lithium RefinedC.Caesium RefinedC.Iris _root_.Iris Iris.BI Iris.ProofMode

variable {GF : BundledGFunctors} [TypeG GF]

/-! ## The hook overrides (automation.v:12–108): `liExtensible_to_i2p_hook ::=` (lines 49–86)
and the six others (lines 18, 25, 42, 45, 47, 88), each registered on its ref by `initialize` as upstream's `::=` is; the
`sidecond_hook`/`unsolved_sidecond_hook` definitions (13–14) below -/

/-- automation.v:13: `Ltac sidecond_hook := idtac` — the extension hook called on every side condition (the
generated proofs' `Unshelve` tail). -/
def sidecond_hook : TacticM Unit := pure ()

scoped elab (name := sidecond_hook_tactic) "sidecond_hook" : tactic => withoutRecover sidecond_hook

/-- automation.v:14: `Ltac unsolved_sidecond_hook := idtac` — called on every side condition the default solver leaves. -/
def unsolved_sidecond_hook : TacticM Unit := pure ()

scoped elab (name := unsolved_sidecond_hook_tactic) "unsolved_sidecond_hook" : tactic => withoutRecover unsolved_sidecond_hook

/-! caesium/tactics.v:699–703: `Arguments subst, subst_l, subst_stmt, W.to_expr, W.to_stmt : simpl never` — the five
registered here, where they are visible to the `simpl` counterpart's table: the
substitution computes only where upstream's does, through `simpl_subst`'s reification and the explicit `unfold` of
`W.to_stmt`/`W.to_expr`. -/
simpl_never RefinedC.Caesium.subst
/-! Caesium's `Arguments … : simpl never` directives and the typing's others (without them
the `simpl` counterpart's faithful rule (c), unfolding through transparent heads as Rocq's
`compute_constant_elimination` does, unfolds `val_of_loc` — `val.v:119` — where Coq keeps it, and the derivations'
`find_place_ctx` no longer computes). Caesium: `val.v:36, 119–120, 409–411`; `struct.v:200, 248`; `tactics.v:699–703`
(`W.to_expr`, `W.to_stmt` with the host's mutual block members, `subst_l`, `subst_stmt`; `subst` above); `heap.v:494`;
`layout.v:88` (`ly_size` is `TypeBase.lean`'s); `loc.v:71, 77`; `lang.v:165`; `notation.v:73–191` (the fifteen notation
definitions). The typing: function.v:10; programs.v:360–362 (constrained.v's are `Constrained.lean`'s, type.v's `TypeBase.lean`'s). -/
simpl_never RefinedC.Caesium.has_layout_val
simpl_never RefinedC.Caesium.val_of_loc
simpl_never RefinedC.Caesium.val_to_loc
simpl_never RefinedC.Caesium.val_to_Z
simpl_never RefinedC.Caesium.val_of_Z
simpl_never RefinedC.Caesium.val_to_byte_prov
simpl_never RefinedC.Caesium.GetMemberLoc
simpl_never RefinedC.Caesium.GetMemberUnionLoc
simpl_never RefinedC.Iris.W.to_expr
simpl_never RefinedC.Iris.W.to_expr_list
simpl_never RefinedC.Iris.W.to_expr_fields
simpl_never RefinedC.Iris.W.to_stmt
simpl_never RefinedC.Iris.W.to_stmt_list
simpl_never RefinedC.Caesium.subst_l
simpl_never RefinedC.Caesium.subst_stmt
simpl_never RefinedC.Caesium.mem_cast
simpl_never RefinedC.Caesium.ly_align
simpl_never RefinedC.Caesium.aligned_to
simpl_never RefinedC.Caesium.has_layout_loc
simpl_never RefinedC.Caesium.coerce_rtexpr
simpl_never RefinedC.Caesium.LogicalAnd
simpl_never RefinedC.Caesium.LogicalOr
simpl_never RefinedC.Caesium.Assert
simpl_never RefinedC.Caesium.Use
simpl_never RefinedC.Caesium.AddrOf
simpl_never RefinedC.Caesium.LValue
simpl_never RefinedC.Caesium.AnnotExpr
simpl_never RefinedC.Caesium.AnnotStmt
simpl_never RefinedC.Caesium.LocInfo
simpl_never RefinedC.Caesium.MacroE
simpl_never RefinedC.Caesium.StructInit
simpl_never RefinedC.Caesium.GetMember
simpl_never RefinedC.Caesium.OffsetOf
simpl_never RefinedC.Caesium.GetMemberUnion
simpl_never RefinedC.Caesium.OffsetOfUnion
simpl_never introduce_typed_stmt
simpl_never typed_annot_expr
simpl_never typed_annot_stmt
simpl_never typed_macro_expr
simpl_never RefinedC.Caesium.subst_l
simpl_never RefinedC.Caesium.subst_stmt
simpl_never W.to_expr
simpl_never W.to_stmt

/-! automation.v:23: `Global Hint Transparent ly_size : solve_protected_eq_db`. -/
hint_transparent RefinedC.Caesium.layout.ly_size : solve_protected_eq_db

/-! automation/normalize.v:4–5: `Hint Rewrite ly_align_ly_with_align ly_align_ly_offset ly_align_ly_set_size : lithium_rewrite`
and `Hint Rewrite ly_size_ly_set_size ly_size_ly_with_align : lithium_rewrite` — the typing's five entries of the
normalisation's rewrite set. Registered after lithium's, they run first in `autorewrite`'s order
(`find_rewrites`: the most recent rule first). -/
hint_rewrite RefinedC.Caesium.ly_align_ly_with_align RefinedC.Caesium.ly_align_ly_offset RefinedC.Caesium.ly_align_ly_set_size : lithium_rewrite
hint_rewrite RefinedC.Caesium.ly_size_ly_set_size RefinedC.Caesium.ly_size_ly_with_align : lithium_rewrite

/-- automation.v:18: `Ltac normalize_hook ::= normalize_autorewrite` — the Lithium package's `normalize_autorewrite`,
implemented in `RefinedC/Lithium/normalize.lean`: the override is the
upstream's, its body escalates. -/
def normalize_hook_override : TacticM Unit := withoutRecover normalize_autorewrite

initialize normalize_hook_ref.set normalize_hook_override

/-- automation.v:25–40: `Ltac solve_protected_eq_hook ::= lazymatch goal with | |- @eq (_ → fn_params) ?a (λ x, _) =>
lazymatch a with | (λ x, _) => idtac | _ => let h := get_head a in unfold h; liSimpl end | |- _ => idtac end` ("unfold
constants for function types"; "necessary to reduce after unfolding because of the strict opaqueness settings for
unification"; "don't fail if nothing matches"): on an equation at a function type into `FnParams` whose right side is
a lambda and whose left side is not, the left side's head constant unfolded in the goal, then `liSimpl`. -/
def solve_protected_eq_hook_override : TacticM Unit := withoutRecover <| withMainContext do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData
  let some (ty, a, b) := t.eq? | return
  let ty := ty.consumeMData
  unless ty.isForall && ty.bindingBody!.consumeMData.isAppOf ``FnParams && b.consumeMData.isLambda do return
  let a := a.consumeMData
  if a.isLambda then return
  let some h := (get_head a).constName? | liNoMatch m!"solve_protected_eq_hook: the head of {a} is not a constant"
  let g ← getMainGoal
  replaceMainGoal [← liChangeTarget g (← liUnfoldExpr #[h] (← g.getType))]
  liSimpl

initialize solve_protected_eq_hook_ref.set solve_protected_eq_hook_override

/-- automation.v:42: `Ltac liUnfoldLetGoal_hook H ::= unfold RETURN_MARKER in H` — the marker unfolded in the let-bound
hypothesis's value (`liUnfoldInLet`, which hands back the re-introduced binding: the
return's `RETURN_MARKER (fn_ret_prop …) VOID void`). -/
def liUnfoldLetGoal_hook_override (H : FVarId) : TacticM FVarId := withoutRecover <| liUnfoldInLet H ``RETURN_MARKER

initialize liUnfoldLetGoal_hook_ref.set liUnfoldLetGoal_hook_override

/-- automation.v:45: `Ltac can_solve_hook ::= solve_goal` — the Lithium package's `solve_goal` (solvers.v:235),
implemented in `RefinedC/Lithium/solvers.lean`: the override is upstream's, its body escalates. -/
def can_solve_hook_override : TacticM Unit := withoutRecover solve_goal

initialize can_solve_hook_ref.set can_solve_hook_override

/-- automation.v:47: `Ltac liTrace_hook info ::= add_case_distinction_info info` (`AutomationProofState.lean`). -/
def liTrace_hook_override (info : Expr) : TacticM Unit := withoutRecover <| add_case_distinction_info info

initialize liTrace_hook_ref.set liTrace_hook_override

/-- automation.v:88–105: `Ltac liToSyntax_hook ::= unfold pop_location_info, LocInfoE; change (typed_value ?x1 ?x2) with
(li.bind1 (typed_value x1 x2)); change (typed_bin_op ?x1 … ?x7) with (li.bind2 (typed_bin_op x1 … x7)); … ; change
(typed_val_expr ?x1) with (li.bind2 (typed_val_expr x1))` (no `typed_if`, `typed_switch`, `typed_assert`,
`typed_stmt`, `typed_annot_stmt`): the two definitions unfolded in the goal (the port's `LocInfoE` an abbrev), then
each `change` as a pass over the goal wrapping every occurrence of the judgement at the pattern's arity — the
judgement applied to all its arguments but the continuations, as upstream's `?x`s count them — in the named
`li.bindN`, definitionally equal (`li.bindN P T = P T`), the goal replaced by `change_no_check`'s counterpart. Two arms of
upstream's are ill-typed where they match and make upstream's hook fail on such a goal (probed under the switch:
`typed_value ?x1 ?x2` over-applied, its replacement `li.bind1 (typed_value v T)` — "The term typed_value v T has type
iProp Σ while it is expected to have type (?A1 → iProp ?Σ) → iProp ?Σ"; `typed_annot_expr ?x1 … ?x4` replaced by
`li.bind0 (typed_cas x1 … x4)`, `typed_cas` named for `typed_annot_expr`): the port fails closed on such an
occurrence naming the line, as upstream does — not fixed (`liToSyntax` is a printing aid; the two arms are to be
reported upstream). -/
def liToSyntax_hook_override : TacticM Unit := withoutRecover <| withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let t ← liUnfoldExpr #[``pop_location_info] t
  let t ← liUnfoldExpr #[``RefinedC.Caesium.LocInfoE] t
  -- the judgement, the continuations its pattern leaves off (none for the over-applied `typed_value` arm), the bind;
  -- the two ill-typed arms carry no bind
  let arms : List (Name × Nat × Option Name × String) := [
    (``RefinedC.Iris.typed_value, 0, none, "90: `change (typed_value ?x1 ?x2) with (li.bind1 (typed_value x1 x2))`, over-applied"),
    (``typed_bin_op, 1, some ``li.bind2, ""), (``typed_un_op, 1, some ``li.bind2, ""), (``typed_call, 1, some ``li.bind2, ""),
    (``typed_copy_alloc_id, 1, some ``li.bind2, ""), (``typed_place, 1, some ``li.bind5, ""), (``typed_read, 1, some ``li.bind2, ""),
    (``typed_read_end, 1, some ``li.bind3, ""), (``typed_write, 1, some ``li.bind0, ""), (``typed_write_end, 1, some ``li.bind1, ""),
    (``typed_addr_of, 1, some ``li.bind3, ""), (``typed_addr_of_end, 1, some ``li.bind3, ""), (``typed_cas, 1, some ``li.bind2, ""),
    (``typed_annot_expr, 1, none, "103: `change (typed_annot_expr ?x1 ?x2 ?x3 ?x4) with (li.bind0 (typed_cas x1 x2 x3 x4))`, `typed_cas` named"),
    (``typed_macro_expr, 1, some ``li.bind2, ""), (``RefinedC.Iris.typed_val_expr, 1, some ``li.bind2, "")]
  let mut t := t
  for (j, omitted, bind?, bug) in arms do
    let arity := (← getConstInfo j).type.getForallArity - omitted
    -- an occurrence is the judgement applied to at least the pattern's arguments: the pattern's prefix wrapped, the
    -- continuations re-applied (Coq's `change` matches the partial application inside the full one)
    t ← Meta.transform t (post := fun e => do
      unless e.isAppOf j && e.getAppNumArgs ≥ arity do return .continue
      let args := e.getAppArgs
      let inner := mkAppN e.getAppFn (args.extract 0 arity)
      match bind? with
      | some b => return .done (mkAppN (← mkAppM b #[inner]) (args.extract arity args.size))
      | none => liNoMatch m!"liToSyntax_hook: upstream's arm (automation.v:{bug}) is ill-typed on {inner} and fails there as here")
  replaceMainGoal [← liChangeTarget g t]

initialize liToSyntax_hook_ref.set liToSyntax_hook_override


/-- automation.v:49–86: `Ltac liExtensible_to_i2p_hook P bind cont ::= lazymatch P with | typed_value ?v ?T => cont
uconstr:(((_ : TypedValue _) _)) | typed_bin_op … => cont (((_ : TypedBinOp _ _ _ _ _ _ _) _)) | … end`: the sixteen
judgements routed to their classes, in upstream's order, each `cont` given the class's projection at a hole instance
applied to the judgement's trailing arguments (`typed_if` two, `typed_switch` seven, `typed_assert` five, the rest one),
no `bind` (upstream's comment: more let-bindings would hurt performance); no arm the `lazymatch`'s failure. Each arm
matches the judgement fully applied, as the `lazymatch`'s pattern names every argument. -/
def liExtensible_to_i2p_hook_override (P : Expr) (_bind : Expr → (Expr → TacticM Expr) → TacticM Unit)
    (cont : Term → TacticM Unit) : TacticM Unit := withoutRecover do
  let P := (← instantiateMVars P).consumeMData
  if P.isAppOfArity ``typed_value 4 then cont (← `((TypedValue.typed_value_proof (self := _) _)))
  else if P.isAppOfArity ``typed_bin_op 10 then cont (← `((TypedBinOp.typed_bin_op_proof (self := _) _)))
  else if P.isAppOfArity ``typed_un_op 7 then cont (← `((TypedUnOp.typed_un_op_proof (self := _) _)))
  else if P.isAppOfArity ``typed_call 7 then cont (← `((TypedCall.typed_call_proof (self := _) _)))
  else if P.isAppOfArity ``typed_copy_alloc_id 8 then cont (← `((TypedCopyAllocId.typed_copy_alloc_id_proof (self := _) _)))
  else if P.isAppOfArity ``typed_place 7 then cont (← `((TypedPlace.typed_place_proof (self := _) _)))
  else if P.isAppOfArity ``typed_if 7 then cont (← `((TypedIf.typed_if_proof (self := _) _ _)))
  else if P.isAppOfArity ``typed_switch 12 then cont (← `((TypedSwitch.typed_switch_proof (self := _) _ _ _ _ _ _ _)))
  else if P.isAppOfArity ``typed_assert 10 then cont (← `((TypedAssert.typed_assert_proof (self := _) _ _ _ _ _)))
  else if P.isAppOfArity ``typed_read_end 10 then cont (← `((TypedReadEnd.typed_read_end_proof (self := _) _)))
  else if P.isAppOfArity ``typed_write_end 11 then cont (← `((TypedWriteEnd.typed_write_end_proof (self := _) _)))
  else if P.isAppOfArity ``typed_addr_of_end 6 then cont (← `((TypedAddrOfEnd.typed_addr_of_end_proof (self := _) _)))
  else if P.isAppOfArity ``typed_cas 10 then cont (← `((TypedCas.typed_cas_proof (self := _) _)))
  else if P.isAppOfArity ``typed_annot_expr 8 then cont (← `((TypedAnnotExpr.typed_annot_expr_proof (self := _) _)))
  else if P.isAppOfArity ``typed_annot_stmt 7 then cont (← `((TypedAnnotStmt.typed_annot_stmt_proof (self := _) _)))
  else if P.isAppOfArity ``typed_macro_expr 5 then cont (← `((TypedMacroExpr.typed_macro_expr_proof (self := _) _)))
  else liNoMatch m!"liExtensible_to_i2p_hook: No matching clauses for match."

/-- The override registered as upstream's `::=` is: for the process, in every importer of this module (the hooks'
contract, `RefinedC/Lithium/hooks.lean`). -/
initialize liExtensible_to_i2p_hook_ref.set liExtensible_to_i2p_hook_override

/-! ## The lemmas (automation.v:110–128, 299–310) -/

/-- automation.v:113. -/
theorem tac_simpl_subst (xs : List (var_name × val)) (s : W.stmt) (fn : function) (ls : List loc)
    (Q : gmap label stmt) (R : val → RefinedType GF → IProp GF) :
    typed_stmt (W.to_stmt (W.subst_stmt xs s)) fn ls R Q ⊢ typed_stmt (subst_stmt xs (W.to_stmt s)) fn ls R Q := by
  rw [W.to_stmt_subst]

omit [TypeG GF] in
/-- Iris's `big_sepM_insert` on the port's `<[i := x]> m` (through `RefinedC.Lithium.insert_eq_mapinsert`, the
Lithium package's bridge, `liAnd` needing it too). -/
theorem bigSepM_mapinsert {K A : Type} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    {m : Std.ExtTreeMap K A compare} {i : K} {x : A} {Φ : K → A → IProp GF}
    (hin : Iris.Std.get? (M := (Std.ExtTreeMap K · compare)) m i = none) :
    iprop(bigSepM (M := (Std.ExtTreeMap K · compare)) Φ (<[i := x]> m)) ⊣⊢
      iprop(Φ i x ∗ bigSepM (M := (Std.ExtTreeMap K · compare)) Φ m) := by
  rw [← insert_eq_mapinsert]; exact BigSepM.bigSepM_insert hin

omit [TypeG GF] in
/-- automation.v:302 (`gmap K A` ↦ `Std.ExtTreeMap K A compare`, `<[i := x]>m` the port's spelling — the printer's —
and `m !! i` ↦ iris-lean's `get? m i`; a statement on `Iris.Std.insert` matches no goal of the printer's
spelling). -/
theorem tac_split_big_sepM {K A : Type} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    (m : Std.ExtTreeMap K A compare) (i : K) (x : A) (Φ : K → A → IProp GF) (P : IProp GF)
    (hin : Iris.Std.get? (M := (Std.ExtTreeMap K · compare)) m i = none) :
    iprop(Φ i x -∗ bigSepM (M := (Std.ExtTreeMap K · compare)) Φ m -∗ P) ⊢
      iprop(bigSepM (M := (Std.ExtTreeMap K · compare)) Φ (<[i := x]> m) -∗ P) := by
  iintro HP Hm
  icases (bigSepM_mapinsert hin).1 $$ Hm with ⟨Hi, Hm⟩
  iapply HP $$ Hi Hm

-- automation.v:118: `tac_typed_single_block_rec` belongs to `liRStmt` (its `Goto` arm).

/-! ## stdpp's `inv_vec` on the port's `LocVec` (`vec_0_inv`, `vec_S_inv`): the inversion lemmas and the tactic -/

/-- stdpp's `vec_0_inv` on `LocVec`: a vector of length 0 is the empty one. -/
theorem LocVec.inv0 (P : LocVec 0 → Prop) (h : P ⟨[], rfl⟩) : ∀ v : LocVec 0, P v := by
  intro ⟨ls, hl⟩
  cases ls with
  | nil => exact h
  | cons _ _ => simp at hl

/-- stdpp's `vec_S_inv` on `LocVec`: a vector of length `n + 1` is a head consed on a vector of length `n`. -/
theorem LocVec.invS {n : Nat} (P : LocVec (n + 1) → Prop)
    (h : ∀ (x : loc) (v : LocVec n), P ⟨x :: v.val, by simp [v.property]⟩) : ∀ v : LocVec (n + 1), P v := by
  intro ⟨ls, hl⟩
  cases ls with
  | nil => simp at hl
  | cons x ls => exact h x ⟨ls, by simpa using hl⟩

/-- A closed natural number by weak-head normalisation (`eval hnf` on upstream's `n`): a literal, `Nat.zero`, or
`Nat.succ` of one (a list's `length` on a literal list reduces so). -/
partial def liWhnfNat (e : Expr) : MetaM (Option Nat) := do
  let e ← whnf e
  if let some n := e.nat? then return some n
  if let some n := e.rawNatLit? then return some n
  match_expr e with
  | Nat.zero => return some 0
  | Nat.succ e' =>
    let some m ← liWhnfNat e' | return none
    return some (m + 1)
  | _ => (Meta.evalNat e).run

/-- stdpp's `inv_vec v` (`vector.v:91`) on `v : LocVec n` with `n` a numeral: `v` reverted and the inversion lemma
applied — length 0 to the empty vector; length `n + 1` to a head and a tail, the head and tail introduced, the tail
inverted recursively, the head reverted again — so that the elements are left as binders `∀ x, …`, which the caller
introduces (upstream's `start_function … => names`). -/
partial def liInvVec (v : FVarId) : TacticM Unit := withMainContext do
  let ty ← instantiateMVars (← v.getType)
  unless ty.isAppOfArity ``LocVec 1 do liNoMatch m!"inv_vec: {mkFVar v} is not a `LocVec`"
  let some n ← liWhnfNat (ty.getArg! 0) | liNoMatch m!"inv_vec: the length {ty.getArg! 0} is not a numeral"
  let g ← getMainGoal
  let (_, g) ← g.revert #[v]
  replaceMainGoal [g]
  if n == 0 then
    liAbortToImplError "inv_vec's refine" <| evalTactic (← `(tactic| refine RefinedC.Typing.LocVec.inv0 _ ?_))
  else
    liAbortToImplError "inv_vec's refine" <| evalTactic (← `(tactic| refine RefinedC.Typing.LocVec.invS _ ?_))
    -- try (let x := fresh "x" in intros x v; inv_vec v; revert x)
    liTry do
      let x ← liIntroFresh `x
      let v' ← liIntroFresh `v
      liInvVec v'
      let g ← getMainGoal
      let (_, g) ← g.revert #[x]
      replaceMainGoal [g]

/-! ## `start_function`, `prepare_parameters` (automation.v:316–326) -/

/-- Upstream's `simple_intropattern` as the generated proofs write it (`start_function "f" ( x )`, automation.v:316):
an identifier, `[]` (the unit argument destructed) or `[p₁ … pₙ]` (a conjunction or pair destructed), to iris-lean's
pure intro pattern — the host's `rcases` pattern that Coq's `intros [p xs]` is: `x`, `⟨⟩`, `⟨p₁, …, pₙ⟩`.
The frontend writes the parameter tuple's pattern left-nested, as Coq's product
is (`[[r g] b]` for `((r, g), b)`, Coq's `(r, g, b)`), while the printer's parameter tuple is Lean's — `Nat × Nat ×
Nat`, right-nested — so a pair pattern's left spine is the parameter list and becomes the one flat tuple pattern,
`⟨r, g, b⟩` (the witness: `getblue`, `rgb`, `xmlCharInRange`, where `⟨⟨r, g⟩, b⟩` cased the first
`Nat` into two goals and `start_function` failed after `isplit`; `set_blue`'s `[[p c] b]` bound `p` and `c` to the
location's two fields in silence). A pair pattern on the right (`[a [b c]]`, Coq's `(a, (b, c))`) stays nested,
which on the right-nested product is the same pattern. -/
declare_syntax_cat li_simple_intropattern
scoped syntax ident : li_simple_intropattern
scoped syntax "[" li_simple_intropattern* "]" : li_simple_intropattern

/-- The pattern to iris-lean's `rcasesPat`: the components of a pair pattern's left spine (`liIntropatternSpine`)
flattened. -/
partial def liSimpleIntropattern (p : TSyntax `li_simple_intropattern) : TacticM (TSyntax `rcasesPat) := do
  match p with
  | `(li_simple_intropattern| $x:ident) => `(rcasesPat| $x:ident)
  | `(li_simple_intropattern| [ $ps* ]) => do
    let comps ← liIntropatternSpine ps
    let los : Array (TSyntax ``Lean.Parser.Tactic.rcasesPatLo) := comps.map fun p =>
      ((p : TSyntax ``Lean.Parser.Tactic.rcasesPatMed) : TSyntax ``Lean.Parser.Tactic.rcasesPatLo)
    `(rcasesPat| ⟨ $los,* ⟩)
  | _ => throwUnsupportedSyntax
where
  /-- The components of `[p₁ … pₙ]`: a pair pattern `[l r]` whose left side is itself a pair pattern contributes
  that side's components, then `r`; anything else its patterns, each translated. -/
  liIntropatternSpine (ps : Array (TSyntax `li_simple_intropattern)) : TacticM (Array (TSyntax `rcasesPat)) := do
    if h : ps.size = 2 then
      if let `(li_simple_intropattern| [ $qs* ]) := ps[0] then
        if qs.size = 2 then
          return (← liIntropatternSpine qs).push (← liSimpleIntropattern ps[1])
    ps.mapM liSimpleIntropattern

/-- automation.v:316: `start_function fnname (x)`: `intros; repeat iIntros "#?"; rewrite /typed_function; iIntros (x);
iSplit; [iPureIntro; simpl; by [repeat constructor] || fail "in" fnname "argument types don't match layout of
arguments" |]; iIntros "!#" (lsa lsv); inv_vec lsv; inv_vec lsa`, then the generated proofs' `=> names` introducing
the argument locations; `x` upstream's `simple_intropattern` as iris-lean's pure intro pattern
(`liSimpleIntropattern`). The IPM steps are iris-lean's tactics of the same names (`istart` first on the `⊢` goal, as
iris-lean's proof mode starts explicitly where Iris's `iIntros` starts it). -/
def start_function (fnname : String) (x : TSyntax `rcasesPat) (names : Array Name) : TacticM Unit := focus <| do
  liIntros
  liHost (.iris "istart") (evalTactic (← `(tactic| istart)))
  -- repeat iIntros "#?": every leading persistent hypothesis (none in the generated proofs)
  liRepeat (liHost (.iris "iintro") (evalTactic (← `(tactic| iintro #_))))
  liTacticCall `unfold <| withMainContext do
    let t ← liUnfoldExpr #[``typed_function] (← instantiateMVars (← getMainTarget))
    replaceMainGoal [← liChangeTarget (← getMainGoal) t]
  liHost (.iris "iintro") (evalTactic (← `(tactic| iintro %$x:rcasesPat)))
  liHost (.iris "isplit") (evalTactic (← `(tactic| isplit)))
  let [gpure, gbody] ← getUnsolvedGoals | throwError "start_function: two goals expected after isplit"
  setGoals [gpure]
  liHost (.iris "ipureintro") (evalTactic (← `(tactic| ipureintro)))
  liSimplTac
  -- by [repeat constructor] || fail …: ssreflect's `by t` is `t; done`;
  -- `||` reports the `fail`'s message (`liOrElse`)
  liOrElse (liSolve (do liRepeat liConstructor; liAllGoals RefinedC.Lithium.done))
    (liNoMatch m!"in {fnname} argument types don't match layout of arguments")
  setGoals [gbody]
  let lsa ← withMainContext do mkFreshUserName `lsa
  let lsv ← withMainContext do mkFreshUserName `lsv
  liHost (.iris "iintro") (evalTactic (← `(tactic| iintro !> %$(mkIdent lsa) %$(mkIdent lsv))))
  withMainContext do liInvVec (← getLocalDeclFromUserName lsv).fvarId
  withMainContext do liInvVec (← getLocalDeclFromUserName lsa).fvarId
  -- => names
  for n in names do
    discard <| liIntro n

/-- The front: `start_function "fnname" (x) => names*`, `x` a `li_simple_intropattern`. -/
scoped syntax (name := start_function_tactic) "start_function " str " (" li_simple_intropattern ")"
  (" => " (ppSpace colGt ident)+)? : tactic
elab_rules : tactic
  | `(tactic| start_function $fnname:str ($x:li_simple_intropattern) $[=> $names*]?) => do
    start_function fnname.getString (← liSimpleIntropattern x) ((names.getD #[]).map (·.getId))

/-- automation.v:325: `prepare_parameters (i)`: `revert i; repeat liForall`. -/
def prepare_parameters (ids : Array Name) : TacticM Unit := focus <| withMainContext do
  let fvs ← ids.mapM fun n => do pure (← getLocalDeclFromUserName n).fvarId
  let g ← getMainGoal
  let (_, g) ← g.revert fvs
  replaceMainGoal [g]
  liRepeat liForall

scoped syntax (name := prepare_parameters_tactic) "prepare_parameters " "(" ident+ ")" : tactic
elab_rules : tactic
  | `(tactic| prepare_parameters ($ids*)) => prepare_parameters (ids.map (·.getId))

/-! ## `liRIntroduceTypedStmt` (automation.v:191), `liRSplitBlocksIntro`, `split_blocks` (lines 328–368) -/

/-! stdpp's `fmap_insert` and `fmap_empty` (`fin_maps.v`) on the port's `gmap` functor, and the host spelling of the
insert — dependency counterparts for `liRIntroduceTypedStmt`'s `rewrite /introduce_typed_stmt !fmap_insert fmap_empty`. -/

/-- stdpp `fmap_insert : f <$> <[k:=v]> m = <[k:=f v]> (f <$> m)` on the port's `gmap` (`Std.ExtTreeMap`), at the
host's `insert` spelling. -/
theorem gmap_fmap_insert {K V W : Type} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K] (f : V → W) (m : gmap K V)
    (k : K) (v : V) : (f <$> m.insert k v : gmap K W) = (f <$> m : gmap K W).insert k (f v) := by
  apply Std.ExtTreeMap.ext_getElem?
  intro a
  show (Std.ExtTreeMap.map (fun _ => f) (m.insert k v))[a]? = ((Std.ExtTreeMap.map (fun _ => f) m).insert k (f v))[a]?
  simp only [Std.ExtTreeMap.getElem?_map, Std.ExtTreeMap.getElem?_insert]
  by_cases h : compare k a = .eq <;> simp [h]

/-- stdpp `fmap_empty : f <$> ∅ = ∅` on the port's `gmap`. -/
theorem gmap_fmap_empty {K V W : Type} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K] (f : V → W) :
    (f <$> (∅ : gmap K V) : gmap K W) = ∅ := by
  apply Std.ExtTreeMap.ext_getElem?
  intro a
  show (Std.ExtTreeMap.map (fun _ => f) (∅ : gmap K V))[a]? = (∅ : gmap K W)[a]?
  simp only [Std.ExtTreeMap.getElem?_map, Std.ExtTreeMap.getElem?_empty, Option.map_none]

/-- The port's `<[k := v]> m` at the host's `Std.ExtTreeMap.insert` spelling (by definition). -/
theorem mapinsert_eq_insert {K V : Type} [Ord K] [Std.TransOrd K] (k : K) (v : V) (m : gmap K V) :
    (<[k := v]> m : gmap K V) = m.insert k v := rfl

/-- stdpp `fmap_insert` at the port's own `<[k := v]> m` spelling (the printed code maps'): the same equation as
`gmap_fmap_insert` (the two spellings are `rfl`-equal, `mapinsert_eq_insert`), stated so that `liRIntroduceTypedStmt`'s
`!fmap_insert` matches the printed chain's spine under `<$>` as upstream's does — and nothing else of the goal. Rewriting
`?mapinsert_eq_insert` over the whole goal first would respell every `<[k := v]>` of the function — a `Switch`
statement's case map included, which would then reach the interpreter's `liAnd` at a spelling its arms do not read (the four
theorems of `tutorial/t09_switch.c`) — where upstream's `rewrite !fmap_insert` touches the code map under `fmap` alone
(stdpp's `insert` is `simpl nomatch`); the witness `RefinedCTest/Regressions/AutomationTests.lean`, section `switch_case_map`. -/
theorem gmap_fmap_mapinsert {K V W : Type} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K] (f : V → W) (m : gmap K V)
    (k : K) (v : V) : (f <$> (<[k := v]> m : gmap K V) : gmap K W) = (f <$> m : gmap K W).insert k (f v) :=
  gmap_fmap_insert f m k v

/-- caesium `tactics.v:681`'s `unfold W.to_stmt, W.to_expr` (and `automation.v:161`'s): the host's mutual blocks behind
the two upstream fixpoints — `to_stmt`/`to_stmt_list`, `to_expr`/`to_expr_list`/`to_expr_fields`, the elaboration's
encoding of upstream's `to_expr <$> args` and the field pairs (`RefinedC/Iris/tactics.lean`) — unfolded together by the
`unfold` counterpart (`liUnfoldExpr`, R6/R9; `liUnfoldAll` and `liUnfoldW` are
`RefinedC/Tactics/Reduction.lean`'s). -/
def liWNames : Array Name := #[``W.to_stmt, ``W.to_stmt_list, ``W.to_expr, ``W.to_expr_list, ``W.to_expr_fields]

/-- caesium `tactics.v:681`: `simpl_subst` ("never call simpl on the goal"): each `subst_stmt xs s` of the goal reified
(`W.of_stmt`), rewritten to `W.to_stmt (W.subst_stmt xs s')` by `W.to_stmt_subst` — a rewrite by proof: `subst_stmt`,
`subst_l` and `subst` recurse through the nested `expr` and are well-founded, so a computed substitution is not
convertible with the original (neither the elaborator nor the kernel unfolds them)
— the reified substitution computed by `simpl` on the term (`W.subst_stmt`, structural), `W.to_stmt`/`W.to_expr`
unfolded (`liUnfoldW`: the mutual blocks' members together), `simpl` again, and the result put in place: here `replaceTargetEq` with `congrArg` of the
lemma, whose sides are convertible with the occurrence and the result (the reified statement prints back to `s`,
the reified substitution computes). A statement that is no constructor is reified as `W.Stmt s` and comes back as
itself, a no-op as upstream's. -/
def simplSubstGoal (g : MVarId) : MetaM MVarId := g.withContext do
  let t ← instantiateMVars (← g.getType)
  let occs := (liSubterms t fun e => e.isAppOfArity ``RefinedC.Caesium.subst_stmt 2 && !e.hasLooseBVars).toList.eraseDups
  let mut g := g
  for occ in occs do
    let t ← instantiateMVars (← g.getType)
    unless (t.find? (· == occ)).isSome do continue
    let xs := occ.getArg! 0
    let s' ← W.of_stmt (occ.getArg! 1)
    let r ← mkAppM ``W.to_stmt #[← mkAppM ``W.subst_stmt #[xs, s']]
    let r ← liSimplExpr r
    let r ← liUnfoldExpr liWNames r
    let r ← liSimplExpr r
    -- rewrite <-(W.to_stmt_subst xs): `subst_stmt xs (W.to_stmt s') = W.to_stmt (W.subst_stmt xs s')`
    let pf ← mkEqSymm (← mkAppM ``W.to_stmt_subst #[xs, s'])
    let tAbs ← kabstract t occ
    unless tAbs.hasLooseBVars do throwError "simpl_subst: the occurrence was not abstracted:{indentExpr occ}"
    let motive := Expr.lam `x (← inferType occ) tAbs .default
    g ← g.replaceTargetEq (tAbs.instantiate1 r) (← mkCongrArg motive pf)
  return g

/-- `simpl_subst` on the goal. -/
def simpl_subst : TacticM Unit := liTacticCall `simpl_subst <| focus <| withMainContext do
  replaceMainGoal [← simplSubstGoal (← getMainGoal)]

scoped elab (name := simpl_subst_tactic) "simpl_subst" : tactic => withoutRecover simpl_subst

/-- automation.v:191: `liRIntroduceTypedStmt`: on `‖_‖ introduce_typed_stmt ?fn ?ls ?R`, `iEval (rewrite
/introduce_typed_stmt !fmap_insert fmap_empty; simpl_subst)` — the code map with the substitution pushed in and
computed — then the goal `‖M‖ typed_stmt s fn ls R Q` gets `Q` posed as `CODE_MARKER Q` and `R` as `RETURN_MARKER R`
(`pose`), is `change_no_check`d to `typed_stmt s fn ls HR HQ`, and `iEval (simpl)` simplifies `f_init`. Lean-forced
(the computation): the port's code maps are `Std.ExtTreeMap.ofList` literals and the substitution is `subst_stmt`
on `RefinedC.Caesium.stmt` directly, so the rewrite and `simpl_subst` are one `simp only` with the map's fold and the
substitution's equations on the `introduce_typed_stmt` application, nothing else of the goal touched. -/
def liRIntroduceTypedStmt : TacticM Unit := focus <| withMainContext do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData
  unless t.isAppOfArity ``Entails' 4 do liNoMatch m!"liRIntroduceTypedStmt: No matching clauses for match."
  let rhs := (t.getArg! 3).consumeMData
  unless rhs.isAppOfArity ``LiModal.li_modal 3 do liNoMatch m!"liRIntroduceTypedStmt: No matching clauses for match."
  let body := (rhs.getArg! 2).consumeMData
  unless body.isAppOfArity ``introduce_typed_stmt 5 do liNoMatch m!"liRIntroduceTypedStmt: No matching clauses for match."
  -- `iEval (rewrite /introduce_typed_stmt !fmap_insert fmap_empty; simpl_subst)`: Iris's `tac_eval` discipline (`liIEval`;
  -- the kernel wants the rewrites by proof, and `rewrite` is by proof).
  -- Inside: ssreflect's `rewrite /introduce_typed_stmt` — R6's unfolding on the goal, with the function constant named
  -- in the goal (Coq's `rewrite` sees through it by conversion; the port unfolds it, recorded on the row) —, the
  -- quotation's `Std.ExtTreeMap.ofList` literal to its insert chain (R8 (b)'s dictionary step, the map-literal counterpart
  -- on the goal), `!fmap_insert fmap_empty` at the port's two chain spellings (`gmap_fmap_mapinsert` on the printed
  -- `<[k := v]>` chain and `gmap_fmap_insert` on the quotation's fold, each repeated; `gmap_fmap_empty` once), then
  -- `simpl_subst` on the result as upstream's
  let fn := (body.getArg! 2).consumeMData
  let unfolds := #[``introduce_typed_stmt] ++ (fn.getAppFn.constName?.map (#[·])).getD #[]
  liIEval do
    liTacticCall `rewrite do
      liRewrite (.unfoldSlash unfolds)
      -- R8 (b)'s step on the goal: the quotation's literal to its insert chain by the map-literal counterpart (the
      -- dictionary's; upstream's maps are insert chains already)
      let g ← getMainGoal
      g.withContext do
        if let some (e', pf) ← liMapLiteral (← instantiateMVars (← g.getType)) then
          replaceMainGoal [← g.replaceTargetEq e' pf]
      -- `!fmap_insert`: the code map's spine under `<$>`, at the printed spelling `<[k := v]>` (`gmap_fmap_mapinsert`) and
      -- at the quotation's fold's (`gmap_fmap_insert`, the host's `insert`), each ssreflect's `rewrite ?c` — `try (rewrite
      -- !c)`, one of the two spellings being absent on either route; `fmap_empty` once, which needs the chain pushed
      -- through, as upstream's `!fmap_insert` needs the chain; nothing else of the goal is respelled — a statement's own
      -- map, a `Switch`'s case map, keeps upstream's `<[k := v]>` for the interpreter's `liAnd` (a goal-wide
      -- `?mapinsert_eq_insert` would respell it)
      liTry (liRewrite (.setoidGoal (mkConst ``gmap_fmap_mapinsert) true))
      liTry (liRewrite (.setoidGoal (mkConst ``gmap_fmap_insert) true))
      liRewrite (.setoidGoal (mkConst ``gmap_fmap_empty) false)
    simpl_subst
  let g ← getMainGoal
  let t ← g.withContext do instantiateMVars (← g.getType)
  let rhs := (t.getArg! 3).consumeMData
  let body' := (rhs.getArg! 2).consumeMData
  -- lazymatch goal with | |- envs_entails Δ (‖M‖ typed_stmt s fn ls R Q) => pose HQ := CODE_MARKER Q; pose HR := RETURN_MARKER R; change_no_check …; iEval (simpl)
  unless body'.isAppOfArity ``typed_stmt 7 do
    throwError "liRIntroduceTypedStmt: the computed goal is not `typed_stmt`:{indentExpr body'}"
  let args := body'.getAppArgs
  let Q := args[6]!
  let R := args[5]!
  let (hq, g) ← (← g.define (← mkFreshUserName `Q) (← inferType Q) (← mkAppM ``CODE_MARKER #[Q])).intro1P
  let (hr, g) ← (← g.define (← mkFreshUserName `R) (← inferType R) (← mkAppM ``RETURN_MARKER #[R])).intro1P
  let body'' := mkAppN body'.getAppFn (args.set! 5 (mkFVar hr) |>.set! 6 (mkFVar hq))
  let g ← liChangeTarget g (mkAppN t.getAppFn (t.getAppArgs.set! 3 (mkAppN rhs.getAppFn (rhs.getAppArgs.set! 2 body''))))
  replaceMainGoal [g]
  liSimplTac

scoped elab (name := liRIntroduceTypedStmt_tactic) "liRIntroduceTypedStmt" : tactic => withoutRecover liRIntroduceTypedStmt

/-- automation.v:328: `liRSplitBlocksIntro := repeat (liEnsureInvariant; first [liSep | liWand | liImpl | liForall |
liExist | liModal | liUnfoldLetGoal]; liSimpl); li_unfold_lets_in_context` (`liImpl` the solvers'
`normalize_and_simpl_impl false`). -/
def liRSplitBlocksIntro : TacticM Unit := focus <| do
  liRepeat do
    liEnsureInvariant
    liFirst #[liSep, liWand, liImpl, liForall, liExist true, liModal, liUnfoldLetGoal]
    liAllGoals liSimpl
  li_unfold_lets_in_context

scoped elab (name := liRSplitBlocksIntro_tactic) "liRSplitBlocksIntro" : tactic => withoutRecover liRSplitBlocksIntro

/-- Upstream's `<[_:=_]>_` pattern: the port's `<[k := v]> m` (`MapInsert.insert`, the printer's spelling, or its
unfolding `Insert.insert (k, v) m`), the spelling the big-op lemmas below are stated on. -/
def liIsMapInsert (m : Expr) : Bool :=
  let m := m.consumeMData
  m.isAppOfArity ``Insert.insert 5 || m.isAppOfArity ``RefinedC.Caesium.MapInsert.insert 7

/-! Upstream's `[reflexivity|]` on the lookup side condition of `big_sepM_insert`/`tac_split_big_sepM` (`m !! i =
None`) is the `reflexivity` counterpart run on the hole inside the applied term (`by run_tac liReflexivity`, elaborated
after the application's unification as a `by` block is): a `by rfl`,
the host's `rfl`, is stuck on the key comparison of a two-block map's lookup where Coq's conversion computes it;
the counterpart's kernel route decides it. -/

/-- automation.v:342: `split_blocks Pfull Ps`: `cbn -[union] in * |-` (the hypotheses' types simplified; `dsimp`
on each); `pose_Ps Ps` (a hypothesis `Hhint : P := I` per `P` of the list `Ps`); `pose (Hfull := Pfull)`;
`liRSplitBlocksIntro; liRIntroduceTypedStmt`; `iApply (typed_block_rec Hfull); unfold Hfull; clear Hfull`; then on
the big-separating-conjunction premise (`last first; [| …]`): `repeat (iApply big_sepM_insert; [reflexivity|];
iSplitL)`, `last by [iApply big_sepM_empty]`, each block's `iExists _; (iSplitR; [iPureIntro;
unfold_code_marker_and_compute_map_lookup|]); iModIntro`; and on the continuation: `repeat (… iApply
tac_split_big_sepM; [reflexivity|]; iIntros "?")` for each inserted block, then `iIntros "_"`. -/
partial def split_blocks (Pfull Ps : Expr) : TacticM Unit := focus <| withMainContext do
  -- cbn -[union] in * |-: the `simpl` counterpart on each hypothesis's type
  -- (`cbn`'s δ on a non-recursive definition is not the counterpart's, recorded on the row; `-[union]` is the counterpart's
  -- own leaving of `union`, a non-recursive map operation it never unfolds)
  liTacticCall `cbn do
    let g ← getMainGoal
    let g ← g.withContext do
      liChangeHypsWhere g fun d ty => do
        if d.isLet then return none
        return some (← liSimplExpr ty)
    replaceMainGoal [g]
  -- pose_Ps Ps: `pose proof (I : P) as Hhint` per element of the list literal
  let rec poseHints (l : Expr) : TacticM Unit := do
    let l := l.consumeMData
    if l.isAppOfArity ``List.cons 3 then
      let P := l.getArg! 1
      let g ← getMainGoal
      let (_, g) ← (← g.assert (← mkFreshUserName `Hhint) P (mkConst ``True.intro)).intro1P
      replaceMainGoal [g]
      poseHints (l.getArg! 2)
    else unless l.isAppOfArity ``List.nil 1 do throwError "split_blocks: {l} is not a list literal"
  poseHints (← instantiateMVars Ps)
  -- pose (Hfull := Pfull)
  let g ← getMainGoal
  let (hfull, g) ← (← g.define (← mkFreshUserName `Hfull) (← inferType Pfull) Pfull).intro1P
  replaceMainGoal [g]
  liRSplitBlocksIntro
  liRIntroduceTypedStmt
  -- iApply (typed_block_rec Hfull); unfold Hfull; clear Hfull; last first; [| …]
  let hfullId := mkIdent (← withMainContext do pure (← hfull.getUserName))
  evalTactic (← `(tactic| iapply RefinedC.Typing.typed_block_rec $hfullId _ _ _ _ _ _))
  let gs ← getUnsolvedGoals
  -- `unfold Hfull; clear Hfull` on each goal: the unfolding, then upstream's `clear H` through the clear counterpart (`liClear`, Coq's evar restriction), each goal the
  -- main one for its clear
  let mut cleared : List MVarId := []
  for g in gs do
    let g ← liZetaDeltaTarget g hfull
    setGoals [g]
    liClear hfull
    cleared := cleared ++ [← getMainGoal]
  let gs := cleared
  let [gsep, gcont] := gs | throwError "split_blocks: two goals expected after typed_block_rec, got {gs.length}"
  -- the big separating conjunction over the blocks: `repeat (iApply big_sepM_insert; [reflexivity|]; iSplitL)` with
  -- `bigSepM_mapinsert`, the lemma at the goal's spelling; the goals
  -- it leaves are the blocks in order, the empty rest last (iris-lean's `isplitl` adds the left goal first)
  setGoals [gsep]
  liRepeat do
    withMainContext do
      let t := (← instantiateMVars (← getMainTarget)).consumeMData
      let some (_, body) := (if t.isAppOfArity ``Entails' 4 then some ((), (t.getArg! 3).consumeMData) else none)
        | liNoMatch m!"not a proof-mode goal"
      unless body.isAppOfArity ``Iris.BI.bigSepM 8 && liIsMapInsert (body.getArg! 7) do
        liNoMatch m!"no inserted block left"
    evalTactic (← `(tactic| iapply (RefinedC.Typing.bigSepM_mapinsert (by run_tac RefinedC.Lithium.liReflexivity)).2))
    evalTactic (← `(tactic| isplitl []))
  -- `last by [iApply big_sepM_empty]`: on the last goal; iris-lean's `iapply` of the `emp ⊢ [∗map] … ∈
  -- ∅, …` direction leaves the premise `emp` as a goal in the empty context, which Iris's `iApply` closes through its
  -- `iFrame` finish (`iEmpIntro`); here `iempintro` closes it
  let gs ← getUnsolvedGoals
  let some glast := gs.getLast? | throwError "split_blocks: no goal after the block loop"
  setGoals [glast]
  evalTactic (← `(tactic| iapply BigSepM.bigSepM_empty.2))
  evalTactic (← `(tactic| iempintro))
  unless (← getUnsolvedGoals).isEmpty do throwError "split_blocks: the empty block map's goal should be closed"
  -- each block's `iExists _; (iSplitR; [iPureIntro; unfold_code_marker_and_compute_map_lookup|]); iModIntro`
  let mut boxes : List MVarId := []
  for gb in gs.dropLast do
    setGoals [gb]
    evalTactic (← `(tactic| iexists _))
    -- `iExists _`: upstream's witness is an evar, shelved; iris-lean's `iexists _` lists it as a goal — dropped from
    -- the list as a natural metavariable, instantiated by the lookup's `rfl` below (as `compute_map_lookup`'s `Some ?res`)
    -- (iris-lean's tactics re-list it after each step; it is dropped after each)
    let gs' ← getUnsolvedGoals
    let (pm, witnesses) ← gs'.partitionM fun g => do
      pure ((← instantiateMVars (← g.getType)).consumeMData.isAppOfArity ``Entails' 4)
    for w in witnesses do w.setKind .natural
    let dropWitnesses : TacticM Unit := do setGoals ((← getGoals).filter fun g => !witnesses.contains g)
    setGoals pm
    evalTactic (← `(tactic| isplitr)); dropWitnesses
    let [glookup, gbox] ← getUnsolvedGoals | throwError "split_blocks: two goals expected after isplitr"
    setGoals [glookup]
    evalTactic (← `(tactic| ipureintro)); dropWitnesses
    unfold_code_marker_and_compute_map_lookup
    unless (← getUnsolvedGoals).isEmpty do throwError "split_blocks: a block's lookup should be closed"
    setGoals [gbox]
    evalTactic (← `(tactic| imodintro)); dropWitnesses
    boxes := boxes ++ (← getUnsolvedGoals)
  -- the tail on every goal — the continuation first (`last first`), then the blocks: each inserted
  -- block's `typed_block` hypothesis introduced through `tac_split_big_sepM`, then the empty conjunction dropped
  setGoals ([gcont] ++ boxes)
  liAllGoals do
    liRepeat do
      withMainContext do
        let t := (← instantiateMVars (← getMainTarget)).consumeMData
        let body := (t.getArg! 3).consumeMData
        unless body.isAppOfArity ``BIBase.wand 4 && (body.getArg! 2).consumeMData.isAppOfArity ``Iris.BI.bigSepM 8
            && liIsMapInsert ((body.getArg! 2).consumeMData.getArg! 7) do
          liNoMatch m!"no inserted block left"
      evalTactic (← `(tactic| iapply RefinedC.Typing.tac_split_big_sepM _ _ _ _ _ (by run_tac RefinedC.Lithium.liReflexivity)))
      evalTactic (← `(tactic| iintro _))  -- `iIntros "?"`: an anonymous hypothesis
    evalTactic (← `(tactic| iintro -))  -- `iIntros "_"`: the empty rest dropped (iris-lean's `-` pattern)

scoped syntax (name := split_blocks_tactic) "split_blocks " term:max term:max : tactic
elab_rules : tactic
  | `(tactic| split_blocks $pfull $ps) => withMainContext do
    split_blocks (← Tactic.elabTerm pfull none) (← Tactic.elabTerm ps none)

/-! ## The `liRStep` section (automation.v:118–298) -/

/-- automation.v:118. -/
theorem tac_typed_single_block_rec (P : IProp GF) (b : label) (Q : gmap label stmt) (fn : function) (ls : List loc)
    (R : val → RefinedType GF → IProp GF) (s : stmt) (hQ : Q !! b = some s) :
    iprop(P ∗ accu (fun A => iprop(typed_block iprop(P ∗ A) b fn ls R Q -∗ P -∗ A -∗ typed_stmt s fn ls R Q))) ⊢
      typed_stmt (Goto b) fn ls R Q := by
  iintro ⟨HP, Hs⟩
  unfold accu typed_stmt
  icases Hs with ⟨%A, HA, #Hs⟩
  iintro %hlen
  iloeb as IH
  iapply stmt_goto Q _ b s hQ
  iintro !>
  iapply Hs $$ [] HP HA %hlen
  unfold typed_block stmt_block
  iintro !> ⟨HP, HA⟩
  iapply IH $$ HP HA

/-- `notypeclasses refine (tac_li_apply (lemma given … _ … _) _)` (`refine` with `typeclasses`): the lemma applied
to holes (`liLemmaApp`, the explicit arguments given in upstream's order), its unassigned holes goals before the
premise, as Coq orders them. -/
def liRefineTacLiApply (lemma : Name) (givenArgs : Array Expr := #[]) (typeclasses := false) : TacticM (List MVarId) :=
  withMainContext do
    let (h, inner) ← liLemmaApp lemma givenArgs
    liRefineCore (← liConstApp ``tac_li_apply #[h]) false typeclasses (holes := some 1) (inner := inner)

/-- The goal `envs_entails Δ (‖M‖ P)` rebuilt with `P'` (`constr:(envs_entails Δ (‖M‖ P'))`, `change_no_check`'s
argument). -/
private def liGoalWith (P' : Expr) : TacticM Expr := withMainContext do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData
  let rhs := (t.getArg! 3).consumeMData
  return mkAppN t.getAppFn (t.getAppArgs.set! 3 (mkApp rhs.appFn! P'))

/-- The hypotheses `H : pat` of upstream's `lazymatch goal with H : pat |- _`, most recent first. -/
private def liHypsWhere (p : Expr → MetaM Bool) : TacticM (Array (FVarId × Expr)) := withMainContext do
  let hs ← (← getLCtx).foldlM (init := #[]) fun acc d => do
    if d.isImplementationDetail then return acc
    let ty := (← instantiateMVars d.type).consumeMData
    if ← p ty then return acc.push (d.fvarId, ty) else return acc
  return hs.reverse

/-- automation.v:130: `liRIntroduceLetInGoal`: on `‖M‖ typed_val_expr e T`, `typed_write b e ot v ty T`,
`typed_place P l1 β1 ty1 T` or `typed_bin_op v1 P1 v2 P2 op ot1 ot2 T`, `li_let_bind T` with the goal rebuilt on
the binding; any other goal the `lazymatch`'s failure. -/
def liRIntroduceLetInGoal : TacticM Unit := withMainContext do
  let (_, rhs) ← liEntailsGoal? "liRIntroduceLetInGoal"
  let some (_, P) := liModal? rhs | liMatch #[] "liRIntroduceLetInGoal"
  let P := P.consumeMData
  unless P.isAppOfArity ``typed_val_expr 4 || P.isAppOfArity ``typed_write 8 || P.isAppOfArity ``typed_place 7
      || P.isAppOfArity ``typed_bin_op 10 do liMatch #[] "liRIntroduceLetInGoal"
  li_let_bind P.appArg! fun H => liGoalWith (mkApp P.appFn! H)

/-- The reified statement's head constructor (`W.of_stmt s`, then `lazymatch s' with | W.Assign _ _ _ _ _ => …`). -/
private def liWStmt (s : Expr) : MetaM Expr := do instantiateMVars (← W.of_stmt s)

/-- automation.v:145: `liRStmt`: the location information of a `LocInfo info s2` taken (`update_loc_info (Some
info)`, the goal changed to `s2`), else `update_loc_info None`; then on `subst_stmt xs s` the reified statement's
`W.to_stmt` (`change`), `tac_simpl_subst` through `tac_li_apply`, `simpl`, `W.to_stmt`/`W.to_expr` unfolded; else
the reified statement's constructor selects its typing lemma (`type_assign`, `type_return`, `type_if`,
`type_switch`, `type_assert`, the `Goto` chain — `type_goto_precond` with a `liFindHyp FICSyntactic` that must
progress, a `BLOCK_PRECOND bid` hint's `tac_typed_single_block_rec P` with the lookup computed, `type_goto` with the
lookup computed —, `type_exprs`, `type_skips'`, an `AssertAnnot id`'s `type_annot_stmt_assert P` from the `ASSERT_COND
id` hint, `type_annot_stmt`), `do_stmt: unknown stmt` otherwise. -/
def liRStmt : TacticM Unit := focus <| withMainContext do
  let (_, rhs) ← liEntailsGoal? "liRStmt"
  let some (_, body) := liModal? rhs | liMatch #[] "liRStmt"
  let body := body.consumeMData
  unless body.isAppOfArity ``typed_stmt 7 do liMatch #[] "liRStmt"
  let s := (body.getArg! 2).consumeMData
  if s.isAppOfArity ``RefinedC.Caesium.LocInfo 3 then
    update_loc_info (← mkAppM ``Option.some #[s.getArg! 1])
    liChangeNoCheck (← liGoalWith (mkAppN body.getAppFn (body.getAppArgs.set! 2 (s.getArg! 2))))
  else
    update_loc_info (← mkAppOptM ``Option.none #[some (mkConst ``RefinedC.Caesium.location_info)])
  withMainContext do
  let (_, rhs) ← liEntailsGoal? "liRStmt"
  let some (_, body) := liModal? rhs | liMatch #[] "liRStmt"
  let body := body.consumeMData
  let s := (body.getArg! 2).consumeMData
  if s.isAppOfArity ``RefinedC.Caesium.subst_stmt 2 then
    let s' ← liWStmt (s.getArg! 1)
    let s'' ← mkAppM ``RefinedC.Caesium.subst_stmt #[s.getArg! 0, ← mkAppM ``W.to_stmt #[s']]
    liChange ((← instantiateMVars (← getMainTarget)).replace fun e => if e == s then some s'' else none)
    discard <| liRefineTacLiApply ``tac_simpl_subst (typeclasses := true)
    liSimplTac
    liTacticCall `unfold do
      let g ← getMainGoal
      let t ← g.withContext do instantiateMVars (← g.getType)
      let t ← liUnfoldExpr liWNames t
      replaceMainGoal [← liChangeTarget g t]
  else
    let s' ← liWStmt s
    if s'.isAppOf ``W.stmt.Assign then discard <| liRefineTacLiApply ``type_assign
    else if s'.isAppOf ``W.stmt.Return then discard <| liRefineTacLiApply ``type_return
    else if s'.isAppOf ``W.stmt.IfS then discard <| liRefineTacLiApply ``type_if
    else if s'.isAppOf ``W.stmt.Switch then discard <| liRefineTacLiApply ``type_switch
    else if s'.isAppOf ``W.stmt.Assert then discard <| liRefineTacLiApply ``type_assert
    else if s'.isAppOfArity ``W.stmt.Goto 1 then
      let bid := s'.getArg! 0
      liFirst #[
        do discard <| liRefineTacLiApply ``type_goto_precond; liProgress (liFindHyp (mkConst ``FICSyntactic)),
        do
          -- lazymatch goal with H : IPROP_HINT (BLOCK_PRECOND bid) (λ _, ?P) |- _
          -- (`IPROP_HINT`'s arguments: `GF`, `A`, `B`, `a`, `P`; the section's `TypeG` instance is not among them)
          let hs ← liHypsWhere fun ty => pure (ty.isAppOfArity ``IPROP_HINT 5
            && (ty.getArg! 3).consumeMData.isAppOfArity ``BLOCK_PRECOND_HINT.BLOCK_PRECOND 1
            && ((ty.getArg! 3).consumeMData.getArg! 0).consumeMData == bid
            && (ty.getArg! 4).consumeMData.isLambda && !(ty.getArg! 4).consumeMData.bindingBody!.hasLooseBVars)
          let some (_, ty) := hs[0]? | liMatch #[] "liRStmt: BLOCK_PRECOND"
          let P := (ty.getArg! 4).consumeMData.bindingBody!
          let g :: gs ← liRefineTacLiApply ``tac_typed_single_block_rec #[P] | throwError "liRStmt: a goal expected after tac_typed_single_block_rec"
          setGoals [g]; unfold_code_marker_and_compute_map_lookup
          setGoals ((← getUnsolvedGoals) ++ gs),
        do
          let g :: gs ← liRefineTacLiApply ``type_goto | throwError "liRStmt: a goal expected after type_goto"
          setGoals [g]; unfold_code_marker_and_compute_map_lookup
          setGoals ((← getUnsolvedGoals) ++ gs)]
    else if s'.isAppOf ``W.stmt.ExprS then discard <| liRefineTacLiApply ``type_exprs
    else if s'.isAppOf ``W.stmt.SkipS then discard <| liRefineTacLiApply ``type_skips'
    else if s'.isAppOfArity ``W.stmt.AnnotStmt 4 && (s'.getArg! 2).consumeMData.isAppOfArity ``assert_annot.AssertAnnot 1 then
      let id := ((s'.getArg! 2).consumeMData.getArg! 0).consumeMData
      -- lazymatch goal with H : IPROP_HINT (ASSERT_COND id) ?P |- _
      let hs ← liHypsWhere fun ty => pure (ty.isAppOfArity ``IPROP_HINT 5
        && (ty.getArg! 3).consumeMData.isAppOfArity ``ASSERT_COND_HINT.ASSERT_COND 1
        && ((ty.getArg! 3).consumeMData.getArg! 0).consumeMData == id)
      let some (_, ty) := hs[0]? | liMatch #[] "liRStmt: ASSERT_COND"
      discard <| liRefineTacLiApply ``type_annot_stmt_assert #[ty.getArg! 4]
    else if s'.isAppOf ``W.stmt.AnnotStmt then discard <| liRefineTacLiApply ``type_annot_stmt
    else liNoMatch m!"do_stmt: unknown stmt {s}"

scoped elab (name := liRStmt_tactic) "liRStmt" : tactic => withoutRecover liRStmt

/-- automation.v:206: `liRPopLocationInfo`: on `‖M‖ pop_location_info info T a1 a2` (upstream's "don't hardcode this
for two arguments"), `update_loc_info [info; info]` and the goal changed to `T a1 a2`. -/
def liRPopLocationInfo : TacticM Unit := focus <| withMainContext do
  let (_, rhs) ← liEntailsGoal? "liRPopLocationInfo"
  let some (_, body) := liModal? rhs | liMatch #[] "liRPopLocationInfo"
  let body := body.consumeMData
  unless body.isAppOfArity ``pop_location_info 5 do liMatch #[] "liRPopLocationInfo"
  let info := body.getArg! 1
  update_loc_info (← mkAppM ``List.cons #[info, ← mkAppM ``List.cons #[info, ← mkAppOptM ``List.nil #[some (mkConst ``RefinedC.Caesium.location_info)]]])
  liChangeNoCheck (← liGoalWith (mkApp2 (body.getArg! 2) (body.getArg! 3) (body.getArg! 4)))

scoped elab (name := liRPopLocationInfo_tactic) "liRPopLocationInfo" : tactic => withoutRecover liRPopLocationInfo

/-- automation.v:214: `liRExpr`: on `‖M‖ typed_val_expr e T`, a `LocInfo info e2` taken (`update_loc_info [info]`,
the goal changed to `typed_val_expr e2 (pop_location_info info T)`; the port's `LocInfoE` is upstream's notation
for `LocInfo (B := expr)`); then the reified expression's constructor selects its typing lemma (`type_val` for
`W.Val` and `W.Loc`, `type_use`, `type_addr_of`, `type_bin_op`, `type_copy_alloc_id`, `type_un_op`, `type_cas`,
`type_call`, `type_offset_of`, `type_annot_expr`, `type_struct_init`, `type_ife`, `type_logical_and`,
`type_logical_or`, `type_skipe'`, `type_macro_expr`), `do_expr: unknown expr` otherwise. -/
def liRExpr : TacticM Unit := focus <| withMainContext do
  let (_, rhs) ← liEntailsGoal? "liRExpr"
  let some (_, body) := liModal? rhs | liMatch #[] "liRExpr"
  let body := body.consumeMData
  unless body.isAppOfArity ``typed_val_expr 4 do liMatch #[] "liRExpr"
  let e := (body.getArg! 2).consumeMData
  let locInfo? : Option (Expr × Expr) :=
    if e.isAppOfArity ``RefinedC.Caesium.LocInfo 3 then some (e.getArg! 1, e.getArg! 2)
    else if e.isAppOfArity ``RefinedC.Caesium.LocInfoE 2 then some (e.getArg! 0, e.getArg! 1) else none
  if let some (info, e2) := locInfo? then
    update_loc_info (← mkAppM ``List.cons #[info, ← mkAppOptM ``List.nil #[some (mkConst ``RefinedC.Caesium.location_info)]])
    let T' ← mkAppM ``pop_location_info #[info, body.getArg! 3]
    liChangeNoCheck (← liGoalWith (mkAppN body.getAppFn ((body.getAppArgs.set! 2 e2).set! 3 T')))
  withMainContext do
  let (_, rhs) ← liEntailsGoal? "liRExpr"
  let some (_, body) := liModal? rhs | liMatch #[] "liRExpr"
  let body := body.consumeMData
  let e := (body.getArg! 2).consumeMData
  let e' ← instantiateMVars (← W.of_expr e)
  let arms : List (Name × Name) := [
    (``W.expr.Val, ``type_val), (``W.expr.Loc, ``type_val), (``W.expr.Use, ``type_use),
    (``W.expr.AddrOf, ``type_addr_of), (``W.expr.BinOp, ``type_bin_op),
    (``W.expr.CopyAllocId, ``type_copy_alloc_id), (``W.expr.UnOp, ``type_un_op), (``W.expr.CAS, ``type_cas),
    (``W.expr.Call, ``type_call), (``W.expr.OffsetOf, ``type_offset_of), (``W.expr.AnnotExpr, ``type_annot_expr),
    (``W.expr.StructInit, ``type_struct_init), (``W.expr.IfE, ``type_ife),
    (``W.expr.LogicalAnd, ``type_logical_and), (``W.expr.LogicalOr, ``type_logical_or),
    (``W.expr.SkipE, ``type_skipe'), (``W.expr.MacroE, ``type_macro_expr)]
  match arms.find? fun (c, _) => e'.isAppOf c with
  | some (_, lemma) => discard <| liRefineTacLiApply lemma
  | none => liNoMatch m!"do_expr: unknown expr {e}"

scoped elab (name := liRExpr_tactic) "liRExpr" : tactic => withoutRecover liRExpr

/-- automation.v:249: `liRJudgement`: `typed_write` ↦ `type_write`, `typed_read` ↦ `type_read`, `typed_addr_of` ↦
`type_addr_of_place`, each through `tac_li_apply` with its `IntoPlaceCtx` hole solved by `typeclasses eauto` (the
search hook); any other goal the `lazymatch`'s failure. -/
def liRJudgement : TacticM Unit := focus <| withMainContext do
  let (_, rhs) ← liEntailsGoal? "liRJudgement"
  let some (_, body) := liModal? rhs | liMatch #[] "liRJudgement"
  let body := body.consumeMData
  let lemma ←
    if body.isAppOfArity ``typed_write 8 then pure ``type_write
    else if body.isAppOfArity ``typed_read 7 then pure ``type_read
    else if body.isAppOfArity ``typed_addr_of 4 then pure ``type_addr_of_place
    else liMatch #[] "liRJudgement"
  let [gi, gh] ← liRefineTacLiApply lemma | throwError "liRJudgement: the class hole and the premise expected"
  setGoals [gi]; liSolve liTypeclassesEauto
  setGoals [gh]

scoped elab (name := liRJudgement_tactic) "liRJudgement" : tactic => withoutRecover liRJudgement

/-- automation.v:257: `liRStep := liEnsureInvariant; try liRIntroduceLetInGoal; first [liRPopLocationInfo | liRStmt |
liRIntroduceTypedStmt | liRExpr | liRJudgement | liStep]; liSimpl` ("This does everything"). -/
def liRStep : TacticM Unit := withoutRecover <| focus <| withMainContext do
  liEnsureInvariant
  liTry liRIntroduceLetInGoal
  liFirst #[liRPopLocationInfo, liRStmt, liRIntroduceTypedStmt, liRExpr, liRJudgement, liStep]
  liAllGoals liSimpl

scoped elab (name := liRStep_tactic) "liRStep" : tactic => withoutRecover liRStep

/-- automation.v:269: `liRStepUntil id` (`open_constr(id)`): `liRStep` repeated while the goal's main term is not
`id` applied to up to sixteen arguments — the pattern's holes matching anything, as Ltac's evars in a bound term do,
without being assigned (`withoutModifyingState`), the match at reducible transparency — then `try unify P id`
(assigning) and `liShow`. -/
def liRStepUntil (id : Expr) : TacticM Unit := focus <| do
  let mainTerm? : TacticM (Option Expr) := withMainContext do
    let t := (← instantiateMVars (← getMainTarget)).consumeMData
    unless t.isAppOfArity ``Entails' 4 do return none
    return (liModal? (t.getArg! 3)).map (·.2.consumeMData)
  let matches? (P : Expr) : TacticM Bool := do
    for k in [0:17] do
      if P.getAppNumArgs ≥ k then
        if ← withoutModifyingState (withReducible (isDefEq (P.getBoundedAppFn k) id)) then return true
    return false
  -- the match and the unification in the goal's context (run outside it, the match meets the goal's
  -- variables as unknown once a `LET_GOAL` is introduced — a host internal error)
  liRepeat <| withMainContext do
    match ← mainTerm? with
    | some P => if ← matches? P then liFail 0 "liRStepUntil: the pattern is reached" else liRStep
    | none => liRStep
  liTry <| withMainContext do
    let some P ← mainTerm? | liNoMatch m!"liRStepUntil: not a proof-mode goal"
    unless ← withAssignableSyntheticOpaque (isDefEq P id) do liNoMatch m!"liRStepUntil: no unification"
  liShow

/-- The pattern `id` of `liRStepUntil id` (Coq's `open_constr(id)`: every hole an evar, the `typeG` instance's
included): elaborated against the type of the goal's right-hand side where the goal is a proof-mode one (`IProp
GF`), so that the host's instance holes are determined, as upstream's are by the later `unify`. -/
scoped syntax (name := liRStepUntil_tactic) "liRStepUntil " term : tactic
elab_rules : tactic
  | `(tactic| liRStepUntil $t:term) => withMainContext do
    let expected? ← do
      let t := (← instantiateMVars (← getMainTarget)).consumeMData
      if t.isAppOfArity ``Entails' 4 then pure (some (← inferType (t.getArg! 3))) else pure none
    -- the holes natural metavariables, matched and later unified as Coq's evars are (`elabTermWithHoles` would make
    -- them synthetic-opaque goals, which no match assigns)
    liRStepUntil (← Term.withoutErrToSorry <| Tactic.elabTerm t expected?)

end RefinedC.Typing
