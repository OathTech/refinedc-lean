import AilSyntax
import AilTypesAux
import GenTypes
import Ctype
import CerbLocation
/-!
# RefinedCFrontend.ExtraAnalysis — RefinedC's extra analyses (`frontend/warn.ml`), in two forms

RefinedC's frontend runs two analyses over the typed Ail and prints a warning: "a function call potentially introduces
non-determinism" and "the address of a block-scoped variable may be escaping". The translation then goes ahead, and the
generated program evaluates every expression in one order and keeps every local alive until the function returns. A
proof about that program says nothing about a C program whose result depends on the other order, or which uses a dead
local.

The frontend has two modes (`--compat`, frontend/NORMALISATION.md "Two modes").

- The upstream-compatible mode runs `warn.ml` as it is and prints its warnings: `upstreamWarnings`, the last section.
- The default mode runs the stricter analyses of the first three sections, and each finding is a refusal
  (`AilToCoq.translate` raises the first; `defaultModeRefuses` is the one switch between refusing and warning). They
  keep `warn.ml`'s domains (an object is a named variable or "anything"; a pointer is tracked through direct
  assignments only). Where `warn.ml` is silent on a construct that can hide the effect it looks for, they are not;
  each such place is marked "closed". The third analysis, on jumps and repeated declarations, has no counterpart in
  `warn.ml`.
-/

namespace RefinedCFrontend.ExtraAnalysis

abbrev AilExpr := expression genTypeCategory
abbrev AilStmt := statement genTypeCategory
abbrev Loc := CerbLocation.Loc
/-- A refusal or a warning: where, and the message. -/
abbrev Finding := Loc × String

/-- The one switch of the default mode: `true`, a finding of the default mode's analyses refuses the source; `false`,
every finding is printed as a warning and the translation goes ahead. The upstream-compatible mode does not read it:
there the analyses are `warn.ml`'s and always warn. -/
def defaultModeRefuses : Bool := true

private def node : AilExpr → expression_ genTypeCategory
  | .AnnotatedExpression _ _ _ e => e

private def locOf : AilExpr → Loc
  | .AnnotatedExpression _ _ loc _ => loc

/-! ## Unspecified evaluation order (`warn.ml`: `taint_expr`, `taints_of_functions`, `may_alias`) -/

/-- What an lvalue may designate: a named variable, or anything. -/
inductive Obj where
  | var (s : sym)
  | wild
  deriving BEq

inductive Taint where
  | load (o : Obj)
  | store (o : Obj)
  | call (f : sym)
  | callWild
  deriving BEq

/-- `points_to` with `warn.ml`'s pointer table empty, as it is when `taints_of_functions` runs: a variable, a member
of one, `*&x`; every other lvalue (a dereference, an element, `p->f`) is anything. A compound or string literal is an
object of its own. -/
private partial def designates (e : AilExpr) : List Obj :=
  match node e with
  | .AilEident s => [.var s]
  | .AilEmemberof a _ | .AilEannot _ a | .AilEatomic a => designates a
  | .AilEunary .Indirection (.AnnotatedExpression _ _ _ (.AilEunary .Address a)) => designates a
  | .AilEcompound .. | .AilEstr _ => []
  | _ => [.wild]

/-- Operands whose relative order C leaves unspecified, with what each may do. -/
structure Race where
  loc : Loc
  what : String
  operands : List (List Taint)

structure TaintState where
  races : Array Race := #[]
  /-- variables whose address is taken (`&x`, `&x.f`, the decay of an array `x`) -/
  addressed : List sym := []

abbrev TaintM := StateM TaintState

private def race (loc : Loc) (what : String) (operands : List (List Taint)) : TaintM Unit :=
  if (operands.filter (!·.isEmpty)).length < 2 then pure ()
  else modify fun st => { st with races := st.races.push { loc, what, operands } }

private def isStore : Taint → Bool
  | .store _ => true
  | _ => false

/-- `is_unseq` (unused in `warn.ml`, whose `taint_expr` treats `&&`, `||` and the comma as unsequenced too). -/
private def isUnseq : binaryOperator → Bool
  | .Comma | .And0 | .Or0 => false
  | _ => true

mutual
/-- `taint_expr`. Closed: an lvalue conversion also carries what computing the lvalue does (`*f()`), `x++` is a store,
the arguments of a call and the initialisers of an aggregate are unsequenced among themselves, and so are the two
sides of an assignment. -/
private partial def taint (e : AilExpr) : TaintM (List Taint) := do
  let loc := locOf e
  match node e with
  | .AilErvalue a => pure ((designates a).map .load ++ (← taint a))
  | .AilEoffsetof .. | .AilEbuiltin _ | .AilEstr _ | .AilEconst _ | .AilEident _ | .AilEsizeof .. | .AilEalignof ..
  | .AilEreg_load _ | .AilEunion _ _ none => pure []
  | .AilEunary op a =>
    let objs := designates a
    match op with
    | .PostfixIncr | .PostfixDecr => pure (objs.map .store ++ objs.map .load ++ (← taint a))
    | .Address =>
      modify fun st => { st with addressed := objs.filterMap (fun | .var s => some s | .wild => none) ++ st.addressed }
      taint a
    | _ => taint a
  | .AilEarray_decay a =>
    modify fun st => { st with addressed := (designates a).filterMap (fun | .var s => some s | .wild => none) ++ st.addressed }
    taint a
  | .AilEcast _ _ a | .AilEassert a | .AilEcompound _ _ a | .AilEmemberof a _ | .AilEmemberofptr a _
  | .AilEsizeof_expr a | .AilEannot _ a | .AilEva_start a _ | .AilEva_arg a _ | .AilEva_end a | .AilEprint_type a
  | .AilEbmc_assume a | .AilEfunction_decay a | .AilEunion _ _ (some a) | .AilEatomic a => taint a
  | .AilEbinary a op b =>
    let ta ← taint a
    let tb ← taint b
    if isUnseq op then race loc "the operands of a binary operator" [ta, tb]
    pure (ta ++ tb)
  | .AilEassign a b | .AilEcompoundAssign a _ b =>
    let ta ← taint a
    let tb ← taint b
    race loc "the two sides of an assignment" [ta, tb]
    let own := (designates a).map .store
    -- the assignment's store follows the operands' values, not their side effects (`i = i++`)
    race loc "an assignment and a side effect of its operands" [own, (ta ++ tb).filter isStore]
    pure (own ++ ta ++ tb)
  | .AilEcond a none c => pure ((← taint a) ++ (← taint c))
  | .AilEcond a (some b) c => pure ((← taint a) ++ (← taint b) ++ (← taint c))
  | .AilEcall f args =>
    let (callee, tf) ← match node f with
      | .AilEfunction_decay (.AnnotatedExpression _ _ _ (.AilEident s)) => pure (Taint.call s, [])
      | _ => pure (Taint.callWild, ← taint f)
    let ts ← args.mapM taint
    race loc "the arguments of a call" (tf :: ts)
    pure (callee :: tf ++ ts.flatten)
  | .AilEgeneric a _ gas =>
    let ts ← gas.mapM fun | .AilGAtype _ _ x | .AilGAdefault x => taint x
    pure ((← taint a) ++ ts.flatten)
  | .AilEarray _ _ xs =>
    let ts ← xs.filterMapM fun x => x.mapM taint
    race (xs.filterMap id |>.head?.map locOf |>.getD loc) "the initialisers of an aggregate" ts
    pure ts.flatten
  | .AilEstruct _ xs =>
    let ts ← xs.filterMapM fun (_, x) => x.mapM taint
    -- the desugarer's own node has no source position: the first initialiser's
    race (xs.filterMap (·.2) |>.head?.map locOf |>.getD loc) "the initialisers of an aggregate" ts
    pure ts.flatten
  | .AilEva_copy a b => pure ((← taint a) ++ (← taint b))
  -- the translator refuses these; nothing is known of what they do
  | .AilEgcc_statement .. | .AilEinvalid .. | .AilElabel_addressGNU _ => pure [.callWild]

/-- `fold_stmt` of `taints_of_functions`. -/
private partial def taintStmt (s : AilStmt) : TaintM (List Taint) := do
  let all (ss : List AilStmt) : TaintM (List Taint) := do pure (← ss.mapM taintStmt).flatten
  match s.node with
  | .AilSskip | .AilSbreak | .AilScontinue | .AilSreturnVoid | .AilSgoto _ => pure []
  | .AilSexpr e | .AilSreturn e | .AilSreg_store _ e => taint e
  | .AilSblock _ ss | .AilSpar ss => all ss
  | .AilSif e a b => pure ((← taint e) ++ (← taintStmt a) ++ (← taintStmt b))
  | .AilSwhile e a _ | .AilSdo a e _ | .AilSswitch e a => pure ((← taint e) ++ (← taintStmt a))
  | .AilScase _ a | .AilScase_rangeGNU _ _ a | .AilSdefault a | .AilSlabel _ a _ | .AilSmarker _ a => taintStmt a
  | .AilSdeclaration xs => do pure (← xs.filterMapM fun (_, e) => e.mapM taint).flatten
end

/-- `resolve_calls`: a call is what its callee may do; a function with no definition here, or a call through a
pointer, may store anywhere. -/
private def resolve (summaries : List (sym × List Taint)) (ts : List Taint) : List Taint :=
  ts.flatMap fun
    | .call f => (summaries.lookup f).getD [.store .wild]
    | .callWild => [.store .wild]
    | t => [t]

/-- `may_alias`. `privates` are the current function's variables whose address is never taken: no pointer designates
one, so "anything" does not include it (a departure from `warn.ml`, where it does). -/
private def mayAlias (privates : List sym) (xs ys : List Taint) : Bool :=
  let objs : Obj → Obj → Bool
    | .wild, .wild => true
    | .wild, .var s | .var s, .wild => !privates.contains s
    | .var s, .var t => s == t
  xs.any fun x => ys.any fun y =>
    match x, y with
    | .store a, .store b | .store a, .load b | .load a, .store b => objs a b
    | _, _ => false

/-- The variables declared in the blocks of a function body. -/
private partial def localsOf (s : AilStmt) : List sym :=
  match s.node with
  | .AilSblock bs ss => bs.map (·.1) ++ ss.flatMap localsOf
  | .AilSpar ss => ss.flatMap localsOf
  | .AilSif _ a b => localsOf a ++ localsOf b
  | .AilSwhile _ a _ | .AilSdo a _ _ | .AilSswitch _ a | .AilScase _ a | .AilScase_rangeGNU _ _ a
  | .AilSdefault a | .AilSlabel _ a _ | .AilSmarker _ a => localsOf a
  | _ => []

/-- The unsequenced operands of the unit's translated functions that may interfere. `skip` names the functions whose
bodies are not translated. `warn.ml` resolves a call one level deep; here a function's effects are closed over its
callees, and only its effects on globals and through pointers are a caller's concern. -/
def unsequenced (name : sym → String) (sigma : sigma genTypeCategory) (skip : List String) : List Finding := Id.run do
  let globals := sigma.declarations.filterMap fun (s, (_, _, d)) =>
    match d with | .Decl_object .. => some s | _ => none
  let bodies := sigma.function_definitions.map fun (f, (_, _, _, params, body)) =>
    let (ts, st) := (taintStmt body).run {}
    (f, params, body, ts.eraseDups, st)
  let visible : Taint → Bool
    | .load (.var s) | .store (.var s) => globals.contains s
    | _ => true
  let direct := bodies.map fun (f, _, _, ts, _) => (f, ts.filter visible)
  let mut summaries := direct.map fun (f, ts) => (f, ts.filter fun | .call _ | .callWild => false | _ => true)
  for _ in [0:direct.length + 1] do
    summaries := direct.map fun (f, ts) => (f, ((resolve summaries ts).filter visible).eraseDups)
  let mut findings : List Finding := []
  for (f, params, body, _, st) in bodies do
    if skip.contains (name f) then continue
    let locals := params ++ localsOf body
    let privates := locals.filter (!st.addressed.contains ·)
    for r in st.races do
      let ops := (r.operands.map (resolve summaries)).filter (!·.isEmpty)
      let clash := (List.range ops.length).any fun i => (List.range i).any fun j =>
        mayAlias privates ops[i]! ops[j]!
      if clash then
        findings := findings ++ [(r.loc, s!"Forbidden: unspecified evaluation order: C does not say in which order {r.what} are evaluated, and one may modify an object that another reads or modifies. The translation fixes one order, so a proof would not hold for a compiler that chooses the other. Evaluate them in separate statements.")]
  return findings

/-! ## The address of a block-scoped variable (`warn.ml`: `points_to`, `gt_pointsto`, `warn_file`) -/

/-- `pointsto`. A block scope is its nesting depth (the parameters are depth 0, the body 1). -/
inductive Pt where
  | current (s : sym)
  | outer (depth : Nat) (s : sym)
  | funptr (s : sym)
  | global (s : sym)
  | wild
  | ptrval (p : Pt)
  deriving BEq

structure EscEnv where
  globals : List sym
  functions : List sym
  isPointer : AilExpr → Bool
  /-- innermost first -/
  scopes : List (Nat × List sym)
  /-- `warn.ml` as it is (the upstream-compatible mode): none of the places marked "closed" below -/
  asUpstream : Bool := false

structure EscState where
  /-- `ptr_taints`: what has been stored in each pointer variable, in the order the statements are met -/
  taints : List (sym × List Pt) := []
  findings : Array (Loc × sym) := #[]
  /-- `asUpstream`: the assignments `warn.ml` warns at -/
  warned : Array Loc := #[]

abbrev EscM := StateM EscState

private def Pt.strip : Pt → Pt
  | .ptrval p => p.strip
  | p => p

private def Pt.sym? : Pt → Option sym
  | .current s | .outer _ s | .global s => some s
  | _ => none

/-- `classify`. -/
private def classify (env : EscEnv) (s : sym) : Pt :=
  if env.globals.contains s then .global s
  else if env.functions.contains s then .funptr s
  else match env.scopes with
    | [] => .wild
    | (_, here) :: rest =>
      if here.contains s then .current s
      else match rest.find? (·.2.contains s) with
        | some (d, _) => .outer d s
        | none => .wild

/-- `gt_pointsto x y`: the object `x` outlives the object `y`. -/
private def outlives (x y : Pt) : Bool :=
  match x, y.strip with
  | .current _, _ => false
  | .outer n _, .outer m _ => n < m
  | .funptr _, _ | _, .funptr _ => false
  | .global _, .current _ | .global _, .outer .. | .outer .., .current _ => true
  | _, .wild => false
  | .wild, _ => true
  | _, _ => false

/-- `get_ptr_taints`: a pointer nothing was recorded for may hold anything. Closed: `warn.ml` keeps the last
variable's entry only (its fold replaces the accumulator). -/
private def storedIn (asUpstream : Bool) (xs : List Pt) : EscM (List Pt) := do
  let st ← get
  let entry (s : sym) := (st.taints.lookup s).getD [.wild]
  if asUpstream then
    pure (xs.foldl (fun acc x => match x.sym? with | some s => entry s | none => acc) [])
  else
    pure (xs.flatMap fun x => match x.sym? with
      | some s => entry s
      | none => [])

/-- `points_to`. Closed: the decay of an array is its address (`warn.ml` gives nothing for it). As in `warn.ml`, a
call's result points to nothing known. -/
private partial def pointsTo (env : EscEnv) (top : AilExpr) : EscM (List Pt) :=
  let isLvalue := match top with
    | .AnnotatedExpression (.GenLValueType ..) _ _ _ => true
    | _ => false
  let rec aux (e : AilExpr) : EscM (List Pt) := do
    let allPtrval (xs : List Pt) := !xs.isEmpty && xs.all fun | .ptrval _ => true | _ => false
    match node e with
    | .AilEident s => pure [classify env s]
    | .AilEunary .Address a => pure ((← aux a).map .ptrval)
    | .AilEarray_decay a => if env.asUpstream then pure [] else pure ((← aux a).map .ptrval)
    | .AilEunary .Indirection a =>
      let pts ← aux a
      let deref := pts.filterMap fun | .ptrval p => some p | _ => none
      -- (`warn.ml` builds this list by consing: reversed, which its `get_ptr_taints` can see)
      let deref := if env.asUpstream then deref.reverse else deref
      if env.isPointer e then
        if allPtrval pts then storedIn env.asUpstream deref else pure [.wild]
      else if isLvalue then pure (if allPtrval pts then deref else [.wild])
      else pure deref
    | .AilEunary _ a | .AilEcast _ _ a | .AilEmemberof a _ | .AilEmemberofptr a _ | .AilEannot _ a
    | .AilEprint_type a | .AilEbmc_assume a | .AilEatomic a => aux a
    | .AilErvalue a => if env.isPointer a then do storedIn env.asUpstream (← aux a) else pure []
    | .AilEbinary a _ b => pure ((← aux a) ++ (← aux b))
    | .AilEassign _ b | .AilEcompoundAssign _ _ b => aux b
    | .AilEcond _ none c => aux c
    | .AilEcond _ (some b) c => pure ((← aux b) ++ (← aux c))
    | _ => pure []
  aux top

private def record (targets : List Pt) (stored : List Pt) : EscM Unit :=
  for t in targets do
    if let some s := t.sym? then
      modify fun st => { st with taints := (s, stored ++ (st.taints.lookup s).getD []) :: st.taints.filter (·.1 != s) }

mutual
/-- `aux_expr`: at an assignment, what the right side may point to must not die before what the left side
designates. -/
private partial def escExpr (env : EscEnv) (e : AilExpr) : EscM Unit := do
  let self := escExpr env
  match node e with
  | .AilEassign a b | .AilEcompoundAssign a _ b =>
    let xs ← pointsTo env a
    let ys ← pointsTo env b
    record xs ys
    if env.asUpstream then
      if xs.any fun x => ys.any fun y => outlives x y then
        modify fun st => { st with warned := st.warned.push (locOf e) }
    else
      for x in xs do
        for y in ys do
          if outlives x y then
            if let some s := y.strip.sym? then modify fun st => { st with findings := st.findings.push (locOf e, s) }
      -- closed: `warn.ml` stops here; an assignment's operands can hold another
      self a
      self b
  | .AilEunary _ a | .AilEcast _ _ a | .AilEassert a | .AilEcompound _ _ a | .AilEmemberof a _ | .AilEmemberofptr a _
  | .AilEsizeof_expr a | .AilEannot _ a | .AilEva_start a _ | .AilEva_arg a _ | .AilEva_end a | .AilEprint_type a
  | .AilEbmc_assume a | .AilErvalue a | .AilEarray_decay a | .AilEfunction_decay a | .AilEatomic a
  | .AilEunion _ _ (some a) => self a
  | .AilEbinary a _ b | .AilEva_copy a b => do self a; self b
  | .AilEcond a b c => do self a; if let some b := b then self b; self c
  | .AilEcall f args => do self f; args.forM self
  | .AilEgeneric a _ gas => do self a; gas.forM fun | .AilGAtype _ _ x | .AilGAdefault x => self x
  | .AilEarray _ _ xs => xs.forM fun x => do if let some x := x then self x
  | .AilEstruct _ xs => xs.forM fun (_, x) => do if let some x := x then self x
  | _ => pure ()

/-- `aux` of `warn_file`. -/
private partial def escStmt (env : EscEnv) (depth : Nat) (s : AilStmt) : EscM Unit := do
  let self := escStmt env depth
  match s.node with
  | .AilSexpr e | .AilSreturn e | .AilSreg_store _ e => escExpr env e
  | .AilSblock bs ss =>
    let env := { env with scopes := (depth, bs.map (·.1)) :: env.scopes }
    ss.forM (escStmt env (depth + 1))
  | .AilSif e a b => do escExpr env e; self a; self b
  | .AilSwhile e a _ => do self a; escExpr env e
  | .AilSdo a e _ | .AilSswitch e a => do escExpr env e; self a
  | .AilScase _ a | .AilScase_rangeGNU _ _ a | .AilSdefault a | .AilSlabel _ a _ | .AilSmarker _ a => self a
  | .AilSdeclaration xs =>
    for (x, init) in xs do
      if let some e := init then
        record [.current x] (← pointsTo env e)
        escExpr env e
  | .AilSpar ss => ss.forM self
  | _ => pure ()
end

/-- Assignments that may store the address of a block-scoped variable where it outlives the variable. -/
def escapes (name : sym → String) (isPointer : AilExpr → Bool) (sigma : sigma genTypeCategory) (skip : List String) :
    List Finding := Id.run do
  let decls (p : declaration → Bool) := sigma.declarations.filterMap fun (s, (_, _, d)) => if p d then some s else none
  let env : EscEnv := { isPointer, scopes := [],
                        globals := decls (· matches .Decl_object ..), functions := decls (· matches .Decl_function ..) }
  let mut findings : List Finding := []
  for (f, (_, _, _, params, body)) in sigma.function_definitions do
    if skip.contains (name f) then continue
    let ((), st) := (escStmt { env with scopes := [(0, params)] } 1 body).run {}
    -- `warn.ml` also warns for a parameter and a local of the outermost block. Those die when the function returns,
    -- and so they do in the translation: only a local of a nested block is kept longer than C keeps it.
    let outermost : List sym := match body.node with | .AilSblock bs _ => bs.map fun b => b.1 | _ => []
    let nested := (localsOf body).filter (!outermost.contains ·)
    findings := findings ++ (st.findings.toList.filter fun (_, s) => nested.contains s).map fun (loc, s) =>
      (loc, s!"Forbidden: the address of the block-scoped variable [{name s}] may escape its block here. In C [{name s}] dies at the end of its block; the translation keeps every local until the function returns, so a use through this pointer after the block would be proved. Declare [{name s}] in the block where the pointer lives.")
  return findings

/-! ## Jumps past a declaration, and declarations passed again (no counterpart in `warn.ml`)

The translation allocates every local once, at function entry, and a declaration without an initialiser is no
statement at all. In C a declaration reached again makes a new object with an indeterminate value, and a jump into a
variable's scope past its declaration leaves it indeterminate. In the translation the variable has the value an
earlier pass left. In a loop body that value reaches the next iteration only through the loop's annotations
(`reentered`). -/

/-- The variables an expression names. -/
private partial def names (e : AilExpr) : List sym :=
  match node e with
  | .AilEident s => [s]
  | .AilEunary _ a | .AilEcast _ _ a | .AilEassert a | .AilEcompound _ _ a | .AilEmemberof a _ | .AilEmemberofptr a _
  | .AilEsizeof_expr a | .AilEannot _ a | .AilEva_start a _ | .AilEva_arg a _ | .AilEva_end a | .AilEprint_type a
  | .AilEbmc_assume a | .AilErvalue a | .AilEarray_decay a | .AilEfunction_decay a | .AilEatomic a
  | .AilEunion _ _ (some a) => names a
  | .AilEbinary a _ b | .AilEassign a b | .AilEcompoundAssign a _ b | .AilEva_copy a b => names a ++ names b
  | .AilEcond a b c => names a ++ (b.map names).getD [] ++ names c
  | .AilEcall f args => names f ++ args.flatMap names
  | .AilEgeneric a _ gas => names a ++ gas.flatMap fun | .AilGAtype _ _ x | .AilGAdefault x => names x
  | .AilEarray _ _ xs => xs.flatMap fun x => (x.map names).getD []
  | .AilEstruct _ xs => xs.flatMap fun (_, x) => (x.map names).getD []
  | _ => []

structure JumpState where
  /-- statements are numbered in source order -/
  next : Nat := 0
  /-- the variables whose declaration has been passed, in the enclosing blocks -/
  scope : List sym := []
  labels : List (sym × Nat × List sym) := []
  gotos : List (sym × Nat × List sym × Loc) := []
  /-- a `case` or `default`: its statement, the variables in scope there but not at its `switch` -/
  cases : List (Nat × List sym × Loc) := []
  /-- declarations without an initialiser -/
  bare : List (sym × Nat × Loc) := []
  uses : List (sym × Nat) := []
  /-- the enclosing `switch` statements: the statement, the variables in scope there -/
  switches : List (Nat × List sym) := []
  /-- a `while` or `do` loop: its location, whether it is a `do`, the first statement of its body, the first after -/
  loops : List (Loc × Bool × Nat × Nat) := []
  /-- a statement control can jump to, and the statement that jumps: a label and a `goto` to it, a `case` or
  `default` and its `switch` -/
  entries : List (Nat × Nat) := []

private partial def jumps (s : AilStmt) : StateM JumpState Unit := do
  let here := (← get).next
  modify fun st => { st with next := st.next + 1 }
  let use (e : AilExpr) : StateM JumpState Unit :=
    modify fun st => { st with uses := (names e).map (·, here) ++ st.uses }
  let label (body : AilStmt) : StateM JumpState Unit := do
    modify fun st => match st.switches with
      | (switch, outside) :: _ => { st with cases := (here, st.scope.filter (!outside.contains ·), s.loc) :: st.cases,
                                            entries := (here, switch) :: st.entries }
      | [] => st
    jumps body
  match s.node with
  | .AilSexpr e | .AilSreturn e | .AilSreg_store _ e => use e
  | .AilSblock _ ss | .AilSpar ss =>
    let scope := (← get).scope
    ss.forM jumps
    modify fun st => { st with scope }
  | .AilSdeclaration xs =>
    for (x, init) in xs do
      if let some e := init then use e
      modify fun st => { st with scope := x :: st.scope, bare := if init.isNone then (x, here, s.loc) :: st.bare else st.bare }
  | .AilSlabel l a _ =>
    modify fun st => { st with labels := (l, here, st.scope) :: st.labels }
    jumps a
  | .AilSgoto l => modify fun st => { st with gotos := (l, here, st.scope, s.loc) :: st.gotos }
  | .AilSif e a b => do use e; jumps a; jumps b
  | .AilSwhile e a _ | .AilSdo a e _ =>
    use e
    jumps a
    modify fun st => { st with loops := (s.loc, s.node matches .AilSdo .., here + 1, st.next) :: st.loops }
  | .AilSswitch e a =>
    use e
    modify fun st => { st with switches := (here, st.scope) :: st.switches }
    jumps a
    modify fun st => { st with switches := st.switches.drop 1 }
  | .AilScase _ a | .AilScase_rangeGNU _ _ a | .AilSdefault a => label a
  | .AilSmarker _ a => jumps a
  | _ => pure ()

/-- Refused: a `goto` or a `switch` that enters a variable's scope past its declaration, when the variable is named
at or after the target or the target lies between a label and a later `goto` to it; a declaration without an
initialiser between a label and a later `goto` to it; and a declaration without an initialiser in the body of a loop
whose annotations carry the variable's value from one iteration to the next.

`annotated` is what the translation read on each `while` and `do` statement: its location, whether it is annotated
`rc::block`, and the variables its `rc::inv_vars` names. At a loop head the proof keeps what the annotations state
and nothing else, and a local they do not name is uninitialised there, as in C. Two annotations keep more:

- `rc::inv_vars` that names the variable;
- `rc::block`, which keeps everything that holds when the head is first reached. That is before the declaration in a
  `while` or `for` loop entered at its head. It is after the declaration in a `do` loop, whose head is its condition,
  and in a loop whose body is entered by a `goto` or a `case` from outside it. -/
def reentered (name : sym → String) (sigma : sigma genTypeCategory) (skip : List String)
    (annotated : List (Loc × Bool × List String)) : List Finding := Id.run do
  let mut findings : List Finding := []
  for (f, (_, _, _, _, body)) in sigma.function_definitions do
    if skip.contains (name f) then continue
    let ((), st) := (jumps body).run {}
    -- the statements between a label and a later goto to it: control can pass them again
    let again := st.gotos.filterMap fun (l, at_, _, _) =>
      (st.labels.lookup l).bind fun (target, _) => if target ≤ at_ then some (target, at_) else none
    let repeated (n : Nat) := again.any fun (first, last) => first ≤ n && n ≤ last
    let entered := st.cases.reverse ++ st.gotos.reverse.filterMap fun (l, _, scope, loc) =>
      (st.labels.lookup l).map fun (target, inScope) => (target, inScope.filter (!scope.contains ·), loc)
    for (target, bypassed, loc) in entered do
      if let some x := bypassed.find? fun x => repeated target || st.uses.any fun (y, n) => y == x && target ≤ n then
        findings := findings ++ [(loc, s!"Forbidden: this jump enters the scope of [{name x}] past its declaration, and [{name x}] may be used after it. C leaves [{name x}] indeterminate there; in the translation it has the value an earlier pass left. Declare [{name x}] before the jump, or put its scope in a block of its own.")]
    let gotos := st.gotos.filterMap fun (l, at_, _, _) => (st.labels.lookup l).map fun (target, _) => (target, at_)
    for (x, at_, loc) in st.bare.reverse do
      let advice := s!"C makes [{name x}] indeterminate each time its declaration is reached; in the translation it keeps the value of the iteration before. Give [{name x}] an initialiser, or declare it before the loop."
      -- the loops whose body holds the declaration, at any depth, and what their annotations keep
      let around := st.loops.filter fun (_, _, first, after) => first ≤ at_ && at_ < after
      let kept := around.flatMap fun (l, isDo, first, after) =>
        let within (n : Nat) := first ≤ n && n < after
        let entered := (gotos ++ st.entries).any fun (target, from_) => within target && !within from_
        (annotated.filter (·.1 == l)).map fun (_, block, named) => (named.contains (name x), block && (isDo || entered))
      if kept.any (·.1) then
        findings := findings ++ [(loc, s!"Forbidden: [{name x}] is declared without an initialiser in the body of a loop whose rc::inv_vars names it, so the invariant carries its value into the next iteration. {advice}")]
      else if kept.any (·.2) then
        findings := findings ++ [(loc, s!"Forbidden: [{name x}] is declared without an initialiser in the body of a loop annotated rc::block whose head is first reached after the declaration (a do loop, or a loop whose body is entered by a jump), so rc::block carries its value into the next iteration. {advice}")]
      if repeated at_ then
        findings := findings ++ [(loc, s!"Forbidden: [{name x}] is declared without an initialiser between a label and a later goto to that label. C makes [{name x}] indeterminate each time its declaration is passed; in the translation it keeps the value of the pass before. Give [{name x}] an initialiser, or declare it before the label.")]
  return findings

/-! ## `warn.ml` as it is: the warnings of the upstream-compatible mode

Nothing above is used here except the escape analysis with `asUpstream` set, which removes its three "closed" places
(the decay of an array, the union in `get_ptr_taints`, the walk into an assignment's operands) and its restriction to
locals of nested blocks. What is kept that `warn.ml` does not have, and why:

- `AilSmarker` is walked through and an Ail node the translation refuses contributes nothing, where `warn.ml` stops
  on `assert false` or a panic: the port's Ail has markers, and the translation gives the refusal.
- Calls are resolved until none remains. `warn.ml` resolves two levels (`resolve_calls`, `resolve_calls2`) and
  `may_alias` then fails an assertion on a call that is left (a callee three calls deep).
  Wherever `warn.ml` ends without that failure the answer is the same.
- An identifier no scope holds is "anything", where `classify` fails an assertion.
-/

/-- `taint`. -/
inductive UTaint where
  | load (p : Pt)
  | store (p : Pt)
  | call (f : sym)
  | callWild
  deriving BEq

/-- `potential_races`. -/
abbrev RaceM := StateM (Array (Loc × List UTaint × List UTaint))

/-- `taint_expr`, with `points_to` over the empty `ptr_taints` it has when `taints_of_functions` runs. Operands are
visited in the order OCaml evaluates them (right to left), which is the order of the warnings. -/
private partial def taintU (env : EscEnv) (e : AilExpr) : RaceM (List UTaint) := do
  let self := taintU env
  let pts (x : AilExpr) : List Pt := ((pointsTo env x).run {}).1
  match node e with
  | .AilErvalue a => pure ((pts a).map .load)
  | .AilEunary _ a | .AilEcast _ _ a | .AilEassert a | .AilEcompound _ _ a | .AilEmemberof a _ | .AilEmemberofptr a _
  | .AilEsizeof_expr a | .AilEannot _ a | .AilEva_start a _ | .AilEva_arg a _ | .AilEva_end a | .AilEprint_type a
  | .AilEbmc_assume a | .AilEarray_decay a | .AilEfunction_decay a | .AilEunion _ _ (some a) | .AilEatomic a => self a
  | .AilEbinary a _ b =>
    let tb ← self b
    let ta ← self a
    if ta.isEmpty then pure tb
    else if tb.isEmpty then pure ta
    else
      modify (·.push (locOf e, ta, tb))
      pure (ta ++ tb)
  | .AilEassign a b | .AilEcompoundAssign a _ b =>
    let tb ← self b
    let ta ← self a
    pure ((pts a).map .store ++ ta ++ tb)
  | .AilEcond a none c => do let tc ← self c; pure ((← self a) ++ tc)
  | .AilEcond a (some b) c => do let tc ← self c; let tb ← self b; pure ((← self a) ++ tb ++ tc)
  | .AilEcall f args =>
    let callee := match node f with
      | .AilEfunction_decay (.AnnotatedExpression _ _ _ (.AilEident s)) => UTaint.call s
      | _ => UTaint.callWild
    pure (callee :: (← args.mapM self).flatten)
  | .AilEgeneric a _ gas =>
    let ts ← gas.mapM fun | .AilGAtype _ _ x | .AilGAdefault x => self x
    pure ((← self a) ++ ts.flatten)
  | .AilEarray _ _ xs => do pure (← xs.filterMapM fun x => x.mapM self).flatten
  | .AilEstruct _ xs => do pure (← xs.filterMapM fun (_, x) => x.mapM self).flatten
  | .AilEva_copy a b => do let tb ← self b; pure ((← self a) ++ tb)
  | _ => pure []

/-- `fold_stmt` of `taints_of_functions`. -/
private partial def taintStmtU (env : EscEnv) (depth : Nat) (s : AilStmt) : RaceM (List UTaint) := do
  let self := taintStmtU env depth
  match s.node with
  | .AilSexpr e | .AilSreturn e | .AilSreg_store _ e => taintU env e
  | .AilSblock bs ss =>
    let env := { env with scopes := (depth, bs.map (·.1)) :: env.scopes }
    pure (← ss.mapM (taintStmtU env (depth + 1))).flatten
  | .AilSpar ss => do pure (← ss.mapM self).flatten
  | .AilSif e a b => pure ((← taintU env e) ++ (← self a) ++ (← self b))
  | .AilSwhile e a _ | .AilSdo a e _ | .AilSswitch e a => pure ((← taintU env e) ++ (← self a))
  | .AilScase _ a | .AilScase_rangeGNU _ _ a | .AilSdefault a | .AilSlabel _ a _ | .AilSmarker _ a => self a
  | .AilSdeclaration xs => do pure (← xs.filterMapM fun (_, e) => e.mapM (taintU env)).flatten
  | _ => pure []

/-- `may_alias`, after the calls are resolved. -/
private def mayAliasU (xs ys : List UTaint) : Bool :=
  let objs : Pt → Pt → Bool
    | .wild, _ | _, .wild => true
    | .current a, .current b | .outer _ a, .outer _ b | .funptr a, .funptr b | .global a, .global b => a == b
    | _, _ => false
  xs.any fun x => ys.any fun y =>
    match x, y with
    | .store a, .store b | .store a, .load b | .load a, .store b => objs a b
    | _, _ => false

/-- `Warn.warn_file`: the two warnings of RefinedC's extra analyses, in the order it prints them (the escaping
addresses function by function, then the unsequenced calls). Each message is `warn.ml`'s text, then in parentheses what a user can do. -/
def upstreamWarnings (isPointer : AilExpr → Bool) (sigma : sigma genTypeCategory) : List Finding := Id.run do
  let decls (p : declaration → Bool) := sigma.declarations.filterMap fun (s, (_, _, d)) => if p d then some s else none
  let env : EscEnv := { isPointer, scopes := [], asUpstream := true,
                        globals := decls (· matches .Decl_object ..), functions := decls (· matches .Decl_function ..) }
  -- `taints_of_functions`: every declared function; one with no definition may store anywhere
  let (raw, races) := (env.functions.mapM fun f => do
    match sigma.function_definitions.lookup f with
    | none => pure (f, [UTaint.store .wild])
    | some (_, _, _, params, body) =>
      pure (f, (← taintStmtU { env with scopes := [(0, params)] } 1 body).eraseDups) : RaceM _).run #[]
  let resolve (summaries : List (sym × List UTaint)) (ts : List UTaint) : List UTaint :=
    ts.flatMap fun
      | .call f => (summaries.lookup f).getD [.store .wild]
      | .callWild => [.store .wild]
      | t => [t]
  let mut summaries := raw.map fun (f, ts) => (f, ts.filter fun | .call _ | .callWild => false | _ => true)
  for _ in [0:raw.length + 1] do
    summaries := raw.map fun (f, ts) => (f, (resolve summaries ts).eraseDups)
  -- the walk of `warn_file`; `ptr_taints` is one table for the whole unit
  let ((), st) := (sigma.function_definitions.forM fun (_, (_, _, _, params, body)) =>
    escStmt { env with scopes := [(0, params)] } 1 body : EscM Unit).run {}
  let escaping := st.warned.toList.map fun loc =>
    (loc, "the address of a block-scoped variable may be escaping (in C a variable dies at the end of its block; the translation keeps every local until the function returns, so a proof may use the variable after its block: check that the pointer is not used after the block, or declare the variable where the pointer lives)")
  let unsequenced := races.toList.filterMap fun (loc, xs, ys) =>
    if mayAliasU (resolve summaries xs) (resolve summaries ys) then
      some (loc, "a function call potentially introduces non-determinism (C does not fix the order in which the operands of this operator are evaluated; the translation evaluates them left to right, so a proof holds for that order only: evaluate the operands in separate statements)")
    else none
  return escaping ++ unsequenced

end RefinedCFrontend.ExtraAnalysis
