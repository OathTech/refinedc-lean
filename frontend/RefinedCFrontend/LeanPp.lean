import RefinedCFrontend.CoqPp

/-- Lean's reserved words: a binder or variable name of the annotations that is one (`from`, `local` in
`examples/mpool.c`'s `rc::parameters` and `rc::let`) is printed as Lean's escaped identifier `«name»` wherever the
printer writes the name — the Coq text prints it bare, Coq having no such reserved word (L-keyword; the list is over-
inclusive without harm among binder names: an escaped non-keyword is the same identifier — but never `Type`, `Prop` or
`Sort`, which stand as terms in a binder's type, `(A : Type)`, where the escape would be wrong). A hole naming such a binder writes `«name»` by
hand, the holes being verbatim. -/
def leanKeywords : List String :=
  ["at", "by", "do", "else", "end", "from", "fun", "have", "if", "in", "let", "local", "match", "show", "then", "with",
   "where", "open", "return", "for", "unless", "break", "continue", "try", "catch", "finally", "mut", "calc", "suffices",
   "obtain", "exists", "forall", "import", "export", "namespace", "section", "variable", "universe", "theorem", "def",
   "abbrev", "instance", "structure", "class", "inductive", "axiom", "example", "opaque", "macro", "syntax", "elab",
   "notation", "infix", "infixl", "infixr", "prefix", "postfix", "mutual", "partial", "private", "protected",
   "noncomputable", "unsafe", "deriving", "extends", "attribute", "omit", "include", "nomatch", "nofun", "scoped",
   "using", "rec", "set_option", "macro_rules", "elab_rules", "initialize", "termination_by", "decreasing_by", "this",
   "exact", "intro"]

/-- L-keyword: the name, escaped when it is a Lean reserved word. -/
def kw (x : String) : String := if leanKeywords.contains x then "«" ++ x ++ "»" else x
/-!
# RefinedCFrontend.LeanPp — `frontend/coq_pp.ml` (RefinedC 2e89846b) printing Lean, like for like

The second printer over the port's AST: the same functions as `CoqPp.lean` (one per AST node and per generated file,
in `coq_pp.ml`'s order, the same `Format` boxes and breaks), emitting Lean modules over the port's notations
(`RefinedC/Caesium/notation.lean`, upstream's names) instead of Coq files over `notation.v`. Selected by `refinedc-frontend --lean`.
Where Lean's syntax forces a departure from the Coq text — a scope
suffix that does not exist, `$` at a notation argument's precedence, `;` as a list separator, a record projection — the
departure is the smallest and is recorded, construct by construct, in `frontend/LEAN-PRINTER.md` (the ledger). The
annotations' holes (`{…}` of the `rc::` attributes, Lean terms in this port) pass through verbatim, as the Coq printer
passes Coq text through; nothing is translated. The printing monad, the `Format` engine and the pure helpers
(`sortStructs`, `binOpString`, …) are `CoqPp`'s: they print nothing Coq-specific.
-/

namespace RefinedCFrontend.LeanPp

open RefinedCFrontend.CoqAst RefinedCFrontend.RcAnnot RefinedCFrontend.CommentAnnot RefinedCFrontend.OCaml
open RefinedCFrontend.CoqPp (PP Ctx PState PpError str sp brk openVbox openHovbox openBox closeBox int panicNoPos
  assertFalse uncaught unreachable locGet binOpString isBoolResultOp sortStructs removeAssoc dedup collectInvs render
  Import ppSep)

/-! ## `coq_pp.ml:13–57`'s helpers, in upstream's order: `pp_as_tuple`, `pp_encoded_patt_name`, `pp_sep` and
`pp_id_args` print the same text in Lean and are `CoqPp`'s (used as such below); `pp_as_binders` the same; the three
whose text Lean forces are defined here (ledger S-prod, S-let, S-unit). -/

/-- `pp_as_binders`, as the Coq one (a binder is a binder). -/
def ppAsBinders {α β : Type} (ppa : α → PP Unit) (ppb : β → PP Unit) : List (α × β) → PP Unit :=
  CoqPp.ppAsBinders ppa ppb

/-- `pp_projection n i`: Coq's `*` is left-associative (`(a, b, c)` is `((a, b), c)`: `.1.1`, `.1.2`, `.2`), Lean's
`×` right-associative (`(a, (b, c))`: `.1`, `.2.1`, `.2.2`), so the `i`-th of `n` is `.2` `i` times then `.1` unless
it is the last (S-prod). -/
def ppProjection (n : Nat) (i : Nat) : PP Unit :=
  if n == 1 then pure ()
  else do
    for _ in List.range i do str ".2"
    if i != n - 1 then str ".1"

/-- `pp_encoded_patt_bindings`: `let x := patt__.1 in` is `let x := patt__.1;` (S-let). -/
def ppEncodedPattBindings (xs : List String) : PP Unit := do
  let nb := xs.length
  if nb ≤ 1 then pure ()
  else
    let mut i := 0
    for x in xs do
      str "let "; str (kw x); str " := patt__"; ppProjection nb i; str ";"; sp
      i := i + 1

/-- `pp_as_prod`: Coq's `A * B` is Lean's `A × B`, the empty product `()` is `Unit` (S-unit). -/
def ppAsProd {α : Type} (pp : α → PP Unit) : List α → PP Unit
  | [] => str "Unit"
  | xs => ppSep " × " pp xs

/-! ## The printer-only helpers (no counterpart in `coq_pp.ml`; each is a row of the ledger's helper table): the Lean
string literal, the scoping lines Coq's `Require Import` makes unnecessary, the linter line, the import mapping, the
rtype table. -/

/-- A Lean string literal (the counterpart of OCaml's `%S`): `\` and `"` escaped, the C0 controls as `\xHH`. The
identifiers, labels and file names the printer quotes are ASCII, so the two escapings agree on every string the 57
sources print. -/
def leanString (s : String) : String :=
  let esc (c : Char) : String :=
    if c == '\\' then "\\\\"
    else if c == '"' then "\\\""
    else if c == '\n' then "\\n"
    else if c == '\t' then "\\t"
    else if c == '\r' then "\\r"
    else if c.toNat < 32 || c.toNat == 127 then
      let h := "0123456789abcdef".toList
      String.ofList ['\\', 'x', h.getD (c.toNat / 16) '?', h.getD (c.toNat % 16) '?']
    else c.toString
  "\"" ++ String.join (s.toList.map esc) ++ "\""

def leanS (s : String) : PP Unit := str (leanString s)

/-- The scoping line in the slot of Coq's `Set Default Proof Using "Type".`, which has no Lean counterpart: Coq's
`Require Import` puts a module's names in scope, Lean's `import` does not, so the port's namespace (its notations are
`scoped`) and the typing package's are opened. The annotation payloads' constructors (`UnlockA`, `StopAnnot`, …)
are bare names in the upstream (Coq constructors are not namespaced); `RefinedC.Typing.Annotations` does not export them
as the port's `lang.lean` exports its constructors, so their inductives' namespaces are opened too — an interim,
recorded in the ledger (L-annot-names). -/
def ppOpens : PP Unit := do
  str "open RefinedC.Caesium RefinedC.Typing"; sp
  str "open RefinedC.Typing.to_uninit_annot RefinedC.Typing.stop_annot RefinedC.Typing.share_annot "
  str "RefinedC.Typing.unfold_once_annot RefinedC.Typing.learn_annot RefinedC.Typing.learn_alignment_annot "
  str "RefinedC.Typing.LockAnnot RefinedC.Typing.reduce_annot RefinedC.Typing.assert_annot"; sp

/-- L-namecheck (Mathlib): the module imports Mathlib, so Mathlib's own name linter runs in it beside iris-lean's. The
printer knows one such import, the library's multiset module (`//@rc::import Multiset from RefinedC.Lithium`). A
side file of the user's that imports Mathlib is not seen here; a `__` name in a module importing it is then reported
by Mathlib's linter. -/
def usesMathlib (imports : List Import) : Bool :=
  imports.any fun (from_, mod) => from_ == "RefinedC.Lithium" && mod == "Multiset"

/-- Iris and Mathlib's style linters reject a
declaration name with `__`; the names are upstream's (`struct___cerbty_unnamed_tag_N`: Cerberus's symbol for an unnamed
tag; `type_of___builtin_ffsll`: a builtin's), so the linter is turned off for that one declaration, with the reason
(ledger L-namecheck; CLAUDE.md lists it). One rule for every back-end: called with the full printed name before every
`def`, `theorem` and `instance` whose name derives from a source identifier (the code file's `struct_`, `union_`, `impl_`;
the spec file's `type_of_`, a type's `_rec`, `_rec_le`, the type itself, `_unfold`, `_<k>_inst_generated`, a tagged
union's `_tag`, `simpl_…_tag_…`, `_tunion_info`; the proof file's `type_`); a name without `__` prints nothing. -/
def ppNameCheckOff (mathlib : Bool) (ns : List String) (name : String) : PP Unit := do
  if (name.splitOn "__").length > 1 then
    str "-- upstream's name carries `__`; the style name check is off for this declaration only"; sp
    str "set_option linter.iris.style.nameCheck false in"; sp
    -- Mathlib's linter of the same check runs only in a module that imports Mathlib (`usesMathlib`)
    if mathlib then str "set_option linter.style.nameCheck false in"; sp
  -- L-dupns: a declaration named like a component of its module's namespace (a typedef named after its unit,
  -- `latch` in `….latch.generated_spec`) trips iris-lean's `linter.iris.dupNamespace`; the name is upstream's and
  -- the namespace upstream's module path (L-namespace), so the linter is off for that declaration only
  if ns.contains name then
    str "-- upstream's name repeats its module's namespace component; iris-lean's dupNamespace linter is off for this declaration only"; sp
    str "set_option linter.iris.dupNamespace false in"; sp

/-- L-dupns (module path): the same linter fires on every declaration of a module whose own path repeats a component
(`list/list.c` is `….list.list`, `Tk.c` in the project `Tk` is `Tk.Tk`), the `file_N` and `loc_N` definitions
included. The path is the source's, so the linter is off for that generated module, said in a comment, before its
`namespace` line; nothing is printed for any other path. -/
def ppPathRepeats (coqPath : CoqPath.Path) (module : String) : PP Unit := do
  let ns := (CoqPath.toString coqPath).splitOn "." ++ [module]
  if ns.eraseDups.length != ns.length then
    str "-- the module's path repeats a component, which iris-lean's dupNamespace linter reports on every declaration; the linter is off for this generated module only"; sp
    str "set_option linter.iris.dupNamespace false"; sp

/-- The context line in the slot of `Context `{!typeG Σ} `{!globalG Σ}.`: the typing package's names (S-context). -/
def ppContextVariables : PP Unit := str "variable {GF : BundledGFunctors} [TypeG GF] [GlobalG GF]"

/-- L-omit: the names a body reaches the globals through — the class `GlobalG` (its fields) and every declaration of
`RefinedC/Typing/Globals.lean`'s section after its `variable [GlobalG GF]` (each carries the instance: the definitions,
the theorems, the instances and their `_inst` definitions) — as a dotted-name component of hole text (a `Coq_ident`, a
`Quot_plain`), the head of a type application, or a `global x : ty` constraint's `global_with_type` (with its type);
`globalsReach` closes the list under a module's own definitions. The
printed `t_unfold` theorem (L-omit) and `type_f` theorem (L-omit (proof)) get `omit [GlobalG GF] in` when their bodies
never name one: Lean includes the section's `[GlobalG GF]` because the statement mentions `GF`, and
`linter.unusedSectionVars` warns when the body never uses it; when it does and the omit were printed, Lean errors
(`cannot omit referenced section variable`, `failed to synthesize GlobalG GF`) — never silent. The list is the
section's as read on 2026-10-25 (a maintenance item like `rtypeHeads`), re-derived by the names of every `def`,
`theorem` and `instance` after the `variable [GlobalG GF]` line of `Globals.lean` (an attribute or a priority before
the name), plus `GlobalG`. -/
def globalsNames : List String := ["GlobalG",
  "global_with_type", "initialized_raw", "initialized", "initialized_persistent", "initialized_intro_persistent",
  "simplify_global_with_type_hyp", "simplify_global_with_type_hyp_inst", "simplify_global_with_type_goal",
  "simplify_global_with_type_goal_inst", "simplify_initialized_hyp", "simplify_initialized_hyp_inst",
  "initialized_intro", "simplify_initialized_goal", "simplify_initialized_goal_inst", "FindInitialized",
  "related_to_initialized", "find_in_context_initialized", "find_in_context_initialized_inst", "subsume_initialized",
  "subsume_initialized_inst"]

/-- L-omit (context): the typing package's own context classes — the classes a source's `rc::context` can name from the
package's headers (`include/refinedc_malloc.h`'s `[MallocG GF]`, `include/spinlock.h`'s `[LockG GF]`) — with the names
each provides: every `def`, `abbrev`, `theorem` and `instance` of the section after the package's `variable [C GF]`
line, as `globalsNames` is `Globals.lean`'s. MAINTENANCE ITEM like `globalsNames`: `Malloc.lean`'s and `Locked.lean`'s
as read on 2026-10-26; a name added there later is a miss, which Lean reports loudly (`cannot omit referenced section
variable`), never silently. -/
def typingClassNames : List (String × List String) := [
  ("MallocG", ["MallocG", "FindMallocBlock", "related_to_malloc_block", "find_in_context_malloc_block",
    "find_in_context_malloc_block_inst", "subsume_malloc_block", "subsume_malloc_block_inst", "malloced_gen",
    "simplify_hyp_malloced_gen", "simplify_hyp_malloced_gen_inst", "simplify_goal_malloced_early",
    "simplify_goal_malloced_early_inst", "simplify_goal_malloced_late", "simplify_goal_malloced_late_inst", "malloced",
    "malloced_early"]),
  ("LockG", ["LockG", "lockGF", "lockGF_pre", "subG_lockG", "lock_token", "lock_token_timeless", "lock_token_exclusive",
    "alloc_lock_token", "related_to_lock_token", "tylocked_ex", "tylocked_simplify_hyp_place",
    "tylocked_simplify_hyp_place_inst", "tylocked_simplify_goal_place", "tylocked_simplify_goal_place_inst",
    "tylocked_subsume", "tylocked_subsume_inst", "tylocked_ex_token", "WithLockId", "tylocked", "tylocked_token",
    "locked_open", "locked_close", "annot_unlock", "annot_unlock_inst", "type_subsume_lock_token",
    "type_subsume_lock_token_inst"])]

def identTokens (text : String) : List String :=
  let (toks, cur) := text.foldl (init := (([] : List String), ""))
    fun (toks, cur) c =>
      if c.isAlphanum || c == '_' || c == '.' || c == '\'' then (toks, cur.push c)
      else if cur.isEmpty then (toks, cur) else (toks ++ [cur], "")
  if cur.isEmpty then toks else toks ++ [cur]

/-- Whether hole text names one of `names` (`globalsNames` closed by `globalsReach`) as a dotted-name component. -/
def textNamesGlobals (names : List String) (text : String) : Bool :=
  (identTokens text).any fun tok => (tok.splitOn ".").any names.contains

mutual
partial def coqExprNamesGlobals (names : List String) : CoqExpr → Bool
  | .ident x => textNamesGlobals names x
  | .all t => t.any fun | .plain s => textNamesGlobals names s | .anti ty => typeExprNamesGlobals names ty
partial def constrNamesGlobals (names : List String) : Constr → Bool
  | .iris t => t.any fun | .plain s => textNamesGlobals names s | .anti ty => typeExprNamesGlobals names ty
  | .exist _ a c => a.any (coqExprNamesGlobals names) || constrNamesGlobals names c
  | .own _ k ty => (match k with | .frac e => coqExprNamesGlobals names e | _ => false) || typeExprNamesGlobals names ty
  | .val _ ty => typeExprNamesGlobals names ty
  | .coq e => coqExprNamesGlobals names e
  -- a `global x : ty` constraint prints `global_with_type "x" OwnState.Own ty` (S-globals): the typing package's name
  -- and the type's, against the list — the globals' list carries `global_with_type`, a context class's does not
  | .glob _ ty => names.contains "global_with_type" || typeExprNamesGlobals names ty
partial def typeExprArgNamesGlobals (names : List String) : TypeExprArg → Bool
  | .expr ty => typeExprNamesGlobals names ty
  | .lambda _ a tya => a.any (coqExprNamesGlobals names) || typeExprArgNamesGlobals names tya
partial def typeExprNamesGlobals (names : List String) : TypeExpr → Bool
  | .refine e ty => coqExprNamesGlobals names e || typeExprNamesGlobals names ty
  | .dots => false
  | .exists _ a ty => a.any (coqExprNamesGlobals names) || typeExprNamesGlobals names ty
  | .constr ty c => typeExprNamesGlobals names ty || constrNamesGlobals names c
  | .params id args => names.contains id || args.any (typeExprArgNamesGlobals names)
  | .list tys => tys.any (typeExprNamesGlobals names)
  | .coq e => coqExprNamesGlobals names e
end

/-- L-omit over a struct typedef's body, following `ppStructDefNp`'s traversal: the annotation's existentials, lets,
constraints, size and typedef expression, and each field — a nested struct printed inline (a basic, non-default
annotation defining no type) through its own annotation and fields. -/
partial def structNamesGlobals (names : List String) (structs : List (String × StructDecl)) (annot : BasicStructAnnot)
    (fields : List (String × TypeExpr × Layout)) : Bool :=
  annot.exists_.any (fun (_, e) => coqExprNamesGlobals names e)
  || annot.lets.any (fun (_, ty, d) => ty.any (coqExprNamesGlobals names) || coqExprNamesGlobals names d)
  || annot.constrs.any (constrNamesGlobals names)
  || annot.size.any (coqExprNamesGlobals names)
  || annot.typedef.any (fun (_, ty) => typeExprNamesGlobals names ty)
  || fields.any fun (_, ty, layout) =>
    match layout with
    | .lStruct sId false =>
      match structs.lookup sId with
      | some s =>
        match s.annot with
        | some (.basic bannot) =>
          if bannot.isDefault || bannot.definesType then typeExprNamesGlobals names ty
          else
            let fields' := s.members.filterMap fun (x, (tyOpt, _, layout)) =>
              match tyOpt with | some (.field ty) => some (x, ty, layout) | _ => none
            structNamesGlobals names (removeAssoc sId structs) { bannot with typedef := some (sId, ty) } fields'
        | _ => typeExprNamesGlobals names ty
      | none => typeExprNamesGlobals names ty
    | _ => typeExprNamesGlobals names ty

/-- L-omit (proof) over a function's annotation, following what `ppSpec` prints into `type_of_f` and `ppProof` into
the theorem's statement: the `rc::context` binders, the parameters' and existentials' types, the argument and return
types, the requires and ensures constraints, the instantiations of a callee's context, and the `rc::tactics` holes
(hole text). -/
def functionAnnotNamesGlobals (names : List String) (a : FunctionAnnot) : Bool :=
  a.context.any (fun (_, e) => coqExprNamesGlobals names e)
  || a.parameters.any (fun (_, e) => coqExprNamesGlobals names e)
  || a.instantiations.any (fun (_, e) => coqExprNamesGlobals names e)
  || a.args.any (typeExprNamesGlobals names)
  || typeExprNamesGlobals names a.returns
  || a.exists_.any (fun (_, e) => coqExprNamesGlobals names e)
  || a.requires.any (constrNamesGlobals names)
  || a.ensures.any (constrNamesGlobals names)
  || a.tactics.any (textNamesGlobals names)

/-- L-omit (proof) over a state descriptor (a loop invariant of `split_blocks`, a block or assert hint), following
`ppProof`'s `ppStateDescr`: the existentials' types, the variables' types, the constraints. -/
def stateDescrNamesGlobals (names : List String) (sd : StateDescr) : Bool :=
  sd.exists_.any (fun (_, e) => coqExprNamesGlobals names e)
  || sd.invVars.any (fun (_, ty) => typeExprNamesGlobals names ty)
  || sd.constrs.any (constrNamesGlobals names)

/-- The item keywords `globalsReach`'s and `sideFileClassNames`'s recognisers read (L-omit's row names them). -/
def itemKeywords : List String := ["Definition", "Fixpoint", "Lemma", "Theorem", "Instance", "Global", "Local", "Program",
  "def", "abbrev", "theorem", "instance", "noncomputable", "private", "protected"]

/-- A line after its leading blanks and, for a Lean item, its attribute `@[…]` (the text after the first `]`). -/
def itemHead (line : String) : List Char :=
  let cs := line.toList.dropWhile Char.isWhitespace
  if "@[".toList.isPrefixOf cs then ((cs.dropWhile (· != ']')).drop 1).dropWhile Char.isWhitespace else cs

/-- L-omit: the names reaching the globals in a module, as far as the printer can see — `globalsNames`, closed under the
module's own definitions whose bodies name one of them: the section's `rc::inlined` items (a line starting a definition
— Coq's `Definition`/`Fixpoint`/`Lemma`/`Theorem`/`Instance` after `Global`/`Local`/`Program`, Lean's
`def`/`abbrev`/`theorem`/`instance` after `noncomputable`/`private`/`protected` or an attribute `@[…]` — names the
item, its text runs to the next such line; a `structure`/`inductive`/`class`/`opaque`/`axiom` or a Coq
`Notation`/`Record`/`Inductive`/`Class` is not an item start, its text joining the previous item's, a spurious reach
at worst, which is a missed omit and a warning, or dropped when first, an omit that errors), the comment typedefs (`td.id`, its body) and the struct typedefs
(the type's name as `ppSpec` prints it, its annotation and fields), iterated to a fixpoint so that a definition naming
such a definition is one too. The spec module's definition of such a name carries `[GlobalG GF]` (the instance is
used in its body), so a statement naming it uses the instance. Invisible, by construction: a definition in an
imported side file (`rc::import`), whose dependencies are recovered from the elaborated theorem signature. -/
def globalsReach (base : List String) (inlined : InlinedCode) (typedefs : List Typedef) (structs : List (String × StructDecl)) :
    List String :=
  let keywords := itemKeywords
  let startsItem (line : String) : Bool :=
    match identTokens (String.ofList (itemHead line)) with
    | tok :: _ => keywords.contains tok && tok.toList.isPrefixOf (itemHead line)
    | [] => false
  let items : List (String × String) :=
    let (items, cur) := inlined.section_.foldl (init := (([] : List (String × String)), (none : Option (String × String))))
      fun (items, cur) line =>
        if startsItem line then
          let name := ((identTokens (String.ofList (itemHead line))).dropWhile keywords.contains).headD ""
          (items ++ cur.toList, some (name, line))
        else
          match cur with
          | some (name, text) => (items, some (name, text ++ "\n" ++ line))
          | none => (items, none)
    items ++ cur.toList
  let structTypes : List (String × BasicStructAnnot × List (String × TypeExpr × Layout)) :=
    structs.filterMap fun (id, s) =>
      match s.annot with
      | some (.basic annot) =>
        if annot.definesType then
          let fields := s.members.filterMap fun (x, (tyOpt, _, layout)) =>
            match tyOpt with | some (.field ty) => some (x, ty, layout) | _ => none
          some ((match annot.typedef with | none => id | some (tid, _) => tid), annot, fields)
        else none
      | _ => none
  let rec go (names : List String) : Nat → List String
    | 0 => names
    | fuel + 1 =>
      let more :=
        items.filterMap (fun (x, text) => if !names.contains x && textNamesGlobals names text then some x else none)
        ++ typedefs.filterMap (fun td => if !names.contains td.id && typeExprNamesGlobals names td.body then some td.id else none)
        ++ structTypes.filterMap (fun (tid, annot, fields) =>
             if !names.contains tid && structNamesGlobals names structs annot fields then some tid else none)
      if more.isEmpty then names else go (names ++ more) fuel
  go base (items.length + typedefs.length + structTypes.length + 1)

/-- L-omit (context): the classes a module's `rc::context` lines declare as instance binders — a printed
`variable [LockG GF]` gives (`LockG`, `[LockG GF]`), each bracket group of a line one class; a line of another form (an
explicit or implicit binder) is included by mention only, raises no warning and is not scanned. -/
def contextClasses (ctxt : List String) : List (String × String) :=
  ctxt.flatMap fun line =>
    -- the line's bracket groups, left to right (the fuel is the line's length: each step consumes at least a `[`)
    let rec groups (fuel : Nat) (cs : List Char) (acc : List String) : List String :=
      match fuel, cs.dropWhile (· != '[') with
      | 0, _ | _, [] => acc.reverse
      | fuel + 1, cs' =>
        let body := (cs'.drop 1).takeWhile (· != ']')
        groups fuel ((cs'.drop 1).dropWhile (· != ']')) (("[" ++ String.ofList body ++ "]") :: acc)
    (groups line.length line.toList []).filterMap fun binder =>
      match identTokens binder with
      | c :: _ => some (c, binder)
      | [] => none

/-- L-omit (context): the names a side file (an `rc::import`ed Lean file beside its source) declares under a context
class — a `variable` line's instance binders `[C …]` open the classes, and every declaration after them (an item
keyword, `structure`/`inductive`/`class`/`opaque`/`axiom` too, an attribute before it) carries them; a section's end is
not read, so the names accumulate — an over-approximation, which omits less, never more. -/
def sideFileClassNames (text : String) : List (String × List String) :=
  let declKeywords := itemKeywords ++ ["structure", "inductive", "class", "opaque", "axiom"]
  let (_, acc) := (text.splitOn "\n").foldl (init := (([] : List String), ([] : List (String × String))))
    fun (current, acc) line =>
      let head := String.ofList (itemHead line)
      match identTokens head with
      | "variable" :: _ => (current ++ (contextClasses [head]).map (·.1), acc)
      | tok :: _ =>
        if declKeywords.contains tok then
          match (identTokens head).dropWhile declKeywords.contains with
          | name :: _ => (current, acc ++ current.map fun c => (c, name))
          | [] => (current, acc)
        else (current, acc)
      | [] => (current, acc)
  let classes := (acc.map (·.1)).eraseDups
  classes.map fun c => (c, (acc.filter (·.1 == c)).map (·.2))

/-- L-lemmas: the `rc::lemmas` sugar — the frontend's own tactic text `all: try by apply: L; solve_goal.`
(`annotLemmas`, upstream's `annot_lemmas`, from a lemma name `L`), an `rc::tactics` item by the time the printer sees
it, not the author's text — is rendered in Lean's tactic syntax on the port's fronts, `liAllGoals (liTry (liApply L;
solve_goal; liAllGoals done))`: stdpp's `by tac` is `tac; done` at the full tactic level, so `by apply: L; solve_goal` is
`(apply: L; solve_goal); done`, `try` outside; `all:` is `liAllGoals`, `try` is `liTry`, `apply:` is the port's front
`liApply` (ssreflect's `apply:` for a printed script: a lemma not fitting a side condition
is its ordinary failure, class 1, which `liTry` absorbs; a class 2 or 3 raised inside `solve_goal` propagates), and
Coq's `;` between the chain's steps is Lean's `;` over the goal list as a whole, not `<;>` (Coq's
`apply: L; solve_goal` runs `solve_goal` once over all the goals `apply:` left — `tclTHEN` — and `solve_goal` is
multi-goal, so a `fast_done` on a later goal assigns an evar an earlier goal's `lia` needs; the
`done` of `by` over every goal left, `liAllGoals done`). Recognised exactly: the prefix, the suffix, and between them what
`annot_lemmas` can emit from a lemma name — an identifier (a qualified name: letters, digits, `_`, `.`, `'`, a final `?` or
`!`; no `;`, no blank). An author's hole of exactly that shape (the sugar written by hand) is the same text with the same meaning
and is rendered; a hole with anything else between — a Coq `;`, a nested `by` — is the author's and passes through
verbatim (P-tactics-hole). -/
def lemmasSugar? (t : String) : Option String :=
  let pre := "all: try by apply: ".toList; let post := "; solve_goal.".toList; let cs := t.toList
  if pre.isPrefixOf cs && post.isSuffixOf cs && cs.length > pre.length + post.length then
    let mid := (cs.drop pre.length).take (cs.length - pre.length - post.length)
    -- a Lean name may end in `?` or `!` (`List.mem_of_getElem?`, the dictionary's counterpart of stdpp's
    -- `list_elem_of_lookup_2`, named by `tutorial/t00_intro.c`'s `rc::lemmas`): the suffix admitted at the last
    -- character alone (the Coq text, which never carries such a
    -- name, is unchanged)
    let body := if mid.getLast? == some '?' || mid.getLast? == some '!' then mid.dropLast else mid
    if body.all (fun c => c.isAlphanum || c == '_' || c == '.' || c == '\'') then some (String.ofList mid) else none
  else none

-- the recogniser's test (a `#guard` is a test, never a proof): a lemma name, a qualified one, a middle with a Coq `;`,
-- a nested `by`, the hole without the suffix
#guard lemmasSugar? "all: try by apply: sorted_nil; solve_goal." == some "sorted_nil"
#guard lemmasSugar? "all: try by apply: Foo.bar'; solve_goal." == some "Foo.bar'"
#guard lemmasSugar? "all: try by apply: List.mem_of_getElem?; solve_goal." == some "List.mem_of_getElem?"
#guard lemmasSugar? "all: try by apply: range_forall_extend; eauto; econstructor; solve_goal." == none
#guard lemmasSugar? "all: try by apply: range_forall_insert; (have ? : i = j by solve_goal); rewrite /elem_of; solve_goal." == none
#guard lemmasSugar? "all: try by apply: swap_intro." == none

/-- The opens of a spec or proof module, in the slot of `Set Default Proof Using "Type".` (as `ppOpens`): the port,
the Iris instance, the Lithium port, the typing package and iris-lean's BI (S-opens). -/
def ppSpecOpens : PP Unit := do
  str "open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing RefinedC.Tactics Iris Iris.BI"; sp

/-- The Lean module a spec or proof module imports for `i` (S-import); a side file declares in the namespace of the same
name (L-namespace), so this is also the qualification of a manual proof's theorem (P-manual). -/
def importModulePath (i : Import) : String :=
  let (from_, mod) := i
  if from_ == "caesium" then "RefinedC.Caesium." ++ mod
  else if from_ == "refinedc.typing" then "RefinedC.Typing." ++ mod
  else from_ ++ "." ++ mod

/-- `pp_import` for a spec or proof module: the Coq library roots are the Lean packages' (`caesium` ↦ `RefinedC.Caesium`,
`refinedc.typing` ↦ `RefinedC.Typing`; the project's own path is the generated library's), ledger S-import. -/
def ppImportMapped (i : Import) : PP Unit := do
  str "import "; str (importModulePath i); sp

/-- L-namespace (side files): a side file declares in the namespace of its module path, as the printed modules do
(Coq qualifies upstream's side files by their module path), so the module importing it opens that namespace as it
opens the printed modules' — one `open` line naming every project-path import (a library root's, `caesium` or
`refinedc.typing`, is a package module and is not a side file), each once. -/
def ppOpenSideImports (imports : List Import) : PP Unit := do
  let sides := dedup ((imports.filter fun (from_, _) => from_ != "caesium" && from_ != "refinedc.typing").map
    fun (from_, mod) => from_ ++ "." ++ mod)
  if !sides.isEmpty then do str "open "; ppSep " " str sides; sp

/-- The typing package's rtype-valued type constructors (`def … : RType GF _` in RefinedC.Typing and RefinedC.Iris, read
from their sources; `&own`/`&shr`/`&frac` are `frac_ptr`'s notations): an unrefined one in a `type` position is written
`ty_of_rty (…)` — Coq's implicit coercion written out, because Lean does not determine the section's `GF` for an
unrefined rtype (ledger S-rtype). A spec module's own typedefs (rtypes by construction) join the list. -/
def rtypeHeads : List String :=
  ["int", "intptr", "ptr", "frac_ptr", "&own", "&shr", "&frac", "function_ptr", "inline_function_ptr", "optional",
   "optionalO", "tyexists", "tunion", "tagged_ptr", "bitfield", "bitfield_raw", "boolean", "generic_boolean",
   "builtin_boolean", "tyfold", "fixpoint_test"]


/-- `pp_simple_coq_expr`: the hole of an annotation, passed through verbatim (a Lean term in this port). -/
def ppSimpleCoqExpr (wrap : Bool) : CoqExpr → PP Unit
  | .ident x => str (kw x)
  | .all [.plain s] => if wrap then do str "("; str s; str ")" else str s
  | _ => panicNoPos "Antiquotation forbidden here."

/-- `pp_int_type`: the port's names are upstream's. -/
def ppIntType (it : IntType) : PP Unit := str it.toStr

/-- `pp_layout`: `void_layout`, `bool_layout`, `void*`, `layout_of struct_s`, `ul_layout union_s`, `it_layout it`,
`mk_array_layout ly n` — the port's names and notation, as the Coq text. -/
partial def ppLayout (wrap : Bool) : Layout → PP Unit
  | .lVoid => str "void_layout"
  | .lBool => str "bool_layout"
  | .lPtr => str "void*"
  | l => if wrap then do str "("; ppLayout false l; str ")" else
    match l with
    | .lStruct id false => do str "layout_of struct_"; str id
    | .lStruct id true => do str "ul_layout union_"; str id
    | .lInt i => do str "it_layout "; ppIntType i
    | .lArray l n => do str "mk_array_layout "; ppLayout true l; str " "; str n
    | _ => unreachable "pp_layout (a layout the arms above cover)"

/-- `pp_op_type`; the list of a `StructOp` with Lean's `,` for Coq's `;` (ledger L-list). -/
partial def ppOpType : OpType → PP Unit
  | .opBool => str "BoolOp"
  | .opInt i => do str "IntOp "; ppIntType i
  | .opPtr _ => str "PtrOp"
  | .opStruct id os => do str "StructOp struct_"; str id; str " ([ "; ppSep " , " ppOpType os; str " ])"
  | .opUntyped ly => do str "UntypedOp ("; ppLayout false ly; str ")"

/-- `pp_un_op`; `(CastOp $ ot)` with Lean's `<|` for Coq's `$` (ledger L-dollar). -/
def ppUnOp : UnOp → PP Unit
  | .notBoolOp => str "NotBoolOp"
  | .notIntOp => str "NotIntOp"
  | .negOp => str "NegOp"
  | .castOp ty => do str "(CastOp <| "; ppOpType ty; str ")"

/-- `pp_bin_op`: the symbols of `notation.v`, which `notation.lean` carries unchanged. -/
def ppBinOp (op : BinOp) : PP Unit := str (binOpString op)

/-- `pp_expr`. -/
partial def ppExpr (e : Expr) : PP Unit := do
  let flags := (← read).flags
  let ppExprBody (e : Expr) : PP Unit := do
    match e.elt with
    | .var none _ => str "\"_\""
    | .var (some x) g => if g then do str "global_"; str x else do str "\""; str x; str "\""
    | .val .null => str "NULL"
    | .val .void => str "VOID"
    -- a negative literal (an enumerator's value) is parenthesised: `i2v -1 i32` is `i2v - (1 i32)` (ledger L-negint)
    | .val (.int s it) => do str "i2v "; str (if s.startsWith "-" then s!"({s})" else s); str " "; ppIntType it
    -- Coq's record projection `(ly).(ly_size)` is Lean's `(ly).ly_size` (ledger L-proj)
    | .val (.sizeOf ly) => do str "i2v ("; ppLayout false ly; str ").ly_size "; ppIntType (.itSize_t false)
    | .unOp op ty e => do str "UnOp "; ppUnOp op; str " ("; ppOpType ty; str ") ("; ppExpr e; str ")"
    | .binOp op ty1 ty2 e1 e2 =>
      match ty1, ty2, op with
      | _, _, .commaOp => do
        str "("; ppExpr e1; str ") "; ppBinOp op; str "{"; ppOpType ty1; str ", "; ppOpType ty2; str "} ("; ppExpr e2; str ")"
      | .opPtr l, .opInt _, .addOp => do
        str "("; ppExpr e1; str ") at_offset{"; ppLayout false l; str ", PtrOp, "; ppOpType ty2; str "} ("; ppExpr e2; str ")"
      | .opPtr l, .opInt _, .subOp => do
        str "("; ppExpr e1; str ") at_neg_offset{"; ppLayout false l; str ", PtrOp, "; ppOpType ty2; str "} ("; ppExpr e2; str ")"
      | .opPtr l1, .opPtr _, .subOp => do
        str "("; ppExpr e1; str ") sub_ptr{"; ppLayout false l1; str ", PtrOp, PtrOp} ("; ppExpr e2; str ")"
      | .opInt _, .opPtr _, .eqOp | .opInt _, .opPtr _, .neOp => do
        let e1 : Expr := .mk (.unOp (.castOp ty2) ty1 e1) e1.loc
        str "("; ppExpr e1; str ") "; ppBinOp op; str "{PtrOp, PtrOp, i32} ("; ppExpr e2; str ")"
      | .opPtr _, .opInt _, .eqOp | .opPtr _, .opInt _, .neOp => do
        let e2 : Expr := .mk (.unOp (.castOp ty1) ty2 e2) e2.loc
        str "("; ppExpr e1; str ") "; ppBinOp op; str "{PtrOp, PtrOp, i32} ("; ppExpr e2; str ")"
      | .opPtr _, .opInt _, _ | .opInt _, .opPtr _, _ => do
        let locS := match ← locGet e.loc with
          | some d => CerbLocation.stringFromLocation
              (.region ⟨d.file, d.line1.toNat, (d.col1 + 1).toNat, d.file, d.line1.toNat⟩
                ⟨d.file, d.line2.toNat, (d.col2 + 1).toNat, d.file, d.line2.toNat⟩ .noCursor)
          | none => CerbLocation.stringFromLocation .unknown
        panicNoPos s!"[{locS}] Invalid use of binary operation [{binOpString op}]."
      | _, _, _ => do
        if isBoolResultOp op then
          str "("; ppExpr e1; str ") "; ppBinOp op; str "{"; ppOpType ty1; str ", "; ppOpType ty2; str ", i32} ("; ppExpr e2; str ")"
        else
          str "("; ppExpr e1; str ") "; ppBinOp op; str "{"; ppOpType ty1; str ", "; ppOpType ty2; str "} ("; ppExpr e2; str ")"
    | .deref atomic ty e => do
      if flags.noMemCast then
        if atomic then do str "!{"; ppOpType ty; str ", ScOrd, false} ("; ppExpr e; str ")"
        else do str "!{"; ppOpType ty; str ", Na1Ord, false} ("; ppExpr e; str ")"
      else
        if atomic then do str "!{"; ppOpType ty; str ", ScOrd} ("; ppExpr e; str ")"
        else do str "!{"; ppOpType ty; str "} ("; ppExpr e; str ")"
    | .cas ty e1 e2 e3 => do
      str "CAS"; sp; str "("; ppOpType ty; str ")"; sp; str "("; ppExpr e1; str ")"; sp; str "("; ppExpr e2; str ")"; sp
      str "("; ppExpr e3; str ")"
    -- `[@{expr} e1 ; e2 ]`: Lean's list literal has no scope ascription and separates with `,` (ledger L-list)
    | .call e es => do
      str "Call ("; ppExpr e; str ") [ "
      let n := es.length
      let mut i := 0
      for a in es do
        if i == n - 1 then ppExpr a
        else do ppExpr a; str " ,"; sp
        i := i + 1
      str " ]"
    | .ifE ty e1 e2 e3 => do
      str "IfE"; sp; str "("; ppOpType ty; str ")"; sp; str "("; ppExpr e1; str ")"; sp; str "("; ppExpr e2; str ")"; sp
      str "("; ppExpr e3; str ")"
    | .skipE e => do str "SkipE ("; ppExpr e; str ")"
    | .use atomic ty e => do
      if flags.noMemCast then
        if atomic then do str "use{"; ppOpType ty; str ", ScOrd, false} ("; ppExpr e; str ")"
        else do str "use{"; ppOpType ty; str ", Na1Ord, false} ("; ppExpr e; str ")"
      else
        if atomic then do str "use{"; ppOpType ty; str ", ScOrd} ("; ppExpr e; str ")"
        else do str "use{"; ppOpType ty; str "} ("; ppExpr e; str ")"
    | .addrOf e => do str "&("; ppExpr e; str ")"
    | .lValue e => do str "LValue ("; ppExpr e; str ")"
    | .getMember e name false field => do str "("; ppExpr e; str ") at{struct_"; str name; str "} "; leanS field
    | .getMember e name true field => do str "("; ppExpr e; str ") at_union{union_"; str name; str "} "; leanS field
    | .offsetOf name false field => do str "(OffsetOf (struct_"; str name; str ") ("; leanS field; str "))"
    | .offsetOf name true field => do str "(OffsetOfUnion (union_"; str name; str ") ("; leanS field; str "))"
    -- `AnnotExpr n%nat a (e)`: the `%nat` scope suffix has no Lean counterpart, the argument is a `Nat` (ledger L-scope)
    | .annotExpr i ce e => do
      str "AnnotExpr "; int i; str " "; ppSimpleCoqExpr true ce; str " ("; ppExpr e; str ")"
    -- `("f", e : expr)`: Lean's tuple takes the ascription parenthesised (ledger L-ascr)
    | .struct id fs => do
      openBox 0; openHovbox 2; str "StructInit struct_"; str id; str " ["
      let n := fs.length
      let mut i := 0
      for (fid, e) in fs do
        let s := if i == n - 1 then "" else " ,"
        sp; str "("; leanS fid; str ", ("; ppExpr e; str " : expr))"; str s
        i := i + 1
      closeBox; sp; str "]"; closeBox
    | .macro name args es expansion => do
      openBox 0; openHovbox 2; str "RefinedC.Caesium.CheckedMacroE ("; str name; str " "; str (" ".intercalate args); str ") ["
      let n := es.length
      let mut i := 0
      for a in es do
        let s := if i == n - 1 then "" else " ,"
        sp; str "("; ppExpr a; str " : expr)"; str s
        i := i + 1
      closeBox; sp; str "] ("; ppExpr expansion; str " : expr) rfl"; closeBox
    | .copyAID ot2 e1 e2 => do
      str "CopyAllocId ("; ppOpType ot2; str ") ("; ppExpr e1; str ") ("; ppExpr e2; str ")"
  match ← locGet e.loc with
  | some d =>
    if flags.printExprLocs then do str "LocInfoE loc_"; int d.key; str " ("; ppExprBody e; str ")"
    else ppExprBody e
  | none => ppExprBody e

/-- `pp_if_join`: Coq's `None`/`Some` are Lean's `none`/`some` (ledger L-option). -/
def ppIfJoin : Option String → PP Unit
  | none => str "none"
  | some lb => do str "some "; leanS lb

/-- `pp_stmt`. -/
partial def ppStmt (stmt : Stmt) : PP Unit := do
  let flags := (← read).flags
  if flags.printStmtLocs then
    match ← locGet stmt.loc with
    | none => pure ()
    | some d => do str "locinfo: loc_"; int d.key; str " ;"; sp
  match stmt.elt with
  | .goto id => do str "Goto "; leanS id
  | .return e => do str "Return "; openHovbox 0; str "("; ppExpr e; str ")"; closeBox
  | .switch it e map bs def_ => do
    openVbox 2; str "Switch "; ppIntType it; sp
    str "("; ppExpr e; str ")"; sp
    -- `<[ k := v%nat ]> $ … $ ∅`: the port's `<[ k := v ]> m` takes `m` at `max`, so each `$` opens a parenthesis
    -- closed after `∅` (ledger L-dollar); the `%nat` suffix is dropped (L-scope)
    match map with
    | [] => do str "∅"; sp
    | (k, v) :: map => do
      openVbox 2; str "("; sp; str "<[ "; str k; str " := "; int v; str " ]> "
      for (k, v) in map do
        str "("; sp; str "<[ "; str k; str " := "; int v; str " ]> "
      str "∅"; for _ in map do str ")"
      closeBox; sp; str ")"; sp
    match bs with
    | [] => do str "[]"; sp
    | b :: bs => do
      openVbox 2; str "("; sp; str "("; ppStmt b; str ")"
      for b in bs do
        str " ::"; sp; str "("; ppStmt b; str ")"
      str " :: []"; closeBox; sp; str ")"; sp
    str "("; ppStmt def_; str ")"; closeBox
  | .assign atomic ot e1 e2 s => do
    let order := if atomic then ", ScOrd" else ""
    openHovbox 2; ppExpr e1; str " <-{ "; ppOpType ot; str order; str " }"; sp; ppExpr e2; str " ;"; closeBox; sp
    ppStmt s
  | .skipS s => ppStmt s
  | .if ot lbOpt e s1 s2 => do
    str "if{"; ppOpType ot; str ", "; ppIfJoin lbOpt; str "}: "; openHovbox 0; ppExpr e; closeBox; sp
    str "then"; sp; openVbox 2; ppStmt s1; closeBox; sp
    str "else"; sp; openVbox 2; ppStmt s2; closeBox
  | .assert ot e s => do
    str "assert{"; ppOpType ot; str "}: ("; ppExpr e; str ") ;"; sp; ppStmt s
  | .exprS annot e s => do
    match annot with
    | some (.annot a) => do str "annot: ("; str a; str ") ;"; sp
    | some (.assert id) => do str "annot: (AssertAnnot \""; int id; str "\") ;"; sp
    | none => pure ()
    str "expr: ("; ppExpr e; str ") ;"; sp; ppStmt s

/-- `pp_import`: `From P Require Import M.` is `import P.M` (a Lean import is a Coq `Require Export`: transitive). -/
def ppImport (i : Import) : PP Unit := do
  str "import "; str i.1; str "."; str i.2; sp

/-- The notices of the source (`--notice TEXT`, from the project file's `notice` lines through the driver (`RefinedCFrontend/Driver.lean`)):
one comment line each, directly after the module's "Generated from" line. The text is the project's, printed as
given: the printer infers nothing about a source's licence (LEAN-PRINTER.md L-notice). `breakBefore` says whether the line
break goes before the comment (the spec module, whose "Generated from" line is not followed by one) or after it. -/
def ppNotices (breakBefore : Bool := false) : PP Unit := do
  for n in (← read).notices do
    if breakBefore then sp
    str "/- "; str n; str " -/"
    if !breakBefore then sp

/-- `pp_code root_dir imports ast`, printing the Lean module `generated_code.lean`; `coqPath` is the module's Coq path
(upstream's module is qualified by its file path, `refinedc.<dir>.<unit>`), the namespace the declarations live in
(L-namespace). -/
def ppCode (coqPath : CoqPath.Path) (relPath : String → String) (imports : List Import) (ast : T) : PP Unit := do
  -- `From caesium Require Export notation.` is the port's module of the same name; `From caesium Require Import
  -- tactics.` has no port module (`solve_struct_obligations` is not ported: the obligations are decided below,
  -- ledger L-struct); `From refinedc.typing Require Import annotations.` is the typing package's module
  let mathlib := usesMathlib imports
  openVbox 0; str "import RefinedC.Caesium.notation"; sp
  str "import RefinedC.Typing.Annotations"; sp
  for i in imports do ppImport i
  ppOpens; sp
  ppOpenSideImports imports
  -- the declarations live in the namespace of the module's path, as upstream's are qualified by it (L-namespace)
  let ns : List String := (CoqPath.toString coqPath).splitOn "." ++ ["generated_code"]
  ppPathRepeats coqPath "generated_code"
  str "namespace "; str (CoqPath.toString coqPath); str ".generated_code"; sp
  str "/- Generated from ["; str ast.sourceFile; str "]. -/"; sp
  ppNotices
  openVbox 2; str "section code"
  let flags := (← read).flags
  if flags.printExprLocs || flags.printStmtLocs then
    let pool := (← read).pool
    -- a location is printed with the lines of the source file, which is where a stuck proof's message is read
    -- (LEAN-PRINTER.md L-source-lines); upstream prints the lines of the preprocessed text
    let sourceLine := (← read).sourceLine
    let mut locs : List Location.LocData := []
    let mut files : List String := []
    for d in pool.iterOrder do
      locs := d :: locs
      if !files.contains d.file then files := d.file :: files
    let sortedLocs := locs.mergeSort (fun d1 d2 => d1.key ≤ d2.key)
    let fileKeys := (List.range files.length).zipWith (fun i s => (s, i)) files
    for (file, key) in fileKeys do
      let file := relPath file
      sp; str "def file_"; int key; str " : String := "; leanS file
    for d in sortedLocs do
      let fkey ← match fileKeys.lookup d.file with
        | some k => pure k
        | none => uncaught "Not_found"
      sp; str "def loc_"; int d.key; str " : location_info := "
      str "LocationInfo file_"; int fkey; str " "; int (sourceLine d.line1); str " "; int d.col1; str " "; int (sourceLine d.line2); str " "; int d.col2
  -- struct/union members: `(None, Layout p%nat 0%nat)` is `(none, Layout p 0)`, `(Some "f", ly)` is `(some "f", ly)`,
  -- the separator `,`
  let ppMembers (members : List (String × FieldData)) (isStruct : Bool) : PP Unit := do
    let mut nbBytes := 0
    let n := members.length
    let mut i := 0
    for (id, (_, (align, size), layout)) in members do
      if isStruct && align == 0 then uncaught "Division_by_zero"
      let pad := if isStruct then alignmentPadding nbBytes align else 0
      if pad != 0 then
        sp; str "(none, Layout "; int pad; str " 0),"
        nbBytes := nbBytes + pad
      let sc := if i == n - 1 then "" else ","
      let some_ := if isStruct then "some " else ""
      sp; str "("; str some_; leanS id; str ", "; ppLayout false layout; str ")"; str sc
      nbBytes := nbBytes + size
      i := i + 1
    if isStruct then
      let maxAlign := aggregateAlignment members
      if maxAlign == 0 then uncaught "Division_by_zero"
      let pad := alignmentPadding nbBytes maxAlign
      if pad != 0 then do str ","; sp; str "(none, Layout "; int pad; str " 0)"
  -- `Program Definition struct_s := {| sl_members := [ … ]; |}. Solve Obligations with solve_struct_obligations.`:
  -- the record's proof fields are decided in place of the obligation tactic (ledger L-struct)
  let ppStruct (id : String) (decl : StructDecl) : PP Unit := do
    str "\n"; sp; str "/- Definition of struct ["; str id; str "]. -/"; sp
    ppNameCheckOff mathlib ns ("struct_" ++ id)
    openVbox 2; str "def struct_"; str id; str " : struct_layout := {"; sp
    openVbox 2; str "sl_members := ["
    ppMembers decl.members true
    closeBox; sp; str "],"; sp
    str "sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide"; closeBox; sp; str "}"
  let ppUnion (id : String) (decl : StructDecl) : PP Unit := do
    str "\n"; sp; str "/- Definition of union ["; str id; str "]. -/"; sp
    ppNameCheckOff mathlib ns ("union_" ++ id)
    openVbox 2; str "def union_"; str id; str " : union_layout := {"; sp
    openVbox 2; str "ul_members := ["
    ppMembers decl.members false
    closeBox; sp; str "],"; sp
    str "ul_nodup := by decide, ul_size := by decide"; closeBox; sp; str "}"
  for (id, s) in sortStructs [] ast.structs do
    if s.isUnion then ppUnion id s else ppStruct id s
  -- functions
  let ppFunctionDef (id : String) (def_ : FuncDef) : PP Unit := do
    let deps := def_.deps.1 ++ def_.deps.2
    str "\n"; sp; str "/- Definition of function ["; str id; str "]. -/"; sp
    ppNameCheckOff mathlib ns ("impl_" ++ id)
    openVbox 2; str "def impl_"; str id; str " "
    if !deps.isEmpty then
      str "("
      for d in deps do str "global_"; str d; str " "
      str ": loc)"
    str ": function := {"; sp
    openVbox 2; str "f_args := ["
    let n := def_.args.length
    let mut i := 0
    for (aid, layout) in def_.args do
      let sc := if i == n - 1 then "" else ","
      sp; str "("; leanS aid; str ", "; ppLayout false layout; str ")"; str sc
      i := i + 1
    closeBox; sp; str "],"; sp
    openVbox 2; str "f_local_vars := ["
    let n := def_.vars.length
    i := 0
    for (vid, layout) in def_.vars do
      let sc := if i == n - 1 then "" else ","
      sp; str "("; leanS vid; str ", "; ppLayout false layout; str ")"; str sc
      i := i + 1
    closeBox; sp; str "],"; sp
    str "f_init := \"#0\","; sp
    -- `<[ "b" := s ]> $ … $ ∅`: each `$` opens a parenthesis closed after `∅` (ledger L-dollar); `( … )%E` loses the
    -- scope suffix (L-scope)
    openVbox 2; str "f_code := ("
    let blocks := def_.blocks.toList
    let nb := blocks.length
    i := 0
    for (bid, (_, stmt)) in blocks do
      sp; openVbox 2; str "<[ "; leanS bid; str " :="; sp
      ppStmt stmt
      closeBox; sp; str "]> "
      if i != nb - 1 then str "("
      i := i + 1
    str "∅"; for _ in List.range (nb - 1) do str ")"
    closeBox; sp; str ")"
    closeBox; sp; str "}"
  for (id, d) in ast.functions do
    match d with
    | .fdef def_ => ppFunctionDef id def_
    | _ => pure ()
  closeBox; sp; str "end code"; sp; str "end "; str (CoqPath.toString coqPath); str ".generated_code"; closeBox

/-! ## Types (`pp_type_expr_rec` and friends), printing the typing package's notations: a refinement `e @ ty` is its
`e @@ ty` (`@` is Lean's explicit-application marker; ledger S-refine), a type list `[@{type} a ; b ]` is `[ a , b ]`
(L-list), `λ x, e` is `fun x => e` (S-fun), `let x := e in` is `let x := e;` (S-let), Coq's `unit` is `Unit`
(S-unit). The holes (`Coq_ident`, `Quot_plain`) pass through verbatim. -/

open RefinedCFrontend.CoqPp (RecMode)

mutual
/-- `pp_quoted pp_ty l`; an anti-quotation standing as `at_type`'s right operand — the plain text before it ending in the
token `at_type` — is printed with `ppRTy`, the rtype-position printer (no S-rtype coercion: the notation takes the
`RType`; L-at-type), `ppTy` otherwise. -/
partial def ppQuoted (ppTy ppRTy : TypeExpr → PP Unit) : List (QuotElt TypeExpr) → PP Unit
  | [] => assertFalse 544 14
  | l => ppQuotedFrom ppTy ppRTy false l

/-- The elements after the first; `rpos` says the element is `at_type`'s right operand. -/
partial def ppQuotedFrom (ppTy ppRTy : TypeExpr → PP Unit) (rpos : Bool) : List (QuotElt TypeExpr) → PP Unit
  | [] => pure ()
  | [e] => ppQuotedElt (if rpos then ppRTy else ppTy) e
  | e :: l => do ppQuotedElt (if rpos then ppRTy else ppTy) e; str " "; ppQuotedFrom ppTy ppRTy (atTypeOperand e) l

/-- Whether the next element is `at_type`'s right operand: a plain text whose last token is `at_type`. -/
partial def atTypeOperand : QuotElt TypeExpr → Bool
  | .plain s => ((s.splitOn " ").filter (· ≠ "")).getLast? == some "at_type"
  | .anti _ => false

partial def ppQuotedElt (ppTy : TypeExpr → PP Unit) : QuotElt TypeExpr → PP Unit
  | .plain s => str s
  | .anti ty => do str "("; ppTy ty; str ")"

/-- `pp_coq_expr wrap pp_ty e`. -/
partial def ppCoqExpr (wrap : Bool) (ppTy ppRTy : TypeExpr → PP Unit) : CoqExpr → PP Unit
  | .ident x => str (kw x)
  | .all l => if wrap then do str "("; ppQuoted ppTy ppRTy l; str ")" else ppQuoted ppTy ppRTy l

/-- `pp_type_annot pp_ty eo`. -/
partial def ppTypeAnnot (ppTy : TypeExpr → PP Unit) : Option CoqExpr → PP Unit
  | none => pure ()
  | some e => do str " : "; ppCoqExpr false ppTy ppTy e

/-- `pp_constr_rec pp_dots r wrap c`; `◁ₗ{Shr}` is `◁ₗ{OwnState.Shr}` and `global_with_type "x" Own ty` takes
`OwnState.Own` (the typing package does not export `OwnState`'s constructors; ledger S-ownstate). -/
partial def ppConstrRec (rt : List String) (ppDots : Option (PP Unit)) (r : RecMode) (wrap : Bool) (c : Constr) : PP Unit := do
  let ppTy := ppTypeExprRec rt ppDots r
  let ppRTy := ppTE rt ppDots r true true   -- L-at-type: an anti-quotation as `at_type`'s right operand
  let ppKind : PtrKind → PP Unit
    | .own => str "◁ₗ"
    | .shr => str "◁ₗ{OwnState.Shr}"
    | .frac e => do str "◁ₗ{"; ppCoqExpr false ppTy ppRTy e; str "}"
  match c with
  | .coq e => do str "⌜"; ppCoqExpr false ppTy ppRTy e; str "⌝"
  | c =>
    if wrap then do str "("; ppConstrRec rt ppDots r false c; str ")"
    else match c with
    | .iris l => ppQuoted ppTy ppRTy l
    | .exist x a c => do str "∃ "; str (kw x); ppTypeAnnot ppTy a; str ", "; ppConstrRec rt ppDots r false c
    | .own x k ty => do str (kw x); str " "; ppKind k; str " "; ppTy ty
    | .val x ty => do str (kw x); str " ◁ᵥ "; ppTy ty
    | .glob x ty => do str "global_with_type "; leanS x; str " OwnState.Own "; ppTy ty
    | .coq _ => unreachable "pp_constr_rec (the `Constr_Coq` arm above)"

/-- `pp_type_expr_rec pp_dots r ty` (= `pp true false ty`). -/
partial def ppTypeExprRec (rt : List String) (ppDots : Option (PP Unit)) (r : RecMode) (ty : TypeExpr) : PP Unit :=
  ppTE rt ppDots r true false ty

/-- The inner `pp wrap rfnd ty`. -/
partial def ppTE (rt : List String) (ppDots : Option (PP Unit)) (r : RecMode) (wrap rfnd : Bool) (ty : TypeExpr) : PP Unit := do
  let ppConstr := ppConstrRec rt ppDots r
  let ppTyAnnot (a : Option CoqExpr) : PP Unit := ppTypeAnnot (ppTE rt ppDots r false false) a
  -- L-at-type: an anti-quotation as `at_type`'s right operand is printed as under `@@` (`rfnd = true`, no coercion)
  let ppCoqE (wrap : Bool) := ppCoqExpr wrap (ppTE rt ppDots r false rfnd) (ppTE rt ppDots r false true)
  let ppArg := ppArgTE rt ppDots r
  -- S-rtype: an rtype-valued head in a `type` position (not under `@@`: `rfnd = false`) is coerced explicitly
  let coerce (id : String) (pp : PP Unit) : PP Unit :=
    if !rfnd && rt.contains id then do str "ty_of_rty ("; pp; str ")" else pp
  match ty with
  | .list tys => do
    str "[ "
    match tys with
    | [] => pure ()
    | t :: ts => do
      ppTE rt ppDots r false rfnd t
      for t in ts do str ", "; ppTE rt ppDots r false rfnd t
    str " ]"
  | .coq e => ppCoqE wrap e
  | .dots =>
    match ppDots with
    | none => panicNoPos "Unexpected ellipsis."
    | some pp => if wrap then do str "("; sp; str "  "; pp; sp; str ")" else pp
  | ty =>
    if wrap then do str "("; ppTE rt ppDots r false rfnd ty; str ")"
    else match ty with
    | .refine e ty =>
      match r, ty with
      | .inDef s, .params c tys =>
        if c == s then do
          str "_self ("; ppCoqE true e
          for t in tys do str ", "; ppArg true t
          str ")"
        else do ppCoqE true e; str " @@ "; ppTE rt ppDots r true true ty
      | .inLem s, .params c tys =>
        if c == s then do
          ppCoqE true e; str " @@ "
          if !tys.isEmpty then str "("
          str c
          for t in tys do str " "; ppArg true t
          if !tys.isEmpty then str ")"
        else do ppCoqE true e; str " @@ "; ppTE rt ppDots r true true ty
      | _, _ => do ppCoqE true e; str " @@ "; ppTE rt ppDots r true true ty
    | .exists xs a ty => do
      str "∃ₜ "; CoqPp.ppEncodedPattName false (xs.map kw); ppTyAnnot a; str ", "; ppEncodedPattBindings xs; ppTE rt ppDots r false false ty
    -- `constrained ty P`: the constraint is an `IProp`, under Coq's `%I` scope in upstream's spec, in a term position
    -- here (inside a type expression, outside the `fn(…)` notation's own slots), so it is written `iprop(…)` (L-constr)
    | .constr ty c => do str "constrained "; ppTE rt ppDots r true false ty; str " iprop("; ppConstr true c; str ")"
    -- a bare `True`/`False` in a type position (the grammar's `Ty_params (id, [])` for a bare identifier) is Iris's
    -- `bi_scope` notation under upstream's `%I` (the `iProp` `True`), not Coq's `Prop`: written `iprop(…)`
    -- (L-iprop-const)
    | .params "True" [] => str "iprop(True)"
    | .params "False" [] => str "iprop(False)"
    | .params id tyas =>
      let default_ : PP Unit := do
        str id
        for t in tyas do str " "; ppArg true t
      match r with
      | .inDef s =>
        if id == s then coerce "tyexists" do
          str "tyexists (fun rfmt__ => "; str "_self (rfmt__"
          for t in tyas do str ", "; ppArg true t
          str "))"
        else ppParamsDefault rt ppDots r rfnd id tyas (coerce id default_)
      | .inLem s =>
        if id == s then coerce "tyexists" do str "tyexists (fun rfmt__ => "; str "rfmt__ @@ "; default_; str ")"
        else ppParamsDefault rt ppDots r rfnd id tyas (coerce id default_)
      | .none => ppParamsDefault rt ppDots r rfnd id tyas (coerce id default_)
    | _ => unreachable "pp_type_expr_rec (the arms above)"

/-- The `match id with | "&frac" | "optional" | "struct" | _` of `Ty_params`. -/
partial def ppParamsDefault (rt : List String) (ppDots : Option (PP Unit)) (r : RecMode) (rfnd : Bool) (id : String) (tyas : List TypeExprArg) (default_ : PP Unit) : PP Unit := do
  let ppArg := ppArgTE rt ppDots r
  let coerce (pp : PP Unit) : PP Unit := if !rfnd then do str "ty_of_rty ("; pp; str ")" else pp
  match id with
  | "&frac" =>
    let (beta, ty) ← match tyas with
      | [t1, t2] => pure (t1, t2)
      | _ => panicNoPos s!"[{id}] expects two arguments."
    coerce do str "&frac{"; ppArg false beta; str "} "; ppArg true ty
  | "optional" =>
    if !rfnd then
      let (tya1, tya2) ← match tyas with
        | [tya] => pure (tya, TypeExprArg.expr (.coq (.ident "null")))
        | [t1, t2] => pure (t1, t2)
        | _ => panicNoPos s!"[{id}] expects one or two arguments."
      let tya1 := TypeExprArg.lambda [] (some (.ident "Unit")) tya1
      coerce do str "optionalO "; ppArg true tya1; str " "; ppArg true tya2
    else ppOptional rt ppDots r id tyas
  | "optionalO" => coerce (ppOptional rt ppDots r id tyas)
  | "struct" =>
    let (tya, tyas) ← match tyas with
      | t :: ts => pure (t, ts)
      | [] => panicNoPos s!"[{id}] expects at least one argument."
    str "struct "; ppArg true tya; str " [ "; ppSep " , " (ppArg false) tyas; str " ]"
  | _ => default_

partial def ppOptional (rt : List String) (ppDots : Option (PP Unit)) (r : RecMode) (id : String) (tyas : List TypeExprArg) : PP Unit := do
  let ppArg := ppArgTE rt ppDots r
  match tyas with
  | [tya] => do str id; str " "; ppArg true tya; str " null"
  | [t1, t2] => do str id; str " "; ppArg true t1; str " "; ppArg true t2
  | _ => panicNoPos s!"[{id}] expects one or two arguments."

/-- The inner `pp_arg wrap tya`; `(λ x, e)` is `(fun x => e)`. -/
partial def ppArgTE (rt : List String) (ppDots : Option (PP Unit)) (r : RecMode) (wrap : Bool) : TypeExprArg → PP Unit
  | .expr ty => ppTE rt ppDots r wrap false ty
  | .lambda xs a tya => do
    str "(fun "; CoqPp.ppEncodedPattName false xs; ppTypeAnnot (ppTE rt ppDots r false false) a; str " =>"; sp; str "  "
    openVbox 0; ppEncodedPattBindings xs; ppArgTE rt ppDots r false tya; closeBox; sp; str ")"

end

def ppTypeExpr (rt : List String) : TypeExpr → PP Unit := ppTypeExprRec rt none .none
def ppConstr (rt : List String) : Constr → PP Unit := ppConstrRec rt none .none true

/-- `pp_constrs`. -/
def ppConstrs (rt : List String) : List Constr → PP Unit
  | [] => str "True"
  | c :: cs => do
    ppConstr rt c
    for c in cs do str " ∗ "; ppConstr rt c

/-- `pp_struct_def_np structs r annot fields id`. -/
partial def ppStructDefNp (rt : List String) (structs : List (String × StructDecl)) (r : RecMode) (annot : BasicStructAnnot)
    (fields : List (String × TypeExpr × Layout)) (id : String) : PP Unit := do
  let ppDots : PP Unit := do
    openVbox 0
    if !annot.exists_.isEmpty then
      str "∃ₜ"
      for (x, e) in annot.exists_ do
        str " ("; str (kw x); str " : "; ppSimpleCoqExpr false e; str ")"
      str ","; sp
    for (lid, ty, def_) in annot.lets do
      match ty with
      | none => do str "let "; str (kw lid); str " := "; ppSimpleCoqExpr false def_; str ";"; sp
      | some ty => do str "let "; str (kw lid); str " : "; ppSimpleCoqExpr false ty; str " := "; ppSimpleCoqExpr false def_; str ";"; sp
    openVbox 2
    if !annot.constrs.isEmpty then str "constrained ("
    if annot.size.isSome then str "padded ("
    str "struct struct_"; str id; str " ["
    let ppField (f : String × TypeExpr × Layout) : PP Unit := do
      let (field, ty, layout) := f
      match layout with
      | .lStruct sId false =>
        let s ← match structs.lookup sId with
          | some s => pure s
          | none => panicNoPos s!"Unknown struct [{sId}]."
        let structs' := removeAssoc sId structs
        let sannot ← match s.annot with
          | some a => pure a
          | none => panicNoPos s!"Annotations on struct [{sId}] are invalid."
        match sannot with
        | .union => panicNoPos s!"Annotations on struct [{sId}] are invalid since it is not a union."
        | .taggedU _ => panicNoPos s!"Annotations on struct [{sId}] are invalid since it is not a tagged union."
        | .basic bannot =>
          if !bannot.isInlineOnly then ppTypeExprRec rt none r ty
          else
            CoqPp.recordInlineStruct id field sId bannot
            let bannot ← match bannot.typedef with
              | none => pure { bannot with typedef := some (sId, ty) }
              | some _ => panicNoPos s!"[rc::typedef] in nested struct [{sId}]."
            let fields ← CoqPp.gatherStructFields sId s
            str "("; ppStructDefNp rt structs' .none bannot fields sId; str ")"
      | .lStruct _ true => assertFalse 792 32
      | _ => ppTypeExprRec rt none r ty
    match fields with
    | [] => pure ()
    | field :: fields => do
      CoqPp.resetNrootCounter
      sp; ppField field
      for f in fields do str " ,"; sp; ppField f
    closeBox; sp; str "]"
    match annot.size with
    | some sz => do str ") struct_"; str id; str " "; ppSimpleCoqExpr true sz
    | none => pure ()
    if !annot.constrs.isEmpty then
      -- the struct's `rc::constraints` as `constrained (struct …) iprop(P ∗ …)`: the same term position (L-constr)
      str ") iprop("; sp; str "  "; openVbox 0
      match annot.constrs with
      | c :: cs => do
        ppConstr rt c
        for c in cs do str " ∗"; sp; ppConstr rt c
      | [] => pure ()
      closeBox; sp; str ")"
    closeBox
  CoqPp.resetNrootCounter
  match annot.typedef with
  | none => ppDots
  | some (name, ty) => CoqPp.ppStructTypedef name (fun body => ppTypeExprRec rt (some body) r ty) ppDots

/-- Let Lean check the proposed omissions against the signature, including implicit
arguments of models reached through imports or re-exports. -/
private def ppOmit (binders : List String) : PP Unit := do
  unless binders.isEmpty do
    str "rc_omit_unused "
    str (" ".intercalate binders); str " in"; sp

/-- `pp_spec coq_path imports inlined typedefs ctxt ast`, printing `generated_spec.lean`. `ctxt` holds the
`rc::context` lines as `variable …` (Main.lean builds them so under `--lean`). -/
def ppSpec (coqPath : CoqPath.Path) (imports : List Import) (inlined : InlinedCode) (typedefs : List Typedef)
    (ctxt : List String) (sideClasses : List (String × List String)) (ast : T) : PP Unit := do
  let ppInlined (extraLineAfter : Bool) (descr : Option String) (ls : List String) : PP Unit := do
    if !ls.isEmpty then str "\n"
    if !ls.isEmpty then
      match descr with
      | none => do sp; str "/- Inlined code. -/"; str "\n"
      | some d => do sp; str "/- Inlined code ("; str d; str "). -/"; str "\n"
    for s in ls do
      if s == "" then str "\n" else do sp; str s
    if extraLineAfter && !ls.isEmpty then str "\n"
  -- `From refinedc.typing Require Import typing.` is the typing package's root
  let mathlib := usesMathlib imports
  openVbox 0; str "import RefinedC.Typing"; sp
  str "import RefinedC.Typing.GeneratedContext"; sp
  str "import "; str (CoqPath.toString coqPath); str ".generated_code"; sp
  for i in imports do ppImportMapped i
  ppSpecOpens
  -- Coq's `Require Import generated_code` puts the code module's names in scope: its namespace is opened; the
  -- module's own declarations, the inlined prelude and final code included, live in its path's namespace (L-namespace)
  str "open "; str (CoqPath.toString coqPath); str ".generated_code"; sp
  ppOpenSideImports imports
  ppPathRepeats coqPath "generated_spec"
  str "namespace "; str (CoqPath.toString coqPath); str ".generated_spec"; str "\n"
  let ns : List String := (CoqPath.toString coqPath).splitOn "." ++ ["generated_spec"]
  sp; str "/- Generated from ["; str ast.sourceFile; str "]. -/"
  ppNotices (breakBefore := true)
  ppInlined true (some "prelude") inlined.prelude
  sp; openVbox 2; str "section spec"; sp
  ppContextVariables
  for s in ctxt do sp; str s
  ppInlined false none inlined.section_
  -- the module's own rtypes (S-rtype): the struct types that define one, the comment typedefs, the tagged unions
  let rt : List String := rtypeHeads ++ typedefs.map (·.id) ++ ast.structs.filterMap fun (id, s) =>
    match s.annot with
    | some (.basic a) => if a.definesType then some (match a.typedef with | none => id | some (tid, _) => tid) else none
    | some (.taggedU _) => some id
    | _ => none
  let mut opaqueL : List String := []
  -- `pp_type id refs params movable unfold_order pp_body` (the printing sugar `Notation "id< … >"` is `only printing`,
  -- not ported: nothing is collected for it)
  let ppType (id : String) (refs : List (Ident × CoqExpr)) (params : List (Ident × CoqExpr)) (movable : Bool)
      (unfoldOrder : Nat) (omitted : List String) (ppBody : RecMode → PP Unit) : PP (List String) := do
    -- the frontend's synthetic unit refinement (`coq_pp.ml:878`: `x__ : unit`) is `_x__` at each of its positions — the
    -- `_rec` lambda, where no body names it and Lean's unused-variables linter would warn, the `_unfold` theorem's
    -- binder and the instances' — the underscore the linter's own exemption, as `_self` (L-self); a hole naming it
    -- writes `_x__` (L-unitref)
    let refs := if refs.isEmpty then [("_x__", CoqExpr.ident "Unit")] else refs
    let (refNames, refTypes) := refs.unzip
    let (parNames, parTypes) := params.unzip
    let rpNames := refNames ++ parNames
    let rpTypes := refTypes ++ parTypes
    let ppParams : PP Unit := do
      for (x, e) in params do str "("; str (kw x); str " : "; ppSimpleCoqExpr false e; str ") "
    str "\n"; sp; str "/- Definition of type ["; str id; str "]. -/"; sp
    let ppProd := ppAsProd (ppSimpleCoqExpr true)
    -- `type` is the typing package's `RefinedType GF` (S-type); `(λ self patt__,` is `(fun _self patt__ =>` and the
    -- recursive occurrences `self (…)` are `_self (…)` (L-self: the underscore is the unused-variables linter's own
    -- exemption, the binder being unused in a non-recursive type); `)%I.` loses the scope (L-scope); every declaration
    -- of the type under L-namecheck
    ppNameCheckOff mathlib ns (id ++ "_rec")
    openVbox 2; str "def "; str id; str "_rec : ("; ppProd rpTypes; str " → RefinedType GF) → ("; ppProd rpTypes; str " → RefinedType GF) := "
    str "(fun _self "; CoqPp.ppEncodedPattName false rpNames; str " =>"; sp
    ppEncodedPattBindings rpNames
    ppBody (.inDef id)
    closeBox; sp; str ")"
    -- `Global Typeclasses Opaque id_rec.`: the port's `hint_opaque id_rec : typeclass_instances` — the hint database's
    -- unification unfolds unregistered constants, as Coq's resolution unfolds everything not `Typeclasses Opaque`
    -- (L-opaque)
    sp; str "hint_opaque "; str id; str "_rec : typeclass_instances"; str "\n"
    -- `Global Instance id_rec_le : TypeMono id_rec. Proof. solve_type_proper. Qed.`: the section's `GF` named at
    -- `TypeMono` (as S-spec-type; the libxml2 scoping study's G1), upstream's tactic name, the automation's (S-tactic)
    sp; ppNameCheckOff mathlib ns (id ++ "_rec_le")
    str "@[li_instance] instance "; str id; str "_rec_le : TypeMono (GF := GF) "; str id; str "_rec := by solve_type_proper\n"; sp
    -- `rtype (T)` is `RType GF (T)`; the record braces `{| |}` are `{ }` (S-rtype)
    ppNameCheckOff mathlib ns id
    openVbox 2; str "def "; str id; str " "; ppParams; str ": RType GF ("; ppProd refTypes; str ") := {"; sp
    str "rty r__ := "; str id; str "_rec (type_fixpoint "; str (id ++ "_rec"); str ") "; CoqPp.ppAsTuple str ("r__" :: parNames.map kw)
    closeBox; sp; str "}\n"
    -- `Lemma id_unfold … : (patt__ @ id)%I ≡@{type} ( … )%I. Proof. apply: (type_fixpoint_unfold2 id_rec). Qed.`:
    -- `≡@{type}` is the typing package's `TypeEquiv` applied (iris-lean's `≡` syntax takes the token at term level
    -- and has no elaborator there; S-equiv); `omit [GlobalG GF] in` when the body never names the globals (L-omit)
    sp; ppNameCheckOff mathlib ns (id ++ "_unfold")
    ppOmit omitted
    openVbox 2; str "theorem "; str id; str "_unfold "; ppParams; str "("; CoqPp.ppEncodedPattName true (refNames.map kw); str " : "
    ppAsProd (ppSimpleCoqExpr true) refTypes; str "):"; sp
    openVbox 2; str "TypeEquiv (GF := GF) ("; CoqPp.ppEncodedPattName true (refNames.map kw); str " @@ "; CoqPp.ppIdArgs false id (parNames.map kw); str ") ("; sp
    ppEncodedPattBindings refNames
    ppBody (.inLem id)
    closeBox; sp; str ")"; closeBox; sp
    -- `apply: (type_fixpoint_unfold2 id_rec)`: Coq's `apply:` fixes the lemma's refinement argument `x` by first-order
    -- unification with the statement's `patt__`; Lean's `apply` unfolds both sides first, and a refinement the body
    -- never uses — a unit-refined typedef's `_x__` — vanishes under delta, leaving `?x : Unit` as a goal; the
    -- theorem's own binder is passed (L-unfold-arg) — tupled with the typedef's parameters as the `rty` line tuples
    -- `r__` with them (`(r__, p1, …)`: `x`'s type is the `_rec`'s domain, the refinement and the parameters together)
    str ":= by apply (type_fixpoint_unfold2 "; str id; str "_rec "
    CoqPp.ppAsTuple (fun (pp : PP Unit) => pp) (CoqPp.ppEncodedPattName true (refNames.map kw) :: (parNames.map kw).map str); str ")\n"
    -- `Definition id_<inst>_inst_generated params patt__ := [instance <inst>_eq _ _ (id_unfold params patt__) with n%N].
    -- Global Existing Instance …`: upstream's text through the port's `[instance L with n]` notation
    -- (`RefinedC/Lithium/proof_state.lean`), `n` the notation's argument — the simplification order, not the cost —
    -- and the registration at upstream's cost, `Global Existing Instance` without `| c` being cost 0, as the typing
    -- package registers its own (`@[reducible] def … := [instance … with n]`, `attribute [instance 1001 - 0] …`;
    -- S-instance)
    let ppInstance (instName : String) : PP Unit := do
      let name := id ++ "_" ++ instName ++ "_inst_generated"
      sp; ppNameCheckOff mathlib ns name
      openVbox 2; str "@[reducible] def "; str name; str " "; ppParams; str "("; CoqPp.ppEncodedPattName true (refNames.map kw); str " : "
      ppAsProd (ppSimpleCoqExpr true) refTypes; str ") :="; sp
      -- `(id_unfold (GF := GF) …)`: the section's `GF` named (S-spec-type) — Coq's section variable is in scope for the
      -- definition, Lean leaves the lemma's implicit `GF` a metavariable and `TypeG ?GF` stuck
      str "[instance "; str instName; str "_eq _ _ ("; str id; str "_unfold (GF := GF) "; ppParams; CoqPp.ppEncodedPattName true (refNames.map kw); str ") with "
      int unfoldOrder; str "]"; closeBox; sp
      str "attribute [instance 1001 - 0, li_instance] "; str name
    ppInstance "simplify_hyp_place"
    ppInstance "simplify_goal_place"
    if movable then
      str "\n"
      ppInstance "simplify_hyp_val"
      ppInstance "simplify_goal_val"
    pure [id ++ "_rec", id]
  -- the names reaching the globals in this module (L-omit): the package's, closed under the module's definitions
  let names := globalsReach globalsNames inlined typedefs ast.structs
  -- the context classes (L-omit (context)): each with the names its side files declare under it, closed likewise
  let classReach : List (String × List String) := (contextClasses ctxt).map fun (c, binder) =>
    (binder, globalsReach (c :: ((typingClassNames ++ sideClasses).filter (·.1 == c)).foldl (· ++ ·.2) []) inlined typedefs ast.structs)
  let omittedFor (namesTest : List String → Bool) : List String :=
    (if namesTest names then [] else ["[GlobalG GF]"]) ++ classReach.filterMap fun (b, r) => if namesTest r then none else some b
  -- structs / tagged unions
  for (id, s) in ast.structs do
    match s.annot with
    | some (.basic annot) =>
      if annot.definesType then
        let fields ← CoqPp.gatherStructFields id s
        let tid := match annot.typedef with
          | none => id
          | some (tid, _) => tid
        let op ← ppType tid annot.refinedBy annot.parameters (!annot.immovable) annot.unfoldOrder
          (omittedFor fun ns => structNamesGlobals ns ast.structs annot fields) (fun r => ppStructDefNp rt ast.structs r annot fields id)
        opaqueL := opaqueL ++ op
    | some (.taggedU tagTypeE) =>
      ppTaggedUnion mathlib ns rt ast id tagTypeE s
    | some .union => pure ()
    | none => panicNoPos s!"Annotations on struct [{id}] are invalid."
  CoqPp.checkInlineStructs ast
  -- typedefs (from comments)
  for td in typedefs do
    let op ← ppType td.id td.refinements td.parameters (!td.immovable) td.unfoldOrder
      (omittedFor fun ns => typeExprNamesGlobals ns td.body) (fun r => ppTypeExprRec rt none r td.body)
    opaqueL := opaqueL ++ op
  -- function specs
  for (id, d) in ast.functions do
    let annot ← match d with
      | .fdef { annot := some a, .. } => pure a
      | .fdec (some a) => pure a
      | _ => panicNoPos s!"Annotations on function [{id}] are invalid."
    -- L-builtin-spec: a builtin the library's header declares has its specification in the library, once; what is
    -- printed for it is the statement that this source's annotations denote that specification
    let lib := ast.libraryDecls.contains id
    match annot.proofKind with
    | .inlined => pure ()
    | .skipped => do
      str "\n"; sp
      if ast.skippedBodies.contains id then
        str "/- Function ["; str id; str "]: no specification, and its body is not translated (rc::skip_body). -/"
      else do str "/- Function ["; str id; str "] has been skipped. -/"
    | _ =>
      if ast.skippedBodies.contains id then
        str "\n"; sp; str "/- The body of ["; str id
        str "] is not translated (rc::skip_body): the specification below is assumed, not proved. -/"
      str "\n"; sp
      if lib then
        str "/- The specification of ["; str id; str "] is the library's (RefinedC.Typing.BuiltinsSpecs), which callers"; sp
        str "   are checked against. This source's annotations for it must denote that specification: checked here. -/"
      else do str "/- Specifications for function ["; str id; str "]. -/"
      let (paramNames, paramTypes) := annot.parameters.unzip
      let (existNames, existTypes) := annot.exists_.unzip
      let ppArgs (tys : List TypeExpr) : PP Unit := do
        match tys with
        | [] => pure ()
        | _ => do str "; "; ppSep ", " (ppTypeExpr rt) tys
      let ppContext := ppAsBinders str (ppSimpleCoqExpr true)
      -- `fn(∀ x : A; T1, T2; Pa) → ∃ y : B, rty; Pr` is the typing package's notation of the same shape
      -- the definition's type names the section's `GF` (`: _ → FnParams GF`): Coq's instance resolution finds `Σ`
      -- among the section's hypotheses, Lean's does not assign the metavariable (S-spec-type); L-namecheck on the name
      let ppProd := ppAsProd (ppSimpleCoqExpr true)
      sp
      if lib then
        -- an `example`, so no name and no name check: the library's definition, named in full, equals by `rfl` the
        -- term these annotations print (the definition's right-hand side below, unchanged)
        str "example "; ppContext annot.context; str ": (RefinedC.Typing.BuiltinsSpecs.type_of_"; str id
        for (x, _) in annot.context do str " "; str x
        str " : "; ppProd paramTypes; str " → FnParams GF) = ("; sp; str "  "; openHovbox 2
      else
        ppNameCheckOff mathlib ns ("type_of_" ++ id)
        str "def type_of_"; str id; str " "; ppContext annot.context; str ": "; ppProd paramTypes; str " → FnParams GF :="; sp; str "  "; openHovbox 2
      str "fn(∀ "; CoqPp.ppAsTuple str (paramNames.map kw); str " : "; ppProd paramTypes; ppArgs annot.args; str "; "
      -- the existential names as upstream's, the unit pattern `()` included: its semantics are the notation's (L-unitpat)
      ppConstrs rt annot.requires; str ")"; sp; str "→ ∃ "; CoqPp.ppAsTuple str (existNames.map kw); str " : "; ppProd existTypes
      str ", "; ppTypeExpr rt annot.returns; str "; "; ppConstrs rt annot.ensures; closeBox
      if lib then str ") := rfl"
  closeBox; sp; str "end spec"
  -- the printing sugar `Notation "id< … >" … : printing_sugar.` (only printing) has no Lean counterpart: dropped;
  -- `Global Typeclasses Opaque …` after the section, one per name upstream lists, is `hint_opaque … :
  -- typeclass_instances` (L-opaque)
  if !opaqueL.isEmpty then sp
  for x in opaqueL do sp; str "hint_opaque "; str x; str " : typeclass_instances"
  ppInlined false (some "final") inlined.final
  sp; str "end "; str (CoqPath.toString coqPath); str ".generated_spec"
  closeBox
where
  /-- `pp_tagged_union id tag_type_e s`: printed in upstream's form with the Lean spellings of its Coq commands
  (`def`, `match … with | … => …`, `instance`, the record braces); the typing package's `tunion` and `tunion_info`
  carry the names; `SimplBoth`'s proof keeps upstream's tactic text (S-tactic); OPEN until exercised. -/
  ppTaggedUnion (mathlib : Bool) (ns : List String) (rt : List String) (ast : T) (id : String) (tagTypeE : CoqExpr) (s : StructDecl) : PP Unit := do
    if s.isUnion then
      panicNoPos s!"Tagged union annotations used on [{id}] should rather be placed on a struct definition."
    let (tagField, unionField) ← match s.members with
      | [t, u] => pure (t, u)
      | _ => panicNoPos s!"Tagged union [{id}] is ill-formed: it should have exactly two fields (tag and union)."
    let tagField ← do
      let (tf, (annot, _, layout)) := tagField
      if !(match annot with | some .none => true | _ => false) then
        panicNoPos s!"Unsupported annotation on the tag field [{tf}] of the tagged union [{id}]."
      if !(layout == Layout.lInt (.itSize_t false)) then
        panicNoPos s!"The tag field [{tf}] of tagged union [{id}] does not have the expected [size_t] type."
      pure tf
    let (unionField, unionName) ← do
      let (uf, (annot, _, layout)) := unionField
      if !(match annot with | some .none => true | _ => false) then
        panicNoPos s!"Unsupported annotation on the union field [{uf}] of the tagged union [{id}]."
      match layout with
      | .lStruct un true => pure (uf, un)
      | _ => panicNoPos s!"The union field [{uf}] of tagged union [{id}] is expected to be a union."
    let unionCases ← do
      let union ← match ast.structs.lookup unionName with
        | some u => pure u
        | none => assertFalse 991 26
      if !union.isUnion then panicNoPos s!"[{unionName}] was expected to be a union."
      match union.annot with
      | some .union => pure ()
      | _ => assertFalse 996 6
      union.members.mapM fun (name, (annot, _, layout)) => do
        match annot with
        | some (.utag ts) =>
          let idStruct ← match layout with
            | .lStruct sid false => pure sid
            | _ => panicNoPos s!"Field [{name}] of union [{unionName}] is not a struct."
          pure (name, ts, idStruct)
        | some .none => panicNoPos s!"Union tag annotation expected on field [{name}] of union [{unionName}]."
        | some (.field _) => panicNoPos s!"Unexpected field annotation on [{name}] in the union [{unionName}]."
        | none => panicNoPos s!"Invalid annotation on field [{name}] in the union [{unionName}]."
    str "\n"; sp; str "/- Definition of type ["; str id; str "] (tagged union). -/"; sp
    -- every declaration of the tagged union under L-namecheck
    ppNameCheckOff mathlib ns (id ++ "_tag")
    openVbox 2; str "def "; str id; str "_tag (c : "; ppSimpleCoqExpr false tagTypeE; str ") : Nat :="; sp
    str "match c with"; sp
    let mut i := 0
    for (_, (c, args), _) in unionCases do
      str "| ."; str c   -- L-tunion-ctor: the constructor through Lean's dot notation, resolved by the scrutinee's type
      for _ in args do str " _"
      str " => "; int i; sp
      i := i + 1
    closeBox; str "\n"; sp
    i := 0
    for (_, (c, args), _) in unionCases do
      ppNameCheckOff mathlib ns ("simpl_" ++ id ++ "_tag_" ++ c)
      str "@[li_instance] instance simpl_"; str id; str "_tag_"; str c; str " (c : "; ppSimpleCoqExpr false tagTypeE; str ") :"; sp
      str "  SimplBoth ("; str id; str "_tag c = "; int i; str ") ("
      if !args.isEmpty then str "∃"
      for (x, e) in args do str " ("; str (kw x); str " : "; ppSimpleCoqExpr false e; str ")"
      if !args.isEmpty then str ", "
      str "c = ."; str c
      for (x, _) in args do str " "; str (kw x)
      str ") := by intro _; constructor; cases c <;> naive_solver\n"; sp
      ppNameCheckOff mathlib ns ("simpl_" ++ id ++ "_tag_" ++ c ++ "_sym")
      str "@[li_instance] instance simpl_"; str id; str "_tag_"; str c; str "_sym (c : "; ppSimpleCoqExpr false tagTypeE; str ") :"; sp
      str "  SimplBoth ("; int i; str " = "; str id; str "_tag c) ("
      if !args.isEmpty then str "∃"
      for (x, e) in args do str " ("; str (kw x); str " : "; ppSimpleCoqExpr false e; str ")"
      if !args.isEmpty then str ", "
      str "c = ."; str c
      for (x, _) in args do str " "; str (kw x)
      str ") := by intro _; constructor; cases c <;> naive_solver\n"; sp
      i := i + 1
    ppNameCheckOff mathlib ns (id ++ "_tunion_info")
    openVbox 2; str "def "; str id; str "_tunion_info : tunion_info GF "; ppSimpleCoqExpr true tagTypeE; str " := {"; sp
    str "ti_base_layout := struct_"; str id; str ","; sp
    str "ti_tag_field_name := \""; str tagField; str "\","; sp
    str "ti_union_field_name := \""; str unionField; str "\","; sp
    str "ti_union_layout := union_"; str unionName; str ","; sp
    str "ti_tag := "; str id; str "_tag,"; sp
    str "ti_type c :="; sp
    str "  match c with"
    for (_, (c, args), structId) in unionCases do
      sp; str "  | ."; str c
      for (x, _) in args do str " "; str (kw x)
      str " => struct struct_"; str structId; str " [ "
      let fields ← CoqPp.taggedPayloadFields ast structId
      match fields with
      | [] => pure ()
      | (_, ty, _) :: fs => do
        ppTypeExpr rt ty
        for (_, ty, _) in fs do str ", "; ppTypeExpr rt ty
      str "]"
    -- the field's closing comma after the last arm (a match alternative's term ends at the `,`)
    str ","; closeBox; sp
    -- L-tunion-obl: upstream's two `Next Obligation` proofs (`coq_pp.ml:1081–1082`, the frontend's own: `done.`,
    -- `by case; eauto.`) are the port's two proof fields, upstream's text through the port's fronts
    -- (`RefinedC/Lithium/solvers.lean`'s `elab "done"`, `elab "eauto"`): Coq's `case` on the field's binder is `cases r`.
    -- The closing `eauto` counterpart either solves its goal or fails, so upstream's final `done` is redundant here.
    str "  ti_base_layout_members := by done,"; sp
    str "  ti_tags_valid r := by cases r <;> eauto"; sp
    str "}"; sp
    str "\n"; sp
    ppNameCheckOff mathlib ns id
    -- L-tunion-rtype: upstream's `rtype _` with the hole filled by the annotation's type (Lean resolves a declared
    -- type's holes before the body)
    str "def "; str id; str " : RType GF "; ppSimpleCoqExpr true tagTypeE; str " := tunion "; str id; str "_tunion_info"

/-- `pp_proof coq_path def imports ctxt proof_kind ast`, printing `generated_proof_<f>.lean` in upstream's form: the
statement over the typing package's notations, the script with upstream's tactic names (the automation's:
ledger P-tactics) in Lean's tactic-block shape (`:= by`, `·` for `-`, `all_goals` for `all:`, no `Qed.`). -/
def ppProof (coqPath : CoqPath.Path) (def_ : FuncDef) (imports : List Import) (ctxt : List String)
    (proofKind : ProofKind) (ast : T) (typedefs : List Typedef) (inlined : InlinedCode)
    (sideClasses : List (String × List String)) (heartbeats : Option (Nat × String × String) := none)
    (recdepth : Option (Nat × String × String) := none) : PP Unit := do
  let rt : List String := rtypeHeads ++ typedefs.map (·.id) ++ ast.structs.filterMap fun (id, s) =>
    match s.annot with
    | some (.basic a) => if a.definesType then some (match a.typedef with | none => id | some (tid, _) => tid) else none
    | some (.taggedU _) => some id
    | _ => none
  match proofKind with
  | .trusted => str "/- Let's skip that, you seem to have some faith. -/"
  | .skipped => str "/- You were too lazy to even write a spec for this function. -/"
  | _ =>
  let imports := match proofKind with
    | .manual (from_, file, _) => imports ++ [(from_, file)]
    | _ => imports
  let mathlib := usesMathlib imports
  openVbox 0; str "import RefinedC.Typing"; sp
  str "import RefinedC.Typing.GeneratedContext"; sp
  if let .normal := proofKind then
    -- the script is the library's tactic `generated_proof_script` (P-script)
    str "import RefinedC.Typing.GeneratedScript"; sp
  str "import "; str (CoqPath.toString coqPath); str ".generated_code"; sp
  str "import "; str (CoqPath.toString coqPath); str ".generated_spec"; sp
  for i in imports do ppImportMapped i
  ppSpecOpens
  -- the hints' constructors `BLOCK_PRECOND` and `ASSERT_COND` are bare names in the upstream (Coq constructors are not
  -- namespaced); the typing package's inductives `BLOCK_PRECOND_HINT`/`ASSERT_COND_HINT` hold them, so their namespaces
  -- are opened, as the code module opens the annotations' (L-annot-names; P-hints)
  str "open RefinedC.Typing.BLOCK_PRECOND_HINT RefinedC.Typing.ASSERT_COND_HINT"; sp
  -- the code and spec modules' namespaces opened (Coq's `Require Import`), the theorem in the module's own (L-namespace)
  str "open "; str (CoqPath.toString coqPath); str ".generated_code "; str (CoqPath.toString coqPath); str ".generated_spec"; sp
  ppOpenSideImports imports
  ppPathRepeats coqPath ("generated_proof_" ++ def_.name)
  str "namespace "; str (CoqPath.toString coqPath); str ".generated_proof_"; str def_.name; sp; sp
  let ns : List String := (CoqPath.toString coqPath).splitOn "." ++ ["generated_proof_" ++ def_.name]
  str "/- Generated from ["; str ast.sourceFile; str "]. -/"; sp
  ppNotices
  openVbox 2; str "section proof_"; str def_.name; sp
  ppContextVariables
  for s in ctxt do sp; str s
  let funcAnnot ← match def_.annot with
    | some a => pure a
    | none => assertFalse 1211 21
  if def_.args.length != funcAnnot.args.length then
    -- upstream: "Argument number missmatch between code and spec." (which function is not said)
    panicNoPos s!"Function [{def_.name}] has {def_.args.length} parameter(s) and its rc::args gives {funcAnnot.args.length} type(s): rc::args needs one type per parameter."
  str "\n"; sp; str "/- Typing proof for ["; str def_.name; str "]. -/"; sp
  let (usedGlobals, usedFunctions) :=
    let merge (a b : List String × List String) : List String × List String :=
      (dedup (a.1 ++ b.1), dedup (a.2 ++ b.2))
    def_.deps.2.foldl (fun acc f =>
      match ast.functions.lookup f with
      | some (.fdef d) => if isInlined d then merge acc d.deps else acc
      | _ => acc) def_.deps
  let deps := usedGlobals ++ usedFunctions
  let ppArgs (xs : List String) : PP Unit := do
    let xs := xs.map (fun s => "global_" ++ s)
    match xs with
    | [] => pure ()
    | _ => do str " ("; ppSep " " str xs; str " : loc)"
  let ppContext := ppAsBinders str (ppSimpleCoqExpr true)
  -- L-builtin-spec: the library's specification of a builtin is in a namespace of its own, and is brought into
  -- scope here, by name, for a callee whose annotations the spec module checked equal to it (a declaration of the
  -- library's header that carries a contract). Printed before the name-check option of the theorem: after it, the
  -- option's `in` would take the `open` as its command and neither would reach the theorem.
  for f in usedFunctions do
    if ast.libraryDecls.contains f then
      if let some (.fdec (some a)) := ast.functions.lookup f then
        unless a.proofKind.isSkipped || a.proofKind.isInlined do
          str "open RefinedC.Typing.BuiltinsSpecs (type_of_"; str f; str ")"; sp
  -- the theorem's name under L-namecheck (as the spec file's `type_of_`)
  ppNameCheckOff mathlib ns ("type_" ++ def_.name)
  -- `omit [GlobalG GF] in` when neither the statement nor the script names the globals (L-omit (proof), the spec
  -- file's L-omit scan with the module's names, `globalsReach`): the premises do when a global is used
  -- (`GlobalG.global_locs`), the statement does through its own `type_of_f` and a called function's `type_of_g`
  -- (their annotations, the instantiations; an inlined callee is typed from its code, its globals among the used
  -- ones), the section's `rc::context` lines, and the script does through the loop invariants, the hints and the
  -- `rc::tactics` holes; a manual proof (`refine <side module>.thm`, P-manual) gets the omit by the same scan of its
  -- statement: Coq's `Set Default Proof Using "Type"` admits in the proof only the section variables the statement
  -- uses, so a side lemma needing an instance the statement never mentions is upstream's error at `Qed` and this
  -- omit's `failed to synthesize` here — never a silent difference; the scan being every theorem's, a manual proof's
  -- also reads the loop invariants and the hints the `refine` never uses: an over-approximation that omits less, never
  -- more, which the leg's warning statuses would surface (none of the 57's five manual proofs has one)
  let usedFunctionAnnots : List FunctionAnnot := usedFunctions.filterMap fun f =>
    match ast.functions.lookup f with
    | some (.fdef d) => if isInlined d then none else d.annot
    | some (.fdec a) => a
    | none => none
  let names := globalsReach globalsNames inlined typedefs ast.structs
  -- the statement and the script scanned for a names list: the globals' (with the premises and the section's
  -- `rc::context` lines) or a context class's (L-omit (context): its binder line names the class itself, so the
  -- context lines are not scanned for it)
  let scanWith (ns : List String) (withCtxt : Bool) : Bool :=
    (withCtxt && ctxt.any (textNamesGlobals ns))
    || functionAnnotNamesGlobals ns funcAnnot
    || usedFunctionAnnots.any (functionAnnotNamesGlobals ns)
    || (collectInvs def_).any (fun (_, sd) => stateDescrNamesGlobals ns sd)
    || def_.hints.any (fun h => stateDescrNamesGlobals ns h.annot)
  let namesGlobals : Bool := !usedGlobals.isEmpty || scanWith names true
  let classReach : List (String × List String) := (contextClasses ctxt).map fun (c, binder) =>
    (binder, globalsReach (c :: ((typingClassNames ++ sideClasses).filter (·.1 == c)).foldl (· ++ ·.2) []) inlined typedefs ast.structs)
  let omitted : List String :=
    (if namesGlobals then [] else ["[GlobalG GF]"]) ++ classReach.filterMap fun (b, r) => if scanWith r false then none else some b
  -- L-heartbeats: the source's recipe names a heartbeat figure for this function (`--heartbeats`, Main.lean) — the
  -- declaration-scoped raise with its reason, immediately before the theorem; nothing is printed otherwise
  if let some (n, reason, origin) := heartbeats then
    str "-- maxHeartbeats "; str (toString n); str " for this theorem ("; str origin; str "): "; str reason; sp
    str "set_option maxHeartbeats "; str (toString n); str " in"; sp
  if let some (n, reason, origin) := recdepth then
    str "-- maxRecDepth "; str (toString n); str " for this theorem ("; str origin; str "): "; str reason; sp
    str "set_option maxRecDepth "; str (toString n); str " in"; sp
  ppOmit omitted
  openVbox 2; str "theorem type_"; str def_.name; ppArgs deps; str " "; ppContext funcAnnot.context; str " :"; sp
  -- the statement is an Iris entailment from `emp`: Coq's `bi_emp_valid` coercion has no Lean counterpart, so `⊢ ` is
  -- printed whether or not the lemma has `-∗` premises (P-entails)
  let ppImpl (d : FuncDef) : PP Unit := do
    let (ug, uf) := d.deps
    let wrap := !ug.isEmpty || !uf.isEmpty
    if wrap then str "("
    str "impl_"; str d.name
    for g in ug do str " global_"; str g
    for f in uf do str " global_"; str f
    if wrap then str ")"
  -- the globals' premises in the typing package's spellings (S-globals): `global_locs !! "g"` is
  -- `GlobalG.global_locs (GF := GF) !! "g"` (a class field, the section's `GF` named); `global_initialized_types !! "g"`
  -- is `(GlobalG.global_initialized_types (GF := GF))["g"]?` (that map is a `Std.ExtTreeMap`, not the port's `gmap`:
  -- `GlobalType` lives in `Type 1`, the package's row); `GT (T) (λ '(p), ty : type)%I` is `GlobalType.mk (T) (fun (p) =>
  -- (ty : RefinedType GF))` (the structure's constructor; its fields `gt_A`, `gt_type`)
  for g in usedGlobals do
    str "GlobalG.global_locs (GF := GF) !! \""; str g; str "\" = some global_"; str g; str " →"; sp
  let ppProd := ppAsProd (ppSimpleCoqExpr true)
  for g in usedGlobals do
    match ast.globalVars.lookup g with
    | some (some gt) =>
      let (pn, pt) := gt.parameters.unzip
      str "(GlobalG.global_initialized_types (GF := GF))[\""; str g; str "\"]? = "
      str "some (GlobalType.mk ("; ppProd pt; str ") (fun "; CoqPp.ppAsTuple str pn; str " => ("; ppTypeExprRec rt none .none gt.type; str " : RefinedType GF))) →"; sp
    | _ => pure ()
  str "⊢ "
  for f in usedFunctions do
    let inlinedDef : Option FuncDef := match ast.functions.lookup f with
      | some (.fdef d) => if isInlined d then some d else none
      | _ => none
    let contextInstantiations : List CoqExpr ←
      if f == def_.name then pure (funcAnnot.context.map (fun (name, _) => CoqExpr.ident name))
      else match ast.functions.lookup f with
        | some d =>
          let items := getContextItems d
          let insts := items.map (fun name => funcAnnot.instantiations.lookup name)
          if insts.all Option.isSome then pure (insts.filterMap id)
          else panicNoPos s!"Context instantiation unsuccessful for function [{def_.name}]."
        | none => pure []
    str "global_"; str f; str " ◁ᵥ global_"; str f; str " @@ "
    match inlinedDef with
    | some d => do str "inline_function_ptr "; ppImpl d
    | none =>
      if contextInstantiations.isEmpty then do str "function_ptr type_of_"; str f
      else do str "function_ptr (type_of_"; str f; str " "; ppSep " " (ppSimpleCoqExpr true) contextInstantiations; str ")"
    str " -∗"; sp
  let contextNames := funcAnnot.context.map (·.1)
  -- the section's `GF` named at `typed_function` (as S-spec-type: Lean does not find it from the section)
  str "typed_function (GF := GF) "; ppImpl def_; str " (type_of_"; str def_.name; str " "; ppSep " " str contextNames; str ") := by"; closeBox; sp
  match proofKind with
  | .manual (from_, file, thm) =>
    -- `Proof. refine thm. Qed.`: inside `theorem type_f` the bare `type_f` is Lean's recursive reference to the
    -- theorem itself, which shadows the side module's lemma of that name (Coq's section lemma is not in scope in its
    -- own proof), so the lemma is named in full: the side module's namespace, which is its module path, then the
    -- annotation's name (P-manual). Nothing is declared or looked up at the top level.
    -- A library root is not a side module of the project: its modules declare in the library's namespaces
    -- (`RefinedC.Caesium`, `RefinedC.Typing`), not in one named after the module, so there is no such name to print.
    if from_ == "caesium" || from_ == "refinedc.typing" then
      panicNoPos s!"Manual proof of [{def_.name}] names a module of the library ([{from_}:{file}]). The Lean port supports a manual proof in a side file of the project only: its theorem is found in the side module's own namespace, and a library module has none."
    str "  refine "; str (importModulePath (from_, file)); str "."; str thm
    closeBox; sp; str "end proof_"; str def_.name; sp; str "end "; str (CoqPath.toString coqPath); str ".generated_proof_"; str def_.name; closeBox
  | _ =>
  let ppIntros (xs : List (Ident × CoqExpr)) : PP Unit := do
    match xs with
    | [] => str "[]"
    | [x] => str (kw x.1)
    | x :: xs => do
      for _ in xs do str "["
      str (kw x.1)
      for y in xs do str " "; str (kw y.1); str "]"
  -- `Proof.` is the `:= by` above; `Local Open Scope printing_sugar.` (printing only) is dropped
  openVbox 2; str "  "
  str "start_function \""; str def_.name; str "\" ("; ppIntros funcAnnot.parameters; str ")"
  if !def_.vars.isEmpty || !def_.args.isEmpty then
    str " =>"
    for (x, _) in def_.args do str " arg_"; str x
    for (x, _) in def_.vars do str " local_"; str x
  sp
  if !funcAnnot.parameters.isEmpty then
    str "prepare_parameters ("; ppSep " " (fun (x, _) => str (kw x)) funcAnnot.parameters; str ")"; sp
  -- `pp_state_descr print_unused print_exist sd`: an Iris assertion, wrapped in `iprop(…)` where the Coq is in `%I`
  let ppStateDescr (printUnused printExist : Bool) (sd : StateDescr) : PP Unit := do
    if printExist then
      for (id, e) in sd.exists_ do
        sp; str "∃ "; str (kw id); str " : "; ppSimpleCoqExpr false e; str ","
    let used ← sd.invVars.mapM fun (id, ty) => do
      match def_.args.lookup id with
      | some layout =>
        if (def_.vars.lookup id).isSome then
          panicNoPos s!"[{id}] denotes both an argument and a local variable of function [{def_.name}]."
        let toplevelTy ← match (def_.args.findIdx? (fun (s, _) => s == id)).bind (fun i => funcAnnot.args[i]?) with
          | some t => pure t
          | none => assertFalse 1364 43
        let _ := toplevelTy
        pure ("arg_" ++ id, (layout, some ty))
      | none =>
        match def_.vars.lookup id with
        | some layout => pure ("local_" ++ id, (layout, some ty))
        | none => panicNoPos s!"[{id}] is neither a local variable nor an argument."
    let unused ← do
      let unusedArgs ← (def_.args.filter (fun (id, _) => used.all (fun (v, _) => v != "arg_" ++ id))).mapM fun (id, layout) => do
        let ty ← match (def_.args.findIdx? (fun (s, _) => s == id)).bind (fun i => funcAnnot.args[i]?) with
          | some t => pure t
          | none => assertFalse 1392 43
        pure ("arg_" ++ id, (layout, some ty))
      let unusedVars := (def_.vars.filter (fun (id, _) => used.all (fun (v, _) => v != "local_" ++ id))).map
        fun (id, layout) => ("local_" ++ id, (layout, (none : Option TypeExpr)))
      pure (unusedArgs ++ unusedVars)
    let allVars := if printUnused then unused ++ used else used
    let mut first := true
    match allVars, sd.constrs with
    | [], [] => str "True"
    | vs, cs =>
      for (id, (layout, tyOpt)) in vs do
        if first then first := false else str " ∗"
        match tyOpt with
        | none => do sp; str id; str " ◁ₗ uninit "; ppLayout true layout
        | some ty => do sp; str id; str " ◁ₗ "; ppTypeExpr rt ty
      for c in cs do
        if first then first := false else str " ∗"
        sp; ppConstr rt c
  let invs := collectInvs def_
  -- `split_blocks ((<[ "b" := inv ]> $ … $ ∅)%I : gmap label (iProp Σ)) (hint :: … :: @nil Prop).`: the inserts'
  -- `$` as in the code file (L-dollar), each invariant under `iprop(…)` (P-iprop), `gmap label (IProp GF)` and
  -- `([] : List Prop)` the Lean spellings (P-names)
  str "split_blocks (("
  let ni := invs.length
  let mut i := 0
  for (id, annot) in invs do
    sp; str "  "; openVbox 2; str "<[ \""; str id; str "\" := iprop("
    ppStateDescr true true annot
    closeBox; sp; str ")]> "
    if i != ni - 1 then str "("
    i := i + 1
  sp; str "  ∅"; for _ in List.range (ni - 1) do str ")"
  sp; str ") : gmap label (IProp GF)) ("
  for hint in def_.hints do
    -- `IPROP_HINT (GF := GF)`: upstream's `IPROP_HINT \`{!typeG Σ}` fixes `Σ` through its class argument; the port's
    -- `IPROP_HINT {GF} {A B} (a : A) (P : B → IProp GF)` has nothing to fix `GF` from `iprop(True)`, and the stray
    -- `⊢ BundledGFunctors` goal made `split_blocks`' `clear` fail (P-hints)
    sp; str "  "; openVbox 2; str "IPROP_HINT (GF := GF) "
    match hint.kind with
    | .block bid =>
      str "(BLOCK_PRECOND \""; str bid; str "\") (fun _ : Unit => iprop("
      ppStateDescr false true hint.annot
    | .assert id =>
      let (ei, et) := hint.annot.exists_.unzip
      -- the pattern's `let`s before `iprop(`, not inside it: Coq's `%I` scope spans the `let … in` body, where
      -- iris-lean's `iprop(` elaborator takes a proposition and hands a `let` term to the term elaborator, which has no
      -- elaborator for `∗` (P-hints: `examples/tests.c`'s `test_rc_assert`, the first assert hint with two existentials)
      str "(ASSERT_COND \""; int id; str "\") (fun "; CoqPp.ppEncodedPattName false (ei.map kw); str " : "; ppAsProd (ppSimpleCoqExpr true) et; str " =>"; sp
      ppEncodedPattBindings ei
      str "iprop("; sp
      ppStateDescr false false hint.annot
    sp; str ")) ::"; closeBox
  sp; str "  ([] : List Prop)"; sp; str ")"
  -- P-script: upstream prints the same script into every proof — one bullet per block, `Unshelve.` and the
  -- side-condition chain, the `rc::tactics` items, `all: print_sidecondition_goal "f".`, then `Unshelve. all: try done;
  -- try apply: inhabitant; print_remaining_shelved_goal "f".`. That script is the library's tactic
  -- `generated_proof_script` (`RefinedC/Typing/GeneratedScript.lean`); what is printed is the function's own: its
  -- name, its blocks' labels in upstream's order, and its items as the tactic's list of hints (P-hints-list).
  sp; openVbox 2; str "generated_proof_script \""; str def_.name; str "\" ["
  ppSep ", " (fun id => do str "\""; str id; str "\"") ("#0" :: invs.map (·.1))
  str "]"
  -- P-hints-list: the `rc::tactics` items and the `rc::lemmas` sugar, in the source's order, one hint to a line, each
  -- line ending in a comma (so that a line can be taken out on its own). An item that names its goals itself —
  -- Lean's `all_goals …`, or the port's `liAllGoals …` by the corpus's convention (P-tactics-hole), where upstream's
  -- `all: …` stood — is the hint `(item)`, run on the goals that are left; an `rc::lemmas` item (`lemmasSugar?`,
  -- L-lemmas) is the lemma's name; from the first item that is neither, every item is `· (item)`, the bullet upstream
  -- prints for it (`+ item.`): the next goal, which it must close.
  let isAll (t : String) : Bool :=
    let isSelector (s : String) : Bool :=
      s == "all" || s == "all_goals" || s.toList.all (fun c => c.isDigit || c == ' ' || c == ',' || c == '-')
    match t.splitOn ":" with
    | [] => false
    | s :: _ => isSelector (CommentAnnot.camlTrim s) || (CommentAnnot.camlTrim t).startsWith "all_goals "
      || (CommentAnnot.camlTrim t).startsWith "liAllGoals "
  -- the parenthesis that closes an item: on a line of its own after an item with a `--` comment, which would
  -- otherwise take it
  let closeHint (t : String) : PP Unit := do
    if (t.splitOn "--").length > 1 then sp
    str ")"
  if !funcAnnot.tactics.isEmpty then
    str " ["
    let rec ppHintsAll : List String → PP (List String)
      | t :: ts =>
        if isAll t then do
          sp
          match lemmasSugar? t with
          | some l => str l
          | none => do str "("; str t; closeHint t
          str ","
          ppHintsAll ts
        else pure (t :: ts)
      | [] => pure []
    let bulletItems ← ppHintsAll funcAnnot.tactics
    for t in bulletItems do
      sp; str "· ("
      match lemmasSugar? t with
      | some l => do str "generated_lemmas_item "; str l; str ")"
      | none => do str t; closeHint t
      str ","
    closeBox; sp; str "]"
  else closeBox
  closeBox
  closeBox; sp; str "end proof_"; str def_.name; sp; str "end "; str (CoqPath.toString coqPath); str ".generated_proof_"; str def_.name; closeBox

end RefinedCFrontend.LeanPp
