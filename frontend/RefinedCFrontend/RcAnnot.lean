import RefinedCFrontend.RcAnnotAst
import RefinedCFrontend.Location
import RefinedCFrontend.OCaml.Escape
/-!
# RefinedCFrontend.RcAnnot — `frontend/rc_annot.ml` (RefinedC 2e89846b): the annotation grammar and the attribute readers

The OCaml grammar is an Earley grammar (`Earley_core`, blanks ` \t\n\r` skipped before every terminal, the whole
input consumed, trailing blanks allowed). It is transcribed rule for rule as a NONDETERMINISTIC recursive-descent parser:
a parser yields every (value, position) pair, alternatives in the grammar's order, and `parseString` keeps the parses
that consume the whole input. Earley keeps one derivation per span (its "merge" of equal nodes); the examples'
annotations are unambiguous, and a string with more than one complete parse is reported as a finding (the first parse
in rule order is used). The left-recursive rule `type_expr Cstr := type_expr Cstr "&" constr` is the left-associative
chain of `&` suffixes over the atom-level alternatives, which is the set of derivations the rule admits.

THE ERROR POSITION. `Earley.parse_string` raises `Parse_error (buf, pos)` at the position its main loop reached
(`internals.ml parse_buffer_aux`): positions are processed in increasing order, each the end of a successful terminal
read, so the last is the furthest any read reached; the blanks after it are skipped (`Blanks.default` through
`Input.read`) and the column of the result is `pos`. Terminals that read through `Input.read` (`Earley.string`,
`Earley.char`, `well_bracketed`) return an end at a line's last byte NORMALISED to `(next line, 0)`; the hand-written
black boxes `base_ident` and `integer` return `(same line, pos + nb)`, so at the end of a single-line argument they
leave `pos = length`. `rc_annot.ml`'s `loc_of_pos` then walks the argument's pieces with `pos < String.length piece`
and falls off the list (`assert false`, a crash of the frontend) exactly when `pos` is the argument's length: an
argument whose furthest read is an identifier or integer ending at its end, or an empty argument. The parser below
records every read's end as Earley keys it (`Reach`) and `earleyErrorCol` reproduces the skip and the normalisation,
so the port decides the crash where the OCaml crashes (the witnesses are the acceptance
tests, `scripts/upstream/check-frontend-acceptance.sh`). Offsets here are codepoints where the OCaml's are bytes: the
crash condition (the end is reached) is the same, and the column reported in the warning is converted to bytes.
-/

namespace RefinedCFrontend.RcAnnot

open RefinedCFrontend.OCaml (assertFailure)

/-! ## Earley's positions -/

/-- `Blanks.default`: spaces, tabs, newlines and carriage returns. -/
def isBlank (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r'

/-- How far the parse reached, as Earley records it: the furthest end of a successful terminal read, keyed
`(line, column)` over the lines of `Input.from_string` (a line runs up to and including its newline; the index after
the last line is the end-of-input buffer), normalised or not as the terminal returns it (module doc); and, beside
it, the antiquotation bodies met with more than one complete parse (text, number of parses). -/
structure Reach where
  key : Nat × Nat := (0, 0)
  ambiguous : List (String × Nat) := []

/-- `Input.from_string`'s lines: (start offset, length) of each, the newline included; no line after a final
newline (the end-of-input buffer follows); none for the empty string. -/
def inputLines (s : Array Char) : Array (Nat × Nat) := Id.run do
  let mut acc : Array (Nat × Nat) := #[]
  let mut start := 0
  for i in [0:s.size] do
    if h : i < s.size then
      if s[i] == '\n' then
        acc := acc.push (start, i + 1 - start)
        start := i + 1
  if start < s.size then acc := acc.push (start, s.size - start)
  return acc

/-- Earley's key of a read ending at offset `e` (`e = 0`: the parse's start): the `(line, column)` of the line of
its last byte, normalised to `(next line, 0)` at the line's end by the `Input.read` terminals (`norm`), left at
`(line, line length)` by the black boxes. -/
def keyOf (lines : Array (Nat × Nat)) (e : Nat) (norm : Bool) : Nat × Nat :=
  if e == 0 then (0, 0) else
  match lines.findIdx? (fun (st, len) => st ≤ e - 1 && e - 1 < st + len) with
  | none => (lines.size, 0)
  | some idx =>
    match lines[idx]? with
    | none => (lines.size, 0)
    | some (st, len) =>
      let col := e - st
      if norm && col ≥ len then (idx + 1, 0) else (idx, col)

/-- Earley's order on keys (`Input.buffer_before`: the line, then the column). -/
def keyLt (a b : Nat × Nat) : Bool := a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)

def Reach.reached (r : Reach) (k : Nat × Nat) : Reach := if keyLt r.key k then { r with key := k } else r

/-- `Input.read` at a key: the byte there (`none` for `'\255'`, the end of input) and the next key, normalised to
`(next line, 0)` when the byte is the line's last; past a line's end it reads on in the next line. -/
partial def inputRead (s : Array Char) (lines : Array (Nat × Nat)) : Nat × Nat → Option Char × (Nat × Nat)
  | (l, c) =>
    match lines[l]? with
    | none => (none, (l, c))
    | some (st, len) =>
      if c + 1 < len then (s[st + c]?, (l, c + 1))
      else if c + 1 == len then (s[st + c]?, (l + 1, 0))
      else inputRead s lines (l + 1, c - len)

/-- `Blanks.default` from a key: the key after the blanks (unchanged when the byte there is not a blank). -/
partial def skipBlanksFrom (s : Array Char) (lines : Array (Nat × Nat)) (k : Nat × Nat) : Nat × Nat :=
  match inputRead s lines k with
  | (some ch, next) => if isBlank ch then skipBlanksFrom s lines next else k
  | (none, _) => k

/-- The `pos` of `Parse_error (buf, pos)`: the column of the furthest key after the blanks (`parse_error`'s
`update_errpos errpos !buf' !col'`). -/
def earleyErrorCol (s : Array Char) (r : Reach) : Nat :=
  (skipBlanksFrom s (inputLines s) r.key).2

/-! ## The nondeterministic parser -/

/-- A parser: all (value, next position) pairs on the character array, the `Reach` threaded through — or an ABORT,
the OCaml's exceptions escaping Earley's black boxes (`well_bracketed`'s `assert false`, `int_of_string`'s
`Failure`), which kill the frontend. -/
def P (α : Type) := Array Char → Nat → Reach → Except String (List (α × Nat) × Reach)

/-- The outcome of `Earley.parse_string`: no complete parse (`Parse_error`, with its position's column), or an
abort. -/
inductive ParseFailure where
  | noParse (pos : Nat)
  | abort (msg : String)
  deriving Inhabited

/-- `List.flatMap` with an abort, the `Reach` threaded through. -/
def concatMapR {α β : Type} (f : α → Reach → Except String (List β × Reach)) : List α → Reach → Except String (List β × Reach)
  | [], r => .ok ([], r)
  | a :: rest, r =>
    match f a r with
    | .error e => .error e
    | .ok (ys, r) =>
      match concatMapR f rest r with
      | .error e => .error e
      | .ok (zs, r) => .ok (ys ++ zs, r)

namespace P
variable {α β : Type}

def pure (a : α) : P α := fun _ p r => .ok ([(a, p)], r)
def bind (m : P α) (f : α → P β) : P β := fun s p r =>
  match m s p r with
  | .error e => .error e
  | .ok (xs, r) => concatMapR (fun (a, p') r => f a s p' r) xs r
instance : Monad P where
  pure := P.pure
  bind := P.bind
/-- Alternatives, in rule order. -/
def alt (a b : P α) : P α := fun s p r =>
  match a s p r with
  | .error e => .error e
  | .ok (xs, r) =>
    match b s p r with
    | .error e => .error e
    | .ok (ys, r) => .ok (xs ++ ys, r)
instance : OrElse (P α) := ⟨fun a b => alt a (b ())⟩
def fail : P α := fun _ _ r => .ok ([], r)
/-- An abort: an exception out of the OCaml grammar. -/
def abort (msg : String) : P α := fun _ _ _ => .error msg
def empty : P Unit := P.pure ()
partial def skipBlanks (s : Array Char) (p : Nat) : Nat :=
  if h : p < s.size then (if isBlank s[p] then skipBlanks s (p + 1) else p) else p
def matchesAt (s : Array Char) (p : Nat) (t : String) : Bool :=
  let ts := t.toList
  let rec go (p : Nat) : List Char → Bool
    | [] => true
    | c :: cs => (if h : p < s.size then s[p] == c else false) && go (p + 1) cs
  go p ts
/-- A successful read ending at `e`: the result, the `Reach` advanced to the read's key. -/
def read (s : Array Char) (r : Reach) (a : α) (e : Nat) (norm : Bool) : Except String (List (α × Nat) × Reach) :=
  .ok ([(a, e)], r.reached (keyOf (inputLines s) e norm))
/-- A string terminal (`Earley.string`: blanks skipped before it; the end read through `Input.read`, normalised). -/
def lit (t : String) : P Unit := fun s p r =>
  let p := skipBlanks s p
  if matchesAt s p t then read s r () (p + t.length) true else .ok ([], r)
def isIdentFirst (c : Char) : Bool := c.isAlpha || c == '_'
def isIdentChar (c : Char) : Bool := c.isAlpha || c == '_' || c.isDigit
/-- `base_ident` (regexp `[A-Za-z_][A-Za-z_0-9]*`), a black box (its end not normalised); `noBlank` for the
`'&' - base_ident` sequence (`no_blank_test`: no blank skipped before it). -/
def baseIdentGen (noBlank : Bool) : P String := fun s p r =>
  let p := if noBlank then p else skipBlanks s p
  if h : p < s.size then
    if isIdentFirst s[p] then
      let rec go (q : Nat) : Nat := if h : q < s.size then (if isIdentChar s[q] then go (q + 1) else q) else q
      let q := go (p + 1)
      read s r (String.ofList ((s.extract p q).toList)) q false
    else .ok ([], r)
  else .ok ([], r)
def baseIdent : P String := baseIdentGen false
/-- `no_star` (`Earley.test`: the byte after the blanks is not `*`); a test reads nothing. -/
def noStar : P Unit := fun s p r =>
  let q := skipBlanks s p
  if h : q < s.size then (if s[q] == '*' then .ok ([], r) else .ok ([((), p)], r)) else .ok ([((), p)], r)
/-- `ident`. -/
def ident : P String := (do let id ← baseIdent; noStar; P.pure id) <|> (do lit "void*"; P.pure "void*")
/-- `ty_name`. -/
def tyName : P String :=
  baseIdent <|> (do lit "&"; let id ← baseIdentGen true; P.pure ("&" ++ id))
/-- `integer` (regexp `[0-9]+`), a black box (its end not normalised). -/
def integer : P Nat := fun s p r =>
  let p := skipBlanks s p
  if h : p < s.size then
    if s[p].isDigit then
      let rec go (q : Nat) : Nat := if h : q < s.size then (if s[q].isDigit then go (q + 1) else q) else q
      let q := go (p + 1)
      match (String.ofList ((s.extract p q).toList)).toNat? with
      | some n =>
        -- `int_of_string`: `Failure` beyond max_int escapes the grammar and kills the frontend
        if n ≤ 4611686018427387903 then read s r n q false else .error "Failure(\"int_of_string\")"
      | none => .ok ([], r)
    else .ok ([], r)
  else .ok ([], r)
/-- `{ g }?` -/
def opt (g : P α) : P (Option α) := alt (do let a ← g; P.pure (some a)) (P.pure none)
/-- `{ g }*` (the most repetitions first). -/
partial def many (g : P α) : P (List α) :=
  alt (do let a ← g; let as ← many g; P.pure (a :: as)) (P.pure [])
/-- `{ g }+` -/
def many1 (g : P α) : P (List α) := do let a ← g; let as ← many g; P.pure (a :: as)
/-- `pattern`. -/
def pattern : P Pattern :=
  (do lit "("; lit ")"; P.pure [])
  <|> (do let x ← ident; P.pure [x])
  <|> (do lit "("; let x ← ident; let xs ← many1 (do lit ","; ident); lit ")"; P.pure (x :: xs))

end P

/-- `Earley.parse_string gr Blanks.default str` run to its complete parses: those in rule order (the first is the
OCaml's result; more than one is the ambiguity finding) and the `Reach`; an abort of the grammar's black boxes is
passed on. -/
def runGrammar {α : Type} (g : P α) (str : String) : Except String (List α × Reach) :=
  let s := str.toList.toArray
  match g s 0 {} with
  | .error m => .error m
  | .ok (results, r) => .ok ((results.filter (fun (_, q) => P.skipBlanks s q == s.size)).map (·.1), r)

/-! ## The well-bracketed black box -/

/-- `well_bracketed c_op c_cl anti_gr` (rc_annot.ml:21-94): the characters between `c_op` and its matching `c_cl`,
split at `!{…}` antiquotations (each parsed by `anti`, a separate `Earley.parse_string` with its own error position:
its reach does not enter the outer one, its ambiguities are recorded); a backslash must be followed by `"` or `\` and
is dropped. Gives up (no parse) where the OCaml gives up; an antiquotation that does not parse is the OCaml's
`assert false` (`rc_annot.pp.ml:23:65`): an abort. The closing bracket is read through `Input.read`: the end is
normalised. -/
partial def wellBracketed (cOp cCl : Char) (anti : String → Except ParseFailure (TypeExpr × Nat)) : P CoqTerm :=
  fun s p0 r =>
  let p0 := P.skipBlanks s p0
  if h : p0 < s.size then if s[p0] != cOp then .ok ([], r) else
    -- state: 0 = Init i, 1 = Bang i, 2 = Anti (k, i)
    let rec loop (state : Nat) (i k : Nat) (elts : List (QuotElt TypeExpr)) (amb : List (String × Nat))
        (buf : String) (pos : Nat) : Except String (Option (List (QuotElt TypeExpr) × Nat × List (String × Nat))) :=
      if hp : pos < s.size then
        let c := s[pos]
        if c == '\\' then
          -- escape: the next character must be EOF, `"` or `\`; the backslash is removed
          if hn : pos + 1 < s.size then
            let c2 := s[pos + 1]
            if c2 == '"' || c2 == '\\' then loop state i k elts amb buf (pos + 1) else .ok none
          else loop state i k elts amb buf (pos + 1)
        else if state == 0 && c == cOp then loop 0 (i + 1) k elts amb (buf.push c) (pos + 1)
        else if state == 0 && i == 1 && c == cCl then .ok (some ((QuotElt.plain buf :: elts).reverse, pos + 1, amb))
        else if state == 0 && c == cCl then loop 0 (i - 1) k elts amb (buf.push c) (pos + 1)
        else if state == 0 && c == '!' then loop 1 i k elts amb buf (pos + 1)
        else if state == 1 && c == '{' then loop 2 i 1 (QuotElt.plain buf :: elts) amb "" (pos + 1)
        else if state == 1 then loop 0 i k elts amb (buf.push '!') pos
        else if state == 2 && c == '{' then loop 2 i (k + 1) elts amb (buf.push c) (pos + 1)
        else if state == 2 && c == '}' && k == 1 then
          match anti buf with
          | .ok (ty, n) =>
            loop 0 i k (QuotElt.anti ty :: elts) (if n > 1 then amb ++ [(buf, n)] else amb) "" (pos + 1)
          | .error (.noParse _) => .error (assertFailure "frontend/rc_annot.pp.ml" 23 65)
          | .error (.abort m) => .error m
        else if state == 2 && c == '}' then loop 2 i (k - 1) elts amb (buf.push '}') (pos + 1)
        else loop state i k elts amb (buf.push c) (pos + 1)
      else .ok none   -- EOF: give_up
    match loop 0 1 0 [] [] "" (p0 + 1) with
    | .ok (some (elts, pos, amb)) =>
      let r := r.reached (keyOf (inputLines s) pos true)
      .ok ([(elts, pos)], { r with ambiguous := r.ambiguous ++ amb })
    | .ok none => .ok ([], r)
    | .error m => .error m
  else .ok ([], r)

/-! ## The main grammar -/

/-- The precedence levels of `type_expr @(p : [`Atom | `Cstr | `Full])`. -/
inductive Lvl where | atom | cstr | full
  deriving BEq

def Lvl.geAtom : Lvl → Bool | _ => true
def Lvl.geCstr : Lvl → Bool | .atom => false | _ => true
def Lvl.geFull : Lvl → Bool | .full => true | _ => false

mutual

/-- `coq_term`: `{…}` with antiquotations parsed as `type_expr Full`. -/
partial def coqTerm : P CoqTerm := wellBracketed '{' '}' parseTypeExprFull

/-- `iris_term`: `[…]`. -/
partial def irisTerm : P CoqTerm := wellBracketed '[' ']' parseTypeExprFull

/-- `coq_expr`. -/
partial def coqExpr : P CoqExpr :=
  (do let x ← P.ident; P.pure (CoqExpr.ident x)) <|> (do let s ← coqTerm; P.pure (CoqExpr.all s))

/-- `constr`. -/
partial def constr : P Constr :=
  (do let s ← irisTerm; P.pure (Constr.iris s))
  <|> (do P.lit "∃"; let x ← P.ident; let a ← P.opt (do P.lit ":"; coqExpr); P.lit "."; let c ← constr
          P.pure (Constr.exist x a c))
  <|> (do let c ← coqExpr; P.pure (Constr.coq c))
  <|> (do P.lit "global"; let x ← P.ident; P.lit ":"; let ty ← typeExpr .full; P.pure (Constr.glob x ty))
  <|> (do let k ← ptrKind; let x ← P.ident; P.lit ":"; let ty ← typeExpr .full; P.pure (Constr.own x k ty))
  <|> (do let x ← P.ident; P.lit ":"; let ty ← typeExpr .full; P.pure (Constr.val x ty))

/-- `ptr_kind`. -/
partial def ptrKind : P PtrKind :=
  (do P.lit "own"; P.pure PtrKind.own)
  <|> (do P.lit "shr"; P.pure PtrKind.shr)
  <|> (do P.lit "frac"; let e ← coqExpr; P.pure (PtrKind.frac e))

/-- The `Atom`-level alternatives of `type_expr` (`coq_expr {"@" atom}?`, `ty_name < … >`, `...`, `( full )`,
`[ … ]`): the parses the `Cstr` rule may extend (a parenthesised `∃` included). -/
partial def typeExprAtom : P TypeExpr :=
  (do let c ← coqExpr; let ty ← P.opt (do P.lit "@"; typeExpr .atom)
      P.pure (match c, ty with
        | .ident x, none => TypeExpr.params x []
        | _, none => TypeExpr.coq c
        | _, some ty => TypeExpr.refine c ty))
  <|> (do let id ← P.tyName; P.lit "<"; let tys ← typeArgs; P.lit ">"; P.pure (TypeExpr.params id tys))
  <|> (do P.lit "..."; P.pure TypeExpr.dots)
  <|> (do P.lit "("; let ty ← typeExpr .full; P.lit ")"; P.pure ty)
  <|> (do P.lit "["; let tys ← typeElems; P.lit "]"; P.pure (TypeExpr.list tys))

/-- `type_expr @p`: the Atom alternatives; at `Cstr` and above each of their parses extended by 0, 1, 2, … `"&"
constr` suffixes (the Cstr rule `ty:(type_expr `Cstr) "&" c:constr`, whose left operand is every alternative but
the `∃` one); at `Full` the `∃` alternative as well, unextended. -/
partial def typeExpr (p : Lvl) : P TypeExpr := fun s pos r =>
  match typeExprAtom s pos r with
  | .error e => .error e
  | .ok (atoms, r) =>
    let extendedE := if p.geCstr then concatMapR (fun (ty, q) r => typeExtend s ty q 64 r) atoms r else .ok (atoms, r)
    match extendedE with
    | .error e => .error e
    | .ok (extended, r) =>
      let existsE :=
        if p.geFull then
          (do P.lit "∃"; let pat ← P.pattern; let a ← P.opt (do P.lit ":"; coqExpr); P.lit "."; let ty ← typeExpr .full
              P.pure (TypeExpr.exists pat a ty)) s pos r
        else .ok ([], r)
      match existsE with
      | .error e => .error e
      | .ok (ex, r) => .ok (extended ++ ex, r)

/-- The parse `(ty, q)` extended by 0, 1, 2, … `"&" constr` suffixes (bounded by `fuel`). -/
partial def typeExtend (s : Array Char) (ty : TypeExpr) (q : Nat) (fuel : Nat) (r : Reach)
    : Except String (List (TypeExpr × Nat) × Reach) :=
  match fuel with
  | 0 => .ok ([(ty, q)], r)
  | fuel + 1 =>
    match (do P.lit "&"; constr) s q r with
    | .error e => .error e
    | .ok (suffixes, r) =>
      match concatMapR (fun (c, q') r => typeExtend s (TypeExpr.constr ty c) q' fuel r) suffixes r with
      | .error e => .error e
      | .ok (rest, r) => .ok ((ty, q) :: rest, r)

/-- `type_expr_arg`. -/
partial def typeExprArg : P TypeExprArg :=
  (do let ty ← typeExpr .full; P.pure (TypeExprArg.expr ty))
  <|> (do P.lit "λ"; let pat ← P.pattern; let a ← P.opt (do P.lit ":"; coqExpr); P.lit "."; let tya ← typeExprArg
          P.pure (TypeExprArg.lambda pat a tya))

/-- `type_args`. -/
partial def typeArgs : P (List TypeExprArg) :=
  P.empty.bind (fun _ => P.pure [])
  <|> (do let e ← typeExprArg; let es ← P.many (do P.lit ","; typeExprArg); P.pure (e :: es))

/-- `type_elems`. -/
partial def typeElems : P (List TypeExpr) :=
  P.empty.bind (fun _ => P.pure [])
  <|> (do let e ← typeExpr .full; let es ← P.many (do P.lit ";"; typeExpr .full); P.pure (e :: es))

/-- `Earley.parse_string gr Blanks.default s`: the first complete parse in rule order, with the number of complete
parses (more than one: the ambiguity finding); `Parse_error` (`noParse`, with its position's column) otherwise;
an abort of the grammar's black boxes is passed on. -/
partial def parseString {α : Type} (g : P α) (str : String) : Except ParseFailure (α × Nat) :=
  match runGrammar g str with
  | .error m => .error (.abort m)
  | .ok ([], r) => .error (.noParse (earleyErrorCol str.toList.toArray r))
  | .ok (a :: rest, _) => .ok (a, rest.length + 1)

/-- `Earley.parse_string (type_expr `Full) Blanks.default` — the whole string, trailing blanks allowed. -/
partial def parseTypeExprFull (str : String) : Except ParseFailure (TypeExpr × Nat) :=
  parseString (typeExpr .full) str

end

/-- The key of an `Invalid_annot` raised with no position (`invalid_annot_no_pos`: a data-less fresh key in the
OCaml): a sentinel no pool holds, so `Location.get` answers `None` as it does there. -/
def noPosKey : Location.T := 4611686018427387903

/-! ## Entry points (`{4 Annotations on …}`) -/

def annotParameter : P (Ident × CoqExpr) := do let id ← P.ident; P.lit ":"; let s ← coqExpr; P.pure (id, s)
def annotRefine : P (Ident × CoqExpr) := annotParameter
def annotTypedef : P (Ident × TypeExpr) := do let id ← P.ident; P.lit ":"; let ty ← typeExpr .full; P.pure (id, ty)
def annotType : P Ident := P.ident
def annotSize : P CoqExpr := coqExpr
def annotExist : P (Ident × CoqExpr) := annotParameter
def annotConstr : P Constr := constr
def annotLet : P (Ident × Option CoqExpr × CoqExpr) := do
  let id ← P.ident; let ty ← P.opt (do P.lit ":"; coqExpr); P.lit "="; let d ← coqExpr; P.pure (id, ty, d)
def annotUnfoldOrder : P Nat := P.integer
def taggedUnion : P CoqExpr := coqExpr
def unionTag : P TagSpec := do
  let c ← P.ident
  let l ← P.many (do P.lit "("; let x ← P.ident; P.lit ":"; let e ← coqExpr; P.lit ")"; P.pure (x, e))
  P.pure (c, l)
def annotField : P TypeExpr := typeExpr .full
def annotGlobal : P TypeExpr := typeExpr .full
def annotContext : P (Ident × CoqExpr) := annotParameter
def annotInstantiate : P (Ident × CoqExpr) := do let id ← P.ident; P.lit ":="; let s ← coqExpr; P.pure (id, s)
def annotArg : P TypeExpr := typeExpr .full
def annotRequires : P Constr := constr
def annotReturns : P TypeExpr := typeExpr .full
def annotEnsures : P Constr := constr
def annotArgs : P AnnotArg := do
  let i ← P.integer; P.lit ":"; let j ← P.integer; let e ← coqExpr; P.pure (i, j, e)
def annotManual : P ManualProof := do
  let f ← P.ident; let fs ← P.many (do P.lit "."; P.ident); P.lit ":"; let file ← P.ident; P.lit ","; let thm ← P.ident
  P.pure (".".intercalate (f :: fs), file, thm)
def annotInvVar : P (Ident × TypeExpr) := do let id ← P.ident; P.lit ":"; let ty ← typeExpr .full; P.pure (id, ty)

def typedefRef : P (Ident × CoqExpr) := annotParameter
def typedefRefs : P (List (Ident × CoqExpr)) :=
  P.empty.bind (fun _ => P.pure []) <|> (do let r ← typedefRef; let rs ← P.many (do P.lit ","; typedefRef); P.pure (r :: rs))
def typedefArg : P (Ident × CoqExpr) := annotParameter
def typedefArgs : P (List (Ident × CoqExpr)) :=
  P.empty.bind (fun _ => P.pure []) <|> (do let a ← typedefArg; let as ← P.many (do P.lit ","; typedefArg); P.pure (a :: as))

/-- `typedef` (the `//@rc::typedef` grammar). -/
def typedef : P Typedef := do
  let refs ← P.opt (do P.lit "("; let r ← typedefRefs; P.lit ")"; P.lit "@"; P.pure r)
  let id ← P.ident
  let args ← P.opt (do P.lit "<"; let a ← typedefArgs; P.lit ">"; P.pure a)
  let unfoldOrder ← P.opt (do P.lit "["; P.lit "unfold_order"; P.lit "("; let i ← P.integer; P.lit ")"; P.lit "]"; P.pure i)
  let immovable ← P.opt (do P.lit "["; P.lit "immovable"; P.lit "]")
  P.lit ":="
  let ty ← typeExpr .full
  P.pure { id, refinements := refs.getD [], parameters := args.getD [], body := ty,
           immovable := immovable.isSome, unfoldOrder := unfoldOrder.getD defaultUnfoldOrder }

/-- `annot_lemmas`. -/
def annotLemmas (l : List String) : List String := l.map (fun s => s!"all: try by apply: {s}; solve_goal.")

/-! ## Parsing of attributes -/

/-- `rc_attr_arg`. -/
structure RcAttrArg where
  value : Location.Located String
  pieces : List (Location.Located String)

/-- `rc_attr`. -/
structure RcAttr where
  id : Location.Located String
  args : List RcAttrArg

/-- The location of an `Invalid_annot`: a key of the rc pool, or — for `parse_attr`'s parse error, which the OCaml
mints at `loc_of_pos` — the piece the error position falls in and the byte offset there (the key is minted by the
handler, `AilToCoq.handleInvalidAnnotE`, which owns the pool). -/
inductive AnnotLoc where
  | key (k : Location.T)
  | inPiece (piece : Location.T) (byteOffset : Nat)

/-- `Invalid_annot of Location.t * string`. -/
abbrev InvalidAnnot := AnnotLoc × String

/-- The failures of the annotation readers: `Invalid_annot` (caught by `handle_invalid_annot`, a warning), or a fatal
abort the OCaml lets escape (`int_of_string`'s `Failure`, the grammar's and `loc_of_pos`'s `assert false`), carried
as OCaml's `Printexc.to_string` text. -/
inductive AnnotError where
  | invalid (e : InvalidAnnot)
  | fatal (exn : String)

/-- The readers' monad: the failures above over a log of ambiguity findings (Earley merges derivations silently; the
port reports a string with more than one complete parse), kept across a throw as the OCaml's side effects are. -/
abbrev AnnotM := ExceptT AnnotError (StateM (Array String))

def invalidAnnot {α : Type} (loc : Location.T) (msg : String) : AnnotM α := throw (.invalid (.key loc, msg))
def fatalAnnot {α : Type} (exn : String) : AnnotM α := throw (.fatal exn)
def annotFinding (msg : String) : AnnotM Unit := modify (·.push msg)

/-- `loc_of_pos`'s `find`: the piece `pos` falls in and the offset there (in bytes, as the OCaml's `col + i` is);
`none` when `pos` is past the pieces' total length. -/
def findPiece (pos : Nat) : List (Location.Located String) → Option (Location.T × Nat)
  | [] => none
  | p :: ps => if pos < p.elt.length then some (p.loc, (p.elt.take pos).utf8ByteSize) else findPiece (pos - p.elt.length) ps

/-- `parse_attr`. A parse error's location is `loc_of_pos`'s (`AnnotLoc.inPiece`); an error position past the
argument's pieces is `loc_of_pos`'s `assert false` (`rc_annot.pp.ml:835:18`), which kills the frontend: an abort.
Every argument parsed is counted for the ambiguity finding, so the finding arises exactly where the OCaml parses. -/
def parseAttr (attr : RcAttr) : AnnotM Annot := do
  let id := attr.id
  let args := attr.args
  let error {α : Type} (msg : String) : AnnotM α := invalidAnnot id.loc s!"Annotation [{id.elt}] {msg}."
  let parse {α : Type} (gr : P α) (arg : RcAttrArg) : AnnotM α := do
    match runGrammar gr arg.value.elt with
    | .error m => fatalAnnot m
    | .ok ([], r) =>
      match findPiece (earleyErrorCol arg.value.elt.toList.toArray r) arg.pieces with
      | some (piece, i) => throw (.invalid (.inPiece piece i, "No parse in annotation."))
      | none => fatalAnnot (assertFailure "frontend/rc_annot.pp.ml" 835 18)
    | .ok (a :: rest, r) =>
      if !rest.isEmpty then
        annotFinding s!"rc annotation [{id.elt}] argument has {rest.length + 1} complete parses (the first in rule order is used): {arg.value.elt}"
      for (body, n) in r.ambiguous do
        annotFinding s!"rc annotation [{id.elt}] antiquotation has {n} complete parses (the first in rule order is used): {body}"
      pure a
  let singleArg {α : Type} (gr : P α) (c : α → Annot) : AnnotM Annot :=
    match args with
    | [s] => do pure (c (← parse gr s))
    | _ => error "should have exactly one argument"
  let manyArgs {α : Type} (gr : P α) (c : List α → Annot) : AnnotM Annot :=
    match args with
    | [] => error "should have at least one argument"
    | _ => do pure (c (← args.mapM (parse gr)))
  let rawSingleArg (c : String → Annot) : AnnotM Annot :=
    match args with
    | [a] => pure (c a.value.elt)
    | _ => error "should have exactly one argument"
  let rawManyArgs (c : List String → Annot) : AnnotM Annot :=
    match args with
    | [] => error "should have at least one argument"
    | _ => pure (c (args.map (·.value.elt)))
  let noArgs (c : Annot) : AnnotM Annot :=
    match args with
    | [] => pure c
    | _ => error "should not have arguments"
  match id.elt with
  | "context" => manyArgs annotContext Annot.context
  | "instantiate" => manyArgs annotInstantiate Annot.instantiate
  | "parameters" => manyArgs annotParameter Annot.parameters
  | "refined_by" => manyArgs annotRefine Annot.refinedBy
  | "typedef" => singleArg annotTypedef Annot.typedef
  | "size" => singleArg annotSize Annot.size
  | "exists" => manyArgs annotExist Annot.exist
  | "let" => manyArgs annotLet Annot.lets
  | "constraints" => manyArgs annotConstr Annot.constraint
  | "immovable" => noArgs Annot.immovable
  | "tagged_union" => singleArg taggedUnion Annot.taggedUnion
  | "union_tag" => singleArg unionTag Annot.unionTag
  | "field" => singleArg annotField Annot.field
  | "global" => singleArg annotGlobal Annot.global
  | "args" => manyArgs annotArg Annot.args
  | "requires" => manyArgs annotRequires Annot.requires
  | "returns" => singleArg annotReturns Annot.returns
  | "ensures" => manyArgs annotEnsures Annot.ensures
  | "annot" => rawSingleArg Annot.annot
  | "asrt" => noArgs Annot.assert
  | "inv_vars" => manyArgs annotInvVar Annot.invVars
  | "annot_args" => manyArgs annotArgs Annot.annotArgs
  | "tactics" => rawManyArgs Annot.tactics
  | "lemmas" => rawManyArgs (fun l => Annot.tactics (annotLemmas l))
  | "trust_me" => noArgs Annot.trustMe
  | "skip" => noArgs Annot.skip
  | "manual_proof" => singleArg annotManual Annot.manual
  | "block" => noArgs Annot.block
  | "full_block" => noArgs Annot.fullBlock
  | "inlined" => noArgs Annot.inlined
  | "unfold_order" => singleArg annotUnfoldOrder Annot.unfoldOrder
  | _ => error "undefined"

/-! ## High level parsing of attributes -/

/-- `function_annot`. -/
def functionAnnot (attrs : List RcAttr) : AnnotM FunctionAnnot := do
  let mut context : List (Ident × CoqExpr) := []
  let mut instantiate : List (Ident × CoqExpr) := []
  let mut parameters : List (Ident × CoqExpr) := []
  let mut args : List TypeExpr := []
  let mut exists_ : List (Ident × CoqExpr) := []
  let mut returns : Option TypeExpr := none
  let mut requires : List Constr := []
  let mut ensures : List Constr := []
  let mut tactics : List String := []
  let mut proof : ProofKind := .normal
  let mut inlined := false
  let mut nbAttrs := 0
  for attr in attrs do
    let id := attr.id
    let error {α : Type} (msg : String) : AnnotM α := invalidAnnot id.loc s!"Annotation [{id.elt}] {msg}."
    if inlined then error "should be the only attribute"
    nbAttrs := nbAttrs + 1
    let a ← parseAttr attr
    if proof.isSkipped then error "a skipped function should not have other annotations"
    match a, returns with
    | .skip, _ =>
      if !proof.isNormal then error "proof mode already specified"
      if nbAttrs != 1 then error "other annotations are given"
      proof := .skipped
    | .trustMe, _ =>
      if !proof.isNormal then error "proof mode already specified"
      proof := .trusted
    | .manual cfg, _ =>
      if !proof.isNormal then error "proof mode already specified"
      proof := .manual cfg
    | .parameters l, _ => parameters := parameters ++ l
    | .context l, _ => context := context ++ l
    | .instantiate bindings, _ =>
      for (name, value) in bindings do
        if (instantiate.lookup name).isSome then error s!"binds [{name}] more than once"
        instantiate := instantiate ++ [(name, value)]
    | .args l, _ => args := args ++ l
    | .returns ty, none => returns := some ty
    | .returns _, _ => error "already specified"
    | .requires l, _ => requires := requires ++ l
    | .ensures l, _ => ensures := ensures ++ l
    | .exist l, _ => exists_ := exists_ ++ l
    | .annotArgs _, _ => pure ()
    | .tactics l, _ => tactics := tactics ++ l
    | .inlined, _ =>
      if nbAttrs != 1 then error "should be the only attribute"
      proof := .inlined
      inlined := true
    | _, _ => error "is invalid for a function"
  if nbAttrs == 0 then proof := .skipped
  pure { parameters, context, instantiations := instantiate, args,
         returns := returns.getD (TypeExpr.params "void" []), exists_, requires, ensures, tactics, proofKind := proof }

/-- `function_annot_args`. -/
def functionAnnotArgs (attrs : List RcAttr) : AnnotM (List AnnotArg) := do
  let mut annotArgs : List AnnotArg := []
  for attr in attrs do
    if attr.id.elt != "annot_args" then pure ()
    else
      match ← parseAttr attr with
      | .annotArgs l => annotArgs := annotArgs ++ l
      | _ => fatalAnnot (assertFailure "frontend/rc_annot.pp.ml" 1027 16)
  pure annotArgs

/-- `member_annot`. -/
def memberAnnot (attrs : List RcAttr) : AnnotM MemberAnnot := do
  let mut annot : MemberAnnot := .none
  for attr in attrs do
    let id := attr.id
    let error {α : Type} (msg : String) : AnnotM α := invalidAnnot id.loc s!"Annotation [{id.elt}] {msg}."
    match ← parseAttr attr, annot with
    | .field ty, .none => annot := .field ty
    | .field _, _ => error "already specified"
    | .unionTag s, .none => annot := .utag s
    | .unionTag _, _ => error "already specified"
    | _, _ => error "is invalid for a field"
  pure annot

/-- `struct_annot`. -/
def structAnnot (attrs : List RcAttr) : AnnotM StructAnnot := do
  let mut parameters : List (Ident × CoqExpr) := []
  let mut refinedBy : List (Ident × CoqExpr) := []
  let mut exists_ : List (Ident × CoqExpr) := []
  let mut lets : List (Ident × Option CoqExpr × CoqExpr) := []
  let mut constrs : List Constr := []
  let mut size : Option CoqExpr := none
  let mut ptr : Option (Ident × TypeExpr) := none
  let mut immovable := false
  let mut unfoldOrder : Option Nat := none
  for attr in attrs do
    let id := attr.id
    let error {α : Type} (msg : String) : AnnotM α := invalidAnnot id.loc s!"Annotation [{id.elt}] {msg}."
    match ← parseAttr attr with
    | .taggedUnion e =>
      if attrs.length != 1 then error "must be the only annotation on a tagged union"
      return .taggedU e
    | .parameters l => parameters := parameters ++ l
    | .refinedBy l => refinedBy := refinedBy ++ l
    | .exist l => exists_ := exists_ ++ l
    | .lets l => lets := lets ++ l
    | .constraint l => constrs := constrs ++ l
    | .size s =>
      if size.isSome then error "already specified"
      size := some s
    | .typedef e =>
      if ptr.isSome then error "already specified"
      ptr := some e
    | .immovable =>
      if immovable then error "already specified"
      immovable := true
    | .unfoldOrder i =>
      match unfoldOrder with
      | some _ => error "already specified"
      | none => unfoldOrder := some i
    | _ => error "is invalid for a struct or a tagged union"
  pure (.basic { parameters, refinedBy, exists_ := exists_, lets, constrs, size, typedef := ptr, immovable,
                 unfoldOrder := unfoldOrder.getD defaultUnfoldOrder })

/-- `loop_annot`. -/
def loopAnnot (attrs : List RcAttr) : AnnotM (Option Bool × StateDescr) := do
  let mut exists_ : List (Ident × CoqExpr) := []
  let mut constrs : List Constr := []
  let mut vars : List (Ident × TypeExpr) := []
  let mut fullBlock : Option Bool := none
  for attr in attrs do
    let id := attr.id
    let error {α : Type} (msg : String) : AnnotM α := invalidAnnot id.loc s!"Annotation [{id.elt}] {msg}."
    let a ← parseAttr attr
    match a with
    | .exist l => exists_ := exists_ ++ l
    | .constraint l => constrs := constrs ++ l
    | .invVars l => vars := vars ++ l
    | .block =>
      match fullBlock with
      | some _ => error "mode already specified"
      | none => fullBlock := some false
    | .fullBlock =>
      match fullBlock with
      | some _ => error "mode already specified"
      | none => fullBlock := some true
    | _ => error "is invalid (wrong kind)"
  pure (fullBlock, { exists_ := exists_, constrs, invVars := vars })

/-- `raw_expr_annot`. -/
def rawExprAnnot (attrs : List RcAttr) : AnnotM (Option RawExprAnnot) := do
  let error {α : Type} (msg : String) : AnnotM α := invalidAnnot noPosKey s!"Expression annotation {msg}."
  match attrs with
  | [] => pure none
  | [attr] =>
    match ← parseAttr attr with
    | .annot s => pure (some (.annot s))
    | _ => error "is invalid (wrong kind)"
  | _ =>
    -- `List.filter (fun attr -> parse_attr attr <> Annot_assert) attrs`: every attribute is parsed (an invalid one raises)
    let mut filtered : List RcAttr := []
    for attr in attrs do
      match ← parseAttr attr with
      | .assert => pure ()
      | _ => filtered := filtered ++ [attr]
    if attrs.length == filtered.length then error "carries more than one attribute"
    else
      let (full, sd) ← loopAnnot filtered
      if full.isSome then error "has block annotation"
      else pure (some (.assert sd))

/-- `global_annot`. -/
def globalAnnot (attrs : List RcAttr) : AnnotM (Option GlobalAnnot) := do
  let mut typ : Option TypeExpr := none
  let mut parameters : List (Ident × CoqExpr) := []
  for attr in attrs do
    let id := attr.id
    let error {α : Type} (msg : String) : AnnotM α := invalidAnnot id.loc s!"Annotation [{id.elt}] {msg}."
    match ← parseAttr attr, typ with
    | .global e, none => typ := some e
    | .parameters l, _ => parameters := parameters ++ l
    | .global _, _ => error "already specified"
    | _, _ => error "is invalid for a global"
  match typ with
  | some ty => pure (some { parameters, type := ty })
  | none =>
    if let attr :: _ := attrs then
      invalidAnnot attr.id.loc "Global rc::parameters requires rc::global."
    pure none

end RefinedCFrontend.RcAnnot
