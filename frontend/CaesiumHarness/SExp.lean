/-
frontend/CaesiumHarness/SExp.lean — THE S-EXPRESSION PRINTER over Caesium's syntax: the Lean side of the mechanical check of
the map against Coq (`scripts/upstream/check-caesium-map.sh`; SYNTAX-MAP.md's open point 4). ONE
grammar, printed here over `RefinedC.Caesium.function` and by the Gallina printer `scripts/upstream/caesium-map-sexp.v` over
`caesium.lang`'s types: every node is `(head item …)`, numbers are decimal, booleans `t`/`f`, names raw tokens (the
identifiers and labels of the 57 sources; a name outside `[A-Za-z0-9_#$.]` prints as `(unsafe-string)`, which can
never compare equal, so that a token the comparator could not read is noticed rather than mis-parsed). The two gmap
orders (`f_code`, a `Switch`'s map) are canonicalised by the comparator, not here. Structural recursion throughout.
-/
import CaesiumHarness.Harness
set_option autoImplicit false

namespace CaesiumHarness.SExp
open RefinedC.Caesium

def node (head : String) (items : List String) : String :=
  "(" ++ head ++ String.join (items.map (" " ++ ·)) ++ ")"
def safeChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '#' || c == '$' || c == '.'
/-- A name as a raw token; one the grammar cannot carry is flagged, never mis-parsed. -/
def name (s : String) : String := if !s.isEmpty && s.all safeChar then s else "(unsafe-string)"
def nat (n : Nat) : String := toString n
def int (z : Int) : String := toString z
def bool (b : Bool) : String := if b then "t" else "f"
def ly (l : layout) : String := node "ly" [nat l.ly_size, nat l.ly_align_log]
def it (i : int_type) : String := node "it" [nat i.it_byte_size_log, bool i.it_signed]
def member : Option var_name × layout → String
  | (some n, l) => node "m" [name n, ly l]
  | (none, l) => node "pad" [ly l]

mutual
def ot : op_type → String
  | .BoolOp => "bool"
  | .IntOp i => node "int" [it i]
  | .PtrOp => "ptr"
  | .StructOp sl l => node "struct" [node "members" (sl.sl_members.map member), node "ots" (ots l)]
  | .UntypedOp l => node "untyped" [ly l]
def ots : List op_type → List String
  | [] => []
  | o :: rest => ot o :: ots rest
end

def unop : un_op → String
  | .NotBoolOp => "notbool"
  | .NotIntOp => "notint"
  | .NegOp => "neg"
  | .CastOp o => node "cast" [ot o]
def binop : bin_op → String
  | .AddOp => "add" | .SubOp => "sub" | .MulOp => "mul" | .DivOp => "div" | .ModOp => "mod" | .AndOp => "and"
  | .OrOp => "or" | .XorOp => "xor" | .ShlOp => "shl" | .ShrOp => "shr" | .Comma => "comma"
  | .EqOp i => node "eq" [it i] | .NeOp i => node "ne" [it i] | .LtOp i => node "lt" [it i]
  | .GtOp i => node "gt" [it i] | .LeOp i => node "le" [it i] | .GeOp i => node "ge" [it i]
  | .PtrOffsetOp l => node "ptroff" [ly l] | .PtrNegOffsetOp l => node "ptrnegoff" [ly l]
  | .PtrDiffOp l => node "ptrdiff" [ly l]
def order : RefinedC.Caesium.order → String
  | .ScOrd => "sc" | .Na1Ord => "na1" | .Na2Ord => "na2"
def prov : RefinedC.Caesium.prov → String
  | .ProvNull => "null"
  | .ProvAlloc none => node "alloc" ["none"]
  | .ProvAlloc (some a) => node "alloc" [int a]
  | .ProvFnPtr => "fnptr"
def loc (l : RefinedC.Caesium.loc) : String := node "loc" [prov l.1, int l.2]
def mbyte : RefinedC.Caesium.mbyte → String
  | .MByte b none => node "b" [int b.byte_val, "none"]
  | .MByte b (some a) => node "b" [int b.byte_val, int a]
  | .MPtrFrag l n => node "frag" [loc l, nat n]
  | .MPoison => "poison"
def val (v : RefinedC.Caesium.val) : String := node "v" (v.map mbyte)

mutual
def expr : RefinedC.Caesium.expr → String
  | .Var x => node "var" [name x]
  | .Val v => node "val" [val v]
  | .UnOp op o e => node "unop" [unop op, ot o, expr e]
  | .BinOp op o1 o2 e1 e2 => node "binop" [binop op, ot o1, ot o2, expr e1, expr e2]
  | .CopyAllocId o e1 e2 => node "copyallocid" [ot o, expr e1, expr e2]
  | .Deref o t mc e => node "deref" [order o, ot t, bool mc, expr e]
  | .CAS t e1 e2 e3 => node "cas" [ot t, expr e1, expr e2, expr e3]
  | .Call f args => node "call" [expr f, node "es" (exprs args)]
  | .Concat es => node "concat" [node "es" (exprs es)]
  | .IfE t e1 e2 e3 => node "ife" [ot t, expr e1, expr e2, expr e3]
  | .Alloc l e => node "alloc" [ly l, expr e]
  | .SkipE e => node "skipe" [expr e]
  | .StuckE => "stucke"
def exprs : List RefinedC.Caesium.expr → List String
  | [] => []
  | e :: rest => expr e :: exprs rest
end

def join : Option label → String
  | none => "none"
  | some l => node "some" [name l]
def entry (p : Int × Nat) : String := node "e" [int p.1, nat p.2]

mutual
def stmt : RefinedC.Caesium.stmt → String
  | .Goto b => node "goto" [name b]
  | .Return e => node "return" [expr e]
  | .IfS t j e s1 s2 => node "ifs" [ot t, join j, expr e, stmt s1, stmt s2]
  | .Switch i e m bs d =>
    node "switch" [it i, expr e, node "map" (m.toList.map entry), node "bs" (stmts bs), stmt d]
  | .Assign o t e1 e2 s => node "assign" [order o, ot t, expr e1, expr e2, stmt s]
  | .Free l e s => node "free" [ly l, expr e, stmt s]
  | .SkipS s => node "skips" [stmt s]
  | .StuckS => "stucks"
  | .ExprS e s => node "exprs" [expr e, stmt s]
def stmts : List RefinedC.Caesium.stmt → List String
  | [] => []
  | s :: rest => stmt s :: stmts rest
end

def arg (a : var_name × layout) : String := node "a" [name a.1, ly a.2]
def block (b : label × RefinedC.Caesium.stmt) : String := node "block" [name b.1, stmt b.2]
def function (f : RefinedC.Caesium.function) : String :=
  node "fn" [node "args" (f.f_args.map arg), node "locals" (f.f_local_vars.map arg), node "init" [name f.f_init],
             node "code" (f.f_code.toList.map block)]

/-- The program as the comparator reads it, one record per line: `env <name> <loc>` for every function name at its
address and then every global of the main unit no function name shadows (exactly `assemble`'s `envOf` for the main
unit, the `Globals` the map resolved `global_<name>` with), `fn <name> <term>` for every function of the main unit
the map carried. A global's block is read back from the prologue: the i-th global over `assemble`'s order (the main
unit's, then the links') is the prologue's allocation i, checked against the global's layout and kind. -/
def program (p : Program) : Except String String := do
  let mut out := ""
  for (f, a) in p.addrs do
    out := out ++ s!"env\t{f}\t{loc (fn_loc a)}\n"
  let mut i : Int := 1
  for (src, gv) in p.globals do
    let some al := p.prologue.σ.st_heap.hs_allocs !! i
      | throw s!"global {gv.name} of {src}: the prologue has no allocation {i}"
    if al.al_len != gv.layout.ly_size || !decide (al.al_kind = GlobalAlloc) then
      throw s!"global {gv.name} of {src}: the prologue's allocation {i} is not its block"
    if src == p.source && (p.addrs.lookup gv.name).isNone then
      out := out ++ s!"env\t{gv.name}\t{loc (ProvAlloc (some i), al.al_start)}\n"
    i := i + 1
  for (f, fn, _) in p.functions do
    out := out ++ s!"fn\t{f}\t{function fn}\n"
  pure out

end CaesiumHarness.SExp
