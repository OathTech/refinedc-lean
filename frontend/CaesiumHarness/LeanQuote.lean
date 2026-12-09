/-
frontend/CaesiumHarness/LeanQuote.lean — THE LEAN-TERM PRINTER over Caesium's syntax: the map's side of the Lean printer's
speedbump (`scripts/upstream/check-frontend-lean.sh`). The term the map (`SyntaxMap.lean`)
produced for a function, printed as Lean source over Caesium's constructors — `Var`, `Val [MByte (Byte 5 (by
decide)) none, …]`, `BinOp (PtrOffsetOp (Layout 1 0)) …`, `list_to_map [ … ]` for a `gmap` in its key order, a
`struct_layout` as its members with the three obligations `by decide` — so that the generated module's `impl_<f>`,
elaborated from the printed text, can be set against it by the kernel (`frontend/tests/lean/LeanCheck.lean`'s
`map_check`). Nothing is abbreviated and no Caesium definition other than `list_to_map` is applied: what the kernel
compares on this side is the value the map computed, constructor by constructor. Structural recursion throughout,
as `SExp.lean`.
-/
import CaesiumHarness.Harness
set_option autoImplicit false

namespace CaesiumHarness.LeanQuote
open RefinedC.Caesium

/-- A Lean string literal: `\` and `"` escaped, the C0 controls as `\xHH`. -/
def str (s : String) : String :=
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

def nat (n : Nat) : String := toString n
/-- An integer literal, parenthesised when negative. -/
def int (z : Int) : String := if z < 0 then s!"({z})" else toString z
def bool (b : Bool) : String := if b then "true" else "false"
def app (head : String) (args : List String) : String :=
  "(" ++ head ++ String.join (args.map (" " ++ ·)) ++ ")"
def list (items : List String) : String := "[" ++ ", ".intercalate items ++ "]"
def pair (a b : String) : String := s!"({a}, {b})"
def option (o : Option String) : String := match o with | none => "none" | some s => app "some" [s]

def ly (l : layout) : String := app "Layout" [nat l.ly_size, nat l.ly_align_log]
def it (i : int_type) : String := app "IntType" [nat i.it_byte_size_log, bool i.it_signed]
def member : Option var_name × layout → String
  | (n, l) => pair (option (n.map str)) (ly l)
/-- A `struct_layout`: its members, the obligations decided (`struct_layout_eq`: the members determine the layout). -/
def structLayout (s : struct_layout) : String :=
  "{ sl_members := " ++ list (s.sl_members.map member) ++
  ", sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide }"
def unionLayout (u : union_layout) : String :=
  "{ ul_members := " ++ list (u.ul_members.map fun (n, l) => pair (str n) (ly l)) ++
  ", ul_nodup := by decide, ul_size := by decide }"

mutual
def ot : op_type → String
  | .BoolOp => "BoolOp"
  | .IntOp i => app "IntOp" [it i]
  | .PtrOp => "PtrOp"
  | .StructOp sl l => app "StructOp" [structLayout sl, list (ots l)]
  | .UntypedOp l => app "UntypedOp" [ly l]
def ots : List op_type → List String
  | [] => []
  | o :: rest => ot o :: ots rest
end

def unop : un_op → String
  | .NotBoolOp => "NotBoolOp"
  | .NotIntOp => "NotIntOp"
  | .NegOp => "NegOp"
  | .CastOp o => app "CastOp" [ot o]
def binop : bin_op → String
  | .AddOp => "AddOp" | .SubOp => "SubOp" | .MulOp => "MulOp" | .DivOp => "DivOp" | .ModOp => "ModOp"
  | .AndOp => "AndOp" | .OrOp => "OrOp" | .XorOp => "XorOp" | .ShlOp => "ShlOp" | .ShrOp => "ShrOp" | .Comma => "Comma"
  | .EqOp i => app "EqOp" [it i] | .NeOp i => app "NeOp" [it i] | .LtOp i => app "LtOp" [it i]
  | .GtOp i => app "GtOp" [it i] | .LeOp i => app "LeOp" [it i] | .GeOp i => app "GeOp" [it i]
  | .PtrOffsetOp l => app "PtrOffsetOp" [ly l] | .PtrNegOffsetOp l => app "PtrNegOffsetOp" [ly l]
  | .PtrDiffOp l => app "PtrDiffOp" [ly l]
def order : RefinedC.Caesium.order → String
  | .ScOrd => "ScOrd" | .Na1Ord => "Na1Ord" | .Na2Ord => "Na2Ord"
def prov : RefinedC.Caesium.prov → String
  | .ProvNull => "ProvNull"
  | .ProvAlloc none => app "ProvAlloc" ["none"]
  | .ProvAlloc (some a) => app "ProvAlloc" [app "some" [int a]]
  | .ProvFnPtr => "ProvFnPtr"
/-- A `loc` (`prov × addr`) as a pair, typed so that the pair's numeral is an `Int`. -/
def loc (l : RefinedC.Caesium.loc) : String := s!"(({prov l.1}, {int l.2}) : loc)"
def byte (b : RefinedC.Caesium.byte) : String := app "Byte" [int b.byte_val, "(by decide)"]
def mbyte : RefinedC.Caesium.mbyte → String
  | .MByte b p => app "MByte" [byte b, option (p.map int)]
  | .MPtrFrag l n => app "MPtrFrag" [loc l, nat n]
  | .MPoison => "MPoison"
def val (v : RefinedC.Caesium.val) : String := list (v.map mbyte)

mutual
def expr : RefinedC.Caesium.expr → String
  | .Var x => app "Var" [str x]
  | .Val v => app "Val" [val v]
  | .UnOp op o e => app "UnOp" [unop op, ot o, expr e]
  | .BinOp op o1 o2 e1 e2 => app "BinOp" [binop op, ot o1, ot o2, expr e1, expr e2]
  | .CopyAllocId o e1 e2 => app "CopyAllocId" [ot o, expr e1, expr e2]
  | .Deref o t mc e => app "Deref" [order o, ot t, bool mc, expr e]
  | .CAS t e1 e2 e3 => app "CAS" [ot t, expr e1, expr e2, expr e3]
  | .Call f args => app "Call" [expr f, list (exprs args)]
  | .Concat es => app "Concat" [list (exprs es)]
  | .IfE t e1 e2 e3 => app "IfE" [ot t, expr e1, expr e2, expr e3]
  | .Alloc l e => app "Alloc" [ly l, expr e]
  | .SkipE e => app "SkipE" [expr e]
  | .StuckE => "StuckE"
def exprs : List RefinedC.Caesium.expr → List String
  | [] => []
  | e :: rest => expr e :: exprs rest
end

def join : Option label → String
  | none => "none"
  | some l => app "some" [str l]
def entry (p : Int × Nat) : String := pair (int p.1) (nat p.2)

mutual
def stmt : RefinedC.Caesium.stmt → String
  | .Goto b => app "Goto" [str b]
  | .Return e => app "Return" [expr e]
  | .IfS t j e s1 s2 => app "IfS" [ot t, join j, expr e, stmt s1, stmt s2]
  | .Switch i e m bs d =>
    app "Switch" [it i, expr e, app "list_to_map" [list (m.toList.map entry)], list (stmts bs), stmt d]
  | .Assign o t e1 e2 s => app "Assign" [order o, ot t, expr e1, expr e2, stmt s]
  | .Free l e s => app "Free" [ly l, expr e, stmt s]
  | .SkipS s => app "SkipS" [stmt s]
  | .StuckS => "StuckS"
  | .ExprS e s => app "ExprS" [expr e, stmt s]
def stmts : List RefinedC.Caesium.stmt → List String
  | [] => []
  | s :: rest => stmt s :: stmts rest
end

def arg (a : var_name × layout) : String := pair (str a.1) (ly a.2)
def block (b : label × RefinedC.Caesium.stmt) : String := pair (str b.1) (stmt b.2)
/-- A `function`, its `f_code` as `list_to_map` of its blocks in key order (the order `coq_pp.ml` prints them in:
`SMap.iter`, increasing keys). -/
def function (f : RefinedC.Caesium.function) : String :=
  "{ f_args := " ++ list (f.f_args.map arg) ++ ", f_local_vars := " ++ list (f.f_local_vars.map arg) ++
  ", f_code := list_to_map " ++ list (f.f_code.toList.map block) ++ ", f_init := " ++ str f.f_init ++ " }"

/-- The check module of a source: imports the generated module and the check support, then one `map_check` per
function of the main unit the map carried — the generated `impl_<f>` applied to the environment's locations for the
globals its header binds (the same `global_<x>` resolution as `assemble`'s `envOf`: a function's address first, then
a global's block) against the map's term — and one `map_check_unmapped` per function the map refused (fail closed:
the verdict is red, the refusal's message printed). -/
def checkModule (p : Program) (generatedModule : String) : Except String String := do
  -- the generated module's declarations live in the namespace of its path (the printer's L-namespace), opened here
  let mut out := s!"import {generatedModule}\nimport LeanCheck\nopen RefinedC.Caesium\nopen {generatedModule}\n\n"
  out := out ++ s!"/- The map check of [{p.source}]: `impl_<f>` of `{generatedModule}` against the map's term. -/\n"
  -- the globals' blocks, read back from the prologue as `SExp.program` reads them
  let mut glocs : List (String × RefinedC.Caesium.loc) := []
  let mut i : Int := 1
  for (src, gv) in p.globals do
    let some al := p.prologue.σ.st_heap.hs_allocs !! i
      | throw s!"global {gv.name} of {src}: the prologue has no allocation {i}"
    if al.al_len != gv.layout.ly_size || !decide (al.al_kind = GlobalAlloc) then
      throw s!"global {gv.name} of {src}: the prologue's allocation {i} is not its block"
    if src == p.source then glocs := glocs ++ [(gv.name, (ProvAlloc (some i), al.al_start))]
    i := i + 1
  let envOf (x : String) : Except String RefinedC.Caesium.loc :=
    match p.addrs.lookup x with
    | some a => pure (fn_loc a)
    | none => match glocs.lookup x with
      | some l => pure l
      | none => throw s!"global_{x}: not bound by the harness's environment"
  for (f, fn, d) in p.functions do
    let deps := d.deps.1 ++ d.deps.2
    let locs ← deps.mapM envOf
    let lhs := "impl_" ++ f ++ String.join (locs.map fun l => " " ++ loc l)
    out := out ++ s!"\nmap_check {f} : {lhs} = {function fn}\n"
  for (f, msg) in p.unmapped do
    out := out ++ s!"\nmap_check_unmapped {f} {str msg}\n"
  out := out ++ s!"\nmap_check_summary {p.functions.length + p.unmapped.length}\n"
  pure out

end CaesiumHarness.LeanQuote
