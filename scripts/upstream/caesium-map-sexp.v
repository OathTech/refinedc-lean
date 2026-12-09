(* THE S-EXPRESSION PRINTER over Caesium's syntax: the Coq side of the mechanical map check
   (scripts/upstream/check-caesium-map.sh). ONE grammar, printed here over caesium.lang's types and
   by frontend/CaesiumHarness/SExp.lean over the port's: every node "(head item ...)", numbers decimal (stdpp's pretty),
   booleans t/f, names raw. Compiled into the check's scratch as the module mapcheck.SExp against RefinedC's built
   theories; a Check.v per source evaluates `s_tagged "<f>" (impl_<f> <locs>)` by vm_compute, so the agreement covers
   the notations' definitions (offset_of, StructInit's padding, AnnotExpr's SkipEs, i2v, val_of_loc, ...) as well as
   the map's arms. The two gmap orders (f_code, a Switch's map) are canonicalised by the comparator, not here. *)
From caesium Require Import lang notation.
From stdpp Require Import pretty.
Open Scope string_scope.

Definition s_node (head : string) (items : list string) : string :=
  "(" ++ head ++ String.concat "" (map (λ x, " " ++ x) items) ++ ")".
Definition s_nat (n : nat) : string := pretty n.
Definition s_Z (z : Z) : string := pretty z.
Definition s_bool (b : bool) : string := if b then "t" else "f".
Definition s_ly (ly : layout) : string := s_node "ly" [s_nat ly.(ly_size); s_nat ly.(ly_align_log)].
Definition s_it (it : int_type) : string := s_node "it" [s_nat it.(it_byte_size_log); s_bool it.(it_signed)].
Definition s_member (m : option var_name * layout) : string :=
  match m.1 with Some n => s_node "m" [n; s_ly m.2] | None => s_node "pad" [s_ly m.2] end.
Fixpoint s_ot (ot : op_type) : string :=
  match ot with
  | BoolOp => "bool"
  | IntOp it => s_node "int" [s_it it]
  | PtrOp => "ptr"
  | StructOp sl ots => s_node "struct" [s_node "members" (map s_member sl.(sl_members)); s_node "ots" (map s_ot ots)]
  | UntypedOp ly => s_node "untyped" [s_ly ly]
  end.
Definition s_unop (op : un_op) : string :=
  match op with NotBoolOp => "notbool" | NotIntOp => "notint" | NegOp => "neg" | CastOp ot => s_node "cast" [s_ot ot] end.
Definition s_binop (op : bin_op) : string :=
  match op with
  | AddOp => "add" | SubOp => "sub" | MulOp => "mul" | DivOp => "div" | ModOp => "mod" | AndOp => "and" | OrOp => "or"
  | XorOp => "xor" | ShlOp => "shl" | ShrOp => "shr" | Comma => "comma"
  | EqOp it => s_node "eq" [s_it it] | NeOp it => s_node "ne" [s_it it] | LtOp it => s_node "lt" [s_it it]
  | GtOp it => s_node "gt" [s_it it] | LeOp it => s_node "le" [s_it it] | GeOp it => s_node "ge" [s_it it]
  | PtrOffsetOp ly => s_node "ptroff" [s_ly ly] | PtrNegOffsetOp ly => s_node "ptrnegoff" [s_ly ly]
  | PtrDiffOp ly => s_node "ptrdiff" [s_ly ly]
  end.
Definition s_order (o : lang.order) : string := match o with ScOrd => "sc" | Na1Ord => "na1" | Na2Ord => "na2" end.
Definition s_prov (p : prov) : string :=
  match p with
  | ProvNull => "null" | ProvAlloc None => s_node "alloc" ["none"] | ProvAlloc (Some a) => s_node "alloc" [s_Z a]
  | ProvFnPtr => "fnptr"
  end.
Definition s_loc (l : loc) : string := s_node "loc" [s_prov l.1; s_Z l.2].
Definition s_mbyte (m : mbyte) : string :=
  match m with
  | MByte b None => s_node "b" [s_Z b.(byte_val); "none"]
  | MByte b (Some a) => s_node "b" [s_Z b.(byte_val); s_Z a]
  | MPtrFrag l n => s_node "frag" [s_loc l; s_nat n]
  | MPoison => "poison"
  end.
Definition s_val (v : val) : string := s_node "v" (map s_mbyte v).
Fixpoint s_expr (e : expr) : string :=
  match e with
  | Var x => s_node "var" [x]
  | Val v => s_node "val" [s_val v]
  | UnOp op ot e => s_node "unop" [s_unop op; s_ot ot; s_expr e]
  | BinOp op ot1 ot2 e1 e2 => s_node "binop" [s_binop op; s_ot ot1; s_ot ot2; s_expr e1; s_expr e2]
  | CopyAllocId ot e1 e2 => s_node "copyallocid" [s_ot ot; s_expr e1; s_expr e2]
  | Deref o ot mc e => s_node "deref" [s_order o; s_ot ot; s_bool mc; s_expr e]
  | CAS ot e1 e2 e3 => s_node "cas" [s_ot ot; s_expr e1; s_expr e2; s_expr e3]
  | Call f args => s_node "call" [s_expr f; s_node "es" (map s_expr args)]
  | Concat es => s_node "concat" [s_node "es" (map s_expr es)]
  | IfE ot e1 e2 e3 => s_node "ife" [s_ot ot; s_expr e1; s_expr e2; s_expr e3]
  | Alloc ly e => s_node "alloc" [s_ly ly; s_expr e]
  | SkipE e => s_node "skipe" [s_expr e]
  | StuckE => "stucke"
  end.
Definition s_join (j : option label) : string := match j with None => "none" | Some l => s_node "some" [l] end.
Definition s_entry (p : Z * nat) : string := s_node "e" [s_Z p.1; s_nat p.2].
Fixpoint s_stmt (s : stmt) : string :=
  match s with
  | Goto b => s_node "goto" [b]
  | Return e => s_node "return" [s_expr e]
  | IfS ot join e s1 s2 => s_node "ifs" [s_ot ot; s_join join; s_expr e; s_stmt s1; s_stmt s2]
  | Switch it e m bs def =>
    s_node "switch" [s_it it; s_expr e; s_node "map" (map s_entry (map_to_list m)); s_node "bs" (map s_stmt bs); s_stmt def]
  | Assign o ot e1 e2 s => s_node "assign" [s_order o; s_ot ot; s_expr e1; s_expr e2; s_stmt s]
  | Free ly e s => s_node "free" [s_ly ly; s_expr e; s_stmt s]
  | SkipS s => s_node "skips" [s_stmt s]
  | StuckS => "stucks"
  | ExprS e s => s_node "exprs" [s_expr e; s_stmt s]
  end.
Definition s_arg (a : var_name * layout) : string := s_node "a" [a.1; s_ly a.2].
Definition s_block (b : label * stmt) : string := s_node "block" [b.1; s_stmt b.2].
Definition s_fn (f : function) : string :=
  s_node "fn" [s_node "args" (map s_arg f.(f_args)); s_node "locals" (map s_arg f.(f_local_vars));
               s_node "init" [f.(f_init)]; s_node "code" (map s_block (map_to_list f.(f_code)))].
(* A tagged function term: the line the comparator reads. *)
Definition s_tagged (name : string) (f : function) : string := "fn " ++ name ++ " " ++ s_fn f.
