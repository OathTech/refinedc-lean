# Mapping the frontend AST to Caesium

RefinedC's `coq_pp.ml` prints Coq notation. The syntax map must construct the
Caesium term denoted by that notation, using the corresponding Lean definitions.
The tables pair the upstream AST constructor and printed text with that term
or an explicit refusal. They were prepared against RefinedC at `2e89846b`.

The implementation is [SyntaxMap.lean](CaesiumHarness/SyntaxMap.lean).
The [harness](CaesiumHarness/README.md) uses it for execution, and the
[upstream reports](../docs/UPSTREAM-REPORTS.md) compare the map with upstream's
elaborated output. The printed Lean module is a separate route and can elaborate
constructs whose definitions the standalone executable mapper cannot resolve.

## Counterparts

| `coq_ast.ml` | printed (`coq_pp.ml`) | the port (`Caesium`) |
|---|---|---|
| `int_type`: `ItI8 s`, `ItI16 s`, `ItI32 s`, `ItI64 s` (`s` signed) | `i8`/`u8`, `i16`/`u16`, `i32`/`u32`, `i64`/`u64` | `int_type.lean`'s `i8 … u64` (`IntType rank signed`) |
| `ItSize_t s` | `size_t` / `ssize_t` | `size_t` / `ssize_t` |
| `ItIntptr_t s` | `intptr_t` / `uintptr_t` | `intptr_t` (= `ssize_t`) / `uintptr_t` (= `size_t`) |
| `ItPtrdiff_t` | `ptrdiff_t` | `ptrdiff_t` (= `ssize_t`) |
| `layout`: `LVoid` | `void_layout` | `void_layout` |
| `LBool` | `bool_layout` | `bool_layout` |
| `LPtr` | `void*` | `void_ptr` |
| `LInt it` | `it_layout it` | `it_layout it` |
| `LStruct (s, false)` | `layout_of struct_s` | `layout_of (the struct_layout of s)` |
| `LStruct (s, true)` | `ul_layout union_s` | `ul_layout (the union_layout of s)` |
| `LArray (ly, n)` | `mk_array_layout ly n` | `mk_array_layout ly n` (= `ly_mult`; `n` the printed decimal, a `Nat`) |
| `op_type`: `OpBool` / `OpInt it` / `OpPtr _` | `BoolOp` / `IntOp it` / `PtrOp` | `BoolOp` / `IntOp it` / `PtrOp` (the pointee layout is dropped by the printer) |
| `OpStruct (s, ots)` | `StructOp struct_s [ots]` | `StructOp (struct_layout of s) ots` |
| `OpUntyped ly` | `UntypedOp ly` | `UntypedOp ly` |
| `un_op`: `NotBoolOp`/`NotIntOp`/`NegOp`/`CastOp ot` | the same names | `NotBoolOp`/`NotIntOp`/`NegOp`/`CastOp ot` |
| `value`: `Null`, `Void`, `Int (s, it)`, `SizeOf ly` | `NULL`, `VOID`, `i2v s it`, `i2v (ly).(ly_size) size_t` | `NULL_loc`-valued `Val`, `VOID`, `i2v (Int.ofString s) it`, `i2v (ly_size ly) size_t` — the port's `NULL`/`VOID`/`i2v` names as `val.lean`/`lang.lean` have them. `s` is what `integer_constant_to_string` printed: a decimal, or `(max_int it)` / `(min_int it)` for `IConstantMax`/`IConstantMin` (10 occurrences in the oracle), which denote the port's `max_int it` / `min_int it` |

The struct and union layouts (`struct_s`, `union_s`) are the `Definition`s `pp_struct_def` prints from `struct_decl`
(`struct_members` with `field_data`'s `(align, size)` and padding, `sl_members : field_list`); the map builds them
from `CoqAst.T.structs` first (`struct_layout` needs every member's layout, nested structs included), then resolves
`struct_s` by name in the tables above.

## Expressions (`expr_aux` → `RefinedC.Caesium.expr`; `Location.located` wrappers → `LocInfoE loc e`, which is `e`)

| `coq_ast.ml` | printed | the term |
|---|---|---|
| `Var (None, _)` | `"_"` | `Var "_"` |
| `Var (Some x, false)` | `"x"` | `Var x` |
| `Var (Some x, true)` | `global_x` | the global's `loc` as a value: `Val (val_of_loc global_x)` — `global_x` is a section variable of the generated file (a `loc` the user instantiates); the map takes the environment `globals : String → loc` as an argument |
| `Val v` | (counterparts) | `Val …` as above |
| `UnOp (op, ot, e)` | `UnOp op (ot) (e)` | `UnOp op ot e` |
| `BinOp (CommaOp, ot1, ot2, e1, e2)` | `(e1) ,{ot1, ot2} (e2)` | `BinOp Comma ot1 ot2 e1 e2` |
| `BinOp (AddOp, OpPtr ly, OpInt _, e1, e2)` | `(e1) at_offset{ly, PtrOp, ot2} (e2)` | `BinOp (PtrOffsetOp ly) ot2 PtrOp e2 e1` — NOTE the notation swaps the operands and the op types (`notation.v`: "the offset must be evaluated first") |
| `BinOp (SubOp, OpPtr ly, OpInt _, e1, e2)` | `(e1) at_neg_offset{ly, PtrOp, ot2} (e2)` | `BinOp (PtrNegOffsetOp ly) ot2 PtrOp e2 e1` (swapped likewise) |
| `BinOp (SubOp, OpPtr l1, OpPtr l2, e1, e2)` | `(e1) sub_ptr{l1, PtrOp, PtrOp} (e2)` | `BinOp (PtrDiffOp l1) PtrOp PtrOp e1 e2` (the op types swapped in the notation, both `PtrOp`; operands in order) |
| `BinOp (EqOp\|NeOp, OpInt _, OpPtr _, e1, e2)` | `(UnOp (CastOp PtrOp) ot1 e1) ={PtrOp, PtrOp, i32} (e2)` | `BinOp (EqOp i32) PtrOp PtrOp (UnOp (CastOp PtrOp) ot1 e1) e2` (the printer inserts the cast; `NeOp` alike) |
| `BinOp (EqOp\|NeOp, OpPtr _, OpInt _, e1, e2)` | symmetric: the cast on `e2` | `BinOp (EqOp i32) PtrOp PtrOp e1 (UnOp (CastOp PtrOp) ot2 e2)` |
| `BinOp (op, OpPtr _, OpInt _, …)` / `(OpInt _, OpPtr _)` otherwise | `panic "Invalid use of binary operation"` | no term: a rejection of the printer (the exe's exit 1) |
| `BinOp (EqOp/NeOp/LtOp/GtOp/LeOp/GeOp, ot1, ot2, e1, e2)` | `(e1) ={ot1, ot2, i32} (e2)` etc. | `BinOp (EqOp i32) ot1 ot2 e1 e2` … (`rit = i32` always) |
| `BinOp (LazyAndOp, ot1, ot2, e1, e2)` | `(e1) &&{ot1, ot2, i32} (e2)` | `LogicalAnd ot1 ot2 i32 e1 e2` = `IfE ot1 e1 (IfE ot2 e2 (i2v 1 i32) (i2v 0 i32)) (i2v 0 i32)` |
| `BinOp (LazyOrOp, …)` | `(e1) \|\|{ot1, ot2, i32} (e2)` | `LogicalOr ot1 ot2 i32 e1 e2` = `IfE ot1 e1 (i2v 1 i32) (IfE ot2 e2 (i2v 1 i32) (i2v 0 i32))` |
| `BinOp (AddOp…ShrOp, ot1, ot2, e1, e2)` | `(e1) +{ot1, ot2} (e2)` etc. | `BinOp AddOp ot1 ot2 e1 e2` … (`×` is `MulOp`, `%` `ModOp`, `^` `XorOp`) |
| `Deref (atomic, ot, e)` | `!{ot, ScOrd} (e)` / `!{ot} (e)` (`no_mem_cast`: `, false` added) | `Deref ScOrd ot true e` / `Deref Na1Ord ot true e` (`memcast = false` under `no_mem_cast`) |
| `Use (atomic, ot, e)` | `use{ot, ScOrd} (e)` / `use{ot} (e)` | `Use ScOrd ot true e` / `Use Na1Ord ot true e` = `Deref …` (same flags) |
| `CAS (ot, e1, e2, e3)` | `CAS (ot) (e1) (e2) (e3)` | `CAS ot e1 e2 e3` |
| `Call (f, es)` | `Call (f) [@{expr} e1 ; … ]` | `Call f [e1, …]` |
| `IfE (ot, e1, e2, e3)` | `IfE (ot) (e1) (e2) (e3)` | `IfE ot e1 e2 e3` |
| `SkipE e` | `SkipE (e)` | `SkipE e` |
| `AddrOf e` | `&(e)` | `AddrOf e` = `e` |
| `LValue e` | `LValue (e)` | `LValue e` = `e` |
| `GetMember (e, s, false, m)` | `(e) at{struct_s} "m"` | `GetMember e (struct_layout of s) m` = `e at_offset{u8, PtrOp, IntOp size_t} Val (offset)` per `notation.lean` |
| `GetMember (e, s, true, m)` | `(e) at_union{union_s} "m"` | `GetMemberUnion e (union_layout of s) m` = `e` |
| `OffsetOf (s, false, m)` | `(OffsetOf (struct_s) ("m"))` | `OffsetOf (struct_layout of s) m` |
| `OffsetOf (s, true, m)` | `(OffsetOfUnion (union_s) ("m"))` | `OffsetOfUnion (union_layout of s) m` = `i2v 0 size_t` |
| `AnnotExpr (n, a, e)` | `AnnotExpr n%nat a (e)` | `AnnotExpr n a e` = `Nat.repeat SkipE n e` — `a` is a `coq_expr` of the annotation language (`pp_simple_coq_expr`), erased by the definition: the map carries it as the printed string |
| `Struct (s, fs)` | `StructInit struct_s [ ("f", e) ; … ]` | `StructInit (struct_layout of s) [(f, e), …]` |
| `Macro (name, args, es, e)` | `CheckedMacroE (name args) [es] e` | The executable mapper refuses provider-defined macros. It has no provider environment. Both proof exporters resolve the imported definition and check it against the C expansion during elaboration. |
| `CopyAID (ot, e1, e2)` | `CopyAllocId (ot) (e1) (e2)` | `CopyAllocId ot e1 e2` |

## Statements (`stmt_aux` → `RefinedC.Caesium.stmt`; `Location.located` → `locinfo: loc_K ; s` = `LocInfo (B := stmt) … s` = `s`)

| `coq_ast.ml` | printed | the term |
|---|---|---|
| `Goto b` | `Goto "b"` | `Goto b` |
| `Return e` | `Return (e)` | `Return e` |
| `Switch (it, e, map, bs, def)` | `Switch it (e) (<[ k := i%nat ]> $ … ∅) ((b1) :: … :: []) (def)` | `Switch it e (the gmap Int Nat of map, each key `k` the printed decimal) bs def` |
| `Assign (atomic, ot, e1, e2, s)` | `e1 <-{ ot, ScOrd } e2 ; s` / `e1 <-{ ot } e2 ; s` | `Assign ScOrd ot e1 e2 s` / `Assign Na1Ord ot e1 e2 s` |
| `SkipS s` | (the printer prints `s` alone: `pp_stmt ff stmt`) | `s` — NOTE `coq_pp.ml` ERASES `SkipS`; the map follows the printed text, so `SkipS s ↦ s` |
| `If (ot, join, e, s1, s2)` | `if{ot, join}: e then s1 else s2` | `IfS ot join e s1 s2` (`join` printed `None`/`Some "l"` ↦ `none`/`some l`) |
| `Assert (ot, e, s)` | `assert{ot}: (e) ; s` | `Assert ot e s` = `IfS ot none e s StuckS` |
| `ExprS (annot, e, s)` | `annot: (a) ; expr: (e) ; s` | `AnnotStmt 0 a (ExprS e s)` = `ExprS e s` (the annotation erased; `annot: (AssertAnnot "n") ;` alike) |

## Functions, blocks, globals (`func_def` → `RefinedC.Caesium.function`)

- `func_args : (string * layout) list` ↦ `f_args`; `func_vars` ↦ `f_local_vars` (the printer's `f_local_vars` order
  is `Hashtbl` order, reproduced by the port's `OCaml.Hashtbl`: the map uses the AST's list as the port holds it);
  `func_init` ↦ `f_init` (the printer prints the literal `f_init := "#0"`, `pp_func_def`; the map uses that literal);
  `func_blocks : (block_annot * stmt) SMap.t` ↦ `f_code : gmap label stmt` (the block
  annotations are typing-side data, erased: `pp_func_def` prints them as `locinfo`/`annot` sugar that `notation.v`
  erases). `SMap` is ordered by key; `gmap` is a finite map: the map's insertion order is irrelevant.
- `FDec` (a declaration) has no function body: the generated file prints it as a section variable; the map yields the
  function table's entry only for `FDef`.
- `global_vars` ↦ the environment `globals : String → loc` the generated file takes as section variables (not a term);
  `entry_point` ↦ the name of `main` where present.
- `structs` ↦ the `struct_layout`/`union_layout` table built first (above).

## Open points for the stream that builds the map

1. The value counterparts' names in the port (`NULL`, `VOID`, `i2v`, `val_of_loc`, `UntypedOp`) are to be read from
   `val.lean`/`struct.lean` at the commit the map is built on; this file names them as `notation.lean` uses them.
2. A future executable mapping for macros needs access to the actual provider definition and a check against the C expansion.
3. `AnnotExpr`'s `coq_expr` and `annot:`'s strings are typing-side data: erased by the port's definitions; the map
   keeps them only as strings for the record.
4. The validation — DONE (2026-10-16, the stream W1-exec-2 after the review harness-1): `scripts/upstream/check-caesium-map.sh`,
   a report under `scripts/report.sh --differentials`, prints Coq's `vm_compute` normal form of every `impl_<f>` of the 57 oracle files (compiled
   unchanged against RefinedC's built theories, at the harness's locations) and the map's term through one
   S-expression grammar (`frontend/CaesiumHarness/SExp.lean`, `scripts/upstream/caesium-map-sexp.v`) and compares them with the gmap
   orders canonicalised. The historical run found 392 equal, 0 different, 0 missing and used a private copy of
   the wrapping-add provider. The current mapper reports that function as unmapped. Its ordinary generated
   proof checks the actual provider. The `Print`/`Repr` route first planned here was not taken:
   vm_compute also checks what the notations' definitions compute (`offset_of`, the padding, `i2v`, `val_of_loc`).
5. Test fixtures: the 57 oracle files are the fixtures of the printed side; for the map, the 392 functions the stepper runs are the map's first
   consumer and its test.
