/-
frontend/CaesiumHarness/Harness.lean — THE HARNESS: one source's program assembled from the port's
AST through the map — its struct layouts, its function table (every defined function at a distinct function address),
its global variables allocated by the prologue (`alloc_new_blocks … GlobalAlloc`, as `refinedc_adequacy`'s initial heap;
values per `Globals.lean`) — and every function carried by the stepper `RefinedC.Caesium.Exec` from entry to an outcome under a
harness main: the source's own `main` where it is one (`initial_prog main := Call main []`), otherwise a call with the
arguments `Synth.lean` synthesises from its specification. The outcome of each is one line of the per-function table:
`source  function  mode  args  outcome  steps  hooks`.

THE EXTERNALS: a declared-only function of the translation unit is bound to
(i) the definition of a LINKED sibling source when one is given (`--link`: the sibling's own translation unit is mapped
too, its functions at their own addresses, its globals allocated by the prologue after the main unit's), else (ii) a HOOK
of this file when the name has one (`hookNames`/`hookOfName`: the allocator `malloc`/`free`/`realloc`/`aligned_alloc`,
the builtins `__builtin_ffsll`/`__builtin_errno`, the string functions `memset`/`memcpy`/`memcmp` — the last five being
the names the driver's `std.core` implements and the suite's programs reach; each hook's
semantics documented at its definition), else (iii) nothing: the call is stuck at `CallS` and the row says
`EXTERNAL <name>`. Every hook or linked function a run calls is named in the row's `hooks` column.
THE PROLOGUE allocates every unit's global blocks first (the main unit's, then the links', in declaration order) and
only then evaluates the initialisers and writes the values into the blocks, so that an initialiser may name another
global's address (`Globals.lean`); the `errno` object follows when a unit declares `__builtin_errno`.
-/
import CaesiumHarness.SyntaxMap
import CaesiumHarness.Synth
import CaesiumHarness.Globals
import CaesiumHarness.Requires
import RefinedCFrontend.AilToCoq
set_option autoImplicit false

namespace CaesiumHarness
open RefinedC.Caesium
open RefinedC.Caesium.Exec
open RefinedCFrontend

/-- The bytes of a value, compactly: `xx` a byte (with `'p` its provenance), `P<i>` a pointer fragment, `??` poison. -/
def renderBytes (v : val) : String :=
  " ".intercalate <| v.map fun b =>
    match b with
    | MByte b none => hex2 b.byte_val.toNat
    | MByte b (some p) => s!"{hex2 b.byte_val.toNat}'{p}"
    | MPtrFrag _ i => s!"P{i}"
    | MPoison => "??"
where
  hex2 (n : Nat) : String :=
    let d := "0123456789abcdef".toList
    String.ofList [d.getD (n / 16 % 16) '?', d.getD (n % 16) '?']

/-- A returned value, compactly: `void`, an integer under the signed and unsigned readings of its size, a pointer, or
the bytes. -/
def renderVal (v : val) : String :=
  if v.isEmpty then "void"
  else if v.all (· matches MPoison) then s!"poison({v.length})"
  else
    let ints := [(i8, u8), (i16, u16), (i32, u32), (i64, u64)].filterMap fun (s, u) =>
      match val_to_Z v s, val_to_Z v u with
      | some a, some b => some (if a == b then s!"{a} ({describeIt u})" else s!"{a} ({describeIt s}) / {b} ({describeIt u})")
      | _, _ => none
    let ptr := (val_to_loc v).map fun l =>
      match l.1 with
      | ProvNull => "NULL"
      | ProvAlloc (some aid) => s!"ptr(alloc {aid}, addr {l.2})"
      | ProvAlloc none => s!"ptr(no provenance, addr {l.2})"
      | ProvFnPtr => s!"fnptr({l.2})"
    match ints, ptr with
    | i :: _, none => i
    | i :: _, some p => if v.length == bytes_per_addr then s!"{p} / {i}" else i
    | [], some p => p
    | [], none => s!"bytes[{renderBytes v}]"

/-! ## Translation units -/

/-- One translation unit as the pipeline and the port produced it. -/
structure TU where
  source : String
  ast : CoqAst.T
  sigma : sigma genTypeCategory
  typedefs : List RcAnnot.Typedef
  /-- the port's `layout_of` in its final translation state -/
  layoutOfC : ctype → MapM CoqAst.Layout
  /-- the file-scope objects the C SOURCE initialises (from the Cabs declarations), by name -/
  initialised : List String

/-- The function addresses: distinct, far from the allocator's cursor (which starts at `min_alloc_start = 1`) so that
an integer cast back to a pointer (`CastOpIP`) never confuses a function address with a block's. -/
def fnBase : addr := 0x10000000
def fnAddrOf (i : Nat) : addr := fnBase + 16 * i

/-! ## Hooks (the allocator, the builtins and the library functions the sources declare without defining) -/

/-- The names this file gives a hook; `assemble` resolves a declared-only name against this list and `hookOfName`
gives the hook (the two agree: a listed name with no hook is an internal error, thrown). -/
def hookNames : List String :=
  ["malloc", "free", "__builtin_ffsll", "memset", "memcpy", "realloc", "memcmp", "aligned_alloc", "__builtin_errno"]

/-- The `n` bytes at `l` as a non-atomic access finds them: one allocation (`l`'s id on every cell), every cell at
`RSt 0` (`deref_start_st Na1Ord`, the condition of `AssignS` and `FreeS` too), the trivial alignment of a byte range. -/
def bytesAt? (l : loc) (n : Nat) (h : heap) : Option val :=
  heap_at? l (Layout n 0) (fun st => decide (st = RSt 0)) h

/-- `memcmp`'s fold: −1, 0 or 1 by the first differing byte (both lists of the same length). -/
def cmpBytes : List Int → List Int → Int
  | x :: xs, y :: ys => if x < y then -1 else if y < x then 1 else cmpBytes xs ys
  | _, _ => 0

/-- The hook of a declared-only name, if this file gives it one (`hookNames`). A hook that refuses its arguments answers
`none` — the run is `STUCK hook <name>: refused`, never a default value. Each hook's semantics, recorded against the C
library (C17) and, where the driver's reading differs, against its `std.core` (`<name>_proxy` over the concrete memory
model, `lean_frontend/generated/CerbMem.lean` of the fetched Cerberus package):
* `malloc(n)` (`n` read as `size_t`): a fresh `HeapAlloc` block of `n` POISON bytes with RefinedC's `ly_max_align n`
  layout (its spec `&own (malloced n (uninit (ly_max_align n)))`), its location returned; never NULL (RefinedC's
  `optionalO … null` alternative is not taken); when the allocator refuses the block the hook refuses
  (`STUCK malloc: refused`, the hook's outcome, not Caesium's `AllocFailS`).
* `free(p)`: `p`'s block must be an alive `HeapAlloc` allocation starting at `p` with every cell at `RSt 0`
  (`FreeS`'s conditions, through `free_block?` at the allocation's recorded size); it is freed and `VOID` returned;
  `free(NULL)` is a no-op (C's rule).
* `__builtin_ffsll(x)` (`x` as `u64`): the index (from 1) of the least significant set bit of `x`, 0 for `x = 0`, as `i32`.
* `memset(p, c, n)`: the `n` bytes at `p` (one allocation, every cell at `RSt 0`) are set to `c` (as `u8`); `p` returned.
* `memcpy(d, s, n)` (C17 7.24.2.1; `n` as `size_t`): the `n` bytes at `s` are copied to the `n` bytes at `d` as they
  are in memory (a poison byte stays poison, a pointer fragment stays a fragment: the representation moves); both
  ranges as `bytesAt?` finds them (one allocation each, every cell at `RSt 0`) and NOT overlapping (`restrict`: C
  makes an overlapping copy undefined), else refused; `d` returned. With `n = 0` both pointers must still carry an
  allocation (C17 7.24.1p2: the pointer arguments of a zero-length call are still required valid), so a NULL or
  provenance-less pointer is refused where the driver's zero-iteration loop answers. The driver: `memop(Memcpy)`
  (`CerbMem.memcpyM`), a per-byte checked `load`/`store` of `unsigned char`, whose overlap check upstream Cerberus leaves
  unimplemented (its own TODO), so `memcpy(p, p, 1)` answers there and is refused here.
* `realloc(p, n)` (C17 7.22.3.5): `p = NULL` is `malloc(n)`; otherwise `p`'s block must be an alive `HeapAlloc`
  allocation starting at `p` (as `free` requires) and `n > 0`: a fresh `HeapAlloc` block of `n` bytes at `ly_max_align
  n` holding the old block's first `min(old size, n)` bytes and poison beyond them, the old block freed
  (`free_block?`), the new location returned; never NULL, as `malloc`. `n = 0` with a non-null `p` is
  implementation-defined in C17 (undefined in C23): refused. The driver: `memop(Realloc, IvMaxAlignment, p, n)`
  (`CerbMem.reallocM`): NULL ↦ a fresh region; a dynamic, alive allocation at its base ↦ allocate, copy `min(size,
  n)` bytes by its checked `memcpy`, kill the old — the same reading, `n = 0` a zero-size region there.
* `memcmp(p, q, n)` (C17 7.24.4.1): the `n` bytes at `p` and at `q` (each as `bytesAt?` finds them) compared as
  `unsigned char` — `mbyte_to_byte`: an integer byte's value, a pointer fragment's address byte, as Caesium's own
  `mem_cast` of a `u8` read gives them —, the result −1, 0 or 1 by the first differing byte (C fixes the sign only), as
  `i32`; a poison byte in either range is refused (C17 6.2.6.1p5: a character-type read of an indeterminate
  representation is not undefined but its value is unspecified, so there is no value to answer); `n = 0` as `memcpy`
  (both pointers must carry an allocation). The driver: `memop(Memcmp)` (`CerbMem.memcmpM`), per-byte checked loads of
  `unsigned char` and the same −1/0/1 fold, a fail-stop panic — no value — on an unspecified byte: neither side
  answers there; its zero-length call answers on any pointer.
* `aligned_alloc(a, n)` (C17 7.22.3.1): `a` a power of two (the alignments a `layout` can state, `2 ^ ly_align_log`)
  and `n` a multiple of `a` (C11: otherwise undefined; C17 after DR 460 drops the size rule and makes an unsupported
  alignment return a null pointer; the refusal is the conservative reading under both), else refused; a fresh `HeapAlloc` block of `n` poison bytes at
  alignment `a` (`Layout n (log2 a)`), its location returned; never NULL. The driver: `n rem a = 0` else undefined,
  then `alloc(a, n)` with no power-of-two condition — `aligned_alloc(3, 9)` answers there and is refused here.
* `__builtin_errno()` (the runtime's `errno.h`: `#define errno (*__builtin_errno())`): the location of the `errno`
  object, an `int` at its own layout that the prologue allocates zeroed (`GlobalAlloc`, after the units' globals) when a
  unit declares the builtin (`assemble` passes it as `errno`; without it the name has no hook); no arguments. The
  driver allocates and zeroes `errno` before `main` runs (`drive`, driver.lem:1860-1868) and its builtin returns
  that pointer: the same reading.
-/
def hookOfName (name : String) (errno : Option loc) : Option (List val → ExecState → Option (val × ExecState)) :=
  match name with
  | "malloc" => some fun args es => do
    let [vn] := args | none
    let n ← val_to_Z vn size_t
    guard (0 ≤ n)
    let ly := ly_max_align n.toNat
    let (l, es') ← alloc_new_block? es HeapAlloc ly (replicate n.toNat MPoison)
    pure (val_of_loc l, es')
  | "free" => some fun args es => do
    let [vp] := args | none
    let l ← val_to_loc vp
    if l = NULL_loc then pure (VOID, es) else do
    let aid ← (match l.1 with | ProvAlloc (some aid) => some aid | _ => none)
    let al ← es.σ.st_heap.hs_allocs !! aid
    guard (al.al_alive ∧ al.al_kind = HeapAlloc ∧ al.al_start = l.2)
    let hs ← free_block? es.σ.st_heap HeapAlloc l (ly_max_align al.al_len)
    pure (VOID, { es with σ := { st_fntbl := es.σ.st_fntbl, st_heap := hs } })
  | "__builtin_ffsll" => some fun args es => do
    let [vx] := args | none
    let x ← val_to_Z vx u64
    let r : Int := if x == 0 then 0 else ffs x 1 64
    let v ← val_of_Z r i32 none
    pure (v, es)
  | "memset" => some fun args es => do
    let [vp, vc, vn] := args | none
    let l ← val_to_loc vp
    let c ← val_to_Z vc i32
    let n ← val_to_Z vn size_t
    guard (0 ≤ n)
    let ly : layout := Layout n.toNat 0
    let _ ← heap_at? l ly (fun st => decide (st = RSt 0)) es.σ.st_heap.hs_heap
    let b ← val_of_Z (Z.modulo c 256) u8 none
    let bytes := (List.range n.toNat).foldl (fun acc _ => acc ++ b) []
    pure (vp, { es with σ := heap_fmap (heap_upd l bytes (fun _ => RSt 0)) es.σ })
  | "memcpy" => some fun args es => do
    let [vd, vs, vn] := args | none
    let ld ← val_to_loc vd
    let ls ← val_to_loc vs
    let n ← val_to_Z vn size_t
    guard (0 ≤ n)
    let h := es.σ.st_heap.hs_heap
    let src ← bytesAt? ls n.toNat h
    let _ ← bytesAt? ld n.toNat h
    guard (ld.2 + n ≤ ls.2 ∨ ls.2 + n ≤ ld.2)
    pure (vd, { es with σ := heap_fmap (heap_upd ld src (fun _ => RSt 0)) es.σ })
  | "realloc" => some fun args es => do
    let [vp, vn] := args | none
    let l ← val_to_loc vp
    let n ← val_to_Z vn size_t
    guard (0 ≤ n)
    if l = NULL_loc then do
      let (l', es') ← alloc_new_block? es HeapAlloc (ly_max_align n.toNat) (replicate n.toNat MPoison)
      pure (val_of_loc l', es')
    else do
      guard (0 < n)
      let aid ← (match l.1 with | ProvAlloc (some aid) => some aid | _ => none)
      let al ← es.σ.st_heap.hs_allocs !! aid
      guard (al.al_alive ∧ al.al_kind = HeapAlloc ∧ al.al_start = l.2)
      let old ← bytesAt? l al.al_len es.σ.st_heap.hs_heap
      let k := min al.al_len n.toNat
      let (l', es1) ← alloc_new_block? es HeapAlloc (ly_max_align n.toNat) (old.take k ++ replicate (n.toNat - k) MPoison)
      let hs ← free_block? es1.σ.st_heap HeapAlloc l (ly_max_align al.al_len)
      pure (val_of_loc l', { es1 with σ := { st_fntbl := es1.σ.st_fntbl, st_heap := hs } })
  | "memcmp" => some fun args es => do
    let [v1, v2, vn] := args | none
    let l1 ← val_to_loc v1
    let l2 ← val_to_loc v2
    let n ← val_to_Z vn size_t
    guard (0 ≤ n)
    let h := es.σ.st_heap.hs_heap
    let bytes (v : val) : Option (List Int) := v.mapM fun b => (mbyte_to_byte b).map (·.1.byte_val)
    let b1 ← bytesAt? l1 n.toNat h >>= bytes
    let b2 ← bytesAt? l2 n.toNat h >>= bytes
    let v ← val_of_Z (cmpBytes b1 b2) i32 none
    pure (v, es)
  | "aligned_alloc" => some fun args es => do
    let [va, vn] := args | none
    let a ← val_to_Z va size_t
    let n ← val_to_Z vn size_t
    guard (0 < a ∧ 0 ≤ n)
    let k ← (List.range 64).find? fun k => (2 ^ k : Int) = a
    guard (n % a = 0)
    let (l, es') ← alloc_new_block? es HeapAlloc (Layout n.toNat k) (replicate n.toNat MPoison)
    pure (val_of_loc l, es')
  | "__builtin_errno" => errno.map fun l => fun args es => do
    guard args.isEmpty
    pure (val_of_loc l, es)
  | _ => none
where
  ffs (x : Int) (i : Nat) (fuel : Nat) : Int :=
    match fuel with
    | 0 => 0
    | fuel + 1 => if Z.testbit x (i - 1 : Nat) then i else ffs x (i + 1) fuel

/-! ## The program -/

/-- A source's assembled program (its main translation unit with its linked siblings). -/
structure Program where
  source : String
  /-- every function name of the main unit at its address, and the linked units' definitions -/
  addrs : List (String × addr)
  /-- the main unit's defined functions the map carried -/
  functions : List (String × function × CoqAst.FuncDef)
  /-- the main unit's defined functions the map could not carry: the finding -/
  unmapped : List (String × String)
  /-- a declared-only name of the main unit: how it was resolved (`linked <source>`, `hook`, or `unresolved`) -/
  externals : List (String × addr × String)
  globals : List (String × GlobalVar)
  entryPoint : Option String
  /-- the stepper's state after the globals' prologue -/
  prologue : ExecState
  ext : Externals
  /-- the name of a hook or linked function at an address, for the `hooks` column -/
  callee : addr → Option String

def Program.addrOf (p : Program) (f : String) : Option addr := p.addrs.lookup f
def Program.nameOfAddr (p : Program) (a : addr) : Option String :=
  (p.addrs.find? fun (_, b) => b == a).map (·.1)

/-- A unit's global variables' layouts, from the declarations' C types (through the port's `layout_of`): the port's
layout and Caesium's, in declaration order — what the prologue allocates before any initialiser is read. -/
def globalLayouts (t : StructTable) (u : TU) : MapM (List (String × CoqAst.Layout × layout)) := do
  let mut out := []
  for (name, _) in u.ast.globalVars do
    let some (_, (_, _, decl)) := u.sigma.declarations.find? fun (id, _) => AilToCoq.symToStr id == name
      | throw s!"global {name}: no declaration"
    let cty ← match decl with
      | .Decl_object _ _ _ cty => pure cty
      | _ => throw s!"global {name}: not an object declaration"
    let ply ← u.layoutOfC cty
    out := out ++ [(name, ply, ← mapLayout t ply)]
  pure out

/-- A unit's global variables: their layouts (`globalLayouts`), their values from the object definitions
(`Globals.lean`; `locOf` the block of a global of this unit, for an initialiser that takes its address). -/
def assembleGlobals (t : StructTable) (u : TU) (lys : List (String × CoqAst.Layout × layout))
    (locOf : String → Option loc) : MapM (List GlobalVar) := do
  let mut out := []
  for (name, ply, ly) in lys do
    let init := u.sigma.object_definitions.find? fun (id, _) => AilToCoq.symToStr id == name
    let inSource := u.initialised.contains name
    let render (v : val) : String := match ply with
      | .lInt it => match val_to_Z v (mapIntType it) with | some n => toString n | none => renderVal v
      | .lPtr => renderVal v
      | _ => s!"bytes[{renderBytes v}]"
    match init with
    | none => out := out ++ [{ name, layout := ly, value := replicate ly.ly_size (MByte byte0 none),
                               record := "zero (an extern declaration without a definition: no object of this unit; the ruling's fallback, applied by the harness)" }]
    | some (_, e) =>
      match evalInit locOf t u.ast.structs ply e with
      | .ok v =>
        if v.length != ly.ly_size then
          out := out ++ [{ name, layout := ly, value := replicate ly.ly_size MPoison,
                           record := s!"init UNEVALUABLE (the value has {v.length} bytes, the layout {ly.ly_size}); poison",
                           finding := some s!"global {name}: the evaluated initialiser does not fit the layout" }]
        else if inSource then
          out := out ++ [{ name, layout := ly, value := v, record := s!"init from the source's initialiser, through the pipeline ({render v})" }]
        else
          out := out ++ [{ name, layout := ly, value := v,
                           record := s!"zero (no initialiser in the source; the desugarer's constant, through the pipeline: {render v})" }]
      | .error msg =>
        out := out ++ [{ name, layout := ly, value := replicate ly.ly_size MPoison,
                         record := s!"init UNEVALUABLE ({msg}); poison",
                         finding := some s!"global {name}: initialiser not evaluable: {msg}" }]
  pure out

/-- A unit's defined and declared function names. -/
def TU.defined (u : TU) : List String := u.ast.functions.filterMap fun (f, d) => match d with | .fdef _ => some f | _ => none
def TU.declaredOnly (u : TU) : List String := u.ast.functions.filterMap fun (f, d) => match d with | .fdec _ => some f | _ => none

/-- The program of a source with its linked siblings. -/
def assemble (main : TU) (links : List TU) : MapM Program := do
  -- the addresses: the main unit's names first (definitions and declarations), then each link's definitions that the
  -- main unit does not define; a main declaration defined by a link resolves to the link's address
  let mut addrs : List (String × addr) := []
  let mut i := 0
  let mainDefs := main.defined
  for (f, _) in main.ast.functions do
    addrs := addrs ++ [(f, fnAddrOf i)]; i := i + 1
  let mut linkDefs : List (String × String) := []  -- name → the link's source
  for u in links do
    for f in u.defined do
      if !mainDefs.contains f && (linkDefs.lookup f).isNone then
        linkDefs := linkDefs ++ [(f, u.source)]
        if (addrs.lookup f).isNone then
          addrs := addrs ++ [(f, fnAddrOf i)]; i := i + 1
  -- the externals of the main unit: linked, hooked (a name of `hookNames`), or unresolved; the hooked addresses
  let mut externals : List (String × addr × String) := []
  let mut hooked : List (addr × String) := []
  for f in main.declaredOnly do
    let some a := addrs.lookup f | throw s!"{f}: no address (an internal error of the harness)"
    match linkDefs.lookup f with
    | some src => externals := externals ++ [(f, a, s!"linked {src}")]
    | none =>
      if hookNames.contains f then externals := externals ++ [(f, a, "hook")]; hooked := hooked ++ [(a, f)]
      else externals := externals ++ [(f, a, "unresolved")]
  -- the links' own declared-only names: linked among the links, hooked, or unresolved (each at its own address)
  for u in links do
    for f in u.declaredOnly do
      if (addrs.lookup f).isNone then
        addrs := addrs ++ [(f, fnAddrOf i)]; i := i + 1
      let some a := addrs.lookup f | throw s!"{f}: no address"
      if (linkDefs.lookup f).isNone && !mainDefs.contains f && (hooked.find? fun (b, _) => b == a).isNone
          && hookNames.contains f then
        hooked := hooked ++ [(a, f)]
  -- the struct tables and the globals' layouts; EVERY global's block allocated (the main unit's first, then the
  -- links', in declaration order; a poison placeholder) before any initialiser is evaluated, so that an initialiser
  -- may take another global's address (`Globals.lean`); the values are written into the blocks after
  let units := main :: links
  let mut tables : List (String × StructTable) := []
  let mut layouts : List (String × List (String × CoqAst.Layout × layout)) := []
  -- the globals' blocks are placed at MAX alignment (`max_align_log`, 8 bytes), not merely their type's: C guarantees
  -- only the type's alignment, but RefinedC's specifications ask more of some globals (`t05_main.c`'s
  -- `requires global allocator_data : uninit<{Layout 10000 3}>` over an `unsigned char[10000]`), as every real linker
  -- gives; a placement at the type's alignment leaves `tfree`'s `size_t` store misaligned and stuck
  let mut es := initial_state []
  let mut glocs : List (String × String × loc) := []  -- unit, name, loc
  for u in units do
    let t ← buildStructTable u.ast.structs
    tables := tables ++ [(u.source, t)]
    let lys ← globalLayouts t u
    layouts := layouts ++ [(u.source, lys)]
    for (name, _, ly) in lys do
      let placed : layout := { ly_size := ly.ly_size, ly_align_log := max ly.ly_align_log max_align_log }
      match alloc_new_block? es GlobalAlloc placed (replicate ly.ly_size MPoison) with
      | some (l, es') => es := es'; glocs := glocs ++ [(u.source, name, l)]
      | none => throw s!"the prologue cannot allocate the global {name} of {u.source}"
  let glocsF := glocs
  let mut globals : List (String × GlobalVar) := []
  for u in units do
    let some t := tables.lookup u.source | throw "no struct table"
    let some lys := layouts.lookup u.source | throw "no global layouts"
    let locOf (x : String) : Option loc := (glocsF.find? fun (s, n, _) => s == u.source && n == x).map (·.2.2)
    for gv in (← assembleGlobals t u lys locOf) do
      globals := globals ++ [(u.source, gv)]
      let some l := locOf gv.name | throw s!"the global {gv.name} of {u.source} has no block (an internal error of the harness)"
      es := { es with σ := heap_fmap (heap_upd l gv.value (fun _ => RSt 0)) es.σ }
  -- the `errno` object, when a unit declares `__builtin_errno`: an `int` at its own layout, zero (`hookOfName`)
  let mut errno : Option loc := none
  if hooked.any fun (_, f) => f == "__builtin_errno" then
    match alloc_new_block? es GlobalAlloc (it_layout i32) (i2v 0 i32) with
    | some (l, es') =>
      es := es'; errno := some l
      globals := globals ++ [(main.source, { name := "errno", layout := it_layout i32, value := i2v 0 i32,
                                             record := "zero (the harness's errno object: __builtin_errno is declared; the driver allocates and zeroes errno before main)" })]
    | none => throw "the prologue cannot allocate the errno object"
  -- the hooks, with the errno block
  let mut hooks : List (addr × String × (List val → ExecState → Option (val × ExecState))) := []
  for (a, f) in hooked do
    let some h := hookOfName f errno | throw s!"{f}: named in hookNames but given no hook (an internal error of the harness)"
    hooks := hooks ++ [(a, f, h)]
  -- each unit's functions mapped under its own environment
  let addrsF := addrs
  let envOf (src : String) : Globals := fun x =>
    match addrsF.lookup x with
    | some a => some (fn_loc a)
    | none => (glocsF.find? fun (s, n, _) => s == src && n == x).map (·.2.2)
  let mut functions : List (String × function × CoqAst.FuncDef) := []
  let mut unmapped : List (String × String) := []
  let mut table : List (addr × function) := []
  for u in units do
    let some t := tables.lookup u.source | throw "no struct table"
    let isMain := u.source == main.source
    for (f, d) in u.ast.functions do
      match d with
      | .fdec _ => pure ()
      | .fdef d =>
        -- a link's definition counts only where it is the definition the link table chose
        if !isMain && (mainDefs.contains f || linkDefs.lookup f != some u.source) then continue
        match mapFunction t (envOf u.source) d with
        | .ok fn =>
          let some a := addrs.lookup f | throw s!"{f}: no address"
          table := table ++ [(a, fn)]
          if isMain then functions := functions ++ [(f, fn, d)]
        | .error msg =>
          if isMain then unmapped := unmapped ++ [(f, msg)]
          else throw s!"the linked unit {u.source}: {f}: unmapped construct: {msg}"
  let prologue : ExecState := { es with σ := { es.σ with st_fntbl := list_to_map table } }
  let hooksF := hooks
  let linkDefsF := linkDefs
  let ext : Externals := ⟨fun a => (hooksF.find? fun (b, _, _) => b == a).map (·.2.2)⟩
  let callee (a : addr) : Option String :=
    match hooksF.find? fun (b, _, _) => b == a with
    | some (_, name, _) => some s!"hook {name}"
    | none =>
      match addrsF.find? fun (_, b) => b == a with
      | some (name, _) => match linkDefsF.lookup name with
        | some src => some s!"{name}←{src}"
        | none => none
      | none => none
  pure { source := main.source, addrs, functions, unmapped, externals, globals, entryPoint := main.ast.entryPoint,
         prologue, ext, callee }

/-! ## Outcomes -/

/-- The rule a redex head is waiting on (the one with no successor when the stepper is stuck there). -/
def ruleOfRedex (e : runtime_expr) : String :=
  match e with
  | .Expr re =>
    match re with
    | RTVar _ => "no rule (an unsubstituted variable)"
    | RTVal _ => "no rule (a value)"
    | RTUnOp _ _ _ => "UnOpS"
    | RTBinOp _ _ _ _ _ => "BinOpS"
    | RTCopyAllocId _ _ _ => "CopyAllocIdS"
    | RTDeref _ _ _ _ => "DerefS"
    | RTCall _ _ => "CallS"
    | RTCAS _ _ _ _ => "CasFailS/CasSucS"
    | RTConcat _ => "ConcatS"
    | RTAlloc _ _ => "AllocS"
    | RTIfE _ _ _ _ => "IfES"
    | RTSkipE _ => "SkipES"
    | RTStuckE => "no rule (StuckE)"
  | Stmt _ rs =>
    match rs with
    | RTGoto _ => "GotoS"
    | RTReturn _ => "ReturnS"
    | RTIfS _ _ _ _ _ => "IfSS"
    | RTSwitch _ _ _ _ _ => "SwitchS"
    | RTAssign _ _ _ _ _ => "AssignS"
    | RTFree _ _ _ => "FreeS"
    | RTSkipS _ => "SkipSS"
    | RTStuckS => "no rule (StuckS)"
    | RTExprS _ _ => "ExprSS"
  | AllocFailed => "AllocFailedStep"

/-- The head of a redex with its values, compactly (`Exec.describe_redex` prints the bytes' `repr`, over several lines). -/
def describeRedex (e : runtime_expr) : String :=
  let rv := renderVal
  match redex e with
  | .Expr re =>
    match re with
    | RTVar x => s!"Var {x}"
    | RTVal v => s!"Val {rv v}"
    | RTUnOp op _ (.Expr (RTVal v)) =>
      s!"{match op with | .CastOp _ => "CastOp" | .NegOp => "NegOp" | .NotIntOp => "NotIntOp" | .NotBoolOp => "NotBoolOp"} on {rv v}"
    | RTUnOp _ _ _ => "UnOp"
    | RTBinOp op _ _ (.Expr (RTVal v1)) (.Expr (RTVal v2)) =>
      let o := match op with
        | .AddOp => "+" | .SubOp => "-" | .MulOp => "×" | .DivOp => "/" | .ModOp => "%" | .AndOp => "&" | .OrOp => "|"
        | .XorOp => "^" | .ShlOp => "<<" | .ShrOp => ">>" | .EqOp _ => "=" | .NeOp _ => "!=" | .LtOp _ => "<" | .GtOp _ => ">"
        | .LeOp _ => "≤" | .GeOp _ => "≥" | .Comma => "," | .PtrOffsetOp _ => "at_offset" | .PtrNegOffsetOp _ => "at_neg_offset"
        | .PtrDiffOp _ => "sub_ptr"
      s!"BinOp {o} on {rv v1} and {rv v2}"
    | RTBinOp _ _ _ _ _ => "BinOp"
    | RTCopyAllocId _ (.Expr (RTVal v1)) (.Expr (RTVal v2)) => s!"CopyAllocId of {rv v1} and {rv v2}"
    | RTCopyAllocId _ _ _ => "CopyAllocId"
    | RTDeref o _ _ (.Expr (RTVal v)) => s!"Deref ({repr o}) at {rv v}"
    | RTDeref _ _ _ _ => "Deref"
    | RTCall (.Expr (RTVal vf)) args => s!"Call of {rv vf} with {args.length} argument(s)"
    | RTCall _ _ => "Call"
    | RTCAS _ (.Expr (RTVal v1)) (.Expr (RTVal v2)) (.Expr (RTVal v3)) => s!"CAS at {rv v1} expecting {rv v2} with {rv v3}"
    | RTCAS _ _ _ _ => "CAS"
    | RTConcat _ => "Concat"
    | RTAlloc _ _ => "Alloc"
    | RTIfE _ (.Expr (RTVal v)) _ _ => s!"IfE on {rv v}"
    | RTIfE _ _ _ _ => "IfE"
    | RTSkipE _ => "SkipE"
    | RTStuckE => "StuckE"
  | Stmt _ rs =>
    match rs with
    | RTGoto b => s!"Goto {b}"
    | RTReturn _ => "Return"
    | RTIfS _ _ (.Expr (RTVal v)) _ _ => s!"IfS on {rv v}"
    | RTIfS _ _ _ _ _ => "IfS"
    | RTSwitch _ (.Expr (RTVal v)) _ _ _ => s!"Switch on {rv v}"
    | RTSwitch _ _ _ _ _ => "Switch"
    | RTAssign o _ (.Expr (RTVal v1)) (.Expr (RTVal v2)) _ => s!"Assign ({repr o}) of {rv v2} at {rv v1}"
    | RTAssign _ _ _ _ _ => "Assign"
    | RTFree _ (.Expr (RTVal v)) _ => s!"Free at {rv v}"
    | RTFree _ _ _ => "Free"
    | RTSkipS _ => "SkipS"
    | RTStuckS => "StuckS"
    | RTExprS _ _ => "ExprS"
  | AllocFailed => "AllocFailed"

/-- The callee of a redex that is a call with value arguments to a function address. -/
def calleeOfRedex (e : runtime_expr) : Option addr :=
  match redex e with
  | .Expr (RTCall (.Expr (RTVal vf)) args) =>
    match val_to_loc vf with
    | some (ProvFnPtr, a) => if (all_vals args).isSome then some a else none
    | _ => none
  | _ => none

/-- A stuck configuration classified: a call whose callee has a table entry is Caesium's `CallS` with no successor; a
call whose callee is a HOOK that answered `none` is the hook's own refusal (its precondition failed: `free` of a block
that is not an alive heap allocation, `memset` over cells not at `RSt 0`, a size `val_to_Z` rejects, …), reported
`STUCK hook <name>: refused`, distinct from Caesium's rule; a call whose callee has
neither is an unresolved external (named when the address is a declared function's); anything else the rule with no
successor at its redex. -/
def classifyStuck (p : Program) (e : runtime_expr) : String :=
  let r := redex e
  match calleeOfRedex e with
  | some a =>
    if (p.prologue.σ.st_fntbl !! a).isSome then s!"STUCK CallS: {describeRedex e}"
    else if (p.ext.lookup a).isSome then
      let who := (p.callee a).getD s!"hook at address {a}"
      s!"STUCK {who}: refused: {describeRedex e}"
    else
      match p.nameOfAddr a with
      | some name =>
        match p.unmapped.lookup name with
        | some reason => s!"NOT-RUN unmapped: call to {name}: {reason}"
        | none => s!"EXTERNAL {name}"
      | none => s!"STUCK CallS: no function at address {a}"
  | none => s!"STUCK {ruleOfRedex r}: {describeRedex e}"

def describeOutcome (p : Program) (fuel : Nat) : Outcome → String
  | .value v => s!"RETURN {renderVal v}"
  | .stuck e => classifyStuck p e
  | .allocFailed => "ALLOC-FAILED"
  | .outOfFuel _ => s!"OUT-OF-FUEL {fuel}"

/-- `Exec.run` with a log of the hooks and linked functions called (the redex before each step). -/
def runLogged (p : Program) (fuel : Nat) (es : ExecState) (e : runtime_expr) :
    Outcome × ExecState × Nat × List (String × Nat) :=
  go fuel es e 0 []
where
  go : Nat → ExecState → runtime_expr → Nat → List (String × Nat) → Outcome × ExecState × Nat × List (String × Nat)
  -- a value reached in exactly `fuel` steps is a value, not fuel exhaustion (`Exec.run.go` likewise)
  | 0, es, e, n, log =>
    match to_val e with
    | some v => (Outcome.value v, es, n, log)
    | none => (Outcome.outOfFuel e, es, n, log)
  | fuel + 1, es, e, n, log =>
    match to_val e with
    | some v => (Outcome.value v, es, n, log)
    | none =>
      match redex e with
      | AllocFailed => (Outcome.allocFailed, es, n, log)
      | _ =>
        let log := match calleeOfRedex e >>= p.callee with
          | some name =>
            match log.lookup name with
            | some _ => log.map fun (m, j) => if m == name then (m, j + 1) else (m, j)
            | none => log ++ [(name, 1)]
          | none => log
        match step p.ext es e with
        | none => (Outcome.stuck e, es, n, log)
        | some (e', es') => go fuel es' e' (n + 1) log

def renderLog (log : List (String × Nat)) : String :=
  ", ".intercalate (log.map fun (name, k) => if k == 1 then name else s!"{name}×{k}")

/-- One row of the table. -/
structure Row where
  source : String
  function : String
  mode : String
  args : String
  outcome : String
  steps : Nat
  /-- the hooks and linked functions the run called -/
  hooks : String := ""
  /-- the findings the rulings produced on this function -/
  findings : List String := []

def Row.line (r : Row) : String :=
  "\t".intercalate [r.source, r.function, r.mode, r.args, r.outcome, toString r.steps, r.hooks]

/-- The C pointee layout of a parameter (`T *p`, `T p[]`): the layout of `T` unless `T` is `void` or a function. -/
def pointeeLayout (layoutOfC : ctype → MapM CoqAst.Layout) (cty : ctype) : Option CoqAst.Layout :=
  match cty with
  | .Ctype _ (.Pointer _ inner) | .Ctype _ (.Array0 inner _) =>
    match inner with
    | .Ctype _ .Void0 | .Ctype _ (.Function _ _ _) | .Ctype _ (.FunctionNoParams _) => none
    | _ => match layoutOfC inner with | .ok ly => some ly | .error _ => none
  | _ => none

/-- The finding a shape's note stands for; `(C)` worded by whether the function has a specification at all. -/
def findingOfNote (hasSpec : Bool) (f : String) (x : String) (note : String) : String :=
  match note with
  | "(C)" =>
    if hasSpec then s!"{f}: argument {x}: the spec type gave no shape; the C type's layout-only shape was used"
    else s!"{f}: argument {x}: no specification; the C type's layout-only shape was used"
  | "(no spec: 1B poison)" => s!"{f}: argument {x}: no specification; a one-byte poison block for a `void *` (F-1)"
  | "(type var: C poison)" => s!"{f}: argument {x}: a type variable; a poison block of the C pointee (F-2)"
  | "(type var: NULL)" => s!"{f}: argument {x}: a type variable with a `void *` C type; NULL (F-2)"
  | "(past bound: NULL, outside the spec)" => s!"{f}: argument {x}: a pointee past the nesting bound is NULL, outside the specification (F-3)"
  | "(fnptr field: NULL)" => s!"{f}: argument {x}: a function-pointer field is NULL (no code to point at)"
  | n => s!"{f}: argument {x}: {n}"

/-- Runs every function of the program: the entry point under `initial_prog`, every other defined function under a
call with synthesised arguments; the unmapped ones are reported `NOT-RUN` with the map's finding. Under `mainOnly`
(the differential's mode) only the entry point runs — a source without one gets the row `NOT-RUN no entry point` —
and the unmapped functions keep their rows. -/
def runProgram (p : Program) (u : TU) (fuel : Nat) (emit : Row → IO Unit) (trace : String → IO Unit)
    (mainOnly : Bool := false) : IO Unit := do
  let funDecls := AilToCoq.functionDecls u.sigma.declarations
  let some t := (buildStructTable u.ast.structs).toOption | throw (IO.userError "no struct table")
  let fieldPointee (s f : String) : Option CoqAst.Layout :=
    match u.sigma.tag_definitions.find? fun (id, _) => AilToCoq.symToStr id == s with
    | some (_, (_, _, .StructDef fs _)) | some (_, (_, _, .UnionDef fs)) =>
      match fs.find? fun (fid, _) => AilToCoq.idToStr fid == f with
      | some (_, (_, _, _, cty)) => pointeeLayout u.layoutOfC cty
      | none => none
    | none => none
  for (f, msg) in p.unmapped do
    emit { source := p.source, function := f, mode := if p.entryPoint == some f then "main" else "-", args := "-",
           outcome := s!"NOT-RUN unmapped: {msg}", steps := 0, findings := [s!"{f}: unmapped construct: {msg}"] }
  if mainOnly && p.entryPoint.isNone then
    emit { source := p.source, function := "main", mode := "main", args := "",
           outcome := "NOT-RUN no entry point", steps := 0 }
  for (f, _, d) in p.functions do
    if mainOnly && p.entryPoint != some f then continue
    let some a := p.addrOf f |
      emit { source := p.source, function := f, mode := "-", args := "-",
             outcome := "NOT-RUN no address (an internal error of the harness)", steps := 0, findings := [s!"{f}: no address"] }
    trace s!"{f}"
    if p.entryPoint == some f then
      let (o, _, n, log) := runLogged p fuel p.prologue (initial_prog (fn_loc a))
      emit { source := p.source, function := f, mode := "main", args := "", outcome := describeOutcome p fuel o, steps := n,
             hooks := renderLog log }
    else
      -- the arguments: the port's layouts, the spec's types, the C pointee layouts, the function's type variables
      -- the frontend gives every function a `FunctionAnnot`, so `d.annot` is `some` for an unspecified function too:
      -- "no specification" is an empty `rc::args`; the C types are then the only source
      let specs : Option (List RcAnnot.TypeExpr) := match d.annot with
        | some an => if an.args.isEmpty then none else some an.args
        | none => none
      let typeVars : List String := match d.annot with
        | some an => an.parameters.map (·.1)
        | none => []
      let env : SynthEnv := { t, decls := u.ast.structs, typedefs := u.typedefs, fieldPointee, typeVars }
      let ctys : List ctype := match funDecls.lookup f with
        | some (_, argsDecl, _) => argsDecl.map (·.2.1)
        | none => []
      let mut shapes : List Shape := []
      let mut err : Option String := none
      let mut i := 0
      for (x, ly) in d.args do
        if err.isNone then
          let spec := specs.bind (·[i]?)
          let cPointee := (ctys[i]?).bind (pointeeLayout u.layoutOfC)
          trace s!"{f}: argument {x}: spec {match spec with | some s => renderSpec s | none => "-"}"
          match shapeOfArg env ly spec cPointee with
          | .ok sh => trace s!"{f}: argument {x}: shape {sh.render}"; shapes := shapes ++ [sh]
          | .error msg =>
            err := some s!"argument {x}{match spec with | some s => s!" : {renderSpec s}" | none => " (no spec)"}: {msg}"
        i := i + 1
      match err with
      | some msg =>
        emit { source := p.source, function := f, mode := "synth", args := "-",
               outcome := s!"NOT-RUN no synthesis: {msg}", steps := 0,
               findings := [s!"{f}: argument synthesis: {msg}"] }
      | none =>
        let argsRecord := ", ".intercalate ((List.zip d.args shapes).map fun ((x, _), sh) => s!"{x}:={sh.render}")
        let noteFindings := (List.zip d.args shapes).foldl (fun acc ((x, _), sh) =>
          acc ++ sh.notes.map (findingOfNote specs.isSome f x)) []
        let noSpec := if specs.isNone && !d.args.isEmpty then [s!"{f}: no specification; arguments by their C types"] else []
        -- the spec's `requires` against the synthesised integer arguments (Requires.lean)
        let intArgs : List (String × Int) := (List.zip d.args shapes).filterMap fun ((x, _), sh) =>
          match sh with | .int _ n => some (x, n) | .bool b => some (x, if b then 1 else 0) | _ => none
        let requires := match d.annot with | some an => an.requires | none => []
        let reqFindings := requiresFindings f intArgs requires
        let violated := requiresViolated intArgs requires
        let argsRecord := if violated then argsRecord ++ " [requires VIOLATED]" else argsRecord
        -- materialise, then run
        let mut es := p.prologue
        let mut vs : List val := []
        let mut merr : Option String := none
        for sh in shapes do
          if merr.isNone then
            match sh.materialise es with
            | .ok (v, es') => vs := vs ++ [v]; es := es'
            | .error msg => merr := some msg
        match merr with
        | some msg =>
          emit { source := p.source, function := f, mode := "synth", args := argsRecord,
                 outcome := s!"NOT-RUN materialisation: {msg}", steps := 0, findings := [s!"{f}: {msg}"] }
        | none =>
          trace s!"{f}: args {argsRecord}"
          let prog := to_rtexpr (Call (Val (val_of_loc (fn_loc a))) (vs.map Val))
          let (o, _, n, log) := runLogged p fuel es prog
          emit { source := p.source, function := f, mode := "synth", args := argsRecord,
                 outcome := describeOutcome p fuel o, steps := n, hooks := renderLog log,
                 findings := noSpec ++ noteFindings ++ reqFindings }

end CaesiumHarness
