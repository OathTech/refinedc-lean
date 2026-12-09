/-
RefinedC/Caesium/Exec.lean — THE STEPPER (ours: an executable stepper beside the relational `expr_step`/`stmt_step`/
`runtime_step`). This module transcribes no Coq file and none of its names is a census item: it is the executable
counterpart of `lang.lean`'s relations, written rule by rule beside them so that each executable case can be read against
the rule it implements (named in the comments). What is NOT determined by Caesium's relations is fixed by policy:
  * allocation addresses (`AllocS`, `CallS`): a bump cursor, aligned up to the block's alignment — never reused;
    allocation identifiers: a counter; both live in the stepper's `Allocator`, not in Caesium's `state`;
  * the allocation-failure branches `AllocFailS`/`CallFailS` are taken exactly when the allocator's own choice is
    refused (`alloc_new_block?`/`alloc_new_blocks?` answer `none`: the identifier is in use, the block is out of the
    allocatable range, or its cells are not free). The relation allows failure at every allocation and success at any
    location that satisfies `alloc_new_block`; the stepper follows one of these runs;
  * evaluation contexts are entered in the order `expr_fill_item`/`stmt_fill_item` fix (left to right; assignment
    right to left), the first non-value position being the hole — Caesium's own deterministic order;
  * EXTERNALS: `step` and `run` take an `Externals` hook, consulted by the `CallS` case
    ONLY when `st_fntbl !! a` has no entry — where Caesium is stuck — so that under `Externals.empty` the stepper's meaning
    is exactly Caesium's; a harness supplies the hooks (an allocator, a builtin) and records their semantics itself.
Side conditions that are `Prop`s are decided by the dictionary's `Decidable` instances or by the `?`-functions here
(`heap_at?`, `free_block?`, `alloc_new_block?`), each documented with the relation it executes. The soundness of `step`
against the relations is `RefinedC/Caesium/ExecSound.lean`: the helpers it unfolds are public.

WHAT IS PROVED. `step_sound` is one-step soundness of a successful step: when `step` answers `some`, that step is a
`runtime_step` of the redex under an evaluation context, or the externals hook's step. A hook step is not a Caesium
step; `step_sound_empty` is the statement without hooks. Nothing else is proved:
  * no completeness: `step` answering `none` (`Outcome.stuck`) is not proved to mean that the relation has no step,
    and the relation's other runs (other addresses, an allocation failure where the allocator succeeds) are not explored;
  * no theorem about `run`, its fuel or its outcomes;
  * one thread: the relation's fork list is always empty, and the stepper has no scheduler.
-/
import RefinedC.Caesium.lang
import RefinedC.Caesium.notation
set_option autoImplicit false

namespace RefinedC.Caesium
namespace Exec

/-! ### Decidability of the side conditions (`def`s returning `Prop` that instance search does not unfold)
`aligned_to` is decided by the port's own `aligned_to_dec` (loc.v:204) and `n ∣ a` by core's `Int.decidableDvd`.
The stepper's own tooling, not the port's: `DecidableEq lock_state`
(no `EqDecision lock_state` in Coq; the stepper decides lock states). -/
instance (v : val) (ly : layout) : Decidable (has_layout_val v ly) :=
  inferInstanceAs (Decidable (v.length = ly.ly_size))
instance (l : loc) (ly : layout) : Decidable (has_layout_loc l ly) :=
  inferInstanceAs (Decidable (aligned_to l (ly_align ly)))
deriving instance DecidableEq for lock_state

/-! ### The allocator -/

/-- The stepper's allocation policy state: the next free address (a cursor that only grows) and the next allocation
identifier. Caesium's relation leaves both choices open. -/
structure Allocator where
  next_addr : addr
  next_aid : alloc_id

/-- The stepper's state: Caesium's `state` and the allocator. -/
structure ExecState where
  σ : state
  al : Allocator

/-- The externals hook: a function address with no table entry may be given a meaning by the caller — the arguments'
values and the state to a returned value and a state, or `none` (stuck). `Externals.empty` gives none: Caesium's own
`CallS`, stuck where the table has no entry. -/
structure Externals where
  lookup : addr → Option (List val → ExecState → Option (val × ExecState))

/-- No externals: under it the stepper's meaning is Caesium's own. -/
def Externals.empty : Externals := ⟨fun _ => none⟩

/-- `a` rounded up to a multiple of `n` (`n = 0`: `a`). -/
def align_up (a : Int) (n : Nat) : Int :=
  if n = 0 then a else if a % n = 0 then a else a + (n - a % n)

/-- `heap_range_free h a n`, decided by looking at the `n` cells. -/
def heap_range_free_b (h : heap) (a : addr) (n : Nat) : Bool :=
  (List.range n).all fun i => (h !! (a + i)).isNone

/-- Executes `alloc_new_block σ kind l v σ'` (heap.v `AllocNewBlock`), choosing `l` by the cursor: the next address aligned
to `ly_align ly` (so that `has_layout_loc l ly`), a fresh identifier; its four premises are checked. -/
def alloc_new_block? (es : ExecState) (kind : alloc_kind) (ly : layout) (v : val) : Option (loc × ExecState) := do
  let a := align_up es.al.next_addr (ly_align ly)
  let aid := es.al.next_aid
  let l : loc := (ProvAlloc (some aid), a)
  let al := Allocation a v.length true kind
  guard (es.σ.st_heap.hs_allocs !! aid = none)
  guard (allocation_in_range al)
  guard (heap_range_free_b es.σ.st_heap.hs_heap a v.length)
  pure (l, { σ := { st_heap := { hs_heap := heap_alloc a v aid es.σ.st_heap.hs_heap,
                                 hs_allocs := <[aid := al]> es.σ.st_heap.hs_allocs },
                    st_fntbl := es.σ.st_fntbl },
             al := { next_addr := a + v.length, next_aid := aid + 1 } })

/-- Executes `alloc_new_blocks` (heap.v): one block per layout/value pair, in order. -/
def alloc_new_blocks? (es : ExecState) (kind : alloc_kind) : List layout → List val → Option (List loc × ExecState)
  | [], [] => some ([], es)
  | ly :: lys, v :: vs => do
    let (l, es1) ← alloc_new_block? es kind ly v
    let (ls, es2) ← alloc_new_blocks? es1 kind lys vs
    pure (l :: ls, es2)
  | _, _ => none

/-! ### Reading and freeing the heap -/

def heap_read_cells (h : heap) (a : addr) : Nat → Option (List heap_cell)
  | 0 => some []
  | n + 1 => do
    let c ← h !! a
    let cs ← heap_read_cells h (Z.succ a) n
    pure (c :: cs)

/-- Executes `heap_at l ly v' Plk h` (heap.v): the value `v'` read at `l` when `l` carries an allocation id, is aligned to
`ly`, and every cell has that id and a lock state satisfying `Plk`. -/
def heap_at? (l : loc) (ly : layout) (Plk : lock_state → Bool) (h : heap) : Option val := do
  let aid ← (match l.1 with | ProvAlloc (some aid) => some aid | _ => none)
  guard (has_layout_loc l ly)
  let cells ← heap_read_cells h l.2 ly.ly_size
  guard (cells.all fun c => decide (c.hc_alloc_id = aid) && Plk c.hc_lock_state)
  pure (cells.map hc_value)

/-- Executes `free_block σ kind l ly σ'` (heap.v `FreeBlock`): the allocation must be exactly the alive block of that size
and kind at `l`, every cell its id with lock state `RSt 0`. -/
def free_block? (σ : heap_state) (kind : alloc_kind) (l : loc) (ly : layout) : Option heap_state := do
  let aid ← (match l.1 with | ProvAlloc (some aid) => some aid | _ => none)
  guard (σ.hs_allocs !! aid = some (Allocation l.2 ly.ly_size true kind))
  let cells ← heap_read_cells σ.hs_heap l.2 ly.ly_size
  guard (cells.all fun c => decide (c.hc_alloc_id = aid) && decide (c.hc_lock_state = RSt 0))
  pure { hs_heap := heap_free l.2 ly.ly_size σ.hs_heap,
         hs_allocs := <[aid := Allocation l.2 ly.ly_size false kind]> σ.hs_allocs }

/-- Executes `free_blocks` (heap.v), in order. -/
def free_blocks? (σ : heap_state) (kind : alloc_kind) : List (loc × layout) → Option heap_state
  | [] => some σ
  | (l, ly) :: ls => do
    let σ' ← free_block? σ kind l ly
    free_blocks? σ' kind ls

/-! ### `eval_bin_op` and `eval_un_op`, executed rule by rule -/

/-- `RelOpPP`: both locations `(ProvAlloc p, _)` with the same `p`, both valid. -/
def rel_pp (σ : state) (v1 v2 : val) (rit : int_type) (cmp : addr → addr → Bool) : Option val := do
  let l1 ← val_to_loc v1
  let l2 ← val_to_loc v2
  let p ← (match l1.1 with | ProvAlloc p => some p | _ => none)
  guard (l2.1 = ProvAlloc p)
  guard (valid_ptr l1 σ.st_heap)
  guard (valid_ptr l2 σ.st_heap)
  val_of_Z (bool_to_Z (cmp l1.2 l2.2)) rit none

/-- `RelOpII`: the two operand types are the same `it`. -/
def rel_ii (v1 v2 : val) (it it' : int_type) (rit : int_type) (cmp : Int → Int → Bool) : Option val := do
  guard (it = it')
  let n1 ← val_to_Z v1 it
  let n2 ← val_to_Z v2 it
  val_of_Z (bool_to_Z (cmp n1 n2)) rit none

/-- `ArithOpII`: the two operand types are the same `it`; the result wraps for unsigned `it`. -/
def arith_ii (v1 v2 : val) (it it' : int_type) (f : Int → Int → Option Int) : Option val := do
  guard (it = it')
  let n1 ← val_to_Z v1 it
  let n2 ← val_to_Z v2 it
  let n ← f n1 n2
  val_of_Z (if it_signed it then n else Z.modulo n (int_modulus it)) it none

/-- `eval_bin_op op ot1 ot2 σ v1 v2 v'` as a function of the first six arguments (the relation is deterministic: its
constructors are keyed by `(op, ot1, ot2)`). -/
def eval_bin_op? (op : bin_op) (ot1 ot2 : op_type) (σ : state) (v1 v2 : val) : Option val :=
  match op, ot1, ot2 with
  | PtrOffsetOp ly, IntOp it, PtrOp => do -- PtrOffsetOpIP
    let o ← val_to_Z v1 it
    let l ← val_to_loc v2
    guard (heap_state_loc_in_bounds (l offset{ly}ₗ o) 0 σ.st_heap)
    pure (val_of_loc (l offset{ly}ₗ o))
  | PtrNegOffsetOp ly, IntOp it, PtrOp => do -- PtrNegOffsetOpIP
    let o ← val_to_Z v1 it
    let l ← val_to_loc v2
    guard (heap_state_loc_in_bounds (l offset{ly}ₗ -o) 0 σ.st_heap)
    pure (val_of_loc (l offset{ly}ₗ -o))
  | PtrDiffOp ly, PtrOp, PtrOp => do -- PtrDiffOpPP
    let l1 ← val_to_loc v1
    let l2 ← val_to_loc v2
    guard (l1.1 = l2.1)
    guard (0 < ly.ly_size)
    guard (valid_ptr l1 σ.st_heap)
    guard (valid_ptr l2 σ.st_heap)
    val_of_Z (Z.div (l1.2 - l2.2) ly.ly_size) ptrdiff_t none
  | EqOp rit, PtrOp, PtrOp => do -- CmpOpPP
    let l1 ← val_to_loc v1
    let l2 ← val_to_loc v2
    let e ← heap_loc_eq l1 l2 σ.st_heap
    val_of_Z (bool_to_Z e) rit none
  | NeOp rit, PtrOp, PtrOp => do -- CmpOpPP
    let l1 ← val_to_loc v1
    let l2 ← val_to_loc v2
    let e ← heap_loc_eq l1 l2 σ.st_heap
    val_of_Z (bool_to_Z (!e)) rit none
  | LtOp rit, PtrOp, PtrOp => rel_pp σ v1 v2 rit fun a1 a2 => decide (a1 < a2)
  | GtOp rit, PtrOp, PtrOp => rel_pp σ v1 v2 rit fun a1 a2 => decide (a1 > a2)
  | LeOp rit, PtrOp, PtrOp => rel_pp σ v1 v2 rit fun a1 a2 => decide (a1 ≤ a2)
  | GeOp rit, PtrOp, PtrOp => rel_pp σ v1 v2 rit fun a1 a2 => decide (a1 ≥ a2)
  | EqOp rit, IntOp it, IntOp it' => rel_ii v1 v2 it it' rit fun n1 n2 => decide (n1 = n2)
  | NeOp rit, IntOp it, IntOp it' => rel_ii v1 v2 it it' rit fun n1 n2 => decide (n1 ≠ n2)
  | LtOp rit, IntOp it, IntOp it' => rel_ii v1 v2 it it' rit fun n1 n2 => decide (n1 < n2)
  | GtOp rit, IntOp it, IntOp it' => rel_ii v1 v2 it it' rit fun n1 n2 => decide (n1 > n2)
  | LeOp rit, IntOp it, IntOp it' => rel_ii v1 v2 it it' rit fun n1 n2 => decide (n1 ≤ n2)
  | GeOp rit, IntOp it, IntOp it' => rel_ii v1 v2 it it' rit fun n1 n2 => decide (n1 ≥ n2)
  | AddOp, IntOp it, IntOp it' => arith_ii v1 v2 it it' fun n1 n2 => some (n1 + n2)
  | SubOp, IntOp it, IntOp it' => arith_ii v1 v2 it it' fun n1 n2 => some (n1 - n2)
  | MulOp, IntOp it, IntOp it' => arith_ii v1 v2 it it' fun n1 n2 => some (n1 * n2)
  | DivOp, IntOp it, IntOp it' => arith_ii v1 v2 it it' fun n1 n2 => if decide (n2 ≠ 0) then some (Z.quot n1 n2) else none
  | ModOp, IntOp it, IntOp it' => arith_ii v1 v2 it it' fun n1 n2 =>
      if decide (n2 ≠ 0 ∧ Z.quot n1 n2 ∈ it) then some (Z.rem n1 n2) else none
  | AndOp, IntOp it, IntOp it' => arith_ii v1 v2 it it' fun n1 n2 => some (Z.land n1 n2)
  | OrOp, IntOp it, IntOp it' => arith_ii v1 v2 it it' fun n1 n2 => some (Z.lor n1 n2)
  | XorOp, IntOp it, IntOp it' => arith_ii v1 v2 it it' fun n1 n2 => some (Z.lxor n1 n2)
  | ShlOp, IntOp it, IntOp it' => arith_ii v1 v2 it it' fun n1 n2 =>
      if decide (0 ≤ n1 ∧ 0 ≤ n2 ∧ n2 < bits_per_int it) then some (n1 ≪ n2) else none
  | ShrOp, IntOp it, IntOp it' => arith_ii v1 v2 it it' fun n1 n2 =>
      if decide (0 ≤ n2 ∧ n2 < bits_per_int it) then some (n1 ≫ n2) else none
  | Comma, _, _ => pure v2 -- CommaOp
  | _, _, _ => none

/-- `eval_un_op op ot σ vs vt` as a function of the first four arguments. -/
def eval_un_op? (op : un_op) (ot : op_type) (σ : state) (vs : val) : Option val :=
  match op, ot with
  | CastOp (IntOp itt), IntOp its => do -- CastOpII
    let i ← val_to_Z vs its
    val_of_Z i itt (val_to_byte_prov vs)
  | CastOp PtrOp, PtrOp => do -- CastOpPP
    let _ ← val_to_loc vs
    pure vs
  | CastOp (IntOp it), PtrOp => do
    let l ← val_to_loc vs
    match l.1 with
    | ProvAlloc p => do -- CastOpPI
      guard (block_alive l σ.st_heap)
      val_of_Z l.2 it p
    | ProvFnPtr => do -- CastOpPIFn
      guard (is_Some (σ.st_fntbl !! l.2))
      val_of_Z l.2 it none
    | ProvNull => do -- CastOpPINull
      guard (l = NULL_loc)
      val_of_Z 0 it none
  | CastOp PtrOp, IntOp it => do -- CastOpIP
    let a ← val_to_Z vs it
    let l : loc := (ProvAlloc (val_to_byte_prov vs), a)
    let l' := if decide (valid_ptr l σ.st_heap) then l else
                (if decide (a = 0) then NULL_loc else
                   if decide (is_Some (σ.st_fntbl !! l.2)) then (ProvFnPtr, a) else (ProvAlloc none, a))
    pure (val_of_loc l')
  | CastOp BoolOp, ot => do -- CastOpB
    let b ← cast_to_bool ot vs σ.st_heap
    pure (val_of_bool b)
  | CastOp (IntOp it), BoolOp => do -- CastOpBI
    let b ← val_to_bool vs
    val_of_Z (bool_to_Z b) it none
  | NegOp, IntOp it => do -- NegOpI
    let n ← val_to_Z vs it
    val_of_Z (-n) it none
  | NotIntOp, IntOp it => do -- NotIntOpI
    let n ← val_to_Z vs it
    val_of_Z (if it_signed it then Z.lnot n else Z_lunot (bits_per_int it) n) it none
  | _, _ => none -- in particular `NotBoolOp` has no rule in lang.v

/-! ### Head steps: `expr_step` and `stmt_step`, executed rule by rule on the runtime forms of their redexes -/

def all_vals : List runtime_expr → Option (List val)
  | [] => some []
  | e :: es => do
    let v ← to_val e
    let vs ← all_vals es
    pure (v :: vs)

/-- The lock-state predicate of `DerefS`'s `start_st`: `∃ n, st = if o is Na2Ord then RSt (S n) else RSt n`. -/
def deref_start_st (o : order) (st : lock_state) : Bool :=
  match o, st with
  | Na2Ord, RSt (_ + 1) => true
  | Na2Ord, _ => false
  | _, RSt _ => true
  | _, WSt => false

/-- `DerefS`'s `end_st`. -/
def deref_end_st (o : order) (st : Option lock_state) : lock_state :=
  match o, st with
  | Na1Ord, some (RSt n)     => RSt (n + 1)
  | Na2Ord, some (RSt (n + 1)) => RSt n
  | ScOrd , some st          => st
  |  _    , _                => WSt -- unreachable

/-- `expr_step e σ [] e' σ' []` on the runtime form of `e`, when `e` is a redex (every evaluation position a value);
`ext` is consulted only where `CallS` has no table entry. -/
def expr_head_step (ext : Externals) (es : ExecState) (re : rtexpr) : Option (runtime_expr × ExecState) :=
  let σ := es.σ
  match re with
  | RTSkipE (Expr (RTVal v)) => some (of_val v, es) -- SkipES
  | RTUnOp op ot (Expr (RTVal v)) => do -- UnOpS
    let v' ← eval_un_op? op ot σ v
    pure (of_val v', es)
  | RTBinOp op ot1 ot2 (Expr (RTVal v1)) (Expr (RTVal v2)) => do -- BinOpS
    let v' ← eval_bin_op? op ot1 ot2 σ v1 v2
    pure (of_val v', es)
  | RTDeref o ot mc (Expr (RTVal v)) => do -- DerefS
    let l ← val_to_loc v
    let v' ← heap_at? l (ot_layout ot) (deref_start_st o) σ.st_heap.hs_heap
    let e' : expr :=
      if let Na1Ord := o then Deref Na2Ord ot mc (Val v)
      else Val (if mc then mem_cast v' ot (dom σ.st_fntbl, σ.st_heap) else v')
    pure (coerce_rtexpr e', { es with σ := heap_fmap (heap_upd l v' (deref_end_st o)) σ })
  | RTCAS ot (Expr (RTVal v1)) (Expr (RTVal v2)) (Expr (RTVal v3)) => do -- CasFailS / CasSucS
    let l1 ← val_to_loc v1
    let l2 ← val_to_loc v2
    let ly := ot_layout ot
    guard (has_layout_val v3 ly)
    guard (ly.ly_size ≤ bytes_per_addr)
    let h := σ.st_heap.hs_heap
    let vo ← heap_at? l1 ly (fun st => st matches RSt _) h
    let ve ← heap_at? l2 ly (fun st => st matches RSt _) h
    let z1 ← val_to_Z_ot vo ot
    let z2 ← val_to_Z_ot ve ot
    if z1 ≠ z2 then do
      let _ ← heap_at? l2 ly (fun st => decide (st = RSt 0)) h -- CasFailS: `ve` under `RSt 0`
      pure (of_val (val_of_bool false), { es with σ := heap_fmap (heap_upd l2 vo (fun _ => RSt 0)) σ })
    else do
      let _ ← heap_at? l1 ly (fun st => decide (st = RSt 0)) h -- CasSucS: `vo` under `RSt 0`
      pure (of_val (val_of_bool true), { es with σ := heap_fmap (heap_upd l1 v3 (fun _ => RSt 0)) σ })
  | RTCall (Expr (RTVal vf)) args => do -- CallS, or CallFailS when the allocator refuses a stack block
    let vs ← all_vals args
    let f ← val_to_loc vf
    guard (f.1 = ProvFnPtr) -- f = fn_loc a
    match σ.st_fntbl !! f.2 with
    | none => do -- no table entry: Caesium is stuck here; the externals hook, if it has one, gives the call its meaning
      let h ← ext.lookup f.2
      let (v, es') ← h vs es
      pure (of_val v, es')
    | some fn => do
      guard (vs.length = fn.f_args.length) -- Forall2 has_layout_val vs fn.f_args.*2
      guard ((zip vs fn.f_args).all fun p => decide (has_layout_val p.1 p.2.2))
      -- the local variables, initialised to poison, then the arguments; both stack blocks aligned to their layouts
      let blocks := do
        let (lsv, es1) ← alloc_new_blocks? es StackAlloc fn.f_local_vars.*2
                           (List.map (fun p => replicate p.2.ly_size MPoison) fn.f_local_vars)
        let (lsa, es2) ← alloc_new_blocks? es1 StackAlloc fn.f_args.*2 vs
        pure (lsv, lsa, es2)
      match blocks with
      | none => pure (AllocFailed, es) -- CallFailS
      | some (lsv, lsa, es2) =>
        let fn' := subst_function (zip (fn.f_args.*1 ++ fn.f_local_vars.*1) (List.map val_of_loc (lsa ++ lsv))) fn
        let rf : runtime_function := { rf_fn := fn', rf_locs := zip lsa fn.f_args.*2 ++ zip lsv fn.f_local_vars.*2 }
        pure (to_rtstmt rf (Goto fn'.f_init), es2)
  | RTConcat exprs => do -- ConcatS
    let vs ← all_vals exprs
    pure (of_val (mjoin vs), es)
  | RTCopyAllocId (IntOp it) (Expr (RTVal v1)) (Expr (RTVal v2)) => do -- CopyAllocIdS
    let a ← val_to_Z v1 it
    let l ← val_to_loc v2
    guard (valid_ptr (l.1, a) σ.st_heap)
    pure (of_val (val_of_loc (l.1, a)), es)
  | RTIfE ot (Expr (RTVal v)) e1 e2 => do -- IfES
    let b ← cast_to_bool ot v σ.st_heap
    pure (if b then e1 else e2, es)
  | RTAlloc ly (Expr (RTVal v)) => do -- AllocS, or AllocFailS when the allocator refuses the block
    guard (has_layout_val v ly)
    match alloc_new_block? es HeapAlloc ly v with
    | none => pure (AllocFailed, es) -- AllocFailS
    | some (l, es') => pure (of_val (val_of_loc l), es')
  | _ => none -- no rule (`RTStuckE`, `RTVar`), or not a redex

/-- `stmt_step s rf σ [] e' σ' []` on the runtime form of `s`, when `s` is a redex. -/
def stmt_head_step (es : ExecState) (rf : runtime_function) (rs : rtstmt) : Option (runtime_expr × ExecState) :=
  let σ := es.σ
  match rs with
  | RTAssign o ot (Expr (RTVal v1)) (Expr (RTVal v2)) s => do -- AssignS
    let l ← val_to_loc v1
    guard (has_layout_val v2 (ot_layout ot))
    let v' ← heap_at? l (ot_layout ot) (fun st => decide (st = (if let Na2Ord := o then WSt else RSt 0))) σ.st_heap.hs_heap
    let end_stmt := if let Na1Ord := o then Assign Na2Ord ot (Val v1) (Val v2) s else s
    let end_val := if let Na1Ord := o then v' else v2
    let end_st : Option lock_state → lock_state := fun _ => if let Na1Ord := o then WSt else RSt 0
    pure (to_rtstmt rf end_stmt, { es with σ := heap_fmap (heap_upd l end_val end_st) σ })
  | RTIfS ot _join (Expr (RTVal v)) s1 s2 => do -- IfSS
    let b ← cast_to_bool ot v σ.st_heap
    pure (to_rtstmt rf (if b then s1 else s2), es)
  | RTSwitch it (Expr (RTVal v)) m bs «def» => do -- SwitchS
    let n ← val_to_Z v it
    let ok : Bool := match m !! n with | some i => (bs !! i).isSome | none => true -- ∀ i, m !! n = Some i → is_Some (bs !! i)
    guard (ok = true)
    pure (to_rtstmt rf ((m !! n >>= fun i => bs !! i).getD «def»), es)
  | RTGoto b => do -- GotoS
    let s ← rf.rf_fn.f_code !! b
    pure (to_rtstmt rf s, es)
  | RTReturn (Expr (RTVal v)) => do -- ReturnS
    let hs ← free_blocks? σ.st_heap StackAlloc rf.rf_locs
    pure (of_val v, { es with σ := { st_fntbl := σ.st_fntbl, st_heap := hs } })
  | RTFree ly (Expr (RTVal v)) s => do -- FreeS
    let l ← val_to_loc v
    guard (has_layout_loc l ly)
    let hs' ← free_block? σ.st_heap HeapAlloc l ly
    pure (to_rtstmt rf s, { es with σ := { st_fntbl := σ.st_fntbl, st_heap := hs' } })
  | RTSkipS s => some (to_rtstmt rf s, es) -- SkipSS
  | RTExprS (Expr (RTVal _)) s => some (to_rtstmt rf s, es) -- ExprSS
  | _ => none -- no rule (`RTStuckS`), or not a redex

/-! ### One step of `runtime_step` under the evaluation contexts
`step` descends into the first non-value evaluation position of a node (the context item of `expr_fill_item` /
`stmt_fill_item` in Caesium's order), rebuilds the node around the stepped hole, and applies the head step at a redex. -/

def is_val (e : runtime_expr) : Bool := (to_val e).isSome

mutual
/-- One step of the executable stepper: the successor of a runtime expression and stepper state, or `none` where the
stepper has none. It follows one of the runs Caesium's relation allows (the module comment says which); `ext` gives a
meaning to calls of addresses that have no entry in the function table. `step_sound` (`ExecSound.lean`) relates a
successful step to `runtime_step`. -/
def step (ext : Externals) (es : ExecState) : runtime_expr → Option (runtime_expr × ExecState)
  | Expr re => step_rtexpr ext es re
  | Stmt rf rs => step_rtstmt ext es rf rs
  | AllocFailed => some (AllocFailed, es) -- AllocFailedStep (the runner stops here)
def step_rtexpr (ext : Externals) (es : ExecState) (re : rtexpr) : Option (runtime_expr × ExecState) :=
  match re with
  | RTUnOp op ot e => -- UnOpCtx
    if is_val e then expr_head_step ext es re
    else (step ext es e).map fun p => (Expr (RTUnOp op ot p.1), p.2)
  | RTBinOp op ot1 ot2 e1 e2 => -- BinOpLCtx, then BinOpRCtx
    if !is_val e1 then (step ext es e1).map fun p => (Expr (RTBinOp op ot1 ot2 p.1 e2), p.2)
    else if !is_val e2 then (step ext es e2).map fun p => (Expr (RTBinOp op ot1 ot2 e1 p.1), p.2)
    else expr_head_step ext es re
  | RTCopyAllocId ot1 e1 e2 => -- CopyAllocIdLCtx, then CopyAllocIdRCtx
    if !is_val e1 then (step ext es e1).map fun p => (Expr (RTCopyAllocId ot1 p.1 e2), p.2)
    else if !is_val e2 then (step ext es e2).map fun p => (Expr (RTCopyAllocId ot1 e1 p.1), p.2)
    else expr_head_step ext es re
  | RTDeref o ot mc e => -- DerefCtx
    if is_val e then expr_head_step ext es re
    else (step ext es e).map fun p => (Expr (RTDeref o ot mc p.1), p.2)
  | RTCall f args => -- CallLCtx, then CallRCtx (the first non-value argument)
    if !is_val f then (step ext es f).map fun p => (Expr (RTCall p.1 args), p.2)
    else match step_list ext es args with
      | some p => some (Expr (RTCall f p.1), p.2)
      | none => expr_head_step ext es re
  | RTCAS ot e1 e2 e3 => -- CASLCtx, CASMCtx, CASRCtx
    if !is_val e1 then (step ext es e1).map fun p => (Expr (RTCAS ot p.1 e2 e3), p.2)
    else if !is_val e2 then (step ext es e2).map fun p => (Expr (RTCAS ot e1 p.1 e3), p.2)
    else if !is_val e3 then (step ext es e3).map fun p => (Expr (RTCAS ot e1 e2 p.1), p.2)
    else expr_head_step ext es re
  | RTConcat exprs => -- ConcatCtx
    match step_list ext es exprs with
    | some p => some (Expr (RTConcat p.1), p.2)
    | none => expr_head_step ext es re
  | RTIfE ot e1 e2 e3 => -- IfECtx (the branches are not evaluation positions)
    if is_val e1 then expr_head_step ext es re
    else (step ext es e1).map fun p => (Expr (RTIfE ot p.1 e2 e3), p.2)
  | RTAlloc ly e => -- AllocCtx
    if is_val e then expr_head_step ext es re
    else (step ext es e).map fun p => (Expr (RTAlloc ly p.1), p.2)
  | RTSkipE e => -- SkipECtx
    if is_val e then expr_head_step ext es re
    else (step ext es e).map fun p => (Expr (RTSkipE p.1), p.2)
  | RTVar _ | RTVal _ | RTStuckE => expr_head_step ext es re
/-- steps the first non-value of the list (`CallRCtx`/`ConcatCtx`); `none` if every element is a value -/
def step_list (ext : Externals) (es : ExecState) : List runtime_expr → Option (List runtime_expr × ExecState)
  | [] => none
  | e :: rest =>
    if is_val e then (step_list ext es rest).map fun p => (e :: p.1, p.2)
    else (step ext es e).map fun p => (p.1 :: rest, p.2)
def step_rtstmt (ext : Externals) (es : ExecState) (rf : runtime_function) (rs : rtstmt) : Option (runtime_expr × ExecState) :=
  match rs with
  | RTAssign o ot e1 e2 s => -- AssignRCtx (right to left), then AssignLCtx
    if !is_val e2 then (step ext es e2).map fun p => (Stmt rf (RTAssign o ot e1 p.1 s), p.2)
    else if !is_val e1 then (step ext es e1).map fun p => (Stmt rf (RTAssign o ot p.1 e2 s), p.2)
    else stmt_head_step es rf rs
  | RTReturn e => -- ReturnCtx
    if is_val e then stmt_head_step es rf rs
    else (step ext es e).map fun p => (Stmt rf (RTReturn p.1), p.2)
  | RTFree ly e s => -- FreeCtx
    if is_val e then stmt_head_step es rf rs
    else (step ext es e).map fun p => (Stmt rf (RTFree ly p.1 s), p.2)
  | RTIfS ot join e s1 s2 => -- IfSCtx
    if is_val e then stmt_head_step es rf rs
    else (step ext es e).map fun p => (Stmt rf (RTIfS ot join p.1 s1 s2), p.2)
  | RTSwitch it e m bs «def» => -- SwitchCtx
    if is_val e then stmt_head_step es rf rs
    else (step ext es e).map fun p => (Stmt rf (RTSwitch it p.1 m bs «def»), p.2)
  | RTExprS e s => -- ExprSCtx
    if is_val e then stmt_head_step es rf rs
    else (step ext es e).map fun p => (Stmt rf (RTExprS p.1 s), p.2)
  | RTGoto _ | RTSkipS _ | RTStuckS => stmt_head_step es rf rs
end

/-! ### The runner -/

/-- The redex of `e` (the hole of its evaluation context), followed as `step` follows it. -/
partial def redex : runtime_expr → runtime_expr
  | e@(Expr re) =>
    match re with
    | RTUnOp _ _ e1 | RTDeref _ _ _ e1 | RTAlloc _ e1 | RTSkipE e1 => if is_val e1 then e else redex e1
    | RTBinOp _ _ _ e1 e2 | RTCopyAllocId _ e1 e2 =>
      if !is_val e1 then redex e1 else if !is_val e2 then redex e2 else e
    | RTCAS _ e1 e2 e3 =>
      if !is_val e1 then redex e1 else if !is_val e2 then redex e2 else if !is_val e3 then redex e3 else e
    | RTCall f args =>
      if !is_val f then redex f else match args.find? (fun a => !is_val a) with | some a => redex a | none => e
    | RTConcat exprs => match exprs.find? (fun a => !is_val a) with | some a => redex a | none => e
    | RTIfE _ e1 _ _ => if is_val e1 then e else redex e1
    | _ => e
  | e@(Stmt _ rs) =>
    match rs with
    | RTAssign _ _ e1 e2 _ => if !is_val e2 then redex e2 else if !is_val e1 then redex e1 else e
    | RTReturn e1 | RTFree _ e1 _ | RTIfS _ _ e1 _ _ | RTSwitch _ e1 _ _ _ | RTExprS e1 _ => if is_val e1 then e else redex e1
    | _ => e
  | AllocFailed => AllocFailed


/-- How a `run` ends: at a value, at a term `step` has no successor for, in Caesium's allocation-failure state, or
out of fuel. -/
inductive Outcome
  | value (v : val)
  | stuck (e : runtime_expr)
  | allocFailed
  | outOfFuel (e : runtime_expr)

/-- Runs `e` for at most `fuel` steps under the externals `ext`; returns the outcome, the final stepper state and the
number of steps taken. `stuck e`: `step` has no successor for `e`. `allocFailed`: the run reached Caesium's
allocation-failure state, which is not stuck. No theorem is stated about `run`. -/
def run (ext : Externals) (fuel : Nat) (es : ExecState) (e : runtime_expr) : Outcome × ExecState × Nat :=
  go fuel es e 0
where
  go : Nat → ExecState → runtime_expr → Nat → Outcome × ExecState × Nat
  -- a value reached in exactly `fuel` steps is a value, not fuel exhaustion
  | 0, es, e, n =>
    match to_val e with
    | some v => (Outcome.value v, es, n)
    | none => (Outcome.outOfFuel e, es, n)
  | fuel + 1, es, e, n =>
    match to_val e with
    | some v => (Outcome.value v, es, n)
    | none =>
      -- the allocation-failure state, at the top or under a context, steps only to itself (`AllocFailedStep`)
      match redex e with
      | AllocFailed => (Outcome.allocFailed, es, n)
      | _ =>
        match step ext es e with
        | none => (Outcome.stuck e, es, n)
        | some (e', es') => go fuel es' e' (n + 1)

/-- The initial state: an empty heap, the function table from the list, the allocator's cursor at the smallest
allocatable address. -/
def initial_state (fns : List (addr × function)) : ExecState :=
  { σ := { st_heap := { hs_heap := ∅, hs_allocs := ∅ }, st_fntbl := list_to_map fns },
    al := { next_addr := min_alloc_start, next_aid := 1 } }

/-- `initial_prog main := Call main []` (RefinedC's `typing/adequacy.v`), as a runtime expression. -/
def initial_prog (main : loc) : runtime_expr := to_rtexpr (Call (Val (val_of_loc main)) [])

/-! ### Printing (for `caesium-run`'s reports) -/

instance : Repr byte := ⟨fun b _ => repr b.byte_val⟩
deriving instance Repr for prov
deriving instance Repr for mbyte
deriving instance Repr for lock_state
deriving instance Repr for order

/-- A value, as bytes and under the integer and pointer readings its length admits. -/
def describe_val (v : val) : String :=
  let bytes := repr v
  let ints := [i8, u8, i16, u16, i32, u32, i64, u64].filterMap fun it =>
    (val_to_Z v it).map fun z => s!"{if it.it_signed then "i" else "u"}{bytes_per_int it * 8}={z}"
  let ptr := (val_to_loc v).map fun l => s!"loc={repr l}"
  s!"{bytes} [{String.intercalate " " (ints ++ ptr.toList)}]"

/-- The head of a redex, for reports. -/
def describe_redex (e : runtime_expr) : String :=
  match redex e with
  | Expr re =>
    match re with
    | RTVar x => s!"Var {x}"
    | RTVal v => s!"Val {describe_val v}"
    | RTUnOp _ _ (Expr (RTVal v)) => s!"UnOp on {describe_val v}"
    | RTUnOp _ _ _ => "UnOp"
    | RTBinOp _ _ _ (Expr (RTVal v1)) (Expr (RTVal v2)) => s!"BinOp on {describe_val v1} and {describe_val v2}"
    | RTBinOp _ _ _ _ _ => "BinOp"
    | RTCopyAllocId _ _ _ => "CopyAllocId"
    | RTDeref o _ _ (Expr (RTVal v)) => s!"Deref ({repr o}) at {describe_val v}"
    | RTDeref _ _ _ _ => "Deref"
    | RTCall (Expr (RTVal vf)) args => s!"Call of {describe_val vf} with {args.length} argument(s)"
    | RTCall _ _ => "Call"
    | RTCAS _ _ _ _ => "CAS"
    | RTConcat _ => "Concat"
    | RTAlloc _ _ => "Alloc"
    | RTIfE _ (Expr (RTVal v)) _ _ => s!"IfE on {describe_val v}"
    | RTIfE _ _ _ _ => "IfE"
    | RTSkipE _ => "SkipE"
    | RTStuckE => "StuckE"
  | Stmt _ rs =>
    match rs with
    | RTGoto b => s!"Goto {b}"
    | RTReturn _ => "Return"
    | RTIfS _ _ (Expr (RTVal v)) _ _ => s!"IfS on {describe_val v}"
    | RTIfS _ _ _ _ _ => "IfS"
    | RTSwitch _ _ _ _ _ => "Switch"
    | RTAssign o _ (Expr (RTVal v1)) (Expr (RTVal v2)) _ => s!"Assign ({repr o}) of {describe_val v2} at {describe_val v1}"
    | RTAssign _ _ _ _ _ => "Assign"
    | RTFree _ (Expr (RTVal v)) _ => s!"Free at {describe_val v}"
    | RTFree _ _ _ => "Free"
    | RTSkipS _ => "SkipS"
    | RTStuckS => "StuckS"
    | RTExprS _ _ => "ExprS"
  | AllocFailed => "AllocFailed"

def describe_outcome : Outcome → String
  | .value v => s!"value {describe_val v}"
  | .stuck e => s!"STUCK at {describe_redex e}"
  | .allocFailed => "ALLOC-FAILED"
  | .outOfFuel e => s!"OUT OF FUEL at {describe_redex e}"

end Exec
end RefinedC.Caesium
