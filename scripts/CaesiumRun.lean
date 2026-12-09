/-
caesium-run — the executable stepper for the port: runs Caesium programs by `RefinedC.Caesium.Exec`'s
step function beside the relational `expr_step`/`stmt_step`/`runtime_step`.
STATUS: the stepper exists (`RefinedC/Caesium/Exec.lean`); the programs it must run — the 57 `C_SRC` files under harness mains, from
the C frontend's translation — do not exist yet. Until they do, this executable
has one mode, `--selftest`, which runs hand-written Caesium programs (below) and checks their results; without it, it
fails closed and loudly: it never reports a run it did not perform.
-/
import RefinedC.Caesium
import RefinedC.Caesium.Exec

open RefinedC.Caesium
open RefinedC.Caesium.Exec

/-! The self-test programs, written in `notation.v`'s notations.
`fact(n) { r = 1; while (n > 0) { r = r * n; n = n - 1; } return r; }` as the frontend would lower it (a block per label). -/
def fact_fn : function := {
  f_args := [("n", it_layout i32)],
  f_local_vars := [("r", it_layout i32)],
  f_init := "#0",
  f_code := list_to_map [
    ("#0", "r" <-{IntOp i32} i2v 1 i32 ; Goto "#1"),
    ("#1", if{IntOp i32, none}: ((use{IntOp i32} "n") >{IntOp i32, IntOp i32, i32} (i2v 0 i32)) then Goto "#2" else Goto "#3"),
    ("#2", "r" <-{IntOp i32} ((use{IntOp i32} "r") ×{IntOp i32, IntOp i32} (use{IntOp i32} "n")) ;
           "n" <-{IntOp i32} ((use{IntOp i32} "n") -{IntOp i32, IntOp i32} (i2v 1 i32)) ;
           Goto "#1"),
    ("#3", Return (use{IntOp i32} "r"))
  ]
}

/-- `main() { return fact(5); }` with `fact` at function address 1. -/
def main_fact_fn : function := {
  f_args := [], f_local_vars := [], f_init := "#0",
  f_code := list_to_map [("#0", Return (Call (Val (val_of_loc (fn_loc 1))) [i2v 5 i32]))]
}

/-- `heap() { int *p = alloc(int); *p = 7; int r = *p; free(p); return r; }` -/
def heap_fn : function := {
  f_args := [],
  f_local_vars := [("p", void*), ("r", it_layout i32)],
  f_init := "#0",
  f_code := list_to_map [
    ("#0", "p" <-{PtrOp} Alloc (it_layout i32) (i2v 0 i32) ;
           (!{PtrOp} "p") <-{IntOp i32} i2v 7 i32 ;
           "r" <-{IntOp i32} use{IntOp i32} (!{PtrOp} "p") ;
           Free (it_layout i32) (use{PtrOp} "p") (Return (use{IntOp i32} "r")))
  ]
}

/-- `main() { return heap(); }` with `heap` at function address 2. -/
def main_heap_fn : function := {
  f_args := [], f_local_vars := [], f_init := "#0",
  f_code := list_to_map [("#0", Return (Call (Val (val_of_loc (fn_loc 2))) []))]
}

/-- Runs `main` (at `main_addr` in `fns`) and checks the returned `i32`. -/
def selftest (name : String) (fns : List (addr × function)) (main_addr : addr) (expected : Int) : IO Bool := do
  let (o, _, n) := run Externals.empty 100000 (initial_state fns) (initial_prog (fn_loc main_addr))
  let ok := match o with
    | .value v => val_to_Z v i32 = some expected
    | _ => false
  IO.println s!"selftest {name}: {describe_outcome o} after {n} step(s); expected i32={expected}: {if ok then "ok" else "FAIL"}"
  return ok

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--selftest"] =>
    let r1 ← selftest "fact(5)" [(1, fact_fn), (10, main_fact_fn)] 10 120
    let r2 ← selftest "heap" [(2, heap_fn), (11, main_heap_fn)] 11 7
    if r1 && r2 then return 0 else do IO.eprintln "caesium-run: self-test FAILED"; return 1
  | _ =>
    IO.eprintln "caesium-run: this executable takes no program input; `--selftest` runs the built-in programs. No program was run."
    return 1
