import RefinedC.Caesium.ExecSound

/-!
# The stepper at an allocation its allocator refuses

Caesium's relation is not stuck at an allocation: `AllocFailS` and `CallFailS` step to the allocation-failure
state `AllocFailed`, which steps to itself. When the stepper's allocator refuses a block (`alloc_new_block?` answers
`none`), `step` takes that step, and `run` reports `Outcome.allocFailed`, never `Outcome.stuck`.

`alloc_refused_step` is the kernel-checked statement for `Alloc`. The `#guard`s run the stepper on concrete
configurations whose allocation cannot succeed (the cursor stands at the last allocatable address), for a heap
allocation at the top, one under an evaluation context, and a call's stack allocation.
-/

namespace RefinedCTest.Caesium.ExecAllocFailure
open RefinedC.Caesium RefinedC.Caesium.Exec

/-- A value of the right layout whose block the allocator refuses: the stepper takes `AllocFailS`. -/
theorem alloc_refused_step (ext : Externals) (es : ExecState) (ly : layout) (v : val)
    (hv : has_layout_val v ly) (h : alloc_new_block? es HeapAlloc ly v = none) :
    step ext es (Expr (RTAlloc ly (Expr (RTVal v)))) = some (AllocFailed, es) := by
  simp [step, step_rtexpr, is_val, to_val, expr_head_step, hv, h, guard]

/-- That step is one of the relation's: the configuration is not stuck in Caesium. -/
theorem alloc_refused_runtime_step (es : ExecState) (ly : layout) (v : val)
    (hv : has_layout_val v ly) (h : alloc_new_block? es HeapAlloc ly v = none) :
    ∃ (K : List lang_ectx) (e1 e2 : runtime_expr),
      Expr (RTAlloc ly (Expr (RTVal v))) = fill K e1 ∧ AllocFailed = fill K e2 ∧
        runtime_step e1 es.σ [] e2 es.σ [] :=
  step_sound_empty es _ _ es (wf.Expr _ (wf_rtexpr.RTAlloc _ _ (wf.Expr _ (wf_rtexpr.RTVal v))))
    (alloc_refused_step _ es ly v hv h)

/-- A state whose cursor leaves no room for a one-byte block. -/
def full (fns : List (addr × function)) : ExecState :=
  { initial_state fns with al := { next_addr := max_alloc_end, next_aid := 1 } }

def one_byte : layout := Layout 1 0

def is_alloc_failed : Outcome → Bool
  | .allocFailed => true
  | _ => false

-- a heap allocation, at the top
#guard is_alloc_failed (run Externals.empty 8 (full []) (to_rtexpr (Alloc one_byte (Val [MPoison])))).1
-- under an evaluation context
#guard is_alloc_failed (run Externals.empty 8 (full []) (to_rtexpr (SkipE (Alloc one_byte (Val [MPoison]))))).1
-- a call whose local variable has no room on the stack
#guard is_alloc_failed (run Externals.empty 8
  (full [(100, { f_args := [], f_local_vars := [("x", one_byte)], f_code := ∅, f_init := "entry" })])
  (initial_prog (fn_loc 100))).1
-- the same call with room is not an allocation failure: it is stuck at the missing block `entry`
#guard !is_alloc_failed (run Externals.empty 8
  (initial_state [(100, { f_args := [], f_local_vars := [("x", one_byte)], f_code := ∅, f_init := "entry" })])
  (initial_prog (fn_loc 100))).1

end RefinedCTest.Caesium.ExecAllocFailure
