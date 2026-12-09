/-
RefinedC/Caesium/ExecSound.lean — THE STEPPER'S SOUNDNESS (ours, beside `Exec.lean`): a
successful step of `RefinedC.Caesium.Exec.step` is a step of the port's relations. Stated in the shape the definitions admit:
the stepper steps under evaluation contexts, so its step is Iris's `prim_step` — a `runtime_step` (the head-step
relation, `lang.v`) of the redex under a context `K` of `lang_fill_item`s (Iris's `fill`, `ectx_language.v`) — except
for the one step that is not Caesium's: a call to an address with no table entry given its meaning by the externals
hook (`hook_step` below; `Externals.empty` has none, and then every step is a `runtime_step` under a context,
`step_sound_empty`). The stepper is total on `runtime_expr`, where the relations are stated on the images of source
terms (`to_rtexpr`/`to_rtstmt`): the one place that matters is `IfES`, whose branches the stepper returns as they are
while the rule requires them to be source expressions, so the theorem assumes `wf` (every `RTIfE`'s branches are
images of source expressions), which `to_rtexpr` establishes (`wf_to_rtexpr`, hence `initial_prog`) and the stepper
preserves (`step_wf`). Where the relation is nondeterministic (the allocation addresses and identifiers of `AllocS`
and `CallS`, and whether an allocation fails: `AllocFailS`, `CallFailS`), the theorem says the stepper's choice is one
of the relation's. The scope (one step, no completeness, nothing about `run`, one thread) is stated in `Exec.lean`'s
header. Proofs only; no definition of the port
is changed.
-/
import RefinedC.Caesium.Exec
import RefinedC.Caesium.LeanSupport.Forall2
set_option autoImplicit false

namespace RefinedC.Caesium
namespace Exec

/-! ### Iris's `fill` (`ectx_language.v`: `fill K e = foldl (flip fill_item) e K`), over `lang_fill_item` -/

def fill (K : List lang_ectx) (e : runtime_expr) : runtime_expr :=
  K.foldl (fun e Ki => lang_fill_item Ki e) e

theorem fill_append (K L : List lang_ectx) (e : runtime_expr) : fill (K ++ L) e = fill L (fill K e) :=
  List.foldl_append ..

theorem fill_concat (K : List lang_ectx) (Ki : lang_ectx) (e : runtime_expr) :
    fill (K ++ [Ki]) e = lang_fill_item Ki (fill K e) := by
  rw [fill_append]; rfl

/-! ### `Option` tooling for the stepper's `do` blocks -/

theorem bind_some_iff {α β : Type} {x : Option α} {f : α → Option β} {b : β} :
    (x >>= f) = some b ↔ ∃ a, x = some a ∧ f a = some b :=
  Option.bind_eq_some_iff

theorem guard_some_iff {p : Prop} [Decidable p] {u : Unit} : (guard p : Option Unit) = some u ↔ p := by
  unfold guard
  split
  · simp_all
  · simp_all [failure]

/-- The stepper's reading of a location's allocation identifier (`heap_at?`, `free_block?`). -/
theorem prov_aid_of_match (p : prov) (aid : alloc_id) :
    (match p with | ProvAlloc (some aid) => some aid | _ => none) = some aid → p = ProvAlloc (some aid) := by
  cases p with
  | ProvAlloc o => cases o <;> simp
  | _ => simp

/-- The simp set that turns a `do` block's success into the conjunction of its steps' successes. -/
scoped syntax "do_simp" (" at " ident)? : tactic
macro_rules
  | `(tactic| do_simp) => `(tactic| simp only [bind_some_iff, guard_some_iff, exists_const, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq])
  | `(tactic| do_simp at $h:ident) => `(tactic| simp only [bind_some_iff, guard_some_iff, exists_const,
      Option.pure_def, Option.some.injEq, Prod.mk.injEq] at $h:ident)

/-! ### The heap operations: each `?`-function executes the relation it names -/

theorem heap_read_cells_length (h : heap) (a : addr) (n : Nat) (cells : List heap_cell) :
    heap_read_cells h a n = some cells → cells.length = n := by
  induction n generalizing a cells with
  | zero => intro hr; simp only [heap_read_cells, Option.some.injEq] at hr; rw [← hr]; rfl
  | succ n ih =>
    intro hr
    rw [heap_read_cells] at hr
    do_simp at hr
    obtain ⟨c, _, cs, hcs, rfl⟩ := hr
    simp [ih _ _ hcs]

theorem heap_read_cells_lookup (h : heap) (a : addr) (n : Nat) (cells : List heap_cell)
    (Paid : alloc_id → Prop) (Plk : lock_state → Prop) :
    heap_read_cells h a n = some cells →
    (∀ c ∈ cells, Paid c.hc_alloc_id ∧ Plk c.hc_lock_state) →
    heap_lookup a (cells.map hc_value) Paid Plk h := by
  induction n generalizing a cells with
  | zero => intro hr _; simp only [heap_read_cells, Option.some.injEq] at hr; rw [← hr]; trivial
  | succ n ih =>
    intro hr hall
    rw [heap_read_cells] at hr
    do_simp at hr
    obtain ⟨c, hc, cs, hcs, rfl⟩ := hr
    obtain ⟨hc1, hc2⟩ := hall c (List.mem_cons_self ..)
    exact ⟨⟨c.hc_alloc_id, c.hc_lock_state, hc, hc1, hc2⟩,
      ih _ _ hcs (fun c' hc' => hall c' (List.mem_cons_of_mem _ hc'))⟩

/-- `heap_at?` executes `heap_at` (heap.v), for a lock-state predicate deciding the relation's. -/
theorem heap_at?_sound (l : loc) (ly : layout) (P : lock_state → Bool) (P' : lock_state → Prop) (h : heap) (v : val)
    (hP : ∀ st, P st = true → P' st) :
    heap_at? l ly P h = some v → heap_at l ly v P' h := by
  intro hat
  unfold heap_at? at hat
  do_simp at hat
  obtain ⟨aid, hp, hly, cells, hcells, hall, rfl⟩ := hat
  replace hp := prov_aid_of_match _ _ hp
  rw [List.all_eq_true] at hall
  refine ⟨⟨aid, hp⟩, hly, ?_, ?_⟩
  · show (cells.map hc_value).length = ly.ly_size
    rw [List.length_map]; exact heap_read_cells_length _ _ _ _ hcells
  · unfold heap_lookup_loc
    apply heap_read_cells_lookup _ _ _ _ _ _ hcells
    intro c hc
    have := hall c hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨by rw [this.1]; exact hp, hP _ this.2⟩

/-- The value `heap_at?` reads does not depend on the lock-state predicate. -/
theorem heap_at?_val (l : loc) (ly : layout) (P Q : lock_state → Bool) (h : heap) (v w : val) :
    heap_at? l ly P h = some v → heap_at? l ly Q h = some w → v = w := by
  intro h1 h2
  unfold heap_at? at h1 h2
  do_simp at h1
  do_simp at h2
  obtain ⟨aid, hp, hly, cells, hcells, _, rfl⟩ := h1
  obtain ⟨aid', hp', hly', cells', hcells', _, rfl⟩ := h2
  rw [hcells] at hcells'
  cases hcells'
  rfl

theorem heap_range_free_b_sound (h : heap) (a : addr) (n : Nat) :
    heap_range_free_b h a n = true → heap_range_free h a n := by
  intro hb a' ⟨h1, h2⟩
  unfold heap_range_free_b at hb
  rw [List.all_eq_true] at hb
  obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a' - a by omega_loc)
  have hin : i < n := by omega_loc
  have := hb i (List.mem_range.mpr hin)
  rw [Option.isNone_iff_eq_none] at this
  have heq : a + (i : Int) = a' := by omega_loc
  rwa [heq] at this

theorem align_up_dvd (a : Int) (n : Nat) (hn : 0 < n) : (n : Int) ∣ align_up a n := by
  unfold align_up
  rw [ite_eq_right (by omega)]
  split
  · exact Int.dvd_of_emod_eq_zero ‹_›
  · refine ⟨a / n + 1, ?_⟩
    have hd := Int.emod_def a n
    rw [Int.mul_add, Int.mul_one]
    omega

/-- `alloc_new_block?` executes `alloc_new_block` (heap.v `AllocNewBlock`) at a location laid out for `ly` (the
cursor aligned up to `ly_align ly`), the function table untouched. -/
theorem alloc_new_block?_sound (es : ExecState) (kind : alloc_kind) (ly : layout) (v : val) (l : loc) (es' : ExecState) :
    alloc_new_block? es kind ly v = some (l, es') →
    alloc_new_block es.σ.st_heap kind l v es'.σ.st_heap ∧ has_layout_loc l ly ∧ es'.σ.st_fntbl = es.σ.st_fntbl := by
  intro h
  unfold alloc_new_block? at h
  do_simp at h
  obtain ⟨hnone, hrange, hfree, rfl, rfl⟩ := h
  refine ⟨AllocNewBlock _ _ _ _ _ rfl hnone hrange (heap_range_free_b_sound _ _ _ hfree), ?_, rfl⟩
  unfold has_layout_loc aligned_to
  cases caesium_config.enforce_alignment
  · trivial
  · exact align_up_dvd _ _ (Nat.two_pow_pos _)

theorem alloc_new_blocks?_sound (es : ExecState) (kind : alloc_kind) (lys : List layout) (vs : List val)
    (ls : List loc) (es' : ExecState) :
    alloc_new_blocks? es kind lys vs = some (ls, es') →
    alloc_new_blocks es.σ.st_heap kind ls vs es'.σ.st_heap ∧ Forall2 has_layout_loc ls lys ∧
      es'.σ.st_fntbl = es.σ.st_fntbl := by
  induction lys generalizing es vs ls with
  | nil =>
    intro h
    cases vs with
    | nil =>
      simp only [alloc_new_blocks?, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨AllocNewBlock_nil _ _, List.Forall₂.nil, rfl⟩
    | cons v vs => simp [alloc_new_blocks?] at h
  | cons ly lys ih =>
    intro h
    cases vs with
    | nil => simp [alloc_new_blocks?] at h
    | cons v vs =>
      rw [alloc_new_blocks?] at h
      do_simp at h
      obtain ⟨⟨l, es1⟩, h1, h⟩ := h
      do_simp at h
      obtain ⟨⟨ls', es2⟩, h2, h⟩ := h
      do_simp at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hb1, hl1, hf1⟩ := alloc_new_block?_sound _ _ _ _ _ _ h1
      obtain ⟨hb2, hl2, hf2⟩ := ih _ _ _ h2
      exact ⟨AllocNewBlock_cons _ _ _ _ _ _ _ _ hb1 hb2, List.Forall₂.cons hl1 hl2, hf2.trans hf1⟩

/-- `free_block?` executes `free_block` (heap.v `FreeBlock`). -/
theorem free_block?_sound (σ : heap_state) (kind : alloc_kind) (l : loc) (ly : layout) (σ' : heap_state) :
    free_block? σ kind l ly = some σ' → free_block σ kind l ly σ' := by
  intro h
  unfold free_block? at h
  do_simp at h
  obtain ⟨aid, hp, halloc, cells, hcells, hall, rfl⟩ := h
  replace hp := prov_aid_of_match _ _ hp
  rw [List.all_eq_true] at hall
  have hlen : (cells.map hc_value).length = ly.ly_size := by
    rw [List.length_map]; exact heap_read_cells_length _ _ _ _ hcells
  refine FreeBlock _ _ _ _ _ (cells.map hc_value) hp halloc hlen ?_
  unfold heap_lookup_loc
  apply heap_read_cells_lookup _ _ _ _ _ _ hcells
  intro c hc
  have := hall c hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨by rw [this.1]; exact hp, this.2⟩

theorem free_blocks?_sound (σ : heap_state) (kind : alloc_kind) (ls : List (loc × layout)) (σ' : heap_state) :
    free_blocks? σ kind ls = some σ' → free_blocks σ kind ls σ' := by
  induction ls generalizing σ with
  | nil =>
    intro h
    simp only [free_blocks?, Option.some.injEq] at h
    rw [← h]; exact FreeBlocks_nil _ _
  | cons p ls ih =>
    obtain ⟨l, ly⟩ := p
    intro h
    rw [free_blocks?] at h
    do_simp at h
    obtain ⟨σ1, h1, h2⟩ := h
    exact FreeBlocks_cons _ _ _ _ _ _ _ (free_block?_sound _ _ _ _ _ h1) (ih _ h2)

/-! ### `eval_bin_op?` and `eval_un_op?` execute `eval_bin_op` and `eval_un_op`, rule by rule -/

theorem prov_p_of_match (q : prov) (p : Option alloc_id) :
    (match q with | ProvAlloc p => some p | _ => none) = some p → q = ProvAlloc p := by
  cases q <;> simp

theorem rel_pp_sound (σ : state) (v1 v2 : val) (rit : int_type) (cmp : addr → addr → Bool) (v' : val) :
    rel_pp σ v1 v2 rit cmp = some v' →
    ∃ l1 l2 p, val_to_loc v1 = some l1 ∧ val_to_loc v2 = some l2 ∧ l1 = (ProvAlloc p, l1.2) ∧ l2 = (ProvAlloc p, l2.2) ∧
      valid_ptr l1 σ.st_heap ∧ valid_ptr l2 σ.st_heap ∧ val_of_Z (bool_to_Z (cmp l1.2 l2.2)) rit none = some v' := by
  intro h
  unfold rel_pp at h
  do_simp at h
  obtain ⟨l1, h1, l2, h2, p, hp, hp2, h5, h6, h7⟩ := h
  exact ⟨l1, l2, p, h1, h2, Prod.ext (prov_p_of_match _ _ hp) rfl, Prod.ext hp2 rfl, h5, h6, h7⟩

theorem rel_ii_sound (v1 v2 : val) (it it' rit : int_type) (cmp : Int → Int → Bool) (v' : val) :
    rel_ii v1 v2 it it' rit cmp = some v' →
    it = it' ∧ ∃ n1 n2, val_to_Z v1 it = some n1 ∧ val_to_Z v2 it = some n2 ∧
      val_of_Z (bool_to_Z (cmp n1 n2)) rit none = some v' := by
  intro h
  unfold rel_ii at h
  do_simp at h
  obtain ⟨rfl, n1, h1, n2, h2, h3⟩ := h
  exact ⟨rfl, n1, n2, h1, h2, h3⟩

theorem arith_ii_sound (v1 v2 : val) (it it' : int_type) (f : Int → Int → Option Int) (v' : val) :
    arith_ii v1 v2 it it' f = some v' →
    it = it' ∧ ∃ n1 n2 n, val_to_Z v1 it = some n1 ∧ val_to_Z v2 it = some n2 ∧ f n1 n2 = some n ∧
      val_of_Z (if it_signed it then n else Z.modulo n (int_modulus it)) it none = some v' := by
  intro h
  unfold arith_ii at h
  do_simp at h
  obtain ⟨rfl, n1, h1, n2, h2, n, hf, h3⟩ := h
  exact ⟨rfl, n1, n2, n, h1, h2, hf, h3⟩

theorem eval_un_op?_sound (op : un_op) (ot : op_type) (σ : state) (v v' : val) :
    eval_un_op? op ot σ v = some v' → eval_un_op op ot σ v v' := by
  intro h
  unfold eval_un_op? at h
  split at h
  · -- CastOpII
    do_simp at h
    obtain ⟨i, h1, h2⟩ := h
    exact CastOpII _ _ _ _ _ _ h1 h2
  · -- CastOpPP
    do_simp at h
    obtain ⟨l, h1, rfl⟩ := h
    exact CastOpPP _ _ _ h1
  · -- CastOpPI, CastOpPIFn, CastOpPINull
    do_simp at h
    obtain ⟨l, h1, h⟩ := h
    split at h
    · next p hp => do_simp at h; exact CastOpPI _ _ _ _ _ _ h1 hp h.2 h.1
    · next hp => do_simp at h; exact CastOpPIFn _ _ _ _ _ h1 hp h.2 h.1
    · next hp => do_simp at h; exact CastOpPINull _ _ _ _ _ h1 h.1 h.2
  · -- CastOpIP
    do_simp at h
    obtain ⟨a, h1, h2⟩ := h
    exact CastOpIP _ _ _ _ _ _ _ h1 rfl rfl h2
  · -- CastOpB
    do_simp at h
    obtain ⟨b, h1, rfl⟩ := h
    exact CastOpB _ _ _ _ _ h1 rfl
  · -- CastOpBI
    do_simp at h
    obtain ⟨b, h1, h2⟩ := h
    exact CastOpBI _ _ _ _ _ h1 h2
  · -- NegOpI
    do_simp at h
    obtain ⟨n, h1, h2⟩ := h
    exact NegOpI _ _ _ _ _ h1 h2
  · -- NotIntOpI
    do_simp at h
    obtain ⟨n, h1, h2⟩ := h
    exact NotIntOpI _ _ _ _ _ h1 h2
  · exact absurd h (by simp)

theorem eval_bin_op?_sound (op : bin_op) (ot1 ot2 : op_type) (σ : state) (v1 v2 v' : val) :
    eval_bin_op? op ot1 ot2 σ v1 v2 = some v' → eval_bin_op op ot1 ot2 σ v1 v2 v' := by
  intro h
  unfold eval_bin_op? at h
  split at h
  · -- PtrOffsetOpIP
    do_simp at h
    obtain ⟨o, h1, l, h2, h3, rfl⟩ := h
    exact PtrOffsetOpIP _ _ _ _ _ _ _ h1 h2 h3
  · -- PtrNegOffsetOpIP
    do_simp at h
    obtain ⟨o, h1, l, h2, h3, rfl⟩ := h
    exact PtrNegOffsetOpIP _ _ _ _ _ _ _ h1 h2 h3
  · -- PtrDiffOpPP
    do_simp at h
    obtain ⟨l1, h1, l2, h2, h3, h4, h5, h6, h7⟩ := h
    exact PtrDiffOpPP _ _ _ _ _ _ _ h1 h2 h3 (by omega) h5 h6 h7
  · -- CmpOpPP, EqOp
    do_simp at h
    obtain ⟨l1, h1, l2, h2, e, h3, h4⟩ := h
    exact CmpOpPP _ _ _ _ _ _ (EqOp _) e e _ h1 h2 h3 rfl h4
  · -- CmpOpPP, NeOp
    do_simp at h
    obtain ⟨l1, h1, l2, h2, e, h3, h4⟩ := h
    exact CmpOpPP _ _ _ _ _ _ (NeOp _) e (!e) _ h1 h2 h3 rfl h4
  · -- RelOpPP, LtOp
    obtain ⟨l1, l2, p, h1, h2, h3, h4, h5, h6, h7⟩ := rel_pp_sound _ _ _ _ _ _ h
    exact RelOpPP _ _ _ _ _ _ _ _ _ _ (LtOp _) _ h1 h2 h3 h4 h5 h6 rfl h7
  · -- RelOpPP, GtOp
    obtain ⟨l1, l2, p, h1, h2, h3, h4, h5, h6, h7⟩ := rel_pp_sound _ _ _ _ _ _ h
    exact RelOpPP _ _ _ _ _ _ _ _ _ _ (GtOp _) _ h1 h2 h3 h4 h5 h6 rfl h7
  · -- RelOpPP, LeOp
    obtain ⟨l1, l2, p, h1, h2, h3, h4, h5, h6, h7⟩ := rel_pp_sound _ _ _ _ _ _ h
    exact RelOpPP _ _ _ _ _ _ _ _ _ _ (LeOp _) _ h1 h2 h3 h4 h5 h6 rfl h7
  · -- RelOpPP, GeOp
    obtain ⟨l1, l2, p, h1, h2, h3, h4, h5, h6, h7⟩ := rel_pp_sound _ _ _ _ _ _ h
    exact RelOpPP _ _ _ _ _ _ _ _ _ _ (GeOp _) _ h1 h2 h3 h4 h5 h6 rfl h7
  · -- RelOpII, EqOp
    obtain ⟨rfl, n1, n2, h1, h2, h3⟩ := rel_ii_sound _ _ _ _ _ _ _ h
    exact RelOpII (EqOp _) _ _ _ _ _ _ _ _ _ rfl h1 h2 h3
  · -- RelOpII, NeOp
    obtain ⟨rfl, n1, n2, h1, h2, h3⟩ := rel_ii_sound _ _ _ _ _ _ _ h
    exact RelOpII (NeOp _) _ _ _ _ _ _ _ _ _ rfl h1 h2 h3
  · -- RelOpII, LtOp
    obtain ⟨rfl, n1, n2, h1, h2, h3⟩ := rel_ii_sound _ _ _ _ _ _ _ h
    exact RelOpII (LtOp _) _ _ _ _ _ _ _ _ _ rfl h1 h2 h3
  · -- RelOpII, GtOp
    obtain ⟨rfl, n1, n2, h1, h2, h3⟩ := rel_ii_sound _ _ _ _ _ _ _ h
    exact RelOpII (GtOp _) _ _ _ _ _ _ _ _ _ rfl h1 h2 h3
  · -- RelOpII, LeOp
    obtain ⟨rfl, n1, n2, h1, h2, h3⟩ := rel_ii_sound _ _ _ _ _ _ _ h
    exact RelOpII (LeOp _) _ _ _ _ _ _ _ _ _ rfl h1 h2 h3
  · -- RelOpII, GeOp
    obtain ⟨rfl, n1, n2, h1, h2, h3⟩ := rel_ii_sound _ _ _ _ _ _ _ h
    exact RelOpII (GeOp _) _ _ _ _ _ _ _ _ _ rfl h1 h2 h3
  · -- ArithOpII, AddOp
    obtain ⟨rfl, n1, n2, n, h1, h2, hf, h3⟩ := arith_ii_sound _ _ _ _ _ _ h
    exact ArithOpII AddOp _ _ _ _ _ _ _ _ hf h1 h2 h3
  · -- SubOp
    obtain ⟨rfl, n1, n2, n, h1, h2, hf, h3⟩ := arith_ii_sound _ _ _ _ _ _ h
    exact ArithOpII SubOp _ _ _ _ _ _ _ _ hf h1 h2 h3
  · -- MulOp
    obtain ⟨rfl, n1, n2, n, h1, h2, hf, h3⟩ := arith_ii_sound _ _ _ _ _ _ h
    exact ArithOpII MulOp _ _ _ _ _ _ _ _ hf h1 h2 h3
  · -- DivOp
    obtain ⟨rfl, n1, n2, n, h1, h2, hf, h3⟩ := arith_ii_sound _ _ _ _ _ _ h
    exact ArithOpII DivOp _ _ _ _ _ _ _ _ hf h1 h2 h3
  · -- ModOp
    obtain ⟨rfl, n1, n2, n, h1, h2, hf, h3⟩ := arith_ii_sound _ _ _ _ _ _ h
    exact ArithOpII ModOp _ _ _ _ _ _ _ _ hf h1 h2 h3
  · -- AndOp
    obtain ⟨rfl, n1, n2, n, h1, h2, hf, h3⟩ := arith_ii_sound _ _ _ _ _ _ h
    exact ArithOpII AndOp _ _ _ _ _ _ _ _ hf h1 h2 h3
  · -- OrOp
    obtain ⟨rfl, n1, n2, n, h1, h2, hf, h3⟩ := arith_ii_sound _ _ _ _ _ _ h
    exact ArithOpII OrOp _ _ _ _ _ _ _ _ hf h1 h2 h3
  · -- XorOp
    obtain ⟨rfl, n1, n2, n, h1, h2, hf, h3⟩ := arith_ii_sound _ _ _ _ _ _ h
    exact ArithOpII XorOp _ _ _ _ _ _ _ _ hf h1 h2 h3
  · -- ShlOp
    obtain ⟨rfl, n1, n2, n, h1, h2, hf, h3⟩ := arith_ii_sound _ _ _ _ _ _ h
    exact ArithOpII ShlOp _ _ _ _ _ _ _ _ hf h1 h2 h3
  · -- ShrOp
    obtain ⟨rfl, n1, n2, n, h1, h2, hf, h3⟩ := arith_ii_sound _ _ _ _ _ _ h
    exact ArithOpII ShrOp _ _ _ _ _ _ _ _ hf h1 h2 h3
  · -- CommaOp
    do_simp at h
    rw [← h]
    exact CommaOp _ _ _ _ _
  · exact absurd h (by simp)

/-! ### Values, the stepper's syntactic helpers, and the two `DerefS` lock-state functions -/

theorem all_vals_sound (es : List runtime_expr) (vs : List val) :
    all_vals es = some vs → es = List.map Expr (List.map RTVal vs) := by
  induction es generalizing vs with
  | nil => intro h; simp only [all_vals, Option.some.injEq] at h; rw [← h]; rfl
  | cons e es ih =>
    intro h
    rw [all_vals] at h
    do_simp at h
    obtain ⟨v, hv, vs', hvs, rfl⟩ := h
    rw [← of_to_val _ _ hv, ih _ hvs]; rfl

theorem is_val_true (e : runtime_expr) : is_val e = true → ∃ v, e = Expr (RTVal v) := by
  unfold is_val
  intro h
  rw [Option.isSome_iff_exists] at h
  obtain ⟨v, hv⟩ := h
  exact ⟨v, (of_to_val _ _ hv).symm⟩

theorem is_val_false (e : runtime_expr) : is_val e = false → to_val e = none := by
  unfold is_val
  intro h
  cases hv : to_val e with
  | none => rfl
  | some v => rw [hv] at h; simp at h

theorem map_to_rtexpr_Val (vs : List val) :
    List.map to_rtexpr (List.map Val vs) = List.map Expr (List.map RTVal vs) := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [List.map_cons, ih]; rw [to_rtexpr]

theorem coerce_rtexpr_Val (v : val) : coerce_rtexpr (Val v) = Expr (RTVal v) := by
  show to_rtexpr (Val v) = _
  rw [to_rtexpr]

theorem deref_start_st_sound (o : order) (st : lock_state) :
    deref_start_st o st = true → ∃ n, st = if let Na2Ord := o then RSt (n + 1) else RSt n := by
  intro h
  cases o with
  | Na2Ord =>
    cases st with
    | WSt => simp [deref_start_st] at h
    | RSt n =>
      cases n with
      | zero => simp [deref_start_st] at h
      | succ n => exact ⟨n, rfl⟩
  | ScOrd =>
    cases st with
    | WSt => simp [deref_start_st] at h
    | RSt n => exact ⟨n, rfl⟩
  | Na1Ord =>
    cases st with
    | WSt => simp [deref_start_st] at h
    | RSt n => exact ⟨n, rfl⟩

theorem forall₂_of_zip_all {A B C : Type} (R : A → C → Prop) [DecidableRel R] (g : B → C) :
    ∀ (l1 : List A) (l2 : List B), l1.length = l2.length →
    (List.zip l1 l2).all (fun p => decide (R p.1 (g p.2))) = true → List.Forall₂ R l1 (List.map g l2)
  | [], [], _, _ => List.Forall₂.nil
  | a :: l1, b :: l2, hlen, hall => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    exact List.Forall₂.cons hall.1 (forall₂_of_zip_all R g l1 l2 (by simpa using hlen) hall.2)
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen

theorem switch_ok_sound (m : gmap Int Nat) (n : Int) (bs : List stmt) :
    (match m !! n with | some i => (bs !! i).isSome | none => true) = true →
    ∀ i : Nat, m !! n = some i → is_Some (bs !! i) := by
  intro hok i hi
  rw [hi] at hok
  exact Option.isSome_iff_exists.mp hok

/-! ### `to_rtexpr` and `to_rtstmt` on each constructor (`to_rtexpr` is compiled by well-founded recursion, P-6: its
equations, not `rfl`, unfold it) -/

theorem to_rtexpr_Var (x : var_name) : to_rtexpr (Var x) = Expr (RTVar x) := by rw [to_rtexpr]
theorem to_rtexpr_Val (v : val) : to_rtexpr (Val v) = Expr (RTVal v) := by rw [to_rtexpr]
theorem to_rtexpr_UnOp (op : un_op) (ot : op_type) (e : expr) :
    to_rtexpr (UnOp op ot e) = Expr (RTUnOp op ot (to_rtexpr e)) := by rw [to_rtexpr]
theorem to_rtexpr_BinOp (op : bin_op) (ot1 ot2 : op_type) (e1 e2 : expr) :
    to_rtexpr (BinOp op ot1 ot2 e1 e2) = Expr (RTBinOp op ot1 ot2 (to_rtexpr e1) (to_rtexpr e2)) := by rw [to_rtexpr]
theorem to_rtexpr_CopyAllocId (ot1 : op_type) (e1 e2 : expr) :
    to_rtexpr (CopyAllocId ot1 e1 e2) = Expr (RTCopyAllocId ot1 (to_rtexpr e1) (to_rtexpr e2)) := by rw [to_rtexpr]
theorem to_rtexpr_Deref (o : order) (ot : op_type) (mc : Bool) (e : expr) :
    to_rtexpr (Deref o ot mc e) = Expr (RTDeref o ot mc (to_rtexpr e)) := by rw [to_rtexpr]
theorem to_rtexpr_Call (f : expr) (args : List expr) :
    to_rtexpr (Call f args) = Expr (RTCall (to_rtexpr f) (List.map to_rtexpr args)) := by rw [to_rtexpr]
theorem to_rtexpr_CAS (ot : op_type) (e1 e2 e3 : expr) :
    to_rtexpr (CAS ot e1 e2 e3) = Expr (RTCAS ot (to_rtexpr e1) (to_rtexpr e2) (to_rtexpr e3)) := by rw [to_rtexpr]
theorem to_rtexpr_Concat (es : List expr) : to_rtexpr (Concat es) = Expr (RTConcat (List.map to_rtexpr es)) := by
  rw [to_rtexpr]
theorem to_rtexpr_IfE (ot : op_type) (e1 e2 e3 : expr) :
    to_rtexpr (IfE ot e1 e2 e3) = Expr (RTIfE ot (to_rtexpr e1) (to_rtexpr e2) (to_rtexpr e3)) := by rw [to_rtexpr]
theorem to_rtexpr_Alloc (ly : layout) (e : expr) : to_rtexpr (Alloc ly e) = Expr (RTAlloc ly (to_rtexpr e)) := by
  rw [to_rtexpr]
theorem to_rtexpr_SkipE (e : expr) : to_rtexpr (SkipE e) = Expr (RTSkipE (to_rtexpr e)) := by rw [to_rtexpr]
theorem to_rtexpr_StuckE : to_rtexpr StuckE = Expr RTStuckE := by rw [to_rtexpr]

theorem to_rtstmt_Goto (rf : runtime_function) (b : label) : to_rtstmt rf (Goto b) = Stmt rf (RTGoto b) := rfl
theorem to_rtstmt_Return (rf : runtime_function) (e : expr) :
    to_rtstmt rf (Return e) = Stmt rf (RTReturn (to_rtexpr e)) := rfl
theorem to_rtstmt_IfS (rf : runtime_function) (ot : op_type) (join : Option label) (e : expr) (s1 s2 : stmt) :
    to_rtstmt rf (IfS ot join e s1 s2) = Stmt rf (RTIfS ot join (to_rtexpr e) s1 s2) := rfl
theorem to_rtstmt_Switch (rf : runtime_function) (it : int_type) (e : expr) (m : gmap Int Nat) (bs : List stmt)
    («def» : stmt) : to_rtstmt rf (Switch it e m bs «def») = Stmt rf (RTSwitch it (to_rtexpr e) m bs «def») := rfl
theorem to_rtstmt_Assign (rf : runtime_function) (o : order) (ot : op_type) (e1 e2 : expr) (s : stmt) :
    to_rtstmt rf (Assign o ot e1 e2 s) = Stmt rf (RTAssign o ot (to_rtexpr e1) (to_rtexpr e2) s) := rfl
theorem to_rtstmt_Free (rf : runtime_function) (ly : layout) (e : expr) (s : stmt) :
    to_rtstmt rf (Free ly e s) = Stmt rf (RTFree ly (to_rtexpr e) s) := rfl
theorem to_rtstmt_SkipS (rf : runtime_function) (s : stmt) : to_rtstmt rf (SkipS s) = Stmt rf (RTSkipS s) := rfl
theorem to_rtstmt_StuckS (rf : runtime_function) : to_rtstmt rf StuckS = Stmt rf RTStuckS := rfl
theorem to_rtstmt_ExprS (rf : runtime_function) (e : expr) (s : stmt) :
    to_rtstmt rf (ExprS e s) = Stmt rf (RTExprS (to_rtexpr e) s) := rfl

/-- The simp set that writes a relation's redex and result (`to_rtexpr`/`to_rtstmt` on constructors, the coercion of a
value) in the stepper's runtime form. -/
scoped syntax "rt_unfold" (" at " ident)? : tactic
macro_rules
  | `(tactic| rt_unfold at $h:ident) => `(tactic| simp only [to_rtexpr_Var, to_rtexpr_Val, to_rtexpr_UnOp,
      to_rtexpr_BinOp, to_rtexpr_CopyAllocId, to_rtexpr_Deref, to_rtexpr_Call, to_rtexpr_CAS, to_rtexpr_Concat,
      to_rtexpr_IfE, to_rtexpr_Alloc, to_rtexpr_SkipE, to_rtexpr_StuckE, to_rtstmt_Goto, to_rtstmt_Return,
      to_rtstmt_IfS, to_rtstmt_Switch, to_rtstmt_Assign, to_rtstmt_Free, to_rtstmt_SkipS, to_rtstmt_StuckS,
      to_rtstmt_ExprS, coerce_rtexpr_Val, map_to_rtexpr_Val] at $h:ident)

/-! ### Well-formedness: the stepper's domain where the relations are stated
The relations step the images of source terms (`to_rtexpr`, `to_rtstmt`); the stepper is total on `runtime_expr`. The
two places where the difference is observable: `IfES` returns a branch, which the rule requires to be a source
expression, and `AssignRCtx` (the right operand evaluated first) carries the left operand as a source expression. `wf`
asks exactly that, everywhere in the term; `to_rtexpr` establishes it and the stepper preserves it (`step_wf`). -/

mutual
/-- Well-formedness of a runtime expression, the domain of `step_sound`: every position that Caesium's relations
require to hold a source term (the branches of `IfE`, the left operand of an assignment whose right operand is being
evaluated) holds the image of one. `wf_to_rtexpr` and `wf_to_rtstmt` establish it and the stepper preserves it
(`step_wf`). -/
inductive wf : runtime_expr → Prop
  | Expr (re : rtexpr) : wf_rtexpr re → wf (Expr re)
  | Stmt (rf : runtime_function) (rs : rtstmt) : wf_rtstmt rs → wf (Stmt rf rs)
  | AllocFailed : wf AllocFailed
inductive wf_rtexpr : rtexpr → Prop
  | RTVar (x : var_name) : wf_rtexpr (RTVar x)
  | RTVal (v : val) : wf_rtexpr (RTVal v)
  | RTUnOp (op : un_op) (ot : op_type) (e : runtime_expr) : wf e → wf_rtexpr (RTUnOp op ot e)
  | RTBinOp (op : bin_op) (ot1 ot2 : op_type) (e1 e2 : runtime_expr) :
    wf e1 → wf e2 → wf_rtexpr (RTBinOp op ot1 ot2 e1 e2)
  | RTCopyAllocId (ot1 : op_type) (e1 e2 : runtime_expr) : wf e1 → wf e2 → wf_rtexpr (RTCopyAllocId ot1 e1 e2)
  | RTDeref (o : order) (ot : op_type) (mc : Bool) (e : runtime_expr) : wf e → wf_rtexpr (RTDeref o ot mc e)
  | RTCall (f : runtime_expr) (args : List runtime_expr) : wf f → (∀ e ∈ args, wf e) → wf_rtexpr (RTCall f args)
  | RTCAS (ot : op_type) (e1 e2 e3 : runtime_expr) : wf e1 → wf e2 → wf e3 → wf_rtexpr (RTCAS ot e1 e2 e3)
  | RTConcat (es : List runtime_expr) : (∀ e ∈ es, wf e) → wf_rtexpr (RTConcat es)
  | RTAlloc (ly : layout) (e : runtime_expr) : wf e → wf_rtexpr (RTAlloc ly e)
  | RTIfE (ot : op_type) (e1 e2 e3 : runtime_expr) :
    wf e1 → (∃ e2', e2 = to_rtexpr e2') → (∃ e3', e3 = to_rtexpr e3') → wf_rtexpr (RTIfE ot e1 e2 e3)
  | RTSkipE (e : runtime_expr) : wf e → wf_rtexpr (RTSkipE e)
  | RTStuckE : wf_rtexpr RTStuckE
inductive wf_rtstmt : rtstmt → Prop
  | RTGoto (b : label) : wf_rtstmt (RTGoto b)
  | RTReturn (e : runtime_expr) : wf e → wf_rtstmt (RTReturn e)
  | RTIfS (ot : op_type) (join : Option label) (e : runtime_expr) (s1 s2 : stmt) :
    wf e → wf_rtstmt (RTIfS ot join e s1 s2)
  | RTSwitch (it : int_type) (e : runtime_expr) (m : gmap Int Nat) (bs : List stmt) («def» : stmt) :
    wf e → wf_rtstmt (RTSwitch it e m bs «def»)
  | RTAssign (o : order) (ot : op_type) (e1 e2 : runtime_expr) (s : stmt) :
    wf e1 → wf e2 → (to_val e2 = none → ∃ e1', e1 = to_rtexpr e1') → wf_rtstmt (RTAssign o ot e1 e2 s)
  | RTFree (ly : layout) (e : runtime_expr) (s : stmt) : wf e → wf_rtstmt (RTFree ly e s)
  | RTSkipS (s : stmt) : wf_rtstmt (RTSkipS s)
  | RTStuckS : wf_rtstmt RTStuckS
  | RTExprS (e : runtime_expr) (s : stmt) : wf e → wf_rtstmt (RTExprS e s)
end

theorem wf_to_rtexpr (e : expr) : wf (to_rtexpr e) := by
  refine expr_ind (fun e => wf (to_rtexpr e)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ e
  · intro x; rw [to_rtexpr_Var]; exact wf.Expr _ (wf_rtexpr.RTVar x)
  · intro v; rw [to_rtexpr_Val]; exact wf.Expr _ (wf_rtexpr.RTVal v)
  · intro op ot e ih; rw [to_rtexpr_UnOp]; exact wf.Expr _ (wf_rtexpr.RTUnOp _ _ _ ih)
  · intro op ot1 ot2 e1 e2 ih1 ih2; rw [to_rtexpr_BinOp]; exact wf.Expr _ (wf_rtexpr.RTBinOp _ _ _ _ _ ih1 ih2)
  · intro ot1 e1 e2 ih1 ih2; rw [to_rtexpr_CopyAllocId]; exact wf.Expr _ (wf_rtexpr.RTCopyAllocId _ _ _ ih1 ih2)
  · intro o ot mc e ih; rw [to_rtexpr_Deref]; exact wf.Expr _ (wf_rtexpr.RTDeref _ _ _ _ ih)
  · intro ot e1 e2 e3 ih1 ih2 ih3; rw [to_rtexpr_CAS]; exact wf.Expr _ (wf_rtexpr.RTCAS _ _ _ _ ih1 ih2 ih3)
  · intro f args ihf ihargs
    rw [to_rtexpr_Call]
    refine wf.Expr _ (wf_rtexpr.RTCall _ _ ihf fun e he => ?_)
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
    exact ihargs a ha
  · intro es ihes
    rw [to_rtexpr_Concat]
    refine wf.Expr _ (wf_rtexpr.RTConcat _ fun e he => ?_)
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
    exact ihes a ha
  · intro ot e1 e2 e3 ih1 _ _; rw [to_rtexpr_IfE]; exact wf.Expr _ (wf_rtexpr.RTIfE _ _ _ _ ih1 ⟨e2, rfl⟩ ⟨e3, rfl⟩)
  · intro ly e ih; rw [to_rtexpr_Alloc]; exact wf.Expr _ (wf_rtexpr.RTAlloc _ _ ih)
  · intro e ih; rw [to_rtexpr_SkipE]; exact wf.Expr _ (wf_rtexpr.RTSkipE _ ih)
  · rw [to_rtexpr_StuckE]; exact wf.Expr _ wf_rtexpr.RTStuckE

theorem wf_to_rtstmt (rf : runtime_function) (s : stmt) : wf (to_rtstmt rf s) := by
  cases s with
  | Goto b => exact wf.Stmt _ _ (wf_rtstmt.RTGoto b)
  | Return e => exact wf.Stmt _ _ (wf_rtstmt.RTReturn _ (wf_to_rtexpr e))
  | IfS ot join e s1 s2 => exact wf.Stmt _ _ (wf_rtstmt.RTIfS _ _ _ _ _ (wf_to_rtexpr e))
  | Switch it e m bs d => exact wf.Stmt _ _ (wf_rtstmt.RTSwitch _ _ _ _ _ (wf_to_rtexpr e))
  | Assign o ot e1 e2 s =>
    exact wf.Stmt _ _ (wf_rtstmt.RTAssign _ _ _ _ _ (wf_to_rtexpr e1) (wf_to_rtexpr e2) fun _ => ⟨e1, rfl⟩)
  | Free ly e s => exact wf.Stmt _ _ (wf_rtstmt.RTFree _ _ _ (wf_to_rtexpr e))
  | SkipS s => exact wf.Stmt _ _ (wf_rtstmt.RTSkipS s)
  | StuckS => exact wf.Stmt _ _ wf_rtstmt.RTStuckS
  | ExprS e s => exact wf.Stmt _ _ (wf_rtstmt.RTExprS _ _ (wf_to_rtexpr e))

theorem wf_initial_prog (main : loc) : wf (initial_prog main) := wf_to_rtexpr _

/-! ### The statement's three relations -/

/-- The one step of the stepper that is not Caesium's: a call to a function address with no table entry,
where Caesium is stuck, given its meaning by the externals hook. `Externals.empty` has none. -/
def hook_step (ext : Externals) (es : ExecState) (e e' : runtime_expr) (es' : ExecState) : Prop :=
  ∃ (vf : val) (vs : List val) (f : loc) (h : List val → ExecState → Option (val × ExecState)) (v : val),
    e = Expr (RTCall (Expr (RTVal vf)) (List.map Expr (List.map RTVal vs))) ∧
    val_to_loc vf = some f ∧ f.1 = ProvFnPtr ∧ es.σ.st_fntbl !! f.2 = none ∧
    ext.lookup f.2 = some h ∧ h vs es = some (v, es') ∧ e' = of_val v

theorem hook_step_empty (es : ExecState) (e e' : runtime_expr) (es' : ExecState) :
    ¬ hook_step Externals.empty es e e' es' := by
  rintro ⟨_, _, _, _, _, _, _, _, _, h, _⟩
  simp [Externals.empty] at h

/-- A head step of the stepper: a step of `runtime_step` (lang.v) on the state's `σ`, or the hook's. -/
def Sound (ext : Externals) (es : ExecState) (e e' : runtime_expr) (es' : ExecState) : Prop :=
  runtime_step e es.σ [] e' es'.σ [] ∨ hook_step ext es e e' es'

/-- A step of the stepper: a head step of the redex under an evaluation context (Iris's `prim_step`). -/
def CtxSound (ext : Externals) (es : ExecState) (e e' : runtime_expr) (es' : ExecState) : Prop :=
  ∃ (K : List lang_ectx) (e1 e2 : runtime_expr), e = fill K e1 ∧ e' = fill K e2 ∧ Sound ext es e1 e2 es'

theorem CtxSound.head {ext : Externals} {es : ExecState} {e e' : runtime_expr} {es' : ExecState}
    (h : Sound ext es e e' es') : CtxSound ext es e e' es' :=
  ⟨[], e, e', rfl, rfl, h⟩

theorem CtxSound.item {ext : Externals} {es : ExecState} {e e' : runtime_expr} {es' : ExecState} (Ki : lang_ectx)
    (h : CtxSound ext es e e' es') : CtxSound ext es (lang_fill_item Ki e) (lang_fill_item Ki e') es' := by
  obtain ⟨K, e1, e2, rfl, rfl, hs⟩ := h
  exact ⟨K ++ [Ki], e1, e2, (fill_concat ..).symm, (fill_concat ..).symm, hs⟩

theorem CtxSound.item' {ext : Externals} {es : ExecState} {e e' : runtime_expr} {es' : ExecState} (Ki : lang_ectx)
    (h : CtxSound ext es e e' es') {f f' : runtime_expr} (hf : lang_fill_item Ki e = f)
    (hf' : lang_fill_item Ki e' = f') : CtxSound ext es f f' es' :=
  hf ▸ hf' ▸ h.item Ki

/-! ### The head steps, rule by rule -/

theorem expr_head_step_sound (ext : Externals) (es : ExecState) (re : rtexpr) (e' : runtime_expr) (es' : ExecState) :
    wf_rtexpr re → expr_head_step ext es re = some (e', es') → Sound ext es (Expr re) e' es' := by
  intro hwf h
  unfold expr_head_step at h
  split at h
  · -- SkipES
    rename_i v
    do_simp at h
    obtain ⟨rfl, rfl⟩ := h
    have hs := ExprStep _ _ _ _ _ _ (SkipES v es.σ)
    rt_unfold at hs
    exact Or.inl hs
  · -- UnOpS
    rename_i op ot v
    do_simp at h
    obtain ⟨v', hv, rfl, rfl⟩ := h
    have hs := ExprStep _ _ _ _ _ _ (UnOpS op v es.σ v' ot (eval_un_op?_sound _ _ _ _ _ hv))
    rt_unfold at hs
    exact Or.inl hs
  · -- BinOpS
    rename_i op ot1 ot2 v1 v2
    do_simp at h
    obtain ⟨v', hv, rfl, rfl⟩ := h
    have hs := ExprStep _ _ _ _ _ _ (BinOpS op v1 v2 es.σ v' ot1 ot2 (eval_bin_op?_sound _ _ _ _ _ _ _ hv))
    rt_unfold at hs
    exact Or.inl hs
  · -- DerefS
    rename_i o ot mc v
    do_simp at h
    obtain ⟨l, hl, v', hat, rfl, rfl⟩ := h
    have hs := ExprStep _ _ _ _ _ _
      (DerefS o v l ot v' es.σ mc hl (heap_at?_sound _ _ _ _ _ _ (deref_start_st_sound o) hat))
    rt_unfold at hs
    exact Or.inl hs
  · -- CasFailS, CasSucS
    rename_i ot v1 v2 v3
    do_simp at h
    obtain ⟨l1, hl1, l2, hl2, hv3, hsz, vo, hvo, ve, hve, z1, hz1, z2, hz2, h⟩ := h
    have hvo' : heap_at l1 (ot_layout ot) vo (fun st => ∃ n, st = RSt n) es.σ.st_heap.hs_heap :=
      heap_at?_sound _ _ _ _ _ _ (fun st hst => by cases st with | WSt => simp at hst | RSt n => exact ⟨n, rfl⟩) hvo
    have hve' : heap_at l2 (ot_layout ot) ve (fun st => ∃ n, st = RSt n) es.σ.st_heap.hs_heap :=
      heap_at?_sound _ _ _ _ _ _ (fun st hst => by cases st with | WSt => simp at hst | RSt n => exact ⟨n, rfl⟩) hve
    split at h
    · -- CasFailS
      rename_i hne
      do_simp at h
      obtain ⟨w, hw, rfl, rfl⟩ := h
      obtain rfl := heap_at?_val _ _ _ _ _ _ _ hve hw
      have hs := ExprStep _ _ _ _ _ _ (CasFailS l1 l2 vo ve es.σ z1 z2 v1 v2 v3 ot hl1 hvo' hl2
        (heap_at?_sound _ _ _ _ _ _ (fun _ hst => of_decide_eq_true hst) hw) hz1 hz2 hv3 hsz hne)
      rt_unfold at hs
      exact Or.inl hs
    · -- CasSucS
      rename_i hne
      do_simp at h
      obtain ⟨w, hw, rfl, rfl⟩ := h
      obtain rfl := heap_at?_val _ _ _ _ _ _ _ hvo hw
      have hs := ExprStep _ _ _ _ _ _ (CasSucS l1 l2 ot vo ve es.σ z1 z2 v1 v2 v3 hl1
        (heap_at?_sound _ _ _ _ _ _ (fun _ hst => of_decide_eq_true hst) hw) hl2 hve' hz1 hz2 hv3 hsz (by omega))
      rt_unfold at hs
      exact Or.inl hs
  · -- CallS, or the hook
    rename_i vf args
    do_simp at h
    obtain ⟨vs, hvs, f, hf, hfn, h⟩ := h
    obtain rfl := all_vals_sound _ _ hvs
    split at h
    · -- no table entry: the hook's step
      rename_i hnone
      do_simp at h
      obtain ⟨hk, hhk, ⟨v, es1⟩, hcall, h⟩ := h
      do_simp at h
      obtain ⟨rfl, rfl⟩ := h
      exact Or.inr ⟨vf, vs, f, hk, v, rfl, hf, hfn, hnone, hhk, hcall, rfl⟩
    · -- CallS, or CallFailS where the allocator refuses a stack block
      rename_i fn hfn'
      do_simp at h
      obtain ⟨hlen, hall, h⟩ := h
      split at h
      · -- CallFailS
        do_simp at h
        obtain ⟨rfl, rfl⟩ := h
        have hs := ExprStep _ _ _ _ _ _ (CallFailS es.σ vf vs f fn f.2 hf (Prod.ext hfn rfl) hfn'
          (forall₂_of_zip_all _ _ _ _ hlen hall))
        rt_unfold at hs
        exact Or.inl hs
      rename_i lsv' lsa' es2' hblocks
      do_simp at hblocks
      obtain ⟨⟨lsv, es1⟩, h1, hblocks⟩ := hblocks
      do_simp at hblocks
      obtain ⟨⟨lsa, es2⟩, h2, hblocks⟩ := hblocks
      do_simp at hblocks
      obtain ⟨rfl, rfl, rfl⟩ := hblocks
      do_simp at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hb1, hl1, hf1⟩ := alloc_new_blocks?_sound _ _ _ _ _ _ h1
      obtain ⟨hb2, hl2, hf2⟩ := alloc_new_blocks?_sound _ _ _ _ _ _ h2
      have hs := ExprStep _ _ _ _ _ _ (CallS lsa lsv es.σ es1.σ.st_heap es2.σ.st_heap vf vs f _ fn _ f.2 hf
        (Prod.ext hfn rfl) hfn' (by rw [LeanSupport.Forall2.length_eq hl2, List.length_map])
        (by rw [LeanSupport.Forall2.length_eq hl1, List.length_map]) rfl (forall₂_of_zip_all _ _ _ _ hlen hall) hl2 hl1
        hb1 hb2 rfl)
      have hσ : ({ st_heap := es2.σ.st_heap, st_fntbl := es.σ.st_fntbl } : state) = es2.σ := by
        rw [← hf1, ← hf2]
      refine Or.inl ?_
      rw [← hσ]
      rt_unfold at hs
      exact hs
  · -- ConcatS
    rename_i exprs
    do_simp at h
    obtain ⟨vs, hvs, rfl, rfl⟩ := h
    obtain rfl := all_vals_sound _ _ hvs
    have hs := ExprStep _ _ _ _ _ _ (ConcatS vs es.σ)
    rt_unfold at hs
    exact Or.inl hs
  · -- CopyAllocIdS
    rename_i it v1 v2
    do_simp at h
    obtain ⟨a, h1, l, h2, h3, rfl, rfl⟩ := h
    have hs := ExprStep _ _ _ _ _ _ (CopyAllocIdS es.σ v1 v2 a it l h1 h2 h3)
    rt_unfold at hs
    exact Or.inl hs
  · -- IfES
    rename_i ot v e1 e2
    cases hwf with
    | RTIfE _ _ _ _ _ he1 he2 =>
      obtain ⟨e1', rfl⟩ := he1
      obtain ⟨e2', rfl⟩ := he2
      do_simp at h
      obtain ⟨b, hb, rfl, rfl⟩ := h
      have hs := ExprStep _ _ _ _ _ _ (IfES v ot e1' e2' b es.σ hb)
      rt_unfold at hs
      exact Or.inl hs
  · -- AllocS, or AllocFailS where the allocator refuses the block
    rename_i ly v
    do_simp at h
    obtain ⟨hv, h⟩ := h
    split at h
    · -- AllocFailS
      do_simp at h
      obtain ⟨rfl, rfl⟩ := h
      have hs := ExprStep _ _ _ _ _ _ (AllocFailS v ly es.σ hv)
      rt_unfold at hs
      exact Or.inl hs
    rename_i l es1 hal
    do_simp at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hb, hl, hf⟩ := alloc_new_block?_sound _ _ _ _ _ _ hal
    have hσ : ({ st_heap := es1.σ.st_heap, st_fntbl := es.σ.st_fntbl } : state) = es1.σ := by rw [← hf]
    refine Or.inl ?_
    rw [← hσ]
    have hs := ExprStep _ _ _ _ _ _ (AllocS v l ly es.σ es1.σ.st_heap hv hl hb)
    rt_unfold at hs
    exact hs
  · exact absurd h (by simp)

theorem stmt_head_step_sound (ext : Externals) (es : ExecState) (rf : runtime_function) (rs : rtstmt)
    (e' : runtime_expr) (es' : ExecState) :
    stmt_head_step es rf rs = some (e', es') → Sound ext es (Stmt rf rs) e' es' := by
  intro h
  unfold stmt_head_step at h
  split at h
  · -- AssignS
    rename_i o ot v1 v2 s
    do_simp at h
    obtain ⟨l, hl, hv2, v', hat, rfl, rfl⟩ := h
    have hs := StmtStep _ _ _ _ _ _ _ (AssignS o rf es.σ s v1 v2 l v' ot hl hv2
      (heap_at?_sound _ _ _ _ _ _ (fun _ hst => of_decide_eq_true hst) hat))
    rt_unfold at hs
    exact Or.inl hs
  · -- IfSS
    rename_i ot join v s1 s2
    do_simp at h
    obtain ⟨b, hb, rfl, rfl⟩ := h
    have hs := StmtStep _ _ _ _ _ _ _ (IfSS ot join v s1 s2 rf es.σ b hb)
    rt_unfold at hs
    exact Or.inl hs
  · -- SwitchS
    rename_i it v m bs d
    do_simp at h
    obtain ⟨n, hn, hok, rfl, rfl⟩ := h
    have hs := StmtStep _ _ _ _ _ _ _ (SwitchS rf es.σ v n m bs d d it hn (switch_ok_sound m n bs hok))
    rt_unfold at hs
    exact Or.inl hs
  · -- GotoS
    rename_i b
    do_simp at h
    obtain ⟨s, hb, rfl, rfl⟩ := h
    exact Or.inl (StmtStep _ _ _ _ _ _ _ (GotoS rf es.σ b s hb))
  · -- ReturnS
    rename_i v
    do_simp at h
    obtain ⟨hs', hfree, rfl, rfl⟩ := h
    have hs := StmtStep _ _ _ _ _ _ _ (ReturnS rf es.σ hs' v (free_blocks?_sound _ _ _ _ hfree))
    rt_unfold at hs
    exact Or.inl hs
  · -- FreeS
    rename_i ly v s
    do_simp at h
    obtain ⟨l, hl, hly, hs', hfree, rfl, rfl⟩ := h
    have hs := StmtStep _ _ _ _ _ _ _ (FreeS ly v l s rf es.σ hs' hl hly (free_block?_sound _ _ _ _ _ hfree))
    rt_unfold at hs
    exact Or.inl hs
  · -- SkipSS
    rename_i s
    do_simp at h
    obtain ⟨rfl, rfl⟩ := h
    exact Or.inl (StmtStep _ _ _ _ _ _ _ (SkipSS rf es.σ s))
  · -- ExprSS
    rename_i v s
    do_simp at h
    obtain ⟨rfl, rfl⟩ := h
    have hs := StmtStep _ _ _ _ _ _ _ (ExprSS rf es.σ s v)
    rt_unfold at hs
    exact Or.inl hs
  · exact absurd h (by simp)

/-! ### The theorem: a step of the stepper is a head step of the redex under a context -/

theorem val_of_is_val {e : runtime_expr} (h : is_val e = true) : ∃ v, e = Expr (RTVal v) := is_val_true e h
theorem val_of_not_not {e : runtime_expr} (h : ¬(!is_val e) = true) : ∃ v, e = Expr (RTVal v) :=
  is_val_true e (by cases hv : is_val e <;> simp_all)
theorem none_of_not {e : runtime_expr} (h : ¬ is_val e = true) : to_val e = none :=
  is_val_false e (by cases hv : is_val e <;> simp_all)
theorem none_of_not' {e : runtime_expr} (h : (!is_val e) = true) : to_val e = none :=
  is_val_false e (by cases hv : is_val e <;> simp_all)

/-- The context case: the hole stepped by the induction hypothesis, the node rebuilt around it. -/
theorem ctx_of_map {ext : Externals} {es : ExecState} {e : runtime_expr}
    (ih : ∀ e' es', wf e → step ext es e = some (e', es') → CtxSound ext es e e' es') (hwf : wf e)
    (Ki : lang_ectx) (f : runtime_expr → runtime_expr) (hf : ∀ x, lang_fill_item Ki x = f x) {e' : runtime_expr}
    {es' : ExecState} : (step ext es e).map (fun p => (f p.1, p.2)) = some (e', es') → CtxSound ext es (f e) e' es' := by
  intro h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨⟨e1, es1⟩, hstep, h⟩ := h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact (ih e1 es1 hwf hstep).item' Ki (hf e) (hf e1)

/-- One-step soundness of the stepper: on a well-formed term, a successful `step` is a head step of a redex under an
evaluation context (`CtxSound`), where a head step is a `runtime_step` between the two states or the step of an
externals hook. `step_sound_empty` is the statement without hooks. Nothing is proved about `none` or about `run`. -/
theorem step_sound (ext : Externals) (es : ExecState) (e : runtime_expr) :
    ∀ (e' : runtime_expr) (es' : ExecState), wf e → step ext es e = some (e', es') → CtxSound ext es e e' es' := by
  refine step.induct ext es
    (motive_1 := fun e => ∀ e' es', wf e → step ext es e = some (e', es') → CtxSound ext es e e' es')
    (motive_2 := fun rf rs => ∀ e' es', wf_rtstmt rs → step_rtstmt ext es rf rs = some (e', es') →
      CtxSound ext es (Stmt rf rs) e' es')
    (motive_3 := fun re => ∀ e' es', wf_rtexpr re → step_rtexpr ext es re = some (e', es') →
      CtxSound ext es (Expr re) e' es')
    (motive_4 := fun l => ∀ l' es', (∀ x ∈ l, wf x) → step_list ext es l = some (l', es') →
      ∃ vl e0 el e1, l = List.map Expr (List.map RTVal vl) ++ e0 :: el ∧
        l' = List.map Expr (List.map RTVal vl) ++ e1 :: el ∧ CtxSound ext es e0 e1 es')
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ e
  -- `step`
  · intro re ih e' es' hwf h
    rw [step] at h
    cases hwf with | Expr _ hw => exact ih e' es' hw h
  · intro rf rs ih e' es' hwf h
    rw [step] at h
    cases hwf with | Stmt _ _ hw => exact ih e' es' hw h
  · intro e' es' _ h
    rw [step] at h
    do_simp at h
    obtain ⟨rfl, rfl⟩ := h
    exact CtxSound.head (Or.inl (AllocFailedStep es.σ))
  -- `step_rtexpr`: `RTUnOp`
  · intro op ot e hv e' es' hwf h
    rw [step_rtexpr, ite_eq_left hv] at h
    exact CtxSound.head (expr_head_step_sound ext es _ e' es' hwf h)
  · intro op ot e hv ih e' es' hwf h
    rw [step_rtexpr, ite_eq_right hv] at h
    cases hwf with
    | RTUnOp _ _ _ hw => exact ctx_of_map ih hw (ExprCtx (UnOpCtx op ot)) (fun x => Expr (RTUnOp op ot x)) (fun _ => rfl) h
  -- `RTBinOp`
  · intro op ot1 ot2 e1 e2 h1 ih e' es' hwf h
    rw [step_rtexpr, ite_eq_left h1] at h
    cases hwf with
    | RTBinOp _ _ _ _ _ hw1 _ =>
      exact ctx_of_map ih hw1 (ExprCtx (BinOpLCtx op ot1 ot2 e2)) (fun x => Expr (RTBinOp op ot1 ot2 x e2))
        (fun _ => rfl) h
  · intro op ot1 ot2 e1 e2 h1 h2 ih e' es' hwf h
    rw [step_rtexpr, ite_eq_right h1, ite_eq_left h2] at h
    obtain ⟨v1, rfl⟩ := val_of_not_not h1
    cases hwf with
    | RTBinOp _ _ _ _ _ _ hw2 =>
      exact ctx_of_map ih hw2 (ExprCtx (BinOpRCtx op ot1 ot2 v1))
        (fun x => Expr (RTBinOp op ot1 ot2 (Expr (RTVal v1)) x))
        (fun _ => by simp only [lang_fill_item, expr_fill_item, coerce_rtexpr_Val]) h
  · intro op ot1 ot2 e1 e2 h1 h2 e' es' hwf h
    rw [step_rtexpr, ite_eq_right h1, ite_eq_right h2] at h
    exact CtxSound.head (expr_head_step_sound ext es _ e' es' hwf h)
  -- `RTCopyAllocId`
  · intro ot1 e1 e2 h1 ih e' es' hwf h
    rw [step_rtexpr, ite_eq_left h1] at h
    cases hwf with
    | RTCopyAllocId _ _ _ hw1 _ =>
      exact ctx_of_map ih hw1 (ExprCtx (CopyAllocIdLCtx ot1 e2)) (fun x => Expr (RTCopyAllocId ot1 x e2))
        (fun _ => rfl) h
  · intro ot1 e1 e2 h1 h2 ih e' es' hwf h
    rw [step_rtexpr, ite_eq_right h1, ite_eq_left h2] at h
    obtain ⟨v1, rfl⟩ := val_of_not_not h1
    cases hwf with
    | RTCopyAllocId _ _ _ _ hw2 =>
      exact ctx_of_map ih hw2 (ExprCtx (CopyAllocIdRCtx ot1 v1))
        (fun x => Expr (RTCopyAllocId ot1 (Expr (RTVal v1)) x))
        (fun _ => by simp only [lang_fill_item, expr_fill_item, coerce_rtexpr_Val]) h
  · intro ot1 e1 e2 h1 h2 e' es' hwf h
    rw [step_rtexpr, ite_eq_right h1, ite_eq_right h2] at h
    exact CtxSound.head (expr_head_step_sound ext es _ e' es' hwf h)
  -- `RTDeref`
  · intro o ot mc e hv e' es' hwf h
    rw [step_rtexpr, ite_eq_left hv] at h
    exact CtxSound.head (expr_head_step_sound ext es _ e' es' hwf h)
  · intro o ot mc e hv ih e' es' hwf h
    rw [step_rtexpr, ite_eq_right hv] at h
    cases hwf with
    | RTDeref _ _ _ _ hw =>
      exact ctx_of_map ih hw (ExprCtx (DerefCtx o ot mc)) (fun x => Expr (RTDeref o ot mc x)) (fun _ => rfl) h
  -- `RTCall`
  · intro f args hf ih e' es' hwf h
    rw [step_rtexpr, ite_eq_left hf] at h
    cases hwf with
    | RTCall _ _ hwf _ => exact ctx_of_map ih hwf (ExprCtx (CallLCtx args)) (fun x => Expr (RTCall x args)) (fun _ => rfl) h
  · intro f args hf p hp ih e' es' hwf h
    rw [step_rtexpr, ite_eq_right hf, hp] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨vf, rfl⟩ := val_of_not_not hf
    cases hwf with
    | RTCall _ _ _ hwargs =>
      obtain ⟨vl, e0, el, e1, hargs, hp1, hc⟩ := ih p.1 p.2 hwargs hp
      exact hc.item' (ExprCtx (CallRCtx vf vl el))
        (by rw [hargs]; simp only [lang_fill_item, expr_fill_item, coerce_rtexpr_Val])
        (by rw [hp1]; simp only [lang_fill_item, expr_fill_item, coerce_rtexpr_Val])
  · intro f args hf hp _ e' es' hwf h
    rw [step_rtexpr, ite_eq_right hf, hp] at h
    exact CtxSound.head (expr_head_step_sound ext es _ e' es' hwf h)
  -- `RTCAS`
  · intro ot e1 e2 e3 h1 ih e' es' hwf h
    rw [step_rtexpr, ite_eq_left h1] at h
    cases hwf with
    | RTCAS _ _ _ _ hw1 _ _ =>
      exact ctx_of_map ih hw1 (ExprCtx (CASLCtx ot e2 e3)) (fun x => Expr (RTCAS ot x e2 e3)) (fun _ => rfl) h
  · intro ot e1 e2 e3 h1 h2 ih e' es' hwf h
    rw [step_rtexpr, ite_eq_right h1, ite_eq_left h2] at h
    obtain ⟨v1, rfl⟩ := val_of_not_not h1
    cases hwf with
    | RTCAS _ _ _ _ _ hw2 _ =>
      exact ctx_of_map ih hw2 (ExprCtx (CASMCtx ot v1 e3)) (fun x => Expr (RTCAS ot (Expr (RTVal v1)) x e3))
        (fun _ => by simp only [lang_fill_item, expr_fill_item, coerce_rtexpr_Val]) h
  · intro ot e1 e2 e3 h1 h2 h3 ih e' es' hwf h
    rw [step_rtexpr, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3] at h
    obtain ⟨v1, rfl⟩ := val_of_not_not h1
    obtain ⟨v2, rfl⟩ := val_of_not_not h2
    cases hwf with
    | RTCAS _ _ _ _ _ _ hw3 =>
      exact ctx_of_map ih hw3 (ExprCtx (CASRCtx ot v1 v2))
        (fun x => Expr (RTCAS ot (Expr (RTVal v1)) (Expr (RTVal v2)) x))
        (fun _ => by simp only [lang_fill_item, expr_fill_item, coerce_rtexpr_Val]) h
  · intro ot e1 e2 e3 h1 h2 h3 e' es' hwf h
    rw [step_rtexpr, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3] at h
    exact CtxSound.head (expr_head_step_sound ext es _ e' es' hwf h)
  -- `RTConcat`
  · intro exprs p hp ih e' es' hwf h
    rw [step_rtexpr, hp] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    cases hwf with
    | RTConcat _ hwes =>
      obtain ⟨vl, e0, el, e1, hes, hp1, hc⟩ := ih p.1 p.2 hwes hp
      exact hc.item' (ExprCtx (ConcatCtx vl el)) (by rw [hes]; rfl) (by rw [hp1]; rfl)
  · intro exprs hp _ e' es' hwf h
    rw [step_rtexpr, hp] at h
    exact CtxSound.head (expr_head_step_sound ext es _ e' es' hwf h)
  -- `RTIfE`
  · intro ot e1 e2 e3 hv e' es' hwf h
    rw [step_rtexpr, ite_eq_left hv] at h
    exact CtxSound.head (expr_head_step_sound ext es _ e' es' hwf h)
  · intro ot e1 e2 e3 hv ih e' es' hwf h
    rw [step_rtexpr, ite_eq_right hv] at h
    cases hwf with
    | RTIfE _ _ _ _ hw1 _ _ =>
      exact ctx_of_map ih hw1 (ExprCtx (IfECtx ot e2 e3)) (fun x => Expr (RTIfE ot x e2 e3)) (fun _ => rfl) h
  -- `RTAlloc`
  · intro ly e hv e' es' hwf h
    rw [step_rtexpr, ite_eq_left hv] at h
    exact CtxSound.head (expr_head_step_sound ext es _ e' es' hwf h)
  · intro ly e hv ih e' es' hwf h
    rw [step_rtexpr, ite_eq_right hv] at h
    cases hwf with
    | RTAlloc _ _ hw => exact ctx_of_map ih hw (ExprCtx (AllocCtx ly)) (fun x => Expr (RTAlloc ly x)) (fun _ => rfl) h
  -- `RTSkipE`
  · intro e hv e' es' hwf h
    rw [step_rtexpr, ite_eq_left hv] at h
    exact CtxSound.head (expr_head_step_sound ext es _ e' es' hwf h)
  · intro e hv ih e' es' hwf h
    rw [step_rtexpr, ite_eq_right hv] at h
    cases hwf with
    | RTSkipE _ hw => exact ctx_of_map ih hw (ExprCtx SkipECtx) (fun x => Expr (RTSkipE x)) (fun _ => rfl) h
  -- `RTVar`, `RTVal`, `RTStuckE`
  · intro x e' es' hwf h
    rw [step_rtexpr] at h
    exact CtxSound.head (expr_head_step_sound ext es _ e' es' hwf h)
  · intro v e' es' hwf h
    rw [step_rtexpr] at h
    exact CtxSound.head (expr_head_step_sound ext es _ e' es' hwf h)
  · intro e' es' hwf h
    rw [step_rtexpr] at h
    exact CtxSound.head (expr_head_step_sound ext es _ e' es' hwf h)
  -- `step_rtstmt`: `RTAssign` (right to left)
  · intro rf o ot e1 e2 s h2 ih e' es' hwf h
    rw [step_rtstmt, ite_eq_left h2] at h
    cases hwf with
    | RTAssign _ _ _ _ _ _ hw2 hsrc =>
      obtain ⟨e1', rfl⟩ := hsrc (none_of_not' h2)
      exact ctx_of_map ih hw2 (StmtCtx (AssignRCtx o ot e1' s) rf)
        (fun x => Stmt rf (RTAssign o ot (to_rtexpr e1') x s)) (fun _ => rfl) h
  · intro rf o ot e1 e2 s h2 h1 ih e' es' hwf h
    rw [step_rtstmt, ite_eq_right h2, ite_eq_left h1] at h
    obtain ⟨v2, rfl⟩ := val_of_not_not h2
    cases hwf with
    | RTAssign _ _ _ _ _ hw1 _ _ =>
      exact ctx_of_map ih hw1 (StmtCtx (AssignLCtx o ot v2 s) rf)
        (fun x => Stmt rf (RTAssign o ot x (Expr (RTVal v2)) s))
        (fun _ => by simp only [lang_fill_item, stmt_fill_item, coerce_rtexpr_Val]) h
  · intro rf o ot e1 e2 s h2 h1 e' es' _ h
    rw [step_rtstmt, ite_eq_right h2, ite_eq_right h1] at h
    exact CtxSound.head (stmt_head_step_sound ext es rf _ e' es' h)
  -- `RTReturn`
  · intro rf e hv e' es' _ h
    rw [step_rtstmt, ite_eq_left hv] at h
    exact CtxSound.head (stmt_head_step_sound ext es rf _ e' es' h)
  · intro rf e hv ih e' es' hwf h
    rw [step_rtstmt, ite_eq_right hv] at h
    cases hwf with
    | RTReturn _ hw => exact ctx_of_map ih hw (StmtCtx ReturnCtx rf) (fun x => Stmt rf (RTReturn x)) (fun _ => rfl) h
  -- `RTFree`
  · intro rf ly e s hv e' es' _ h
    rw [step_rtstmt, ite_eq_left hv] at h
    exact CtxSound.head (stmt_head_step_sound ext es rf _ e' es' h)
  · intro rf ly e s hv ih e' es' hwf h
    rw [step_rtstmt, ite_eq_right hv] at h
    cases hwf with
    | RTFree _ _ _ hw =>
      exact ctx_of_map ih hw (StmtCtx (FreeCtx ly s) rf) (fun x => Stmt rf (RTFree ly x s)) (fun _ => rfl) h
  -- `RTIfS`
  · intro rf ot join e s1 s2 hv e' es' _ h
    rw [step_rtstmt, ite_eq_left hv] at h
    exact CtxSound.head (stmt_head_step_sound ext es rf _ e' es' h)
  · intro rf ot join e s1 s2 hv ih e' es' hwf h
    rw [step_rtstmt, ite_eq_right hv] at h
    cases hwf with
    | RTIfS _ _ _ _ _ hw =>
      exact ctx_of_map ih hw (StmtCtx (IfSCtx ot join s1 s2) rf) (fun x => Stmt rf (RTIfS ot join x s1 s2))
        (fun _ => rfl) h
  -- `RTSwitch`
  · intro rf it e m bs d hv e' es' _ h
    rw [step_rtstmt, ite_eq_left hv] at h
    exact CtxSound.head (stmt_head_step_sound ext es rf _ e' es' h)
  · intro rf it e m bs d hv ih e' es' hwf h
    rw [step_rtstmt, ite_eq_right hv] at h
    cases hwf with
    | RTSwitch _ _ _ _ _ hw =>
      exact ctx_of_map ih hw (StmtCtx (SwitchCtx it m bs d) rf) (fun x => Stmt rf (RTSwitch it x m bs d))
        (fun _ => rfl) h
  -- `RTExprS`
  · intro rf e s hv e' es' _ h
    rw [step_rtstmt, ite_eq_left hv] at h
    exact CtxSound.head (stmt_head_step_sound ext es rf _ e' es' h)
  · intro rf e s hv ih e' es' hwf h
    rw [step_rtstmt, ite_eq_right hv] at h
    cases hwf with
    | RTExprS _ _ hw =>
      exact ctx_of_map ih hw (StmtCtx (ExprSCtx s) rf) (fun x => Stmt rf (RTExprS x s)) (fun _ => rfl) h
  -- `RTGoto`, `RTSkipS`, `RTStuckS`
  · intro rf b e' es' _ h
    rw [step_rtstmt] at h
    exact CtxSound.head (stmt_head_step_sound ext es rf _ e' es' h)
  · intro rf s e' es' _ h
    rw [step_rtstmt] at h
    exact CtxSound.head (stmt_head_step_sound ext es rf _ e' es' h)
  · intro rf e' es' _ h
    rw [step_rtstmt] at h
    exact CtxSound.head (stmt_head_step_sound ext es rf _ e' es' h)
  -- `step_list`
  · intro l' es' _ h
    rw [step_list] at h
    exact absurd h (by simp)
  · intro e rest hv ih l' es' hwf h
    rw [step_list, ite_eq_left hv, Option.map_eq_some_iff] at h
    obtain ⟨p, hp, hpe⟩ := h
    simp only [Prod.mk.injEq] at hpe
    obtain ⟨rfl, rfl⟩ := hpe
    obtain ⟨v, rfl⟩ := val_of_is_val hv
    obtain ⟨vl, e0, el, e1, hrest, hp1, hc⟩ := ih p.1 p.2 (fun x hx => hwf x (List.mem_cons_of_mem _ hx)) hp
    refine ⟨v :: vl, e0, el, e1, ?_, ?_, hc⟩
    · rw [hrest]; rfl
    · rw [hp1]; rfl
  · intro e rest hv ih l' es' hwf h
    rw [step_list, ite_eq_right hv, Option.map_eq_some_iff] at h
    obtain ⟨p, hp, hpe⟩ := h
    simp only [Prod.mk.injEq] at hpe
    obtain ⟨rfl, rfl⟩ := hpe
    exact ⟨[], e, rest, p.1, rfl, rfl, ih p.1 p.2 (hwf e (List.mem_cons_self ..)) hp⟩

/-- Under `Externals.empty` — Caesium's own meaning — every step of the stepper is a `runtime_step` of
the redex under an evaluation context: the stepper's result is one of the relation's. -/
theorem step_sound_empty (es : ExecState) (e e' : runtime_expr) (es' : ExecState) :
    wf e → step Externals.empty es e = some (e', es') →
    ∃ (K : List lang_ectx) (e1 e2 : runtime_expr), e = fill K e1 ∧ e' = fill K e2 ∧
      runtime_step e1 es.σ [] e2 es'.σ [] := by
  intro hwf h
  obtain ⟨K, e1, e2, rfl, rfl, hs⟩ := step_sound Externals.empty es _ e' es' hwf h
  exact ⟨K, e1, e2, rfl, rfl, hs.resolve_right (hook_step_empty _ _ _ _)⟩

/-! ### Well-formedness is preserved: the stepper's whole run from `initial_prog` is within the theorem's domain -/

theorem runtime_step_wf (e : runtime_expr) (σ : state) (e' : runtime_expr) (σ' : state) :
    runtime_step e σ [] e' σ' [] → wf e' := by
  intro h
  cases h with
  | ExprStep _ _ _ _ _ _ hs =>
    cases hs
    all_goals first
      | exact wf_to_rtexpr _
      | exact wf_to_rtstmt _ _
      | exact wf.AllocFailed
      | (split <;> exact wf_to_rtexpr _)
  | StmtStep _ _ _ _ _ _ _ hs =>
    cases hs
    all_goals first
      | exact wf_to_rtstmt _ _
      | exact wf_to_rtexpr _
  | AllocFailedStep => exact wf.AllocFailed

theorem Sound.wf {ext : Externals} {es : ExecState} {e e' : runtime_expr} {es' : ExecState}
    (h : Sound ext es e e' es') : wf e' := by
  cases h with
  | inl h => exact runtime_step_wf _ _ _ _ h
  | inr h =>
    obtain ⟨_, _, _, _, v, _, _, _, _, _, _, rfl⟩ := h
    exact wf.Expr _ (wf_rtexpr.RTVal v)

/-- Proof tooling: an element of a list replaced by a well-formed one. -/
theorem wf_list_replace (vl : List val) (e e' : runtime_expr) (el : List runtime_expr)
    (h : ∀ x ∈ List.map Expr (List.map RTVal vl) ++ e :: el, wf x) (he' : wf e') :
    ∀ x ∈ List.map Expr (List.map RTVal vl) ++ e' :: el, wf x := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact h x (List.mem_append_left _ hx)
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact he'
    · exact h x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))

theorem wf_fill_item_inv (Ki : lang_ectx) (e : runtime_expr) : wf (lang_fill_item Ki e) → wf e := by
  intro h
  cases Ki with
  | ExprCtx E =>
    cases E <;> (try (cases h with | Expr _ hw => (cases hw; assumption)))
    · cases h with
      | Expr _ hw => cases hw with
        | RTCall _ _ _ hargs => exact hargs e (List.mem_append_right _ (List.mem_cons_self ..))
    · cases h with
      | Expr _ hw => cases hw with
        | RTConcat _ hes => exact hes e (List.mem_append_right _ (List.mem_cons_self ..))
  | StmtCtx E rf =>
    cases E <;> (cases h with | Stmt _ _ hw => (cases hw; assumption))

theorem wf_fill_item (Ki : lang_ectx) (e e' : runtime_expr) :
    wf (lang_fill_item Ki e) → wf e' → wf (lang_fill_item Ki e') := by
  intro h he'
  cases Ki with
  | ExprCtx E =>
    cases E <;> (try (cases h with | Expr _ hw => (cases hw; refine wf.Expr _ ?_; constructor <;> assumption)))
    · cases h with
      | Expr _ hw => cases hw with
        | RTCall _ _ hf hargs => exact wf.Expr _ (wf_rtexpr.RTCall _ _ hf (wf_list_replace _ _ _ _ hargs he'))
    · cases h with
      | Expr _ hw => cases hw with
        | RTConcat _ hes => exact wf.Expr _ (wf_rtexpr.RTConcat _ (wf_list_replace _ _ _ _ hes he'))
  | StmtCtx E rf =>
    cases E <;> (try (cases h with | Stmt _ _ hw => (cases hw; refine wf.Stmt _ _ ?_; constructor <;> assumption)))
    · cases h with
      | Stmt _ _ hw => cases hw with
        | RTAssign _ _ _ _ _ hw1 _ _ => exact wf.Stmt _ _ (wf_rtstmt.RTAssign _ _ _ _ _ hw1 he' fun _ => ⟨_, rfl⟩)
    · cases h with
      | Stmt _ _ hw => cases hw with
        | RTAssign _ _ _ _ _ _ hw2 _ =>
          exact wf.Stmt _ _ (wf_rtstmt.RTAssign _ _ _ _ _ he' hw2 fun hn => absurd hn (by rw [coerce_rtexpr_Val]; simp [to_val]))

theorem wf_fill_inv (K : List lang_ectx) (e : runtime_expr) : wf (fill K e) → wf e := by
  induction K generalizing e with
  | nil => exact id
  | cons Ki K ih => intro h; exact wf_fill_item_inv Ki e (ih _ h)

theorem wf_fill (K : List lang_ectx) (e e' : runtime_expr) : wf (fill K e) → wf e' → wf (fill K e') := by
  induction K generalizing e e' with
  | nil => intro _ h; exact h
  | cons Ki K ih => intro h he'; exact ih _ _ h (wf_fill_item Ki e e' (wf_fill_inv K _ h) he')

theorem step_wf (ext : Externals) (es : ExecState) (e e' : runtime_expr) (es' : ExecState) :
    wf e → step ext es e = some (e', es') → wf e' := by
  intro hwf h
  obtain ⟨K, e1, e2, rfl, rfl, hs⟩ := step_sound ext es _ e' es' hwf h
  exact wf_fill K e1 e2 hwf hs.wf

end Exec
end RefinedC.Caesium
